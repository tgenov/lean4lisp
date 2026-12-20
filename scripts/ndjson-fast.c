/* scripts/ndjson-fast.c -- Fast C11 NDJSON 3.1.0 analyzer & modular slicer
 * for multi-GB Lean 4 exports (e.g. build/grh-main.ndjson, 4.9 GB, 95M lines).
 *
 * Untrusted proposer (0 LOC in Soundness TCB): every emitted slice is
 * certified by build/kc-interp / build/kc-native (--check-export).
 *
 * Modes:
 *   ndjson-fast stats FILE.ndjson
 *   ndjson-fast spine FILE.ndjson [TOP_N]
 *   ndjson-fast slice FILE.ndjson TARGET[,T2...] OUT.ndjson [--stop-axioms A,B,...] [--opaque D1,D2,...]
 *   ndjson-fast opaque-candidates FILE.ndjson TARGET[,T2...] [--stop-axioms A,B,...] [--prefix P] [--top N]
 *   ndjson-fast bottlenecks FILE.ndjson TARGET [--stop-axioms A,B,...] [--prefix P] [--top N] [--emit-outline OUT.sexp]
 *   ndjson-fast propose-outline FILE.ndjson TARGET[,T2...] OUT.sexp [--milestones K] [--max-fan-in F] [--min-dom N] [--prefix P] [--include-defs] [--allow-internal]
 *   ndjson-fast port-plan FILE.ndjson [--target THM] [--profile PROF] [--opaque-prune] [--ported-out OUT.ndjson] [--markdown-out PLAN.md] [-o REPORT.json] [--jobs N]
 */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "oom (%zu bytes)\n", n); exit(1); }
    return p;
}
static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz);
    if (!p) { fprintf(stderr, "oom (%zu x %zu)\n", n, sz); exit(1); }
    return p;
}
static void *xrealloc(void *p, size_t n) {
    p = realloc(p, n ? n : 1);
    if (!p) { fprintf(stderr, "oom (%zu bytes)\n", n); exit(1); }
    return p;
}

/* ---------- Fast inline JSON line scanners (for leanexport 3.1.0 lines) ---------- */

static inline const char *find_key(const char *s, const char *end, const char *key, size_t klen) {
    const char *p = s;
    while (p + klen + 3 < end) {
        p = (const char *)memchr(p, '"', (size_t)(end - p));
        if (!p || p + klen + 3 >= end) return NULL;
        if (p[klen + 1] == '"' && memcmp(p + 1, key, klen) == 0) {
            const char *q = p + klen + 2;
            while (q < end && (*q == ' ' || *q == '\t')) q++;
            if (q < end && *q == ':') {
                q++;
                while (q < end && (*q == ' ' || *q == '\t')) q++;
                return q;
            }
        }
        p++;
    }
    return NULL;
}

static inline uint32_t parse_u32(const char *p, const char *end, const char **out_end) {
    uint32_t v = 0;
    while (p < end && *p >= '0' && *p <= '9') { v = v * 10u + (uint32_t)(*p - '0'); p++; }
    if (out_end) *out_end = p;
    return v;
}

/* Parse a JSON array of uint32s starting at '[' */
static size_t parse_u32_array(const char *p, const char *end, uint32_t **out_arr, size_t *out_cap) {
    size_t n = 0;
    if (!p || p >= end || *p != '[') return 0;
    p++;
    while (p < end && *p != ']') {
        while (p < end && (*p == ' ' || *p == ',' || *p == '\t')) p++;
        if (p >= end || *p == ']') break;
        if (*p >= '0' && *p <= '9') {
            uint32_t v = parse_u32(p, end, &p);
            if (n == *out_cap) {
                *out_cap = *out_cap ? *out_cap * 2 : 16;
                *out_arr = (uint32_t *)xrealloc(*out_arr, *out_cap * sizeof(uint32_t));
            }
            (*out_arr)[n++] = v;
        } else {
            p++;
        }
    }
    return n;
}

/* ---------- Data structures ---------- */

typedef struct {
    uint32_t pre;
    bool is_num;
    uint32_t num;
    uint64_t off;
    uint32_t slen;
    uint64_t line_off;
    uint32_t line_len;
} NameEntry;

typedef struct {
    uint8_t kind; /* 1=succ, 2=max, 3=imax, 4=param */
    uint32_t a, b;
    uint64_t line_off;
    uint32_t line_len;
} LevelEntry;

enum {
    ET_NONE = 0, ET_BVAR = 1, ET_SORT = 2, ET_CONST = 3, ET_APP = 4,
    ET_LAM = 5, ET_PI = 6, ET_LET = 7, ET_PROJ = 8, ET_NATLIT = 9,
    ET_STRLIT = 10, ET_MDATA = 11, ET_BYTEARR = 12
};

typedef struct {
    uint8_t tag;
    uint32_t a0, a1, a2; /* meaning depends on tag; for CONST: a0=name_id, a1=off into us_pool, a2=n_us */
} ExprNode;

enum { DK_AXIOM = 1, DK_DEF = 2, DK_THM = 3, DK_OPAQUE = 4, DK_IND = 5, DK_QUOT = 6 };

typedef struct {
    uint8_t kind;
    uint32_t primary_nid;
    uint32_t type_eid;
    uint32_t val_eid;
    uint64_t line_off;
    uint32_t line_len;
    uint32_t extra_eids_off; /* for inductive: all exprs in types/ctors/recs */
    uint32_t extra_eids_len;
    uint32_t names_off;      /* all name_ids declared by this decl */
    uint32_t names_len;
    uint32_t uparams_off;    /* levelParams name_ids (for axiom rewrite) */
    uint32_t uparams_len;
} DeclEntry;

typedef struct {
    const char *base;
    size_t size;
    uint64_t meta_off;
    uint32_t meta_len;

    NameEntry *names;
    uint32_t max_in, cap_in;
    char **name_str;

    LevelEntry *levels;
    uint32_t max_il, cap_il;

    ExprNode *exprs;
    uint64_t *expr_line_off;
    uint32_t *expr_line_len;
    uint32_t max_ie, cap_ie;
    bool has_expr_lines;

    uint32_t *us_pool;
    size_t us_len, us_cap;

    DeclEntry *decls;
    uint32_t n_decls, cap_decls;

    uint32_t *extra_eids;
    size_t extra_eids_len, extra_eids_cap;

    uint32_t *decl_names_pool;
    size_t decl_names_len, decl_names_cap;

    uint32_t *uparams_pool;
    size_t uparams_len, uparams_cap;

    /* name_id -> decl_idx + 1 (0 = not declared) */
    uint32_t *nid_to_decl;

    /* string -> decl_idx + 1 hash table */
    uint32_t *str_ht;
    size_t str_ht_cap;
} ExportDB;

static uint64_t fnv1a(const char *s) {
    uint64_t h = 1469598103934665603ULL;
    for (; *s; s++) { h ^= (uint8_t)*s; h *= 1099511628211ULL; }
    return h;
}

static const char *resolve_name(ExportDB *db, uint32_t nid) {
    if (nid == 0) return "[anonymous]";
    if (nid > db->max_in) return "?";
    if (db->name_str[nid]) return db->name_str[nid];
    /* Iterative resolve */
    uint32_t stack[64];
    int sp = 0;
    uint32_t cur = nid;
    while (cur != 0 && cur <= db->max_in && !db->name_str[cur] && sp < 64) {
        stack[sp++] = cur;
        cur = db->names[cur].pre;
    }
    while (sp > 0) {
        uint32_t id = stack[--sp];
        NameEntry *ne = &db->names[id];
        const char *pre_s = (ne->pre == 0) ? NULL : db->name_str[ne->pre];
        char numbuf[32];
        const char *comp;
        size_t clen;
        if (ne->is_num) {
            clen = (size_t)snprintf(numbuf, sizeof(numbuf), "%" PRIu32, ne->num);
            comp = numbuf;
        } else {
            comp = db->base + ne->off;
            clen = ne->slen;
        }
        size_t plen = pre_s ? strlen(pre_s) : 0;
        char *out = (char *)xmalloc(plen + (pre_s ? 1 : 0) + clen + 1);
        size_t pos = 0;
        if (pre_s) { memcpy(out, pre_s, plen); out[plen] = '.'; pos = plen + 1; }
        memcpy(out + pos, comp, clen);
        out[pos + clen] = '\0';
        db->name_str[id] = out;
    }
    return db->name_str[nid] ? db->name_str[nid] : "?";
}

static uint32_t find_decl_by_str(ExportDB *db, const char *name) {
    if (!db->str_ht_cap) return 0;
    uint64_t h = fnv1a(name);
    size_t mask = db->str_ht_cap - 1;
    size_t idx = (size_t)(h & mask);
    while (db->str_ht[idx]) {
        uint32_t nid = db->str_ht[idx];
        const char *s = resolve_name(db, nid);
        if (strcmp(s, name) == 0) return db->nid_to_decl[nid];
        idx = (idx + 1) & mask;
    }
    return 0;
}

static void str_ht_insert(ExportDB *db, uint32_t nid) {
    const char *s = resolve_name(db, nid);
    uint64_t h = fnv1a(s);
    size_t mask = db->str_ht_cap - 1;
    size_t idx = (size_t)(h & mask);
    while (db->str_ht[idx]) {
        if (db->str_ht[idx] == nid) return;
        idx = (idx + 1) & mask;
    }
    db->str_ht[idx] = nid;
}

static void pool_push(uint32_t **pool, size_t *len, size_t *cap, uint32_t v) {
    if (*len == *cap) {
        *cap = *cap ? *cap * 2 : 1024;
        *pool = (uint32_t *)xrealloc(*pool, *cap * sizeof(uint32_t));
    }
    (*pool)[(*len)++] = v;
}

static void free_export(ExportDB *db) {
    if (!db) return;
    if (db->base && db->base != MAP_FAILED && db->size > 0) {
        munmap((void *)db->base, db->size);
    }
    if (db->name_str) {
        for (uint32_t i = 0; i <= db->max_in; i++) free(db->name_str[i]);
        free(db->name_str);
    }
    free(db->names);
    free(db->levels);
    free(db->exprs);
    free(db->expr_line_off);
    free(db->expr_line_len);
    free(db->us_pool);
    free(db->decls);
    free(db->extra_eids);
    free(db->decl_names_pool);
    free(db->uparams_pool);
    free(db->nid_to_decl);
    free(db->str_ht);
    memset(db, 0, sizeof(*db));
}

static void load_export_ex(ExportDB *db, const char *path, bool keep_expr_lines, bool quiet) {
    double t0 = now_sec();
    memset(db, 0, sizeof(*db));
    db->has_expr_lines = keep_expr_lines;
    int fd = open(path, O_RDONLY);
    if (fd < 0) { perror(path); exit(1); }
    struct stat st;
    if (fstat(fd, &st) != 0) { perror("fstat"); exit(1); }
    db->size = (size_t)st.st_size;
    if (db->size > 0) {
        db->base = (const char *)mmap(NULL, db->size, PROT_READ, MAP_PRIVATE, fd, 0);
        if (db->base == MAP_FAILED) { perror("mmap"); exit(1); }
        posix_madvise((void *)db->base, db->size, POSIX_MADV_SEQUENTIAL);
    } else {
        db->base = "";
    }
    close(fd);

    bool large = db->size >= (64ULL << 20);
    db->cap_in = large ? 2000000 : 16384;
    db->names = (NameEntry *)xcalloc(db->cap_in, sizeof(NameEntry));
    db->cap_il = large ? 500000 : 4096;
    db->levels = (LevelEntry *)xcalloc(db->cap_il, sizeof(LevelEntry));
    db->cap_ie = large ? 100000000 : 65536;
    db->exprs = (ExprNode *)xcalloc(db->cap_ie, sizeof(ExprNode));
    if (keep_expr_lines) {
        db->expr_line_off = (uint64_t *)xcalloc(db->cap_ie, sizeof(uint64_t));
        db->expr_line_len = (uint32_t *)xcalloc(db->cap_ie, sizeof(uint32_t));
    }
    db->cap_decls = large ? 500000 : 4096;
    db->decls = (DeclEntry *)xcalloc(db->cap_decls, sizeof(DeclEntry));

    uint32_t *tmp_arr = NULL; size_t tmp_cap = 0;

    const char *p = db->base, *eof = db->base + db->size;
    uint64_t line_no = 0;
    while (p < eof) {
        const char *nl = (const char *)memchr(p, '\n', (size_t)(eof - p));
        const char *le = nl ? nl : eof;
        uint64_t loff = (uint64_t)(p - db->base);
        uint32_t llen = (uint32_t)(le - p);
        line_no++;

        if (llen < 4 || p[0] != '{') { p = nl ? nl + 1 : eof; continue; }

        if (line_no == 1 && find_key(p, le, "meta", 4)) {
            db->meta_off = loff; db->meta_len = llen;
        } else if (memcmp(p, "{\"in\":", 6) == 0) {
            uint32_t id = parse_u32(p + 6, le, NULL);
            if (id >= db->cap_in) {
                uint32_t nc = db->cap_in * 2; while (nc <= id) nc *= 2;
                db->names = (NameEntry *)xrealloc(db->names, nc * sizeof(NameEntry));
                memset(db->names + db->cap_in, 0, (nc - db->cap_in) * sizeof(NameEntry));
                db->cap_in = nc;
            }
            if (id > db->max_in) db->max_in = id;
            NameEntry *ne = &db->names[id];
            ne->line_off = loff; ne->line_len = llen;
            const char *pre_p = find_key(p + 6, le, "pre", 3);
            ne->pre = pre_p ? parse_u32(pre_p, le, NULL) : 0;
            const char *num_p = find_key(p + 6, le, "num", 3);
            if (num_p) {
                ne->is_num = true;
                const char *ip = find_key(num_p, le, "i", 1);
                ne->num = ip ? parse_u32(ip, le, NULL) : 0;
            } else {
                ne->is_num = false;
                const char *sp = find_key(p + 6, le, "str", 3);
                if (sp) sp = find_key(sp, le, "str", 3);
                if (sp && sp < le && *sp == '"') {
                    sp++;
                    const char *q = sp;
                    while (q < le && *q != '"') { if (*q == '\\' && q + 1 < le) q += 2; else q++; }
                    ne->off = (uint64_t)(sp - db->base);
                    ne->slen = (uint32_t)(q - sp);
                }
            }
        } else if (memcmp(p, "{\"il\":", 6) == 0) {
            uint32_t id = parse_u32(p + 6, le, NULL);
            if (id >= db->cap_il) {
                uint32_t nc = db->cap_il * 2; while (nc <= id) nc *= 2;
                db->levels = (LevelEntry *)xrealloc(db->levels, nc * sizeof(LevelEntry));
                memset(db->levels + db->cap_il, 0, (nc - db->cap_il) * sizeof(LevelEntry));
                db->cap_il = nc;
            }
            if (id > db->max_il) db->max_il = id;
            LevelEntry *lv = &db->levels[id];
            lv->line_off = loff; lv->line_len = llen;
            const char *kp;
            if ((kp = find_key(p + 6, le, "succ", 4))) { lv->kind = 1; lv->a = parse_u32(kp, le, NULL); }
            else if ((kp = find_key(p + 6, le, "max", 3))) {
                lv->kind = 2; size_t nn = parse_u32_array(kp, le, &tmp_arr, &tmp_cap);
                if (nn >= 2) { lv->a = tmp_arr[0]; lv->b = tmp_arr[1]; }
            } else if ((kp = find_key(p + 6, le, "imax", 4))) {
                lv->kind = 3; size_t nn = parse_u32_array(kp, le, &tmp_arr, &tmp_cap);
                if (nn >= 2) { lv->a = tmp_arr[0]; lv->b = tmp_arr[1]; }
            } else if ((kp = find_key(p + 6, le, "param", 5))) { lv->kind = 4; lv->a = parse_u32(kp, le, NULL); }
        } else {
            const char *iep = find_key(p, le, "ie", 2);
            if (iep) {
                uint32_t id = parse_u32(iep, le, NULL);
                if (id >= db->cap_ie) {
                    uint32_t nc = db->cap_ie * 2; while (nc <= id) nc *= 2;
                    db->exprs = (ExprNode *)xrealloc(db->exprs, nc * sizeof(ExprNode));
                    memset(db->exprs + db->cap_ie, 0, (nc - db->cap_ie) * sizeof(ExprNode));
                    if (keep_expr_lines) {
                        db->expr_line_off = (uint64_t *)xrealloc(db->expr_line_off, nc * sizeof(uint64_t));
                        db->expr_line_len = (uint32_t *)xrealloc(db->expr_line_len, nc * sizeof(uint32_t));
                        memset(db->expr_line_off + db->cap_ie, 0, (nc - db->cap_ie) * sizeof(uint64_t));
                        memset(db->expr_line_len + db->cap_ie, 0, (nc - db->cap_ie) * sizeof(uint32_t));
                    }
                    db->cap_ie = nc;
                }
                if (id > db->max_ie) db->max_ie = id;
                if (keep_expr_lines) { db->expr_line_off[id] = loff; db->expr_line_len[id] = llen; }
                ExprNode *en = &db->exprs[id];
                const char *kp;
                if ((kp = find_key(p, le, "app", 3))) {
                    en->tag = ET_APP;
                    const char *fp = find_key(kp, le, "fn", 2), *ap = find_key(kp, le, "arg", 3);
                    en->a0 = fp ? parse_u32(fp, le, NULL) : 0;
                    en->a1 = ap ? parse_u32(ap, le, NULL) : 0;
                } else if ((kp = find_key(p, le, "const", 5))) {
                    en->tag = ET_CONST;
                    const char *np = find_key(kp, le, "name", 4), *up = find_key(kp, le, "us", 2);
                    en->a0 = np ? parse_u32(np, le, NULL) : 0;
                    size_t nu = parse_u32_array(up, le, &tmp_arr, &tmp_cap);
                    en->a1 = (uint32_t)db->us_len;
                    en->a2 = (uint32_t)nu;
                    for (size_t i = 0; i < nu; i++) pool_push(&db->us_pool, &db->us_len, &db->us_cap, tmp_arr[i]);
                } else if ((kp = find_key(p, le, "bvar", 4))) {
                    en->tag = ET_BVAR; en->a0 = parse_u32(kp, le, NULL);
                } else if ((kp = find_key(p, le, "lam", 3))) {
                    en->tag = ET_LAM;
                    const char *tp = find_key(kp, le, "type", 4), *bp = find_key(kp, le, "body", 4), *np = find_key(kp, le, "name", 4);
                    en->a0 = tp ? parse_u32(tp, le, NULL) : 0;
                    en->a1 = bp ? parse_u32(bp, le, NULL) : 0;
                    en->a2 = np ? parse_u32(np, le, NULL) : 0;
                } else if ((kp = find_key(p, le, "forallE", 7))) {
                    en->tag = ET_PI;
                    const char *tp = find_key(kp, le, "type", 4), *bp = find_key(kp, le, "body", 4), *np = find_key(kp, le, "name", 4);
                    en->a0 = tp ? parse_u32(tp, le, NULL) : 0;
                    en->a1 = bp ? parse_u32(bp, le, NULL) : 0;
                    en->a2 = np ? parse_u32(np, le, NULL) : 0;
                } else if ((kp = find_key(p, le, "sort", 4))) {
                    en->tag = ET_SORT; en->a0 = parse_u32(kp, le, NULL);
                } else if ((kp = find_key(p, le, "letE", 4))) {
                    en->tag = ET_LET;
                    const char *tp = find_key(kp, le, "type", 4), *vp = find_key(kp, le, "value", 5), *bp = find_key(kp, le, "body", 4);
                    en->a0 = tp ? parse_u32(tp, le, NULL) : 0;
                    en->a1 = vp ? parse_u32(vp, le, NULL) : 0;
                    en->a2 = bp ? parse_u32(bp, le, NULL) : 0;
                } else if ((kp = find_key(p, le, "proj", 4))) {
                    en->tag = ET_PROJ;
                    const char *tn = find_key(kp, le, "typeName", 8), *sp = find_key(kp, le, "struct", 6);
                    en->a0 = tn ? parse_u32(tn, le, NULL) : 0;
                    en->a1 = sp ? parse_u32(sp, le, NULL) : 0;
                } else if (find_key(p, le, "natVal", 6)) {
                    en->tag = ET_NATLIT;
                } else if (find_key(p, le, "strVal", 6)) {
                    en->tag = ET_STRLIT;
                } else if (find_key(p, le, "byteArrayVal", 12)) {
                    en->tag = ET_BYTEARR;
                } else if ((kp = find_key(p, le, "mdata", 5))) {
                    en->tag = ET_MDATA;
                    const char *ep = find_key(kp, le, "expr", 4);
                    en->a0 = ep ? parse_u32(ep, le, NULL) : 0;
                }
            } else {
                /* Declaration record */
                uint8_t dk = 0;
                const char *body = NULL;
                if ((body = find_key(p, le, "thm", 3))) dk = DK_THM;
                else if ((body = find_key(p, le, "def", 3))) dk = DK_DEF;
                else if ((body = find_key(p, le, "axiom", 5))) dk = DK_AXIOM;
                else if ((body = find_key(p, le, "opaque", 6))) dk = DK_OPAQUE;
                else if ((body = find_key(p, le, "inductive", 9))) dk = DK_IND;
                else if ((body = find_key(p, le, "quot", 4))) dk = DK_QUOT;
                if (dk) {
                    if (db->n_decls == db->cap_decls) {
                        db->cap_decls *= 2;
                        db->decls = (DeclEntry *)xrealloc(db->decls, db->cap_decls * sizeof(DeclEntry));
                    }
                    DeclEntry *de = &db->decls[db->n_decls++];
                    memset(de, 0, sizeof(*de));
                    de->kind = dk;
                    de->line_off = loff; de->line_len = llen;
                    de->names_off = (uint32_t)db->decl_names_len;
                    de->extra_eids_off = (uint32_t)db->extra_eids_len;
                    de->uparams_off = (uint32_t)db->uparams_len;
                    if (dk == DK_IND) {
                        /* Scan all "name":N, "type":E, "rhs":E, "levelParams":[...] in the inductive block */
                        const char *q = body;
                        while (q < le) {
                            const char *np = find_key(q, le, "name", 4);
                            if (!np) break;
                            uint32_t nid = parse_u32(np, le, &q);
                            if (!de->primary_nid) de->primary_nid = nid;
                            pool_push(&db->decl_names_pool, &db->decl_names_len, &db->decl_names_cap, nid);
                        }
                        q = body;
                        while (q < le) {
                            const char *tp = find_key(q, le, "type", 4);
                            if (!tp) break;
                            uint32_t eid = parse_u32(tp, le, &q);
                            pool_push(&db->extra_eids, &db->extra_eids_len, &db->extra_eids_cap, eid);
                        }
                        q = body;
                        while (q < le) {
                            const char *rp = find_key(q, le, "rhs", 3);
                            if (!rp) break;
                            uint32_t eid = parse_u32(rp, le, &q);
                            pool_push(&db->extra_eids, &db->extra_eids_len, &db->extra_eids_cap, eid);
                        }
                        q = body;
                        while (q < le) {
                            const char *lp = find_key(q, le, "levelParams", 11);
                            if (!lp) break;
                            size_t nu = parse_u32_array(lp, le, &tmp_arr, &tmp_cap);
                            for (size_t i = 0; i < nu; i++)
                                pool_push(&db->uparams_pool, &db->uparams_len, &db->uparams_cap, tmp_arr[i]);
                            q = lp + 1;
                        }
                        de->names_len = (uint32_t)db->decl_names_len - de->names_off;
                        de->extra_eids_len = (uint32_t)db->extra_eids_len - de->extra_eids_off;
                        de->uparams_len = (uint32_t)db->uparams_len - de->uparams_off;
                    } else {
                        const char *np = find_key(body, le, "name", 4);
                        const char *tp = find_key(body, le, "type", 4);
                        const char *vp = find_key(body, le, "value", 5);
                        const char *lp = find_key(body, le, "levelParams", 11);
                        de->primary_nid = np ? parse_u32(np, le, NULL) : 0;
                        de->type_eid = tp ? parse_u32(tp, le, NULL) : 0;
                        de->val_eid = vp ? parse_u32(vp, le, NULL) : UINT32_MAX;
                        pool_push(&db->decl_names_pool, &db->decl_names_len, &db->decl_names_cap, de->primary_nid);
                        de->names_len = 1;
                        if (lp) {
                            size_t nu = parse_u32_array(lp, le, &tmp_arr, &tmp_cap);
                            for (size_t i = 0; i < nu; i++)
                                pool_push(&db->uparams_pool, &db->uparams_len, &db->uparams_cap, tmp_arr[i]);
                            de->uparams_len = (uint32_t)nu;
                        }
                    }
                }
            }
        }
        p = nl ? nl + 1 : eof;
    }
    free(tmp_arr);

    /* Build name resolution & lookup tables */
    db->name_str = (char **)xcalloc((size_t)db->max_in + 1, sizeof(char *));
    db->nid_to_decl = (uint32_t *)xcalloc((size_t)db->max_in + 1, sizeof(uint32_t));
    size_t ht_cap = 1024;
    while (ht_cap < (size_t)db->decl_names_len * 4) ht_cap *= 2;
    db->str_ht_cap = ht_cap;
    db->str_ht = (uint32_t *)xcalloc(ht_cap, sizeof(uint32_t));

    for (uint32_t i = 0; i < db->n_decls; i++) {
        DeclEntry *de = &db->decls[i];
        for (uint32_t j = 0; j < de->names_len; j++) {
            uint32_t nid = db->decl_names_pool[de->names_off + j];
            if (nid <= db->max_in) {
                db->nid_to_decl[nid] = i + 1;
                str_ht_insert(db, nid);
            }
        }
    }
    if (!quiet) {
        fprintf(stderr, "[ndjson-fast] loaded %" PRIu64 " lines in %.2fs (names=%u, levels=%u, exprs=%u, decls=%u)\n",
                line_no, now_sec() - t0, db->max_in, db->max_il, db->max_ie, db->n_decls);
    }
}

static void load_export(ExportDB *db, const char *path, bool keep_expr_lines) {
    load_export_ex(db, path, keep_expr_lines, false);
}

static bool match_any_prefix(const char *s, const char *prefix_csv) {
    if (!prefix_csv || !*prefix_csv) return true;
    const char *p = prefix_csv;
    while (*p) {
        const char *c = strchr(p, ',');
        size_t len = c ? (size_t)(c - p) : strlen(p);
        if (len > 0 && strncmp(s, p, len) == 0) return true;
        if (!c) break;
        p = c + 1;
    }
    return false;
}

/* Extract direct declaration dependencies for every decl in need_decl.
 * Separated into type_deps (referenced from type_eid) and all_deps (type + val). */
static void extract_decl_adj(ExportDB *db, const uint8_t *need_decl, const uint8_t *is_stop,
                             uint32_t **out_offs, uint32_t **out_edges,
                             uint32_t **out_toffs, uint32_t **out_tedges) {
    uint32_t n = db->n_decls;
    uint32_t *offs = (uint32_t *)xcalloc((size_t)n + 1, sizeof(uint32_t));
    uint32_t *toffs = out_toffs ? (uint32_t *)xcalloc((size_t)n + 1, sizeof(uint32_t)) : NULL;
    size_t ecap = 65536, elen = 0;
    uint32_t *edges = (uint32_t *)xmalloc(ecap * sizeof(uint32_t));
    size_t tecap = out_tedges ? 32768 : 0, telen = 0;
    uint32_t *tedges = out_tedges ? (uint32_t *)xmalloc(tecap * sizeof(uint32_t)) : NULL;

    uint32_t *seen_e = (uint32_t *)xcalloc((size_t)db->max_ie + 1, sizeof(uint32_t));
    uint32_t *seen_d = (uint32_t *)xcalloc(n, sizeof(uint32_t));
    size_t stk_cap = 4096;
    uint32_t *stk = (uint32_t *)xmalloc(stk_cap * sizeof(uint32_t));
    uint32_t *dlist = (uint32_t *)xmalloc(n * sizeof(uint32_t));
    uint32_t stamp = 1, dstamp = 1;

    uint32_t nat_d1 = find_decl_by_str(db, "Nat"), bool_d1 = find_decl_by_str(db, "Bool");
    const char *sreqs_s[] = { "String", "Char", "List", "Nat", "UInt32", "Fin", "LT", "Nat.le" };
    uint32_t sreqs[8];
    for (int r = 0; r < 8; r++) sreqs[r] = find_decl_by_str(db, sreqs_s[r]);
    const char *breqs_s[] = { "ByteArray", "Array", "UInt8", "List", "Nat", "Bool", "Fin", "LT", "Nat.le" };
    uint32_t breqs[9];
    for (int r = 0; r < 9; r++) breqs[r] = find_decl_by_str(db, breqs_s[r]);
    const char *qreqs_s[] = { "Eq", "Quot", "Quot.mk" };
    uint32_t qreqs[3];
    for (int r = 0; r < 3; r++) qreqs[r] = find_decl_by_str(db, qreqs_s[r]);

    for (uint32_t di = 0; di < n; di++) {
        offs[di] = (uint32_t)elen;
        if (toffs) toffs[di] = (uint32_t)telen;
        if (!need_decl[di]) continue;
        DeclEntry *de = &db->decls[di];
        dstamp++;
        seen_d[di] = dstamp;
        uint32_t nd = 0;

        /* Pass 1: type expressions (or all inductive exprs) */
        stamp++;
        size_t sp = 0;
        if (de->kind == DK_IND) {
            for (uint32_t j = 0; j < de->extra_eids_len; j++) {
                uint32_t e = db->extra_eids[de->extra_eids_off + j];
                if (e <= db->max_ie && seen_e[e] != stamp) {
                    seen_e[e] = stamp;
                    if (sp == stk_cap) { stk_cap *= 2; stk = (uint32_t *)xrealloc(stk, stk_cap * sizeof(uint32_t)); }
                    stk[sp++] = e;
                }
            }
        } else if (de->type_eid <= db->max_ie) {
            seen_e[de->type_eid] = stamp;
            stk[sp++] = de->type_eid;
        }
        if (de->kind == DK_QUOT) {
            for (int r = 0; r < 3; r++) {
                if (qreqs[r] && need_decl[qreqs[r] - 1] && seen_d[qreqs[r] - 1] != dstamp) {
                    seen_d[qreqs[r] - 1] = dstamp;
                    dlist[nd++] = qreqs[r] - 1;
                }
            }
        }

        for (int phase = 0; phase < 2; phase++) {
            if (phase == 1) {
                if (toffs && tedges) {
                    while (telen + nd > tecap) { tecap *= 2; tedges = (uint32_t *)xrealloc(tedges, tecap * sizeof(uint32_t)); }
                    memcpy(tedges + telen, dlist, nd * sizeof(uint32_t));
                    telen += nd;
                }
                if (de->kind == DK_IND || is_stop[di] || de->val_eid == UINT32_MAX || de->val_eid > db->max_ie) break;
                if (seen_e[de->val_eid] != stamp) {
                    seen_e[de->val_eid] = stamp;
                    stk[sp++] = de->val_eid;
                }
            }
            while (sp > 0) {
                uint32_t cur = stk[--sp];
                ExprNode *en = &db->exprs[cur];
                uint32_t ch[3]; int nc = 0;
                if (en->tag == ET_CONST && en->a0 <= db->max_in) {
                    uint32_t d1 = db->nid_to_decl[en->a0];
                    if (d1 && need_decl[d1 - 1] && seen_d[d1 - 1] != dstamp) {
                        seen_d[d1 - 1] = dstamp;
                        dlist[nd++] = d1 - 1;
                    }
                } else if (en->tag == ET_PROJ) {
                    if (en->a0 <= db->max_in) {
                        uint32_t d1 = db->nid_to_decl[en->a0];
                        if (d1 && need_decl[d1 - 1] && seen_d[d1 - 1] != dstamp) {
                            seen_d[d1 - 1] = dstamp;
                            dlist[nd++] = d1 - 1;
                        }
                    }
                    ch[nc++] = en->a1;
                } else if (en->tag == ET_APP || en->tag == ET_LAM || en->tag == ET_PI) {
                    ch[nc++] = en->a0; ch[nc++] = en->a1;
                } else if (en->tag == ET_LET) {
                    ch[nc++] = en->a0; ch[nc++] = en->a1; ch[nc++] = en->a2;
                } else if (en->tag == ET_MDATA) {
                    ch[nc++] = en->a0;
                } else if (en->tag == ET_NATLIT) {
                    uint32_t nrs[2] = { nat_d1, bool_d1 };
                    for (int r = 0; r < 2; r++) {
                        if (nrs[r] && need_decl[nrs[r] - 1] && seen_d[nrs[r] - 1] != dstamp) {
                            seen_d[nrs[r] - 1] = dstamp;
                            dlist[nd++] = nrs[r] - 1;
                        }
                    }
                } else if (en->tag == ET_STRLIT) {
                    for (int r = 0; r < 8; r++) {
                        if (sreqs[r] && need_decl[sreqs[r] - 1] && seen_d[sreqs[r] - 1] != dstamp) {
                            seen_d[sreqs[r] - 1] = dstamp;
                            dlist[nd++] = sreqs[r] - 1;
                        }
                    }
                } else if (en->tag == ET_BYTEARR) {
                    for (int r = 0; r < 9; r++) {
                        if (breqs[r] && need_decl[breqs[r] - 1] && seen_d[breqs[r] - 1] != dstamp) {
                            seen_d[breqs[r] - 1] = dstamp;
                            dlist[nd++] = breqs[r] - 1;
                        }
                    }
                }
                for (int i = 0; i < nc; i++) {
                    uint32_t c = ch[i];
                    if (c <= db->max_ie && seen_e[c] != stamp) {
                        seen_e[c] = stamp;
                        if (sp == stk_cap) { stk_cap *= 2; stk = (uint32_t *)xrealloc(stk, stk_cap * sizeof(uint32_t)); }
                        stk[sp++] = c;
                    }
                }
            }
        }
        while (elen + nd > ecap) { ecap *= 2; edges = (uint32_t *)xrealloc(edges, ecap * sizeof(uint32_t)); }
        memcpy(edges + elen, dlist, nd * sizeof(uint32_t));
        elen += nd;
    }
    offs[n] = (uint32_t)elen;
    if (toffs) toffs[n] = (uint32_t)telen;
    free(dlist); free(stk); free(seen_d); free(seen_e);
    *out_offs = offs; *out_edges = edges;
    if (out_toffs) *out_toffs = toffs;
    if (out_tedges) *out_tedges = tedges;
}

/* Compute backward slice over declaration graph (usingoffs/edges, and toffs/tedges for stopped nodes). */
static uint32_t compute_graph_slice(uint32_t n_decls, const uint32_t *targets, size_t n_targets,
                                    const uint8_t *is_stop,
                                    const uint32_t *offs, const uint32_t *edges,
                                    const uint32_t *toffs, const uint32_t *tedges,
                                    uint8_t *vis, uint32_t *q, uint32_t *dist) {
    memset(vis, 0, n_decls);
    if (dist) for (uint32_t i = 0; i < n_decls; i++) dist[i] = UINT32_MAX;
    size_t qh = 0, qt = 0;
    for (size_t i = 0; i < n_targets; i++) {
        uint32_t t = targets[i];
        if (!vis[t]) { vis[t] = 1; if (dist) dist[t] = 0; q[qt++] = t; }
    }
    while (qh < qt) {
        uint32_t u = q[qh++];
        uint32_t d_next = dist ? (dist[u] + 1) : 0;
        const uint32_t *eo = is_stop[u] ? toffs : offs;
        const uint32_t *ee = is_stop[u] ? tedges : edges;
        for (uint32_t e = eo[u]; e < eo[u + 1]; e++) {
            uint32_t v = ee[e];
            if (!vis[v]) {
                vis[v] = 1;
                if (dist) dist[v] = d_next;
                q[qt++] = v;
            }
        }
    }
    return (uint32_t)qt;
}

typedef struct {
    uint32_t di;
    uint32_t dist;
    uint32_t dom_saved;
    uint32_t fan_in;
} CandRow;

static int cmp_cand_row(const void *a, const void *b) {
    const CandRow *x = (const CandRow *)a, *y = (const CandRow *)b;
    if (x->dist != y->dist) return (x->dist < y->dist) ? -1 : 1;
    if (y->dom_saved != x->dom_saved) return (y->dom_saved > x->dom_saved) ? 1 : -1;
    return (x->di < y->di) ? -1 : 1;
}

typedef struct {
    uint32_t di;
    uint32_t dom_size;
    uint32_t fan_in;
    uint32_t fan_out;
    const char *name;
} BnRow;

static int cmp_bn_row(const void *a, const void *b) {
    const BnRow *x = (const BnRow *)a, *y = (const BnRow *)b;
    if (y->dom_size != x->dom_size) return (y->dom_size > x->dom_size) ? 1 : -1;
    if (y->fan_in != x->fan_in) return (y->fan_in > x->fan_in) ? 1 : -1;
    int sc = strcmp(x->name, y->name);
    if (sc != 0) return sc;
    return (x->di < y->di) ? -1 : 1;
}

static bool is_internal_decl_name(const char *nm) {
    if (!nm || !*nm || nm[0] == '_') return true;
    static const char *const subs[] = {
        "._proof_", "._f", "._auto", "._simp_", "._unary", "._mutual",
        ".match_", ".brecOn", ".casesOn", ".recOn", ".noConfusion", ".injEq", ".sizeOf",
        NULL
    };
    for (int i = 0; subs[i]; i++) {
        if (strstr(nm, subs[i]) != NULL) return true;
    }
    return false;
}

static void format_milestone_id(int idx1, const char *nm, char *out, size_t out_sz) {
    const char *last_dot = strrchr(nm, '.');
    const char *start = nm;
    if (last_dot && last_dot > nm) {
        const char *p = last_dot - 1;
        while (p > nm && *p != '.') p--;
        start = (*p == '.') ? (p + 1) : nm;
    }
    char slug[32];
    size_t sl = 0;
    bool prev_dash = true;
    for (const char *p = start; *p && sl < 28; p++) {
        unsigned char c = (unsigned char)*p;
        if ((c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) {
            slug[sl++] = (char)c;
            prev_dash = false;
        } else if (c >= 'a' && c <= 'z') {
            slug[sl++] = (char)(c - 'a' + 'A');
            prev_dash = false;
        } else if (!prev_dash && sl < 27) {
            slug[sl++] = '-';
            prev_dash = true;
        }
    }
    while (sl > 0 && slug[sl - 1] == '-') sl--;
    slug[sl] = '\0';
    if (sl == 0) strcpy(slug, "STEP");
    snprintf(out, out_sz, "M-%02d-%s", idx1, slug);
}

typedef struct {
    int max_milestones;
    uint32_t max_fan_in;
    uint32_t min_dom;
    bool include_defs;
    bool allow_internal;
} ProposeOpts;

/* Cooper-Harvey-Kennedy dominator tree + OP-1 / CP-6 / M2 fast analysis in C11. */
static int cmd_graph_analyze(ExportDB *db, const char *target_csv, const char *stop_csv,
                             const char *prefix_csv, int top_n, int mode,
                             const char *emit_outline_path, const ProposeOpts *popts) {
    double t0 = now_sec();
    uint32_t n = db->n_decls;
    uint8_t *all_one = (uint8_t *)xmalloc(n);
    memset(all_one, 1, n);
    uint8_t *is_stop = (uint8_t *)xcalloc(n, 1);
    if (stop_csv && *stop_csv) {
        char *cp = strdup(stop_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (d1) is_stop[d1 - 1] = 1;
        }
        free(cp);
    }
    uint32_t *targets = NULL; size_t n_targets = 0, cap_targets = 0;
    {
        char *cp = strdup(target_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (!d1) { fprintf(stderr, "error: target %s not found\n", tok); exit(1); }
            pool_push(&targets, &n_targets, &cap_targets, d1 - 1);
        }
        free(cp);
    }

    /* First fast slice to restrict adjacency extraction to reachable declarations */
    uint32_t *offs = NULL, *edges = NULL, *toffs = NULL, *tedges = NULL;
    extract_decl_adj(db, all_one, is_stop, &offs, &edges, &toffs, &tedges);
    free(all_one);

    uint8_t *in_slice = (uint8_t *)xcalloc(n, 1);
    uint32_t *q = (uint32_t *)xmalloc(n * sizeof(uint32_t));
    uint32_t *dist = (uint32_t *)xmalloc(n * sizeof(uint32_t));
    uint32_t slice_cnt = compute_graph_slice(n, targets, n_targets, is_stop, offs, edges, toffs, tedges, in_slice, q, dist);

    /* Reverse edges + RPO from virtual super-root n (connecting to all targets) */
    uint32_t vroot = n;
    uint32_t *rev_cnt = (uint32_t *)xcalloc((size_t)n + 1, sizeof(uint32_t));
    for (uint32_t u = 0; u < n; u++) {
        if (!in_slice[u]) continue;
        const uint32_t *eo = is_stop[u] ? toffs : offs;
        const uint32_t *ee = is_stop[u] ? tedges : edges;
        for (uint32_t e = eo[u]; e < eo[u + 1]; e++) {
            uint32_t v = ee[e];
            if (in_slice[v]) rev_cnt[v]++;
        }
    }
    for (size_t i = 0; i < n_targets; i++) rev_cnt[targets[i]]++;

    uint32_t *rev_offs = (uint32_t *)xcalloc((size_t)n + 2, sizeof(uint32_t));
    for (uint32_t i = 0; i <= n; i++) rev_offs[i + 1] = rev_offs[i] + rev_cnt[i];
    uint32_t *rev_edges = (uint32_t *)xmalloc((size_t)(rev_offs[n + 1] + 1) * sizeof(uint32_t));
    uint32_t *rev_cur = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    memcpy(rev_cur, rev_offs, ((size_t)n + 1) * sizeof(uint32_t));
    for (size_t i = 0; i < n_targets; i++) rev_edges[rev_cur[targets[i]]++] = vroot;
    for (uint32_t u = 0; u < n; u++) {
        if (!in_slice[u]) continue;
        const uint32_t *eo = is_stop[u] ? toffs : offs;
        const uint32_t *ee = is_stop[u] ? tedges : edges;
        for (uint32_t e = eo[u]; e < eo[u + 1]; e++) {
            uint32_t v = ee[e];
            if (in_slice[v]) rev_edges[rev_cur[v]++] = u;
        }
    }

    /* Iterative DFS post-order from vroot */
    uint32_t *rpo = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    uint32_t *rpo_idx = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= n; i++) rpo_idx[i] = UINT32_MAX;
    uint8_t *dfs_vis = (uint8_t *)xcalloc((size_t)n + 1, 1);
    uint32_t *dfs_u = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    uint32_t *dfs_ei = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    size_t dsp = 0, rpo_len = 0;
    dfs_vis[vroot] = 1;
    dfs_u[dsp] = vroot; dfs_ei[dsp] = 0; dsp++;
    while (dsp > 0) {
        uint32_t u = dfs_u[dsp - 1];
        uint32_t ei = dfs_ei[dsp - 1];
        if (u == vroot) {
            if (ei < n_targets) {
                dfs_ei[dsp - 1]++;
                uint32_t v = targets[ei];
                if (!dfs_vis[v]) { dfs_vis[v] = 1; dfs_u[dsp] = v; dfs_ei[dsp] = (is_stop[v] ? toffs[v] : offs[v]); dsp++; }
            } else {
                rpo[rpo_len++] = u; dsp--;
            }
        } else {
            uint32_t eend = is_stop[u] ? toffs[u + 1] : offs[u + 1];
            const uint32_t *ee = is_stop[u] ? tedges : edges;
            if (ei < eend) {
                dfs_ei[dsp - 1]++;
                uint32_t v = ee[ei];
                if (in_slice[v] && !dfs_vis[v]) {
                    dfs_vis[v] = 1;
                    dfs_u[dsp] = v; dfs_ei[dsp] = (is_stop[v] ? toffs[v] : offs[v]); dsp++;
                }
            } else {
                rpo[rpo_len++] = u; dsp--;
            }
        }
    }
    /* Reverse post-order */
    for (size_t i = 0; i < rpo_len / 2; i++) {
        uint32_t tmp = rpo[i]; rpo[i] = rpo[rpo_len - 1 - i]; rpo[rpo_len - 1 - i] = tmp;
    }
    for (size_t i = 0; i < rpo_len; i++) rpo_idx[rpo[i]] = (uint32_t)i;

    uint32_t *idom = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= n; i++) idom[i] = UINT32_MAX;
    idom[vroot] = vroot;
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t ri = 1; ri < rpo_len; ri++) {
            uint32_t b = rpo[ri];
            uint32_t new_idom = UINT32_MAX;
            for (uint32_t e = rev_offs[b]; e < rev_offs[b + 1]; e++) {
                uint32_t p = rev_edges[e];
                if (idom[p] == UINT32_MAX) continue;
                if (new_idom == UINT32_MAX) { new_idom = p; continue; }
                uint32_t f1 = p, f2 = new_idom;
                while (f1 != f2) {
                    while (rpo_idx[f1] > rpo_idx[f2]) f1 = idom[f1];
                    while (rpo_idx[f2] > rpo_idx[f1]) f2 = idom[f2];
                }
                new_idom = f1;
            }
            if (new_idom != UINT32_MAX && idom[b] != new_idom) {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }
    uint32_t *dom_size = (uint32_t *)xcalloc((size_t)n + 1, sizeof(uint32_t));
    for (size_t ri = rpo_len; ri-- > 0;) {
        uint32_t u = rpo[ri];
        dom_size[u] += 1;
        if (u != vroot && idom[u] != UINT32_MAX) dom_size[idom[u]] += dom_size[u];
    }

    if (mode == 1) {
        CandRow *cands = (CandRow *)xmalloc(slice_cnt * sizeof(CandRow));
        size_t nc = 0;
        for (uint32_t di = 0; di < n; di++) {
            if (!in_slice[di] || is_stop[di] || db->decls[di].kind != DK_DEF) continue;
            bool is_t = false;
            for (size_t i = 0; i < n_targets; i++) if (targets[i] == di) is_t = true;
            if (is_t) continue;
            const char *nm = resolve_name(db, db->decls[di].primary_nid);
            if (!match_any_prefix(nm, prefix_csv)) continue;
            cands[nc++] = (CandRow){ di, dist[di], dom_size[di] > 0 ? dom_size[di] - 1 : 0, rev_cnt[di] };
        }
        qsort(cands, nc, sizeof(CandRow), cmp_cand_row);

        /* Also measure exact slice size if ALL matching candidate defs are sealed! */
        uint8_t *trial_stop = (uint8_t *)xmalloc(n);
        memcpy(trial_stop, is_stop, n);
        for (size_t i = 0; i < nc; i++) trial_stop[cands[i].di] = 1;
        uint8_t *vis2 = (uint8_t *)xcalloc(n, 1);
        uint32_t sealed_cnt = compute_graph_slice(n, targets, n_targets, trial_stop, offs, edges, toffs, tedges, vis2, q, NULL);
        free(vis2); free(trial_stop);

        printf("OPAQUE-CANDIDATES: slice=%u -> all_sealed_floor=%u decls (candidates=%zu) in %.2fs\n",
               slice_cnt, sealed_cnt, nc, now_sec() - t0);
        printf("%5s  %9s  %6s  %s\n", "DIST", "DOM_SAVED", "FAN_IN", "DEF_NAME");
        size_t lim = (top_n > 0 && (size_t)top_n < nc) ? (size_t)top_n : nc;
        for (size_t i = 0; i < lim; i++) {
            printf("%5u  %9u  %6u  %s\n", cands[i].dist, cands[i].dom_saved, cands[i].fan_in,
                   resolve_name(db, db->decls[cands[i].di].primary_nid));
        }
        free(cands);
    } else if (mode == 0) {
        const char *knames[] = { "?", "axiom", "def", "thm", "opaque", "ind", "quot" };
        BnRow *rows = (BnRow *)xmalloc(slice_cnt * sizeof(BnRow));
        size_t nr = 0;
        for (uint32_t di = 0; di < n; di++) {
            if (!in_slice[di]) continue;
            uint8_t dk = db->decls[di].kind;
            if (dk != DK_THM && dk != DK_DEF) continue;
            bool is_t = false;
            for (size_t i = 0; i < n_targets; i++) if (targets[i] == di) is_t = true;
            if (is_t) continue;
            const char *nm = resolve_name(db, db->decls[di].primary_nid);
            if (!match_any_prefix(nm, prefix_csv)) continue;
            uint32_t fout = is_stop[di] ? (toffs[di + 1] - toffs[di]) : (offs[di + 1] - offs[di]);
            rows[nr++] = (BnRow){ di, dom_size[di], rev_cnt[di], fout, nm };
        }
        qsort(rows, nr, sizeof(BnRow), cmp_bn_row);
        printf("BOTTLENECKS: target=%s, slice=%u decls (%.2fs)\n", target_csv, slice_cnt, now_sec() - t0);
        printf("%11s  %6s  %7s  %-6s  %s\n", "DOM_SUBTREE", "FAN_IN", "FAN_OUT", "KIND", "NAME");
        size_t lim = (top_n > 0 && (size_t)top_n < nr) ? (size_t)top_n : nr;
        for (size_t i = 0; i < lim; i++) {
            DeclEntry *de = &db->decls[rows[i].di];
            printf("%11u  %6u  %7u  %-6s  %s\n",
                   rows[i].dom_size, rows[i].fan_in, rows[i].fan_out,
                   knames[de->kind], resolve_name(db, de->primary_nid));
        }
        if (emit_outline_path && n_targets == 1) {
            /* Emit starter outline matching comprehension.py CP-6 */
            uint32_t picks[5]; size_t np = 0;
            uint8_t *is_pick = (uint8_t *)xcalloc(n, 1);
            for (size_t i = 0; i < lim && np < 5; i++) {
                if (db->decls[rows[i].di].kind == DK_THM && rows[i].dom_size >= 2) {
                    picks[np] = rows[i].di;
                    is_pick[rows[i].di] = (uint8_t)(np + 1);
                    np++;
                }
            }
            FILE *of = fopen(emit_outline_path, "w");
            if (!of) { perror(emit_outline_path); exit(1); }
            fprintf(of, ";; Auto-proposed starter outline for %s\n;; Certify with: lean4lisp check-outline <FILE.ndjson> <THIS.sexp>\n\n", target_csv);
            uint8_t *vis_p = (uint8_t *)xcalloc(n, 1);
            for (size_t pi = 0; pi <= np; pi++) {
                uint32_t start = (pi < np) ? picks[pi] : targets[0];
                memset(vis_p, 0, n);
                uint8_t found_m[6] = {0};
                size_t qh = 0, qt = 0;
                const uint32_t *eo = is_stop[start] ? toffs : offs;
                const uint32_t *ee = is_stop[start] ? tedges : edges;
                for (uint32_t e = eo[start]; e < eo[start + 1]; e++) {
                    uint32_t v = ee[e];
                    if (in_slice[v] && !vis_p[v]) { vis_p[v] = 1; q[qt++] = v; }
                }
                while (qh < qt) {
                    uint32_t cur = q[qh++];
                    if (is_pick[cur] && cur != start) {
                        found_m[is_pick[cur]] = 1;
                        continue;
                    }
                    const uint32_t *ceo = is_stop[cur] ? toffs : offs;
                    const uint32_t *cee = is_stop[cur] ? tedges : edges;
                    for (uint32_t e = ceo[cur]; e < ceo[cur + 1]; e++) {
                        uint32_t nxt = cee[e];
                        if (in_slice[nxt] && !vis_p[nxt]) { vis_p[nxt] = 1; q[qt++] = nxt; }
                    }
                }
                if (pi < np) {
                    fprintf(of, "(defmilestone M-%zu\n  :doc \"Candidate bottleneck: %s\"\n  :exports (%s)\n  :depends (",
                            pi + 1, resolve_name(db, db->decls[start].primary_nid),
                            resolve_name(db, db->decls[start].primary_nid));
                } else {
                    fprintf(of, "(defmilestone M-TARGET\n  :doc \"Final target theorem: %s\"\n  :exports (%s)\n  :depends (",
                            target_csv, target_csv);
                }
                bool first = true;
                for (int m = 1; m <= (int)np; m++) {
                    if (found_m[m]) { fprintf(of, "%sM-%d", first ? "" : " ", m); first = false; }
                }
                fprintf(of, "))\n\n");
            }
            fclose(of);
            free(vis_p); free(is_pick);
            printf("Wrote starter outline to %s\n", emit_outline_path);
        }
        free(rows);
    } else if (mode == 2 && emit_outline_path && popts) {
        /* M2: Balanced Dominator-Tree Auto-Decomposer (propose-outline) */
        int max_m = (popts->max_milestones >= 1) ? popts->max_milestones : 8;
        int max_picks = (max_m > 1) ? (max_m - 1) : 0;
        uint32_t eff_min_dom = (popts->min_dom > 0) ? popts->min_dom : ((slice_cnt / 500 > 2) ? (slice_cnt / 500) : 2);
        uint32_t min_layer = (popts->min_dom > 0) ? ((popts->min_dom / 2 > 1) ? (popts->min_dom / 2) : 1)
                                                  : ((slice_cnt >= 600) ? (slice_cnt / 300) : 1);

        uint32_t *elig = (uint32_t *)xmalloc(slice_cnt * sizeof(uint32_t));
        size_t n_elig = 0;
        for (uint32_t di = 0; di < n; di++) {
            if (!in_slice[di] || idom[di] == UINT32_MAX) continue;
            uint8_t dk = db->decls[di].kind;
            if (dk != DK_THM && !(popts->include_defs && dk == DK_DEF)) continue;
            bool is_t = false;
            for (size_t i = 0; i < n_targets; i++) if (targets[i] == di) is_t = true;
            if (is_t) continue;
            if (rev_cnt[di] < 1 || rev_cnt[di] > popts->max_fan_in) continue;
            if (dom_size[di] < eff_min_dom) continue;
            const char *nm = resolve_name(db, db->decls[di].primary_nid);
            if (!popts->allow_internal && is_internal_decl_name(nm)) continue;
            if (!match_any_prefix(nm, prefix_csv)) continue;
            elig[n_elig++] = di;
        }

        uint8_t *selected = (uint8_t *)xcalloc((size_t)n + 1, 1);
        uint32_t *near_sel = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
        uint32_t *carved = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
        uint32_t *raw_picks = (uint32_t *)xmalloc(((size_t)max_picks + 1) * sizeof(uint32_t));
        size_t np = 0;
        selected[vroot] = 1;

        for (int round = 0; round < max_picks; round++) {
            near_sel[vroot] = vroot;
            for (size_t ri = 1; ri < rpo_len; ri++) {
                uint32_t x = rpo[ri];
                uint32_t p = idom[x];
                near_sel[x] = selected[p] ? p : near_sel[p];
            }
            memset(carved, 0, ((size_t)n + 1) * sizeof(uint32_t));
            for (size_t pi = 0; pi < np; pi++) {
                uint32_t s = raw_picks[pi];
                uint32_t a = idom[s];
                for (;;) {
                    carved[a] += dom_size[s];
                    if (a == near_sel[s]) break;
                    a = idom[a];
                }
            }

            uint32_t best_u = UINT32_MAX;
            uint64_t best_score = 0;
            uint32_t best_gain = 0, best_fan = UINT32_MAX, best_dom = 0;
            const char *best_nm = NULL;

            for (size_t ei = 0; ei < n_elig; ei++) {
                uint32_t u = elig[ei];
                if (selected[u]) continue;
                uint32_t p = near_sel[u];
                uint32_t sub_p = (p == vroot) ? slice_cnt : dom_size[p];
                if (carved[p] >= sub_p || carved[u] >= dom_size[u]) continue;
                uint32_t res_p = sub_p - carved[p];
                uint32_t eff_u = dom_size[u] - carved[u];
                if (eff_u < eff_min_dom || res_p < eff_u + min_layer) continue;
                uint32_t rem_p = res_p - eff_u;
                uint32_t gain = eff_u;
                (void)rem_p;
                uint64_t score = ((uint64_t)gain * 2ULL) / (uint64_t)(1U + rev_cnt[u]);
                if (score == 0) continue;
                const char *nm = resolve_name(db, db->decls[u].primary_nid);
                bool better = false;
                if (best_u == UINT32_MAX) better = true;
                else if (score != best_score) better = (score > best_score);
                else if (gain != best_gain) better = (gain > best_gain);
                else if (rev_cnt[u] != best_fan) better = (rev_cnt[u] < best_fan);
                else if (dom_size[u] != best_dom) better = (dom_size[u] > best_dom);
                else better = (strcmp(nm, best_nm) < 0);
                if (better) {
                    best_u = u; best_score = score; best_gain = gain;
                    best_fan = rev_cnt[u]; best_dom = dom_size[u]; best_nm = nm;
                }
            }
            if (best_u == UINT32_MAX) break;
            selected[best_u] = 1;
            raw_picks[np++] = best_u;
        }

        /* Compute direct milestone dependencies among raw_picks via stop-at-pick BFS */
        uint32_t *pick_slot = (uint32_t *)xcalloc(n, sizeof(uint32_t));
        for (size_t i = 0; i < np; i++) pick_slot[raw_picks[i]] = (uint32_t)(i + 1);

        uint8_t *dep_mat = (uint8_t *)xcalloc((np + 1) * (np + 1), 1);
        uint32_t *dep_deg = (uint32_t *)xcalloc(np + 1, sizeof(uint32_t));
        uint8_t *vis_p = (uint8_t *)xcalloc(n, 1);

        for (size_t i = 0; i <= np; i++) {
            memset(vis_p, 0, n);
            size_t qh = 0, qt = 0;
            if (i < np) {
                uint32_t start = raw_picks[i];
                const uint32_t *eo = is_stop[start] ? toffs : offs;
                const uint32_t *ee = is_stop[start] ? tedges : edges;
                for (uint32_t e = eo[start]; e < eo[start + 1]; e++) {
                    uint32_t v = ee[e];
                    if (in_slice[v] && !vis_p[v]) { vis_p[v] = 1; q[qt++] = v; }
                }
            } else {
                for (size_t ti = 0; ti < n_targets; ti++) {
                    uint32_t start = targets[ti];
                    vis_p[start] = 1;
                    const uint32_t *eo = is_stop[start] ? toffs : offs;
                    const uint32_t *ee = is_stop[start] ? tedges : edges;
                    for (uint32_t e = eo[start]; e < eo[start + 1]; e++) {
                        uint32_t v = ee[e];
                        if (in_slice[v] && !vis_p[v]) { vis_p[v] = 1; q[qt++] = v; }
                    }
                }
            }
            while (qh < qt) {
                uint32_t cur = q[qh++];
                uint32_t ps = pick_slot[cur];
                if (ps > 0 && (i == np || (ps - 1) != i)) {
                    size_t j = (size_t)(ps - 1);
                    if (!dep_mat[i * (np + 1) + j]) {
                        dep_mat[i * (np + 1) + j] = 1;
                        dep_deg[i]++;
                    }
                    continue;
                }
                const uint32_t *ceo = is_stop[cur] ? toffs : offs;
                const uint32_t *cee = is_stop[cur] ? tedges : edges;
                for (uint32_t e = ceo[cur]; e < ceo[cur + 1]; e++) {
                    uint32_t nxt = cee[e];
                    if (in_slice[nxt] && !vis_p[nxt]) { vis_p[nxt] = 1; q[qt++] = nxt; }
                }
            }
        }

        /* Topological order of raw_picks[0..np-1] (leaf milestones first) */
        size_t *topo = (size_t *)xmalloc((np + 1) * sizeof(size_t));
        size_t *rem_deg = (size_t *)xmalloc((np + 1) * sizeof(size_t));
        uint8_t *done_p = (uint8_t *)xcalloc(np + 1, 1);
        for (size_t i = 0; i < np; i++) rem_deg[i] = dep_deg[i];
        size_t n_topo = 0;
        while (n_topo < np) {
            size_t best_i = SIZE_MAX;
            for (size_t i = 0; i < np; i++) {
                if (done_p[i] || rem_deg[i] != 0) continue;
                if (best_i == SIZE_MAX) { best_i = i; continue; }
                uint32_t ui = raw_picks[i], ub = raw_picks[best_i];
                if (dep_deg[i] != dep_deg[best_i]) {
                    if (dep_deg[i] < dep_deg[best_i]) best_i = i;
                } else if (dom_size[ui] != dom_size[ub]) {
                    if (dom_size[ui] > dom_size[ub]) best_i = i;
                } else if (strcmp(resolve_name(db, db->decls[ui].primary_nid),
                                  resolve_name(db, db->decls[ub].primary_nid)) < 0) {
                    best_i = i;
                }
            }
            if (best_i == SIZE_MAX) {
                for (size_t i = 0; i < np; i++) if (!done_p[i]) { best_i = i; break; }
            }
            done_p[best_i] = 1;
            topo[n_topo++] = best_i;
            for (size_t k = 0; k < np; k++) {
                if (!done_p[k] && dep_mat[k * (np + 1) + best_i] && rem_deg[k] > 0) rem_deg[k]--;
            }
        }

        char (*m_ids)[64] = (char (*)[64])xcalloc(np + 1, 64);
        for (size_t ti = 0; ti < np; ti++) {
            size_t orig_i = topo[ti];
            format_milestone_id((int)(ti + 1), resolve_name(db, db->decls[raw_picks[orig_i]].primary_nid),
                                m_ids[orig_i], 64);
        }
        strcpy(m_ids[np], "M-FINAL");

        uint8_t *m_stop = (uint8_t *)xmalloc(n);
        uint8_t *m_vis = (uint8_t *)xmalloc(n);

        FILE *of = fopen(emit_outline_path, "w");
        if (!of) { perror(emit_outline_path); exit(1); }
        fprintf(of, ";; Auto-proposed certified milestone outline for %s (%u reachable decls -> %zu milestones)\n",
                target_csv, slice_cnt, np + 1);
        fprintf(of, ";; Generated by `lean4lisp propose-outline` via balanced Cooper-Harvey-Kennedy dominator partitioning.\n\n");

        printf("PROPOSE-OUTLINE: target=%s, monolithic_slice=%u decls -> %zu milestones (%.2fs)\n",
               target_csv, slice_cnt, np + 1, now_sec() - t0);
        printf("  %-32s  %10s  %10s  %6s  %s\n", "MILESTONE", "MOD_SLICE", "DOM_CONES", "FAN_IN", "EXPORTS");

        uint32_t max_mod_slice = 0;
        for (size_t step = 0; step <= np; step++) {
            size_t orig_i = (step < np) ? topo[step] : np;
            memcpy(m_stop, is_stop, n);
            for (size_t j = 0; j < np; j++) {
                if (dep_mat[orig_i * (np + 1) + j]) m_stop[raw_picks[j]] = 1;
            }
            memset(m_vis, 0, n);
            uint32_t mod_cnt = 0;
            if (step < np) {
                uint32_t root_u = raw_picks[orig_i];
                mod_cnt = compute_graph_slice(n, &root_u, 1, m_stop, offs, edges, toffs, tedges, m_vis, q, NULL);
            } else {
                mod_cnt = compute_graph_slice(n, targets, n_targets, m_stop, offs, edges, toffs, tedges, m_vis, q, NULL);
            }
            if (mod_cnt > max_mod_slice) max_mod_slice = mod_cnt;

            if (step < np) {
                uint32_t u = raw_picks[orig_i];
                const char *unm = resolve_name(db, db->decls[u].primary_nid);
                printf("  %-32s  %10u  %10u  %6u  %s\n",
                       m_ids[orig_i], mod_cnt, dom_size[u], rev_cnt[u], unm);
                fprintf(of, "(defmilestone %s\n", m_ids[orig_i]);
                fprintf(of, "  :doc \"Narrow-waist bottleneck (%u modular slice decls, %u dominated cone, fan-in %u): %s\"\n",
                        mod_cnt, dom_size[u], rev_cnt[u], unm);
                fprintf(of, "  :exports (%s)\n", unm);
            } else {
                printf("  %-32s  %10u  %10u  %6s  %s\n",
                       m_ids[np], mod_cnt, slice_cnt, "-", target_csv);
                fprintf(of, "(defmilestone %s\n", m_ids[np]);
                fprintf(of, "  :doc \"Final target theorem(s) (%u modular slice decls vs %u monolithic): %s\"\n",
                        mod_cnt, slice_cnt, target_csv);
                fprintf(of, "  :exports (");
                for (size_t ti = 0; ti < n_targets; ti++) {
                    fprintf(of, "%s%s", ti ? " " : "", resolve_name(db, db->decls[targets[ti]].primary_nid));
                }
                fprintf(of, ")\n");
            }
            fprintf(of, "  :depends (");
            bool first = true;
            for (size_t ti = 0; ti < np; ti++) {
                size_t j = topo[ti];
                if (dep_mat[orig_i * (np + 1) + j]) {
                    fprintf(of, "%s%s", first ? "" : " ", m_ids[j]);
                    first = false;
                }
            }
            fprintf(of, "))\n\n");
        }
        fclose(of);
        printf("OUTLINE WRITTEN: %s (max milestone slice %u decls vs %u monolithic)\n",
               emit_outline_path, max_mod_slice, slice_cnt);

        free(m_vis); free(m_stop); free(m_ids);
        free(done_p); free(rem_deg); free(topo);
        free(vis_p); free(dep_deg); free(dep_mat); free(pick_slot);
        free(raw_picks); free(carved); free(near_sel); free(selected); free(elig);
    }

    free(dom_size); free(idom); free(dfs_ei); free(dfs_u); free(dfs_vis);
    free(rpo_idx); free(rpo); free(rev_cur); free(rev_edges); free(rev_offs); free(rev_cnt);
    free(dist); free(q); free(in_slice); free(tedges); free(toffs); free(edges); free(offs);
    free(targets); free(is_stop);
    return 0;
}

static void mark_level(ExportDB *db, uint32_t lid, uint8_t *need_il, uint8_t *need_in) {
    uint32_t stk[128]; int sp = 0;
    if (lid == 0 || lid > db->max_il || need_il[lid]) return;
    stk[sp++] = lid;
    while (sp > 0) {
        uint32_t c = stk[--sp];
        if (c == 0 || c > db->max_il || need_il[c]) continue;
        need_il[c] = 1;
        LevelEntry *lv = &db->levels[c];
        if (lv->kind == 1) { if (lv->a && !need_il[lv->a] && sp < 128) stk[sp++] = lv->a; }
        else if (lv->kind == 2 || lv->kind == 3) {
            if (lv->a && !need_il[lv->a] && sp < 128) stk[sp++] = lv->a;
            if (lv->b && !need_il[lv->b] && sp < 128) stk[sp++] = lv->b;
        } else if (lv->kind == 4 && lv->a <= db->max_in) {
            need_in[lv->a] = 1;
        }
    }
}

static void mark_name_chain(ExportDB *db, uint32_t nid, uint8_t *need_in) {
    while (nid != 0 && nid <= db->max_in && !need_in[nid]) {
        need_in[nid] = 1;
        nid = db->names[nid].pre;
    }
}

static int cmd_stats(ExportDB *db) {
    uint32_t by_kind[8] = {0};
    uint32_t n_new = 0, n_lib = 0, n_mathlib = 0, n_other = 0;
    for (uint32_t i = 0; i < db->n_decls; i++) {
        DeclEntry *de = &db->decls[i];
        by_kind[de->kind]++;
        const char *s = resolve_name(db, de->primary_nid);
        if (strncmp(s, "New.", 4) == 0 || strncmp(s, "Data.", 5) == 0 || strncmp(s, "Parameters.", 11) == 0) n_new++;
        else if (strncmp(s, "Lib.", 4) == 0) n_lib++;
        else if (strncmp(s, "Init.", 5) == 0 || strncmp(s, "Std.", 4) == 0 || strncmp(s, "Lean.", 5) == 0) n_other++;
        else n_mathlib++;
    }
    printf("STATS: decls=%u (axiom=%u, def=%u, thm=%u, opaque=%u, inductive=%u, quot=%u)\n",
           db->n_decls, by_kind[DK_AXIOM], by_kind[DK_DEF], by_kind[DK_THM],
           by_kind[DK_OPAQUE], by_kind[DK_IND], by_kind[DK_QUOT]);
    printf("NAMESPACES: New/Data/Params=%u, Lib=%u, Mathlib/Other=%u, Init/Std/Lean=%u\n",
           n_new, n_lib, n_mathlib, n_other);
    return 0;
}

static void load_name_list_file(ExportDB *db, const char *path, uint8_t *mark) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    char buf[4096];
    while (fgets(buf, sizeof(buf), f)) {
        size_t len = strlen(buf);
        while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r' || buf[len - 1] == ' ' || buf[len - 1] == '\t'))
            buf[--len] = '\0';
        char *s = buf;
        while (*s == ' ' || *s == '\t') s++;
        if (!*s || *s == '#') continue;
        uint32_t d1 = find_decl_by_str(db, s);
        if (!d1) { fprintf(stderr, "warning: name %s not found\n", s); continue; }
        mark[d1 - 1] = 1;
    }
    fclose(f);
}

static inline uint32_t remap_u32(const uint32_t *map, uint32_t max_id, uint32_t old_id) {
    if (old_id <= max_id) return map[old_id];
    return old_id;
}

/* Losslessly emit a single NDJSON 3.1.0/3.2.0 line with dense-compacted in/il/ie IDs. */
static void emit_remapped_line(FILE *out, const char *s, size_t len,
                               const uint32_t *in_map, uint32_t max_in,
                               const uint32_t *il_map, uint32_t max_il,
                               const uint32_t *ie_map, uint32_t max_ie) {
    const char *p = s, *e = s + len;
    while (p < e) {
        if (*p != '"') {
            fputc(*p++, out);
            continue;
        }
        /* Parse JSON string token verbatim */
        const char *qs = p++;
        while (p < e) {
            if (*p == '\\' && p + 1 < e) { p += 2; continue; }
            if (*p == '"') { p++; break; }
            p++;
        }
        const char *qe = p;
        fwrite(qs, 1, (size_t)(qe - qs), out);

        /* Check if this string is an object key (followed by optional ws and ':') */
        const char *q = p;
        while (q < e && (*q == ' ' || *q == '\t')) q++;
        if (q >= e || *q != ':') continue;

        /* Write ws + ':' */
        fwrite(p, 1, (size_t)(q - p + 1), out);
        p = q + 1;
        while (p < e && (*p == ' ' || *p == '\t')) { fputc(*p++, out); }

        size_t klen = (size_t)(qe - qs - 2);
        const char *k = qs + 1;

        /* Skip mdata.data object verbatim so arbitrary metadata keys are untouched */
        if (klen == 4 && memcmp(k, "data", 4) == 0 && p < e && *p == '{') {
            int depth = 0;
            const char *ds = p;
            while (p < e) {
                if (*p == '"') {
                    p++;
                    while (p < e) {
                        if (*p == '\\' && p + 1 < e) { p += 2; continue; }
                        if (*p == '"') { p++; break; }
                        p++;
                    }
                    continue;
                }
                if (*p == '{') depth++;
                else if (*p == '}') { depth--; p++; if (depth == 0) break; continue; }
                p++;
            }
            fwrite(ds, 1, (size_t)(p - ds), out);
            continue;
        }

        /* Determine ID map kind: 0 = none, 1 = name (in), 2 = level (il), 3 = expr (ie);
           arr = 1 if array of ints, 0 if scalar int. */
        int kind = 0, arr = 0;
        if (klen == 2 && memcmp(k, "in", 2) == 0) { kind = 1; }
        else if (klen == 3 && memcmp(k, "pre", 3) == 0) { kind = 1; }
        else if (klen == 5 && memcmp(k, "param", 5) == 0) { kind = 1; }
        else if (klen == 4 && memcmp(k, "name", 4) == 0) { kind = 1; }
        else if (klen == 8 && memcmp(k, "typeName", 8) == 0) { kind = 1; }
        else if (klen == 6 && memcmp(k, "induct", 6) == 0) { kind = 1; }
        else if (klen == 4 && memcmp(k, "ctor", 4) == 0) { kind = 1; }
        else if (klen == 11 && memcmp(k, "levelParams", 11) == 0) { kind = 1; arr = 1; }
        else if (klen == 3 && memcmp(k, "all", 3) == 0) { kind = 1; arr = 1; }
        else if (klen == 5 && memcmp(k, "ctors", 5) == 0) { kind = 1; arr = 1; }
        else if (klen == 2 && memcmp(k, "il", 2) == 0) { kind = 2; }
        else if (klen == 4 && memcmp(k, "succ", 4) == 0) { kind = 2; }
        else if (klen == 4 && memcmp(k, "sort", 4) == 0) { kind = 2; }
        else if (klen == 3 && memcmp(k, "max", 3) == 0) { kind = 2; arr = 1; }
        else if (klen == 4 && memcmp(k, "imax", 4) == 0) { kind = 2; arr = 1; }
        else if (klen == 2 && memcmp(k, "us", 2) == 0) { kind = 2; arr = 1; }
        else if (klen == 2 && memcmp(k, "ie", 2) == 0) { kind = 3; }
        else if (klen == 2 && memcmp(k, "fn", 2) == 0) { kind = 3; }
        else if (klen == 3 && memcmp(k, "arg", 3) == 0) { kind = 3; }
        else if (klen == 4 && memcmp(k, "type", 4) == 0) { kind = 3; }
        else if (klen == 4 && memcmp(k, "body", 4) == 0) { kind = 3; }
        else if (klen == 5 && memcmp(k, "value", 5) == 0) { kind = 3; }
        else if (klen == 6 && memcmp(k, "struct", 6) == 0) { kind = 3; }
        else if (klen == 4 && memcmp(k, "expr", 4) == 0) { kind = 3; }
        else if (klen == 3 && memcmp(k, "rhs", 3) == 0) { kind = 3; }

        if (kind == 0) continue;

        const uint32_t *mp = (kind == 1) ? in_map : (kind == 2 ? il_map : ie_map);
        uint32_t mx = (kind == 1) ? max_in : (kind == 2 ? max_il : max_ie);

        if (!arr) {
            if (p < e && *p >= '0' && *p <= '9') {
                const char *np = p;
                uint32_t old_id = parse_u32(p, e, &np);
                fprintf(out, "%" PRIu32, remap_u32(mp, mx, old_id));
                p = np;
            }
        } else if (p < e && *p == '[') {
            /* Peek first non-ws char inside '[': only remap if it is an int array (not object array like inductive.ctors) */
            const char *pk = p + 1;
            while (pk < e && (*pk == ' ' || *pk == '\t')) pk++;
            if (pk < e && (*pk == ']' || (*pk >= '0' && *pk <= '9'))) {
                fputc(*p++, out); /* '[' */
                while (p < e && *p != ']') {
                    if (*p >= '0' && *p <= '9') {
                        const char *np = p;
                        uint32_t old_id = parse_u32(p, e, &np);
                        fprintf(out, "%" PRIu32, remap_u32(mp, mx, old_id));
                        p = np;
                    } else {
                        fputc(*p++, out);
                    }
                }
                if (p < e && *p == ']') fputc(*p++, out);
            }
        }
    }
    fputc('\n', out);
}

/* Emit a dense-compacted NDJSON slice directly from an in-memory ExportDB.
 * Returns the number of declarations emitted into out_path. */
static uint64_t emit_slice_from_masks(ExportDB *db, const char *out_path,
                                      const uint32_t *roots, size_t n_roots,
                                      const uint8_t *is_stop, const uint8_t *is_opaque,
                                      const uint8_t *is_dropped, bool quiet) {
    double t0 = now_sec();
    uint8_t *need_decl = (uint8_t *)xcalloc(db->n_decls, 1);
    uint8_t *need_ie = (uint8_t *)xcalloc((size_t)db->max_ie + 1, 1);
    uint8_t *need_il = (uint8_t *)xcalloc((size_t)db->max_il + 1, 1);
    uint8_t *need_in = (uint8_t *)xcalloc((size_t)db->max_in + 1, 1);

    uint32_t *dq = (uint32_t *)xmalloc((db->n_decls + 1) * sizeof(uint32_t));
    size_t dq_h = 0, dq_t = 0;

    for (size_t ri = 0; ri < n_roots; ri++) {
        uint32_t di = roots[ri];
        if (di < db->n_decls && !(is_dropped && is_dropped[di]) && !need_decl[di]) {
            need_decl[di] = 1;
            dq[dq_t++] = di;
        }
    }

    uint32_t *estk = (uint32_t *)xmalloc(4096 * sizeof(uint32_t));
    size_t estk_cap = 4096;
    bool saw_nat = false, saw_str = false, saw_barr = false;

    #define PUSH_E(eid) do { \
        uint32_t _e = (eid); \
        if (_e <= db->max_ie && !need_ie[_e]) { \
            need_ie[_e] = 1; \
            if (esp == estk_cap) { estk_cap *= 2; estk = (uint32_t *)xrealloc(estk, estk_cap * sizeof(uint32_t)); } \
            estk[esp++] = _e; \
        } \
    } while (0)
    #define ENQ_DECL(didx1) do { \
        uint32_t _d1 = (didx1); \
        if (_d1 && !(is_dropped && is_dropped[_d1 - 1]) && !need_decl[_d1 - 1]) { \
            need_decl[_d1 - 1] = 1; dq[dq_t++] = _d1 - 1; \
        } \
    } while (0)

    while (dq_h < dq_t) {
        uint32_t di = dq[dq_h++];
        DeclEntry *de = &db->decls[di];
        for (uint32_t j = 0; j < de->names_len; j++)
            need_in[db->decl_names_pool[de->names_off + j]] = 1;
        for (uint32_t j = 0; j < de->uparams_len; j++)
            need_in[db->uparams_pool[de->uparams_off + j]] = 1;

        size_t esp = 0;
        if (de->kind == DK_IND) {
            for (uint32_t j = 0; j < de->extra_eids_len; j++)
                PUSH_E(db->extra_eids[de->extra_eids_off + j]);
        } else {
            PUSH_E(de->type_eid);
            if (!(is_stop && is_stop[di]) && de->val_eid != UINT32_MAX) PUSH_E(de->val_eid);
        }
        if (de->kind == DK_QUOT) {
            const char *reqs[] = { "Eq", "Quot", "Quot.mk" };
            for (int r = 0; r < 3; r++) ENQ_DECL(find_decl_by_str(db, reqs[r]));
        }

        while (esp > 0) {
            uint32_t cur = estk[--esp];
            ExprNode *en = &db->exprs[cur];
            switch (en->tag) {
                case ET_SORT: mark_level(db, en->a0, need_il, need_in); break;
                case ET_CONST:
                    if (en->a0 <= db->max_in) {
                        need_in[en->a0] = 1;
                        ENQ_DECL(db->nid_to_decl[en->a0]);
                    }
                    for (uint32_t k = 0; k < en->a2; k++)
                        mark_level(db, db->us_pool[en->a1 + k], need_il, need_in);
                    break;
                case ET_APP: PUSH_E(en->a0); PUSH_E(en->a1); break;
                case ET_LAM:
                case ET_PI:
                    if (en->a2 <= db->max_in) need_in[en->a2] = 1;
                    PUSH_E(en->a0); PUSH_E(en->a1);
                    break;
                case ET_LET:
                    PUSH_E(en->a0); PUSH_E(en->a1); PUSH_E(en->a2);
                    break;
                case ET_PROJ:
                    if (en->a0 <= db->max_in) {
                        need_in[en->a0] = 1;
                        ENQ_DECL(db->nid_to_decl[en->a0]);
                    }
                    PUSH_E(en->a1);
                    break;
                case ET_NATLIT:
                    if (!saw_nat) {
                        saw_nat = true;
                        ENQ_DECL(find_decl_by_str(db, "Nat"));
                        ENQ_DECL(find_decl_by_str(db, "Bool"));
                    }
                    break;
                case ET_STRLIT:
                    if (!saw_str) {
                        saw_str = true;
                        const char *reqs[] = { "String", "Char", "List", "Nat", "UInt32", "Fin", "LT", "Nat.le" };
                        for (int r = 0; r < 8; r++) ENQ_DECL(find_decl_by_str(db, reqs[r]));
                    }
                    break;
                case ET_BYTEARR:
                    if (!saw_barr) {
                        saw_barr = true;
                        const char *reqs[] = { "ByteArray", "Array", "UInt8", "List", "Nat", "Bool", "Fin", "LT", "Nat.le" };
                        for (int r = 0; r < 9; r++) ENQ_DECL(find_decl_by_str(db, reqs[r]));
                    }
                    break;
                case ET_MDATA: PUSH_E(en->a0); break;
                default: break;
            }
        }
    }
    #undef PUSH_E
    #undef ENQ_DECL

    /* Also scan any extra name references inside kept letE / inductive lines so no name id is missing */
    for (uint32_t i = 0; i < db->n_decls; i++) {
        if (!need_decl[i]) continue;
        DeclEntry *de = &db->decls[i];
        if (de->kind == DK_IND) {
            const char *s = db->base + de->line_off, *le = s + de->line_len;
            const char *keys[] = { "induct", "ctor" };
            for (int k = 0; k < 2; k++) {
                size_t kl = strlen(keys[k]);
                const char *q = s;
                while (q < le) {
                    const char *kp = find_key(q, le, keys[k], kl);
                    if (!kp) break;
                    uint32_t nid = parse_u32(kp, le, &q);
                    if (nid <= db->max_in) need_in[nid] = 1;
                }
            }
        }
    }
    for (uint32_t i = 0; i <= db->max_ie; i++) {
        if (need_ie[i] && db->exprs[i].tag == ET_LET) {
            const char *s = db->base + db->expr_line_off[i], *le = s + db->expr_line_len[i];
            const char *np = find_key(s, le, "name", 4);
            if (np) {
                uint32_t nid = parse_u32(np, le, NULL);
                if (nid <= db->max_in) need_in[nid] = 1;
            }
        }
    }

    for (uint32_t i = 1; i <= db->max_in; i++) {
        if (need_in[i]) mark_name_chain(db, db->names[i].pre, need_in);
    }

    uint32_t *in_map = (uint32_t *)xcalloc((size_t)db->max_in + 1, sizeof(uint32_t));
    uint32_t *il_map = (uint32_t *)xcalloc((size_t)db->max_il + 1, sizeof(uint32_t));
    uint32_t *ie_map = (uint32_t *)xcalloc((size_t)db->max_ie + 1, sizeof(uint32_t));
    uint32_t next_in = 0, next_il = 0, next_ie = 0;
    for (uint32_t i = 1; i <= db->max_in; i++) {
        if (need_in[i] && db->names[i].line_len) in_map[i] = ++next_in;
    }
    for (uint32_t i = 1; i <= db->max_il; i++) {
        if (need_il[i] && db->levels[i].line_len) il_map[i] = ++next_il;
    }
    for (uint32_t i = 0; i <= db->max_ie; i++) {
        if (need_ie[i] && db->expr_line_len[i]) ie_map[i] = next_ie++;
    }

    FILE *out = fopen(out_path, "wb");
    if (!out) { perror(out_path); exit(1); }
    static char io_buf[1 << 20];
    setvbuf(out, io_buf, _IOFBF, sizeof(io_buf));

    if (db->meta_len > 0) {
        fwrite(db->base + db->meta_off, 1, db->meta_len, out);
        fputc('\n', out);
    } else {
        fputs("{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"exporter\":{\"name\":\"ndjson-fast\",\"version\":\"0.1.0\"}}}\n", out);
    }

    uint64_t c_in = 0, c_il = 0, c_ie = 0, c_decl = 0, c_stop = 0;
    for (uint32_t i = 1; i <= db->max_in; i++) {
        if (need_in[i] && db->names[i].line_len) {
            emit_remapped_line(out, db->base + db->names[i].line_off, db->names[i].line_len,
                               in_map, db->max_in, il_map, db->max_il, ie_map, db->max_ie);
            c_in++;
        }
    }
    for (uint32_t i = 1; i <= db->max_il; i++) {
        if (need_il[i] && db->levels[i].line_len) {
            emit_remapped_line(out, db->base + db->levels[i].line_off, db->levels[i].line_len,
                               in_map, db->max_in, il_map, db->max_il, ie_map, db->max_ie);
            c_il++;
        }
    }
    for (uint32_t i = 0; i <= db->max_ie; i++) {
        if (need_ie[i] && db->expr_line_len[i]) {
            emit_remapped_line(out, db->base + db->expr_line_off[i], db->expr_line_len[i],
                               in_map, db->max_in, il_map, db->max_il, ie_map, db->max_ie);
            c_ie++;
        }
    }
    for (uint32_t i = 0; i < db->n_decls; i++) {
        if (!need_decl[i]) continue;
        DeclEntry *de = &db->decls[i];
        if (is_stop && is_stop[i] && de->kind != DK_IND && de->kind != DK_QUOT) {
            fprintf(out, "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[");
            for (uint32_t j = 0; j < de->uparams_len; j++) {
                if (j > 0) fputc(',', out);
                fprintf(out, "%" PRIu32, remap_u32(in_map, db->max_in, db->uparams_pool[de->uparams_off + j]));
            }
            fprintf(out, "],\"name\":%" PRIu32 ",\"type\":%" PRIu32 "}}\n",
                    remap_u32(in_map, db->max_in, de->primary_nid),
                    remap_u32(ie_map, db->max_ie, de->type_eid));
            c_stop++;
        } else if (is_opaque && is_opaque[i] && de->kind == DK_DEF) {
            fprintf(out, "{\"opaque\":{\"all\":[%" PRIu32 "],\"isUnsafe\":false,\"levelParams\":[",
                    remap_u32(in_map, db->max_in, de->primary_nid));
            for (uint32_t j = 0; j < de->uparams_len; j++) {
                if (j > 0) fputc(',', out);
                fprintf(out, "%" PRIu32, remap_u32(in_map, db->max_in, db->uparams_pool[de->uparams_off + j]));
            }
            fprintf(out, "],\"name\":%" PRIu32 ",\"type\":%" PRIu32 ",\"value\":%" PRIu32 "}}\n",
                    remap_u32(in_map, db->max_in, de->primary_nid),
                    remap_u32(ie_map, db->max_ie, de->type_eid),
                    remap_u32(ie_map, db->max_ie, de->val_eid));
        } else {
            emit_remapped_line(out, db->base + de->line_off, de->line_len,
                               in_map, db->max_in, il_map, db->max_il, ie_map, db->max_ie);
        }
        c_decl++;
    }
    fclose(out);
    if (!quiet) {
        printf("SLICE: %u -> %" PRIu64 " decls (%" PRIu64 " stop-axioms, %" PRIu64 " names, %" PRIu64 " levels, %" PRIu64 " exprs) in %.2fs -> %s\n",
               db->n_decls, c_decl, c_stop, c_in, c_il, c_ie, now_sec() - t0, out_path);
    }
    free(in_map); free(il_map); free(ie_map);
    free(estk); free(dq); free(need_decl);
    free(need_ie); free(need_il); free(need_in);
    return c_decl;
}

static int cmd_slice(ExportDB *db, const char *target_csv, const char *out_path,
                     const char *stop_csv, const char *opaque_csv,
                     const char *stop_file, const char *opaque_file) {
    uint8_t *is_stop = (uint8_t *)xcalloc(db->n_decls, 1);
    uint8_t *is_opaque = (uint8_t *)xcalloc(db->n_decls, 1);
    uint32_t *roots = NULL; size_t n_roots = 0, cap_roots = 0;

    if (stop_csv && *stop_csv) {
        char *cp = strdup(stop_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (!d1) { fprintf(stderr, "warning: stop-axiom %s not found\n", tok); continue; }
            is_stop[d1 - 1] = 1;
        }
        free(cp);
    }
    if (stop_file && *stop_file) load_name_list_file(db, stop_file, is_stop);
    if (opaque_csv && *opaque_csv) {
        char *cp = strdup(opaque_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (d1) is_opaque[d1 - 1] = 1;
        }
        free(cp);
    }
    if (opaque_file && *opaque_file) load_name_list_file(db, opaque_file, is_opaque);
    {
        char *cp = strdup(target_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (!d1) { fprintf(stderr, "error: target %s not found\n", tok); exit(1); }
            pool_push(&roots, &n_roots, &cap_roots, d1 - 1);
        }
        free(cp);
    }
    emit_slice_from_masks(db, out_path, roots, n_roots, is_stop, is_opaque, NULL, false);
    free(roots); free(is_stop); free(is_opaque);
    return 0;
}

typedef struct {
    uint32_t decl_idx;
    uint32_t fan_in;
    uint32_t grh_deps;
    uint32_t type_nodes;
    uint32_t val_nodes;
} SpineRow;

static int cmp_spine_row(const void *a, const void *b) {
    const SpineRow *x = (const SpineRow *)a, *y = (const SpineRow *)b;
    if (y->fan_in != x->fan_in) return (y->fan_in > x->fan_in) ? 1 : -1;
    if (y->val_nodes != x->val_nodes) return (y->val_nodes > x->val_nodes) ? 1 : -1;
    return (x->decl_idx > y->decl_idx) ? 1 : -1;
}

static bool is_grh_decl(const char *s) {
    return strncmp(s, "New.", 4) == 0 ||
           strncmp(s, "Data.", 5) == 0 ||
           strncmp(s, "Parameters.", 11) == 0 ||
           strncmp(s, "IsPolar.", 8) == 0 ||
           strcmp(s, "star_inequality") == 0 ||
           strcmp(s, "eventually_primeError_le_rpow") == 0 ||
           strcmp(s, "exists_data") == 0 ||
           strcmp(s, "entireL_ne_zero_of_primeError_le") == 0 ||
           strcmp(s, "isPolar_primeError") == 0 ||
           strcmp(s, "riemannHypothesis") == 0 ||
           strcmp(s, "LFunction_eq_zero_re") == 0 ||
           strcmp(s, "LFunction_ne_zero_of_half_lt_re") == 0;
}

static uint32_t count_expr_nodes(ExportDB *db, uint32_t root, uint32_t *seen, uint32_t stamp,
                                 uint32_t *estk, size_t *estk_cap,
                                 uint32_t *grh_refs, uint32_t *n_grh_refs, uint8_t *is_grh_arr,
                                 uint32_t *dep_seen, uint32_t dstamp) {
    if (root == UINT32_MAX || root > db->max_ie) return 0;
    size_t sp = 0;
    uint32_t cnt = 0;
    if (seen[root] != stamp) { seen[root] = stamp; estk[sp++] = root; }
    while (sp > 0) {
        uint32_t cur = estk[--sp];
        cnt++;
        ExprNode *en = &db->exprs[cur];
        uint32_t ch[3]; int nc = 0;
        if (en->tag == ET_CONST && en->a0 <= db->max_in) {
            uint32_t d1 = db->nid_to_decl[en->a0];
            if (d1 && is_grh_arr[d1 - 1] && dep_seen[d1 - 1] != dstamp) {
                dep_seen[d1 - 1] = dstamp;
                grh_refs[(*n_grh_refs)++] = d1 - 1;
            }
        } else if (en->tag == ET_PROJ) {
            if (en->a0 <= db->max_in) {
                uint32_t d1 = db->nid_to_decl[en->a0];
                if (d1 && is_grh_arr[d1 - 1] && dep_seen[d1 - 1] != dstamp) {
                    dep_seen[d1 - 1] = dstamp;
                    grh_refs[(*n_grh_refs)++] = d1 - 1;
                }
            }
            ch[nc++] = en->a1;
        } else if (en->tag == ET_APP || en->tag == ET_LAM || en->tag == ET_PI) {
            ch[nc++] = en->a0; ch[nc++] = en->a1;
        } else if (en->tag == ET_LET) {
            ch[nc++] = en->a0; ch[nc++] = en->a1; ch[nc++] = en->a2;
        } else if (en->tag == ET_MDATA) {
            ch[nc++] = en->a0;
        }
        for (int i = 0; i < nc; i++) {
            uint32_t c = ch[i];
            if (c <= db->max_ie && seen[c] != stamp) {
                seen[c] = stamp;
                if (sp == *estk_cap) { *estk_cap *= 2; estk = (uint32_t *)xrealloc(estk, *estk_cap * sizeof(uint32_t)); }
                estk[sp++] = c;
            }
        }
    }
    return cnt;
}

static int cmd_spine(ExportDB *db, int top_n) {
    double t0 = now_sec();
    uint8_t *is_grh_arr = (uint8_t *)xcalloc(db->n_decls, 1);
    uint32_t n_grh = 0;
    for (uint32_t i = 0; i < db->n_decls; i++) {
        if (is_grh_decl(resolve_name(db, db->decls[i].primary_nid))) {
            is_grh_arr[i] = 1;
            n_grh++;
        }
    }
    uint32_t *fan_in = (uint32_t *)xcalloc(db->n_decls, sizeof(uint32_t));
    uint32_t *seen = (uint32_t *)xcalloc((size_t)db->max_ie + 1, sizeof(uint32_t));
    uint32_t *dep_seen = (uint32_t *)xcalloc(db->n_decls, sizeof(uint32_t));
    uint32_t *grh_refs = (uint32_t *)xmalloc((n_grh + 16) * sizeof(uint32_t));
    size_t estk_cap = 65536;
    uint32_t *estk = (uint32_t *)xmalloc(estk_cap * sizeof(uint32_t));
    SpineRow *rows = (SpineRow *)xmalloc(n_grh * sizeof(SpineRow));
    uint32_t rcount = 0, stamp = 1, dstamp = 1;

    for (uint32_t i = 0; i < db->n_decls; i++) {
        if (!is_grh_arr[i]) continue;
        DeclEntry *de = &db->decls[i];
        uint32_t nrefs = 0;
        dstamp++;
        dep_seen[i] = dstamp;
        uint32_t tnodes = 0, vnodes = 0;
        if (de->kind == DK_IND) {
            for (uint32_t j = 0; j < de->extra_eids_len; j++)
                tnodes += count_expr_nodes(db, db->extra_eids[de->extra_eids_off + j], seen, ++stamp,
                                           estk, &estk_cap, grh_refs, &nrefs, is_grh_arr, dep_seen, dstamp);
        } else {
            tnodes = count_expr_nodes(db, de->type_eid, seen, ++stamp, estk, &estk_cap,
                                      grh_refs, &nrefs, is_grh_arr, dep_seen, dstamp);
            if (de->val_eid != UINT32_MAX)
                vnodes = count_expr_nodes(db, de->val_eid, seen, ++stamp, estk, &estk_cap,
                                          grh_refs, &nrefs, is_grh_arr, dep_seen, dstamp);
        }
        for (uint32_t k = 0; k < nrefs; k++) fan_in[grh_refs[k]]++;
        rows[rcount++] = (SpineRow){ i, 0, nrefs, tnodes, vnodes };
    }
    for (uint32_t r = 0; r < rcount; r++) rows[r].fan_in = fan_in[rows[r].decl_idx];
    qsort(rows, rcount, sizeof(SpineRow), cmp_spine_row);

    const char *knames[] = { "?", "axiom", "def", "thm", "opaque", "ind", "quot" };
    printf("GRH SPINE MAP: %u GRH-namespace declarations analyzed in %.2fs\n", n_grh, now_sec() - t0);
    printf("%6s  %6s  %9s  %10s  %-6s  %s\n", "FAN_IN", "G_DEPS", "TYPE_EXPR", "VAL_EXPR", "KIND", "NAME");
    int lim = (top_n < (int)rcount) ? top_n : (int)rcount;
    for (int r = 0; r < lim; r++) {
        DeclEntry *de = &db->decls[rows[r].decl_idx];
        printf("%6u  %6u  %9u  %10u  %-6s  %s\n",
               rows[r].fan_in, rows[r].grh_deps, rows[r].type_nodes, rows[r].val_nodes,
               knames[de->kind], resolve_name(db, de->primary_nid));
    }
    /* Also print the key spine theorems specifically */
    const char *pillars[] = {
        "riemannHypothesis", "LFunction_eq_zero_re", "New.grh",
        "eventually_primeError_le_rpow", "star_inequality",
        "Data.exists_family_covolumeSq_le", "Data.integral_forms_long",
        "Data.short_forms", "Data.enough_forms", "Data.heightPerRow_le",
        "Data.abs_mainHeight_add_remainder_le", "Data.remainder_eq",
        "exists_data", "IsPolar.exists_window_sub_mul_le",
        "entireL_ne_zero_of_primeError_le", "isPolar_primeError",
        NULL
    };
    printf("\nKEY SPINE PILLARS:\n");
    printf("%6s  %6s  %9s  %10s  %-6s  %s\n", "FAN_IN", "G_DEPS", "TYPE_EXPR", "VAL_EXPR", "KIND", "NAME");
    for (int p = 0; pillars[p]; p++) {
        uint32_t d1 = find_decl_by_str(db, pillars[p]);
        if (!d1) { printf("  (not found: %s)\n", pillars[p]); continue; }
        for (uint32_t r = 0; r < rcount; r++) {
            if (rows[r].decl_idx == d1 - 1) {
                DeclEntry *de = &db->decls[d1 - 1];
                printf("%6u  %6u  %9u  %10u  %-6s  %s\n",
                       rows[r].fan_in, rows[r].grh_deps, rows[r].type_nodes, rows[r].val_nodes,
                       knames[de->kind], pillars[p]);
                break;
            }
        }
    }
    free(rows); free(estk); free(grh_refs); free(dep_seen); free(seen); free(fan_in); free(is_grh_arr);
    return 0;
}

/* =========================================================================
 * Product Phase 2: Pure C11 Certified Portability Surgery Planner (port-plan)
 * ========================================================================= */

static const char *decl_kind_str(uint8_t dk) {
    switch (dk) {
        case DK_AXIOM:  return "axiom";
        case DK_DEF:    return "def";
        case DK_THM:    return "thm";
        case DK_OPAQUE: return "opaque";
        case DK_IND:    return "inductive";
        case DK_QUOT:   return "quot";
        default:        return "?";
    }
}

static char *xstrdup(const char *s) {
    if (!s) return NULL;
    size_t l = strlen(s);
    char *r = (char *)xmalloc(l + 1);
    memcpy(r, s, l + 1);
    return r;
}

static void json_write_str(FILE *f, const char *s) {
    if (!s) { fputs("null", f); return; }
    fputc('"', f);
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        unsigned char c = *p;
        switch (c) {
            case '"':  fputs("\\\"", f); break;
            case '\\': fputs("\\\\", f); break;
            case '\b': fputs("\\b", f); break;
            case '\f': fputs("\\f", f); break;
            case '\n': fputs("\\n", f); break;
            case '\r': fputs("\\r", f); break;
            case '\t': fputs("\\t", f); break;
            default:
                if (c < 0x20) fprintf(f, "\\u%04x", (unsigned)c);
                else fputc((int)c, f);
                break;
        }
    }
    fputc('"', f);
}

static void ensure_parent_dir(const char *path) {
    char *cp = xstrdup(path);
    for (char *p = cp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(cp, 0755) != 0 && errno != EEXIST) { /* best effort */ }
            *p = '/';
        }
    }
    free(cp);
}

static bool copy_file_bytes(const char *src, const char *dst) {
    ensure_parent_dir(dst);
    FILE *in = fopen(src, "rb");
    if (!in) return false;
    FILE *out = fopen(dst, "wb");
    if (!out) { fclose(in); return false; }
    char *buf = (char *)xmalloc(1 << 20);
    bool ok = true;
    for (;;) {
        size_t nr = fread(buf, 1, 1 << 20, in);
        if (nr > 0 && fwrite(buf, 1, nr, out) != nr) { ok = false; break; }
        if (nr < (1 << 20)) {
            if (ferror(in)) ok = false;
            break;
        }
    }
    free(buf);
    if (fclose(out) != 0) ok = false;
    fclose(in);
    return ok;
}

typedef struct {
    char **items;
    size_t len;
    size_t cap;
} StrList;

static void sl_free(StrList *sl) {
    for (size_t i = 0; i < sl->len; i++) free(sl->items[i]);
    free(sl->items);
    memset(sl, 0, sizeof(*sl));
}

static bool sl_contains(const StrList *sl, const char *s) {
    for (size_t i = 0; i < sl->len; i++) {
        if (strcmp(sl->items[i], s) == 0) return true;
    }
    return false;
}

static void sl_push_unique(StrList *sl, const char *s) {
    if (!s || !*s || sl_contains(sl, s)) return;
    if (sl->len == sl->cap) {
        sl->cap = sl->cap ? sl->cap * 2 : 8;
        sl->items = (char **)xrealloc(sl->items, sl->cap * sizeof(char *));
    }
    sl->items[sl->len++] = xstrdup(s);
}

static int cmp_str_ptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static void sl_sort(StrList *sl) {
    if (sl->len > 1) qsort(sl->items, sl->len, sizeof(char *), cmp_str_ptr);
}

/* Decode KC's ASCII-tuple verdict key `(69_113).(114_101_99)` / `[0]` into UTF-8 Lean name. */
static void decode_vkey_c(const char *vkey, char *out, size_t out_cap) {
    if (!out_cap) return;
    if (!vkey || !*vkey || strcmp(vkey, "?") == 0 || strcmp(vkey, "A") == 0) {
        snprintf(out, out_cap, "%s", vkey ? vkey : "");
        return;
    }
    size_t pos = 0;
    bool had_seg = false;
    const char *p = vkey;
    while (*p) {
        if (*p == '(') {
            const char *close = strchr(p + 1, ')');
            if (!close) break;
            if (had_seg && pos + 1 < out_cap) out[pos++] = '.';
            had_seg = true;
            const char *q = p + 1;
            while (q < close) {
                while (q < close && *q == '_') q++;
                if (q >= close) break;
                uint32_t cp = 0;
                while (q < close && *q >= '0' && *q <= '9') {
                    cp = cp * 10u + (uint32_t)(*q - '0');
                    q++;
                }
                if (cp <= 0x7Fu) {
                    if (pos + 1 < out_cap) out[pos++] = (char)cp;
                } else if (cp <= 0x7FFu) {
                    if (pos + 2 < out_cap) {
                        out[pos++] = (char)(0xC0u | (cp >> 6));
                        out[pos++] = (char)(0x80u | (cp & 0x3Fu));
                    }
                } else if (cp <= 0xFFFFu) {
                    if (pos + 3 < out_cap) {
                        out[pos++] = (char)(0xE0u | (cp >> 12));
                        out[pos++] = (char)(0x80u | ((cp >> 6) & 0x3Fu));
                        out[pos++] = (char)(0x80u | (cp & 0x3Fu));
                    }
                } else if (cp <= 0x10FFFFu) {
                    if (pos + 4 < out_cap) {
                        out[pos++] = (char)(0xF0u | (cp >> 18));
                        out[pos++] = (char)(0x80u | ((cp >> 12) & 0x3Fu));
                        out[pos++] = (char)(0x80u | ((cp >> 6) & 0x3Fu));
                        out[pos++] = (char)(0x80u | (cp & 0x3Fu));
                    }
                }
            }
            p = close + 1;
        } else if (*p == '[') {
            const char *close = strchr(p + 1, ']');
            if (!close) break;
            if (had_seg && pos + 1 < out_cap) out[pos++] = '.';
            had_seg = true;
            char nbuf[64];
            size_t nl = (size_t)(close - (p + 1));
            if (nl >= sizeof(nbuf)) nl = sizeof(nbuf) - 1;
            memcpy(nbuf, p + 1, nl);
            nbuf[nl] = '\0';
            long long val = 0;
            if ((strncmp(nbuf, "0x", 2) == 0) || (strncmp(nbuf, "-0x", 3) == 0))
                val = strtoll(nbuf, NULL, 16);
            else
                val = strtoll(nbuf, NULL, 10);
            int w = snprintf(out + pos, out_cap - pos, "%lld", val);
            if (w > 0 && pos + (size_t)w < out_cap) pos += (size_t)w;
            p = close + 1;
        } else {
            p++;
        }
    }
    if (!had_seg) {
        snprintf(out, out_cap, "%s", vkey);
    } else {
        out[pos] = '\0';
    }
}

static int run_process_capture(char *const argv[], const char *cwd,
                               char **out_stdout, size_t *out_len, bool quiet_stderr) {
    int pfd[2];
    if (pipe(pfd) != 0) { perror("pipe"); exit(1); }
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(1); }
    if (pid == 0) {
        close(pfd[0]);
        if (cwd && *cwd && chdir(cwd) != 0) _exit(127);
        if (dup2(pfd[1], STDOUT_FILENO) < 0) _exit(127);
        close(pfd[1]);
        if (quiet_stderr) {
            int dn = open("/dev/null", O_WRONLY);
            if (dn >= 0) { (void)dup2(dn, STDERR_FILENO); close(dn); }
        }
        execvp(argv[0], argv);
        _exit(127);
    }
    close(pfd[1]);
    size_t cap = 65536, len = 0;
    char *buf = (char *)xmalloc(cap);
    for (;;) {
        if (len + 16384 > cap) {
            cap *= 2;
            buf = (char *)xrealloc(buf, cap);
        }
        ssize_t nr = read(pfd[0], buf + len, cap - len - 1);
        if (nr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (nr == 0) break;
        len += (size_t)nr;
    }
    buf[len] = '\0';
    close(pfd[0]);
    int wstatus = 0;
    while (waitpid(pid, &wstatus, 0) < 0) {
        if (errno != EINTR) break;
    }
    if (out_stdout) *out_stdout = buf; else free(buf);
    if (out_len) *out_len = len;
    if (WIFEXITED(wstatus)) return WEXITSTATUS(wstatus);
    if (WIFSIGNALED(wstatus)) return 128 + WTERMSIG(wstatus);
    return 1;
}

typedef struct {
    char exe_dir[PATH_MAX];
    char repo_root[PATH_MAX];
    char opt_bin_dir[PATH_MAX];
} L4LPaths;

static void path_join_c(char *dst, size_t dst_sz, const char *dir, const char *rel) {
    int n = snprintf(dst, dst_sz, "%s/%s", dir, rel);
    if (n < 0 || (size_t)n >= dst_sz) {
        fprintf(stderr, "error: path overflow (%s/%s)\n", dir, rel);
        exit(1);
    }
}

static void init_l4l_paths(L4LPaths *lp, const char *argv0, const char *bin_dir_opt) {
    memset(lp, 0, sizeof(*lp));
    if (bin_dir_opt && *bin_dir_opt) {
        if (!realpath(bin_dir_opt, lp->opt_bin_dir))
            snprintf(lp->opt_bin_dir, sizeof(lp->opt_bin_dir), "%s", bin_dir_opt);
    }
    char resolved[PATH_MAX];
    resolved[0] = '\0';
    if (argv0 && strchr(argv0, '/')) {
        if (!realpath(argv0, resolved)) snprintf(resolved, sizeof(resolved), "%s", argv0);
    } else if (argv0) {
        const char *path_env = getenv("PATH");
        if (path_env) {
            char *cp = xstrdup(path_env);
            for (char *tok = strtok(cp, ":"); tok; tok = strtok(NULL, ":")) {
                char cand[PATH_MAX];
                snprintf(cand, sizeof(cand), "%s/%s", tok, argv0);
                if (access(cand, X_OK) == 0 && realpath(cand, resolved)) break;
            }
            free(cp);
        }
    }
    if (resolved[0]) {
        char *slash = strrchr(resolved, '/');
        if (slash) {
            *slash = '\0';
            snprintf(lp->exe_dir, sizeof(lp->exe_dir), "%s", resolved);
        }
    }
    if (!lp->exe_dir[0]) {
        if (!getcwd(lp->exe_dir, sizeof(lp->exe_dir))) strcpy(lp->exe_dir, ".");
    }
    /* Detect repo_root if exe_dir/.. contains scripts/kc-compile-c.lisp */
    char parent_probe[PATH_MAX + 64];
    snprintf(parent_probe, sizeof(parent_probe), "%s/../scripts/kc-compile-c.lisp", lp->exe_dir);
    if (access(parent_probe, R_OK) == 0) {
        char parent_dir[PATH_MAX + 16];
        snprintf(parent_dir, sizeof(parent_dir), "%s/..", lp->exe_dir);
        if (!realpath(parent_dir, lp->repo_root))
            snprintf(lp->repo_root, sizeof(lp->repo_root), "%.*s", (int)(sizeof(lp->repo_root) - 1), parent_dir);
    } else if (access("scripts/kc-compile-c.lisp", R_OK) == 0) {
        if (!realpath(".", lp->repo_root)) strcpy(lp->repo_root, ".");
    }
}

static bool file_is_exec(const char *p) {
    struct stat st;
    return p && *p && stat(p, &st) == 0 && S_ISREG(st.st_mode) && access(p, X_OK) == 0;
}

static void ensure_kc_native_c(const L4LPaths *lp, char *out_path, size_t out_sz) {
    const char *env_bin = getenv("L4L_KC_C_NATIVE");
    if (file_is_exec(env_bin)) { snprintf(out_path, out_sz, "%s", env_bin); return; }
    const char *dirs[5] = {
        lp->opt_bin_dir[0] ? lp->opt_bin_dir : NULL,
        lp->exe_dir[0] ? lp->exe_dir : NULL,
        "build",
        "bin",
        NULL
    };
    for (int i = 0; i < 4; i++) {
        if (!dirs[i]) continue;
        char cand[PATH_MAX];
        snprintf(cand, sizeof(cand), "%s/kc-native", dirs[i]);
        if (file_is_exec(cand)) { snprintf(out_path, out_sz, "%s", cand); return; }
    }
    if (lp->repo_root[0]) {
        char cand[PATH_MAX];
        int nw = snprintf(cand, sizeof(cand), "%s/build/kc-native", lp->repo_root);
        if (nw > 0 && (size_t)nw < sizeof(cand)) {
            if (file_is_exec(cand)) { snprintf(out_path, out_sz, "%s", cand); return; }
            char *mk_argv[] = { "make", "kc-native", NULL };
            int rc = run_process_capture(mk_argv, lp->repo_root, NULL, NULL, false);
            if (rc == 0 && file_is_exec(cand)) { snprintf(out_path, out_sz, "%s", cand); return; }
        }
    }
    fprintf(stderr, "error: kc-native binary not found (build with `make kc-native` or pass --bin-dir)\n");
    exit(1);
}

static void ensure_variant_bin_c(const L4LPaths *lp, const char *vname, char *out_path, size_t out_sz) {
    const char *env_vdir = getenv("L4L_VARIANT_DIR");
    const char *dirs[5] = {
        lp->opt_bin_dir[0] ? lp->opt_bin_dir : NULL,
        (env_vdir && *env_vdir) ? env_vdir : NULL,
        lp->exe_dir[0] ? lp->exe_dir : NULL,
        "bin",
        "build"
    };
    char kc_src[PATH_MAX];
    kc_src[0] = '\0';
    struct stat kc_st;
    bool have_kc_src = false;
    if (lp->repo_root[0]) {
        int nk = snprintf(kc_src, sizeof(kc_src), "%s/build/variants/%s.kc", lp->repo_root, vname);
        if (nk > 0 && (size_t)nk < sizeof(kc_src))
            have_kc_src = (stat(kc_src, &kc_st) == 0);
    }

    for (int i = 0; i < 5; i++) {
        if (!dirs[i]) continue;
        char cand[PATH_MAX];
        snprintf(cand, sizeof(cand), "%s/kc-variant-%s", dirs[i], vname);
        struct stat bst;
        if (stat(cand, &bst) == 0 && S_ISREG(bst.st_mode) && access(cand, X_OK) == 0) {
            if (!have_kc_src || bst.st_mtime >= kc_st.st_mtime) {
                snprintf(out_path, out_sz, "%s", cand);
                return;
            }
        }
    }

    if (!lp->repo_root[0]) {
        fprintf(stderr, "error: missing prebuilt kc-variant-%s binary (and no repo root to compile it)\n", vname);
        exit(1);
    }
    if (!have_kc_src) {
        char *bv_argv[] = { "sbcl", "--dynamic-space-size", "4096", "--script", "scripts/build-variants.lisp", NULL };
        int rc = run_process_capture(bv_argv, lp->repo_root, NULL, NULL, false);
        if (rc != 0 || stat(kc_src, &kc_st) != 0) {
            fprintf(stderr, "error: failed to emit variant KC source %s\n", kc_src);
            exit(1);
        }
    }
    char out_bin[PATH_MAX];
    int nb = snprintf(out_bin, sizeof(out_bin), "%s/build/kc-variant-%s", lp->repo_root, vname);
    if (nb <= 0 || (size_t)nb >= sizeof(out_bin)) { fprintf(stderr, "error: path overflow\n"); exit(1); }
    struct stat bst2;
    if (stat(out_bin, &bst2) == 0 && S_ISREG(bst2.st_mode) && access(out_bin, X_OK) == 0 && bst2.st_mtime >= kc_st.st_mtime) {
        snprintf(out_path, out_sz, "%s", out_bin);
        return;
    }
    char gen_c[PATH_MAX];
    int ng = snprintf(gen_c, sizeof(gen_c), "%s/build/variants/%s-gen.c", lp->repo_root, vname);
    if (ng <= 0 || (size_t)ng >= sizeof(gen_c)) { fprintf(stderr, "error: path overflow\n"); exit(1); }
    char *kcc_argv[] = { "sbcl", "--dynamic-space-size", "4096", "--script", "scripts/kc-compile-c.lisp", gen_c, kc_src, NULL };
    if (run_process_capture(kcc_argv, lp->repo_root, NULL, NULL, false) != 0) {
        fprintf(stderr, "error: kc-compile-c.lisp failed on %s\n", kc_src);
        exit(1);
    }
    const char *cc = getenv("CC");
    if (!cc || !*cc) cc = "cc";
    char def_gen[256];
    snprintf(def_gen, sizeof(def_gen), "-DKC_NATIVE_GENERATED=\"build/variants/%s-gen.c\"", vname);
    char *cc_argv[] = {
        (char *)cc, "-std=c11", "-O3", "-pthread", "-Wall", "-Wextra", "-I.",
        "-D_POSIX_C_SOURCE=200809L", def_gen, "kc/ref/interp.c", "-o", out_bin, NULL
    };
    if (run_process_capture(cc_argv, lp->repo_root, NULL, NULL, false) != 0 || !file_is_exec(out_bin)) {
        fprintf(stderr, "error: C compilation failed for %s\n", out_bin);
        exit(1);
    }
    snprintf(out_path, out_sz, "%s", out_bin);
}

enum { V_ACCEPTED = 1, V_REJECTED = 2, V_UNKNOWN = 3 };

typedef struct {
    char *decl;
    uint8_t status;
    char *category;
    char *axioms_csv;
} VerdictRow;

typedef struct {
    int exit_code;
    double wall_sec;
    uint32_t total;
    uint32_t accepted;
    uint32_t direct_rejected;
    uint32_t unknown_dependency;
    uint32_t unknown_resource;
    uint32_t unknown_other;
    bool has_strata;
    uint32_t pure_0_axiom;
    uint32_t propext_only;
    uint32_t quot_without_choice;
    uint32_t classical_choice;
    uint32_t non_standard_axiom_decls;
    StrList non_standard_axioms_used;
    VerdictRow *rows;
    size_t n_rows;
} SweepResult;

static void free_sweep_result(SweepResult *sr) {
    sl_free(&sr->non_standard_axioms_used);
    for (size_t i = 0; i < sr->n_rows; i++) {
        free(sr->rows[i].decl);
        free(sr->rows[i].category);
        free(sr->rows[i].axioms_csv);
    }
    free(sr->rows);
    memset(sr, 0, sizeof(*sr));
}

static bool is_std_axiom_name(const char *s) {
    return strcmp(s, "propext") == 0 ||
           strcmp(s, "Quot.sound") == 0 ||
           strcmp(s, "Classical.choice") == 0;
}

static void run_tsv_sweep_c(const char *bin_path, const char *ndjson_path,
                            int jobs, int fuel, bool collect_strata,
                            bool keep_rows, SweepResult *out) {
    memset(out, 0, sizeof(*out));
    out->has_strata = collect_strata;
    char jobs_s[32], fuel_s[32];
    snprintf(jobs_s, sizeof(jobs_s), "%d", jobs > 0 ? jobs : 1);
    char *argv[12];
    int ac = 0;
    argv[ac++] = (char *)bin_path;
    argv[ac++] = "--certify-export";
    argv[ac++] = (char *)ndjson_path;
    argv[ac++] = "--jobs";
    argv[ac++] = jobs_s;
    argv[ac++] = "--shelve-theorems";
    if (fuel > 0) {
        snprintf(fuel_s, sizeof(fuel_s), "%d", fuel);
        argv[ac++] = "--fuel";
        argv[ac++] = fuel_s;
    }
    argv[ac] = NULL;

    double t0 = now_sec();
    char *buf = NULL;
    size_t blen = 0;
    out->exit_code = run_process_capture(argv, NULL, &buf, &blen, true);
    out->wall_sec = now_sec() - t0;

    size_t rcap = 0;
    char dname[2048], axname[1024];
    char *p = buf;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        if (strncmp(p, "VERDICT\t", 8) == 0) {
            char *f1 = p + 8;
            char *t1 = strchr(f1, '\t');
            if (t1) {
                *t1 = '\0';
                char *f2 = t1 + 1;
                char *t2 = strchr(f2, '\t');
                if (t2) {
                    *t2 = '\0';
                    char *f3 = t2 + 1;
                    char *t3 = strchr(f3, '\t');
                    char *f4 = (char *)"";
                    if (t3) { *t3 = '\0'; f4 = t3 + 1; }
                    size_t f4l = strlen(f4);
                    if (f4l > 0 && f4[f4l - 1] == '\r') f4[f4l - 1] = '\0';

                    decode_vkey_c(f1, dname, sizeof(dname));
                    out->total++;
                    uint8_t st = V_UNKNOWN;
                    if (strcmp(f2, "ACCEPTED") == 0) {
                        st = V_ACCEPTED;
                        out->accepted++;
                        if (collect_strata) {
                            bool has_propext = false, has_quot = false, has_choice = false, has_nonstd = false;
                            bool any_ax = false;
                            if (*f4) {
                                char *axcp = xstrdup(f4);
                                for (char *tok = strtok(axcp, ","); tok; tok = strtok(NULL, ",")) {
                                    if (!*tok || tok[0] == 'E') continue;
                                    decode_vkey_c(tok, axname, sizeof(axname));
                                    any_ax = true;
                                    if (strcmp(axname, "propext") == 0) has_propext = true;
                                    else if (strcmp(axname, "Quot.sound") == 0) has_quot = true;
                                    else if (strcmp(axname, "Classical.choice") == 0) has_choice = true;
                                    else if (!is_std_axiom_name(axname)) {
                                        has_nonstd = true;
                                        sl_push_unique(&out->non_standard_axioms_used, axname);
                                    }
                                }
                                free(axcp);
                            }
                            if (has_nonstd) out->non_standard_axiom_decls++;
                            if (!any_ax) out->pure_0_axiom++;
                            else if (!has_quot && !has_choice && !has_nonstd && has_propext) out->propext_only++;
                            else if (has_choice) out->classical_choice++;
                            else if (has_quot && !has_choice) out->quot_without_choice++;
                        }
                    } else if (strcmp(f2, "REJECTED") == 0) {
                        st = V_REJECTED;
                        out->direct_rejected++;
                    } else {
                        st = V_UNKNOWN;
                        if (strcmp(f3, "DEPENDENCY") == 0) out->unknown_dependency++;
                        else if (strcmp(f3, "RESOURCE") == 0) out->unknown_resource++;
                        else out->unknown_other++;
                    }

                    if (keep_rows) {
                        if (out->n_rows == rcap) {
                            rcap = rcap ? rcap * 2 : 256;
                            out->rows = (VerdictRow *)xrealloc(out->rows, rcap * sizeof(VerdictRow));
                        }
                        out->rows[out->n_rows++] = (VerdictRow){
                            xstrdup(dname), st, xstrdup(f3), xstrdup(f4)
                        };
                    }
                }
            }
        }
        if (!nl) break;
        p = nl + 1;
    }
    sl_sort(&out->non_standard_axioms_used);
    free(buf);
}

static void json_write_sweep_summary(FILE *f, const SweepResult *sr, const char *indent) {
    fprintf(f, "{\n");
    fprintf(f, "%s  \"exit_code\": %d,\n", indent, sr->exit_code);
    fprintf(f, "%s  \"wall_sec\": %.3f,\n", indent, sr->wall_sec);
    fprintf(f, "%s  \"total\": %u,\n", indent, sr->total);
    fprintf(f, "%s  \"accepted\": %u,\n", indent, sr->accepted);
    fprintf(f, "%s  \"direct_rejected\": %u,\n", indent, sr->direct_rejected);
    fprintf(f, "%s  \"unknown_dependency\": %u,\n", indent, sr->unknown_dependency);
    fprintf(f, "%s  \"unknown_resource\": %u,\n", indent, sr->unknown_resource);
    fprintf(f, "%s  \"unknown_other\": %u", indent, sr->unknown_other);
    if (sr->has_strata) {
        fprintf(f, ",\n%s  \"axiom_strata\": {\n", indent);
        fprintf(f, "%s    \"pure_0_axiom\": %u,\n", indent, sr->pure_0_axiom);
        fprintf(f, "%s    \"propext_only\": %u,\n", indent, sr->propext_only);
        fprintf(f, "%s    \"quot_without_choice\": %u,\n", indent, sr->quot_without_choice);
        fprintf(f, "%s    \"classical_choice\": %u,\n", indent, sr->classical_choice);
        fprintf(f, "%s    \"non_standard_axiom_decls\": %u\n", indent, sr->non_standard_axiom_decls);
        fprintf(f, "%s  },\n", indent);
        fprintf(f, "%s  \"non_standard_axioms_used\": [", indent);
        for (size_t i = 0; i < sr->non_standard_axioms_used.len; i++) {
            if (i > 0) fputs(", ", f);
            json_write_str(f, sr->non_standard_axioms_used.items[i]);
        }
        fputs("]", f);
    }
    fprintf(f, "\n%s}", indent);
}

typedef struct {
    char *statement_sha256;
    char *type_sha256;
    char *canonical_signature;
    char *type_only_sig;
} DeclHashInfo;

static void free_decl_hash_info(DeclHashInfo *hi) {
    free(hi->statement_sha256);
    free(hi->type_sha256);
    free(hi->canonical_signature);
    free(hi->type_only_sig);
    memset(hi, 0, sizeof(*hi));
}

/* Strip leading `<kind> ` and trailing ` := <val>` from a `--show` target line
 * (e.g. `def id [u] : (pi ...) := (lam ...)` -> `id [u] : (pi ...)`). */
static char *extract_type_only_sig_c(const char *line) {
    const char *sp = strchr(line, ' ');
    const char *sig = sp ? (sp + 1) : line;
    size_t n = strlen(sig);
    /* Locate ` : ` outside «...» guillemets and [...] levelParam brackets */
    bool in_guil = false;
    int br_depth = 0;
    size_t colon_pos = SIZE_MAX;
    for (size_t i = 0; i + 3 <= n; i++) {
        unsigned char c0 = (unsigned char)sig[i];
        unsigned char c1 = (unsigned char)sig[i + 1];
        if (c0 == 0xC2 && c1 == 0xAB) { in_guil = true; i++; continue; }
        if (c0 == 0xC2 && c1 == 0xBB) { in_guil = false; i++; continue; }
        if (!in_guil) {
            if (sig[i] == '[') br_depth++;
            else if (sig[i] == ']' && br_depth > 0) br_depth--;
            else if (br_depth == 0 && strncmp(sig + i, " : ", 3) == 0) {
                colon_pos = i + 3;
                break;
            }
        }
    }
    if (colon_pos == SIZE_MAX || colon_pos >= n) return xstrdup(sig);
    size_t pos = colon_pos;
    if (sig[pos] == '(') {
        int depth = 0;
        bool in_str = false;
        while (pos < n) {
            char c = sig[pos];
            if (c == '"') in_str = !in_str;
            else if (!in_str) {
                if (c == '(') depth++;
                else if (c == ')') {
                    depth--;
                    if (depth == 0) { pos++; break; }
                }
            }
            pos++;
        }
    } else {
        while (pos < n && sig[pos] != ' ') pos++;
    }
    if (pos + 4 <= n && strncmp(sig + pos, " := ", 4) == 0) {
        char *r = (char *)xmalloc(pos + 1);
        memcpy(r, sig, pos);
        r[pos] = '\0';
        return r;
    }
    return xstrdup(sig);
}

static void query_decl_hash_c(const char *base_bin, const char *ndjson_path,
                              const char *decl_name, DeclHashInfo *out) {
    memset(out, 0, sizeof(*out));
    char *argv[] = {
        (char *)base_bin, "--check-export", (char *)ndjson_path,
        "--show", (char *)decl_name, "--hashes", NULL
    };
    char *buf = NULL;
    int rc = run_process_capture(argv, NULL, &buf, NULL, true);
    if (rc == 0 && buf) {
        int section = 0; /* 1=closure, 2=target, 3=axioms */
        char *p = buf;
        while (*p) {
            char *nl = strchr(p, '\n');
            if (nl) *nl = '\0';
            size_t ll = strlen(p);
            if (ll > 0 && p[ll - 1] == '\r') p[--ll] = '\0';
            const char *t = p;
            while (*t == ' ' || *t == '\t') t++;

            if (strncmp(t, "=== CLOSURE", 11) == 0) {
                section = 1;
            } else if (strcmp(t, "=== TARGET ===") == 0) {
                section = 2;
            } else if (strncmp(t, "=== AXIOMS", 10) == 0) {
                section = 3;
            } else if (strncmp(t, "STATEMENT_SHA256: ", 18) == 0) {
                free(out->statement_sha256);
                out->statement_sha256 = xstrdup(t + 18);
            } else if (section == 2 && strncmp(t, "sha256: ", 8) == 0 && !out->type_sha256) {
                out->type_sha256 = xstrdup(t + 8);
            } else if (section == 2 && *t && !out->canonical_signature) {
                out->canonical_signature = xstrdup(t);
                out->type_only_sig = extract_type_only_sig_c(t);
            }
            if (!nl) break;
            p = nl + 1;
        }
        if (!out->type_sha256 && out->statement_sha256)
            out->type_sha256 = xstrdup(out->statement_sha256);
    }
    free(buf);
}

typedef struct {
    const char *name;
    const char *variant;       /* NULL -> kc-native */
    const char *rules[12];
    int n_rules;
    const char *forbidden[4];
    int n_forbidden;
    bool needs_fuel_cap;
    const char *description;
} ProfileSpec;

static const ProfileSpec PROFILES[] = {
    {
        "hott", "profile-hott",
        { "no-k-iota", "no-proof-irrel" }, 2,
        { "Classical.choice", "propext", "Quot.sound" }, 3,
        false,
        "Univalent / HoTT / Cubical Agda (no R-IOTA-K, no C-PROOF-IRREL, no classical/propext/Quot.sound)"
    },
    {
        "rocq", "profile-rocq",
        { "no-proof-irrel", "no-k-iota", "no-unit-eta", "no-quot-reduce" }, 4,
        { "Classical.choice" }, 1,
        false,
        "Constructive Rocq / Coq (no C-PROOF-IRREL, no R-IOTA-K, no C-UNIT, no computational R-QUOT, no Classical.choice)"
    },
    {
        "agda", "profile-agda",
        { "no-k-iota", "no-proof-irrel", "no-impredicative-prop", "no-quot-reduce" }, 4,
        { "Classical.choice", "propext", "Quot.sound" }, 3,
        false,
        "Predicative Agda (no R-IOTA-K, no C-PROOF-IRREL, no impredicative Prop, no R-QUOT, no axioms)"
    },
    {
        "constructive", NULL,
        { NULL }, 0,
        { "Classical.choice" }, 1,
        false,
        "Constructive Lean 4 (standard conversion, zero Classical.choice)"
    },
    {
        "pure-mltt", "profile-pure-mltt",
        { "no-proof-irrel", "no-k-iota", "no-eta", "no-struct-eta", "no-unit-eta", "no-natop", "no-quot-reduce" }, 7,
        { "Classical.choice", "propext", "Quot.sound" }, 3,
        true,
        "Pure intensional Martin-Lof Type Theory (no proof-irrel, K-iota, fun/struct/unit eta, R-NATOP, R-QUOT, or axioms)"
    },
    { "no-proof-irrel", "no-proof-irrel", { "no-proof-irrel" }, 1, { NULL }, 0, false,
      "Disable definitional proof irrelevance (SPEC §6.4 C-PROOF-IRREL)" },
    { "no-k-iota", "no-k-iota", { "no-k-iota" }, 1, { NULL }, 0, false,
      "Disable K-like singleton iota reduction (SPEC §5.1 R-IOTA-K)" },
    { "no-eta", "no-eta", { "no-eta" }, 1, { NULL }, 0, false,
      "Disable function eta conversion (SPEC §6.3 C-ETA)" },
    { "no-struct-eta", "no-struct-eta", { "no-struct-eta" }, 1, { NULL }, 0, false,
      "Disable structure eta conversion & major expansion (SPEC §6.3 C-ETA-STRUCT, §5.1 R-IOTA-ETA)" },
    { "no-unit-eta", "no-unit-eta", { "no-unit-eta" }, 1, { NULL }, 0, false,
      "Disable zero-field unit-like uniqueness (SPEC §6.3 C-UNIT)" },
    { "no-natop", "no-natop", { "no-natop" }, 1, { NULL }, 0, true,
      "Disable hardware Nat.* reduction (SPEC §5.3 R-NATOP)" },
    { "no-quot-reduce", "no-quot-reduce", { "no-quot-reduce" }, 1, { NULL }, 0, false,
      "Disable computational Quot.lift beta reduction (SPEC §5.1 R-QUOT)" },
    { "no-impredicative-prop", "no-impredicative-prop", { "no-impredicative-prop" }, 1, { NULL }, 0, false,
      "Disable impredicative Prop quantification & impredicative Prop inductive fields (Phase 3)" },
    { "no-prop-singleton-elim", "no-prop-singleton-elim", { "no-prop-singleton-elim" }, 1, { NULL }, 0, false,
      "Disable large elimination from 1-constructor Prop singletons into Type (SPEC §7.7 I-ELIM)" },
    { NULL, NULL, { NULL }, 0, { NULL }, 0, false, NULL }
};

static const char *rule_label_c(const char *rname) {
    if (strcmp(rname, "no-proof-irrel") == 0)         return "C-PROOF-IRREL";
    if (strcmp(rname, "no-k-iota") == 0)              return "R-IOTA-K";
    if (strcmp(rname, "no-eta") == 0)                 return "C-ETA";
    if (strcmp(rname, "no-struct-eta") == 0)          return "C-ETA-STRUCT";
    if (strcmp(rname, "no-unit-eta") == 0)            return "C-UNIT";
    if (strcmp(rname, "no-natop") == 0)               return "R-NATOP";
    if (strcmp(rname, "no-quot-reduce") == 0)         return "R-QUOT";
    if (strcmp(rname, "no-impredicative-prop") == 0)  return "IMPRED-PROP";
    if (strcmp(rname, "no-prop-singleton-elim") == 0) return "LARGE-ELIM-PROP";
    return rname;
}

/* ---------- Step 0: Pure C11 Certified Opaque Pre-Pruning ---------- */

typedef struct {
    ExportDB *db;
    uint32_t target_di;
    const char *base_bin;
    const char *probe_path;
    int jobs;
    uint8_t *confirmed_stop;
    uint8_t *trial_stop;
} OpaqueBisectCtx;

static bool test_opaque_seal_set(OpaqueBisectCtx *ctx, const uint32_t *grp, size_t n_grp) {
    memcpy(ctx->trial_stop, ctx->confirmed_stop, ctx->db->n_decls);
    for (size_t i = 0; i < n_grp; i++) ctx->trial_stop[grp[i]] = 1;
    emit_slice_from_masks(ctx->db, ctx->probe_path, &ctx->target_di, 1,
                          ctx->trial_stop, NULL, NULL, true);
    char jobs_s[32];
    snprintf(jobs_s, sizeof(jobs_s), "%d", ctx->jobs > 0 ? ctx->jobs : 1);
    char *argv[] = {
        (char *)ctx->base_bin, "--check-export", (char *)ctx->probe_path,
        "--jobs", jobs_s, "--shelve-theorems", NULL
    };
    return run_process_capture(argv, NULL, NULL, NULL, true) == 0;
}

static void bisect_opaque_group(OpaqueBisectCtx *ctx, const uint32_t *grp, size_t n_grp) {
    if (n_grp == 0) return;
    if (test_opaque_seal_set(ctx, grp, n_grp)) {
        for (size_t i = 0; i < n_grp; i++) ctx->confirmed_stop[grp[i]] = 1;
        return;
    }
    if (n_grp == 1) return;
    size_t mid = n_grp / 2;
    bisect_opaque_group(ctx, grp, mid);
    bisect_opaque_group(ctx, grp + mid, n_grp - mid);
}

typedef struct {
    char *name;
    char *type_sha256;
} SealedDefRec;

typedef struct {
    bool active;
    uint32_t decls_before;
    uint32_t decls_after;
    uint32_t provider_slice_decls;
    SealedDefRec *sealed_defs;
    size_t n_sealed_defs;
} OpaquePruneInfo;

static void free_opaque_prune_info(OpaquePruneInfo *op) {
    for (size_t i = 0; i < op->n_sealed_defs; i++) {
        free(op->sealed_defs[i].name);
        free(op->sealed_defs[i].type_sha256);
    }
    free(op->sealed_defs);
    memset(op, 0, sizeof(*op));
}

static int run_opaque_pre_prune_c(ExportDB *db, const char *target_name,
                                  const char *opaque_prefix, int max_cands,
                                  const char *base_bin, int jobs,
                                  const char *td_dir, char *out_upper_path, size_t out_upper_sz,
                                  OpaquePruneInfo *op_out) {
    memset(op_out, 0, sizeof(*op_out));
    uint32_t n = db->n_decls;
    uint32_t td1 = find_decl_by_str(db, target_name);
    if (!td1) return 1;
    uint32_t target_di = td1 - 1;

    uint8_t *all_one = (uint8_t *)xmalloc(n);
    memset(all_one, 1, n);
    uint8_t *zero_stop = (uint8_t *)xcalloc(n, 1);
    uint32_t *offs = NULL, *edges = NULL, *toffs = NULL, *tedges = NULL;
    extract_decl_adj(db, all_one, zero_stop, &offs, &edges, &toffs, &tedges);
    free(all_one);

    uint8_t *in_slice = (uint8_t *)xcalloc(n, 1);
    uint32_t *q = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    uint32_t *dist = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    uint32_t slice_cnt = compute_graph_slice(n, &target_di, 1, zero_stop, offs, edges, toffs, tedges, in_slice, q, dist);

    /* Cooper-Harvey-Kennedy dominator sizes from target_di */
    uint32_t vroot = n;
    uint32_t *rev_cnt = (uint32_t *)xcalloc((size_t)n + 1, sizeof(uint32_t));
    for (uint32_t u = 0; u < n; u++) {
        if (!in_slice[u]) continue;
        for (uint32_t e = offs[u]; e < offs[u + 1]; e++) {
            uint32_t v = edges[e];
            if (in_slice[v]) rev_cnt[v]++;
        }
    }
    rev_cnt[target_di]++;
    uint32_t *rev_offs = (uint32_t *)xcalloc((size_t)n + 2, sizeof(uint32_t));
    for (uint32_t i = 0; i <= n; i++) rev_offs[i + 1] = rev_offs[i] + rev_cnt[i];
    uint32_t *rev_edges = (uint32_t *)xmalloc((size_t)(rev_offs[n + 1] + 1) * sizeof(uint32_t));
    uint32_t *rev_cur = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    memcpy(rev_cur, rev_offs, ((size_t)n + 1) * sizeof(uint32_t));
    rev_edges[rev_cur[target_di]++] = vroot;
    for (uint32_t u = 0; u < n; u++) {
        if (!in_slice[u]) continue;
        for (uint32_t e = offs[u]; e < offs[u + 1]; e++) {
            uint32_t v = edges[e];
            if (in_slice[v]) rev_edges[rev_cur[v]++] = u;
        }
    }

    uint32_t *rpo = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    uint32_t *rpo_idx = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= n; i++) rpo_idx[i] = UINT32_MAX;
    uint8_t *dfs_vis = (uint8_t *)xcalloc((size_t)n + 1, 1);
    uint32_t *dfs_u = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    uint32_t *dfs_ei = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    size_t dsp = 0, rpo_len = 0;
    dfs_vis[vroot] = 1;
    dfs_u[dsp] = vroot; dfs_ei[dsp] = 0; dsp++;
    while (dsp > 0) {
        uint32_t u = dfs_u[dsp - 1], ei = dfs_ei[dsp - 1];
        if (u == vroot) {
            if (ei < 1) {
                dfs_ei[dsp - 1]++;
                if (!dfs_vis[target_di]) {
                    dfs_vis[target_di] = 1;
                    dfs_u[dsp] = target_di; dfs_ei[dsp] = offs[target_di]; dsp++;
                }
            } else { rpo[rpo_len++] = u; dsp--; }
        } else if (ei < offs[u + 1]) {
            dfs_ei[dsp - 1]++;
            uint32_t v = edges[ei];
            if (in_slice[v] && !dfs_vis[v]) {
                dfs_vis[v] = 1;
                dfs_u[dsp] = v; dfs_ei[dsp] = offs[v]; dsp++;
            }
        } else { rpo[rpo_len++] = u; dsp--; }
    }
    for (size_t i = 0; i < rpo_len / 2; i++) {
        uint32_t tmp = rpo[i]; rpo[i] = rpo[rpo_len - 1 - i]; rpo[rpo_len - 1 - i] = tmp;
    }
    for (size_t i = 0; i < rpo_len; i++) rpo_idx[rpo[i]] = (uint32_t)i;

    uint32_t *idom = (uint32_t *)xmalloc(((size_t)n + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= n; i++) idom[i] = UINT32_MAX;
    idom[vroot] = vroot;
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t ri = 1; ri < rpo_len; ri++) {
            uint32_t b = rpo[ri], new_idom = UINT32_MAX;
            for (uint32_t e = rev_offs[b]; e < rev_offs[b + 1]; e++) {
                uint32_t p = rev_edges[e];
                if (idom[p] == UINT32_MAX) continue;
                if (new_idom == UINT32_MAX) { new_idom = p; continue; }
                uint32_t f1 = p, f2 = new_idom;
                while (f1 != f2) {
                    while (rpo_idx[f1] > rpo_idx[f2]) f1 = idom[f1];
                    while (rpo_idx[f2] > rpo_idx[f1]) f2 = idom[f2];
                }
                new_idom = f1;
            }
            if (new_idom != UINT32_MAX && idom[b] != new_idom) { idom[b] = new_idom; changed = true; }
        }
    }
    uint32_t *dom_size = (uint32_t *)xcalloc((size_t)n + 1, sizeof(uint32_t));
    for (size_t ri = rpo_len; ri-- > 0;) {
        uint32_t u = rpo[ri];
        dom_size[u] += 1;
        if (u != vroot && idom[u] != UINT32_MAX) dom_size[idom[u]] += dom_size[u];
    }

    CandRow *cands = (CandRow *)xmalloc((slice_cnt + 1) * sizeof(CandRow));
    size_t nc = 0;
    for (uint32_t di = 0; di < n; di++) {
        if (!in_slice[di] || di == target_di || db->decls[di].kind != DK_DEF) continue;
        const char *nm = resolve_name(db, db->decls[di].primary_nid);
        if (!match_any_prefix(nm, opaque_prefix)) continue;
        cands[nc++] = (CandRow){ di, dist[di], dom_size[di] > 0 ? dom_size[di] - 1 : 0, rev_cnt[di] };
    }
    qsort(cands, nc, sizeof(CandRow), cmp_cand_row);
    if (max_cands > 0 && nc > (size_t)max_cands) nc = (size_t)max_cands;

    uint32_t *cand_dis = (uint32_t *)xmalloc((nc + 1) * sizeof(uint32_t));
    for (size_t i = 0; i < nc; i++) cand_dis[i] = cands[i].di;

    char probe_path[PATH_MAX], upper_path[PATH_MAX], prov_path[PATH_MAX];
    path_join_c(probe_path, sizeof(probe_path), td_dir, "00-opaque-probe.ndjson");
    path_join_c(upper_path, sizeof(upper_path), td_dir, "00-opaque-upper.ndjson");
    path_join_c(prov_path, sizeof(prov_path), td_dir, "00-opaque-provider.ndjson");

    OpaqueBisectCtx bctx = {
        db, target_di, base_bin, probe_path, jobs,
        (uint8_t *)xcalloc(n, 1),
        (uint8_t *)xcalloc(n, 1)
    };
    if (nc > 0) bisect_opaque_group(&bctx, cand_dis, nc);
    (void)unlink(probe_path);

    /* Determine active sealed defs that remain reachable in the upper slice */
    uint8_t *upper_vis = (uint8_t *)xcalloc(n, 1);
    uint32_t upper_cnt = compute_graph_slice(n, &target_di, 1, bctx.confirmed_stop,
                                             offs, edges, toffs, tedges, upper_vis, q, NULL);

    uint32_t *active_dis = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    uint8_t *active_stop = (uint8_t *)xcalloc(n, 1);
    size_t n_active = 0;
    for (uint32_t di = 0; di < n; di++) {
        if (upper_vis[di] && bctx.confirmed_stop[di]) {
            active_stop[di] = 1;
            active_dis[n_active++] = di;
        }
    }

    op_out->active = true;
    op_out->decls_before = slice_cnt;

    if (n_active > 0 && upper_cnt < slice_cnt) {
        uint64_t u_emitted = emit_slice_from_masks(db, upper_path, &target_di, 1,
                                                   active_stop, NULL, NULL, true);
        uint64_t p_emitted = emit_slice_from_masks(db, prov_path, active_dis, n_active,
                                                   zero_stop, NULL, NULL, true);
        char jobs_s[32];
        snprintf(jobs_s, sizeof(jobs_s), "%d", jobs > 0 ? jobs : 1);
        char *u_argv[] = { (char *)base_bin, "--check-export", upper_path, "--jobs", jobs_s, "--shelve-theorems", NULL };
        char *p_argv[] = { (char *)base_bin, "--check-export", prov_path, "--jobs", jobs_s, "--shelve-theorems", NULL };
        if (run_process_capture(u_argv, NULL, NULL, NULL, true) != 0 ||
            run_process_capture(p_argv, NULL, NULL, NULL, true) != 0) {
            fprintf(stderr, "error: certified opaque-prune slice check failed\n");
            (void)unlink(prov_path);
            free(active_stop); free(active_dis); free(upper_vis);
            free(bctx.trial_stop); free(bctx.confirmed_stop);
            free(cand_dis); free(cands); free(dom_size); free(idom);
            free(dfs_ei); free(dfs_u); free(dfs_vis); free(rpo_idx); free(rpo);
            free(rev_cur); free(rev_edges); free(rev_offs); free(rev_cnt);
            free(dist); free(q); free(in_slice);
            free(tedges); free(toffs); free(edges); free(offs); free(zero_stop);
            return 1;
        }
        /* Certify matching canonical kernel type signature across upper and provider slices for every sealed def */
        op_out->sealed_defs = (SealedDefRec *)xcalloc(n_active, sizeof(SealedDefRec));
        op_out->n_sealed_defs = n_active;
        for (size_t i = 0; i < n_active; i++) {
            const char *dnm = resolve_name(db, db->decls[active_dis[i]].primary_nid);
            DeclHashInfo hu, hp;
            query_decl_hash_c(base_bin, upper_path, dnm, &hu);
            query_decl_hash_c(base_bin, prov_path, dnm, &hp);
            if (!hu.type_sha256 || !hu.type_only_sig || !hp.type_only_sig ||
                strcmp(hu.type_only_sig, hp.type_only_sig) != 0) {
                fprintf(stderr, "error: opaque-prune canonical type mismatch on %s\n", dnm);
                free_decl_hash_info(&hu);
                free_decl_hash_info(&hp);
                (void)unlink(prov_path);
                return 1;
            }
            op_out->sealed_defs[i].name = xstrdup(dnm);
            op_out->sealed_defs[i].type_sha256 = xstrdup(hu.type_sha256);
            free_decl_hash_info(&hu);
            free_decl_hash_info(&hp);
        }
        (void)unlink(prov_path);
        op_out->decls_after = (uint32_t)u_emitted;
        op_out->provider_slice_decls = (uint32_t)p_emitted;
        snprintf(out_upper_path, out_upper_sz, "%s", upper_path);
    } else {
        /* No opaque sealing reduced the slice */
        emit_slice_from_masks(db, upper_path, &target_di, 1, zero_stop, NULL, NULL, true);
        op_out->decls_after = slice_cnt;
        op_out->provider_slice_decls = 0;
        snprintf(out_upper_path, out_upper_sz, "%s", upper_path);
    }

    free(active_stop); free(active_dis); free(upper_vis);
    free(bctx.trial_stop); free(bctx.confirmed_stop);
    free(cand_dis); free(cands); free(dom_size); free(idom);
    free(dfs_ei); free(dfs_u); free(dfs_vis); free(rpo_idx); free(rpo);
    free(rev_cur); free(rev_edges); free(rev_offs); free(rev_cnt);
    free(dist); free(q); free(in_slice);
    free(tedges); free(toffs); free(edges); free(offs); free(zero_stop);
    return 0;
}

/* ---------- DAG Chokepoint Cascade Attribution (64-bit word bitsets) ---------- */

typedef struct {
    uint32_t decl_idx;
    char *decl;
    char *kind;
    bool shimmable;
    char *status;
    char *category;
    uint32_t total_cascade_count;
    uint32_t exclusive_unblock_count;
    StrList path_from_target;
} ChokepointRec;

static void free_chokepoint(ChokepointRec *cp) {
    free(cp->decl);
    free(cp->kind);
    free(cp->status);
    free(cp->category);
    sl_free(&cp->path_from_target);
    memset(cp, 0, sizeof(*cp));
}

static void clone_chokepoint(ChokepointRec *dst, const ChokepointRec *src) {
    memset(dst, 0, sizeof(*dst));
    dst->decl_idx = src->decl_idx;
    dst->decl = xstrdup(src->decl);
    dst->kind = xstrdup(src->kind);
    dst->shimmable = src->shimmable;
    dst->status = xstrdup(src->status);
    dst->category = xstrdup(src->category);
    dst->total_cascade_count = src->total_cascade_count;
    dst->exclusive_unblock_count = src->exclusive_unblock_count;
    for (size_t i = 0; i < src->path_from_target.len; i++)
        sl_push_unique(&dst->path_from_target, src->path_from_target.items[i]);
}

static int cmp_chokepoint(const void *a, const void *b) {
    const ChokepointRec *x = (const ChokepointRec *)a, *y = (const ChokepointRec *)b;
    if (y->exclusive_unblock_count != x->exclusive_unblock_count)
        return (y->exclusive_unblock_count > x->exclusive_unblock_count) ? 1 : -1;
    if (y->total_cascade_count != x->total_cascade_count)
        return (y->total_cascade_count > x->total_cascade_count) ? 1 : -1;
    return (x->decl_idx < y->decl_idx) ? -1 : (x->decl_idx > y->decl_idx ? 1 : 0);
}

static void json_write_chokepoint(FILE *f, const ChokepointRec *cp, const char *indent) {
    fprintf(f, "{\n");
    fprintf(f, "%s  \"decl\": ", indent); json_write_str(f, cp->decl); fprintf(f, ",\n");
    fprintf(f, "%s  \"decl_idx\": %u,\n", indent, cp->decl_idx);
    fprintf(f, "%s  \"kind\": ", indent); json_write_str(f, cp->kind); fprintf(f, ",\n");
    fprintf(f, "%s  \"shimmable\": %s,\n", indent, cp->shimmable ? "true" : "false");
    fprintf(f, "%s  \"status\": ", indent); json_write_str(f, cp->status); fprintf(f, ",\n");
    fprintf(f, "%s  \"category\": ", indent); json_write_str(f, cp->category); fprintf(f, ",\n");
    fprintf(f, "%s  \"total_cascade_count\": %u,\n", indent, cp->total_cascade_count);
    fprintf(f, "%s  \"exclusive_unblock_count\": %u", indent, cp->exclusive_unblock_count);
    if (cp->path_from_target.len > 0) {
        fprintf(f, ",\n%s  \"path_from_target\": [", indent);
        for (size_t i = 0; i < cp->path_from_target.len; i++) {
            if (i > 0) fputs(", ", f);
            json_write_str(f, cp->path_from_target.items[i]);
        }
        fputs("]", f);
    }
    fprintf(f, "\n%s}", indent);
}

static size_t compute_dag_cascade_c(ExportDB *db, const uint32_t *offs, const uint32_t *edges,
                                    const SweepResult *sw, const char *target_name,
                                    ChokepointRec **out_ranked) {
    uint32_t n = db->n_decls;
    uint8_t *is_root = (uint8_t *)xcalloc(n + 1, 1);
    uint8_t *is_dep_blk = (uint8_t *)xcalloc(n + 1, 1);
    uint8_t *root_st = (uint8_t *)xcalloc(n + 1, 1);
    const char **root_cat = (const char **)xcalloc(n + 1, sizeof(char *));

    for (size_t i = 0; i < sw->n_rows; i++) {
        const VerdictRow *vr = &sw->rows[i];
        uint32_t d1 = find_decl_by_str(db, vr->decl);
        if (!d1) continue;
        uint32_t di = d1 - 1;
        if (vr->status == V_REJECTED || (vr->status == V_UNKNOWN && strcmp(vr->category, "DEPENDENCY") != 0)) {
            if (!is_root[di] || vr->status == V_REJECTED) {
                is_root[di] = 1;
                root_st[di] = vr->status;
                root_cat[di] = vr->category;
            }
        } else if (vr->status == V_UNKNOWN && strcmp(vr->category, "DEPENDENCY") == 0) {
            is_dep_blk[di] = 1;
        }
    }

    uint32_t *root_dis = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    uint32_t *root_slot = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    size_t n_roots = 0;
    for (uint32_t di = 0; di < n; di++) {
        if (is_root[di]) {
            root_slot[di] = (uint32_t)n_roots;
            root_dis[n_roots++] = di;
        } else {
            root_slot[di] = UINT32_MAX;
        }
    }
    if (n_roots == 0) {
        free(root_slot); free(root_dis); free(root_cat); free(root_st); free(is_dep_blk); free(is_root);
        *out_ranked = NULL;
        return 0;
    }

    size_t words = (n_roots + 63) / 64;
    uint64_t *anc = (uint64_t *)xcalloc((size_t)n * words, sizeof(uint64_t));

    /* Iterative post-order DFS over arbitrary DAG order to propagate ancestor root bitsets */
    uint8_t *state = (uint8_t *)xcalloc(n + 1, 1); /* 0=unvisited, 1=active, 2=done */
    uint32_t *stk_u = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    uint32_t *stk_e = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    for (uint32_t start = 0; start < n; start++) {
        if (state[start] != 0) continue;
        size_t sp = 0;
        state[start] = 1;
        stk_u[sp] = start; stk_e[sp] = offs[start]; sp++;
        while (sp > 0) {
            uint32_t u = stk_u[sp - 1];
            uint32_t ei = stk_e[sp - 1];
            if (ei < offs[u + 1]) {
                stk_e[sp - 1]++;
                uint32_t v = edges[ei];
                if (v < n && state[v] == 0) {
                    state[v] = 1;
                    stk_u[sp] = v; stk_e[sp] = offs[v]; sp++;
                }
            } else {
                uint64_t *au = anc + (size_t)u * words;
                if (is_root[u]) {
                    uint32_t sl = root_slot[u];
                    au[sl >> 6] |= (1ULL << (sl & 63));
                }
                for (uint32_t e = offs[u]; e < offs[u + 1]; e++) {
                    uint32_t v = edges[e];
                    if (v < n) {
                        const uint64_t *av = anc + (size_t)v * words;
                        for (size_t w = 0; w < words; w++) au[w] |= av[w];
                    }
                }
                state[u] = 2;
                sp--;
            }
        }
    }
    free(stk_e); free(stk_u); free(state);

    uint32_t *tot_casc = (uint32_t *)xcalloc(n_roots, sizeof(uint32_t));
    uint32_t *excl_unb = (uint32_t *)xcalloc(n_roots, sizeof(uint32_t));
    for (uint32_t u = 0; u < n; u++) {
        if (is_root[u] || !is_dep_blk[u]) continue;
        const uint64_t *au = anc + (size_t)u * words;
        uint32_t pop = 0;
        uint32_t last_bit = 0;
        for (size_t w = 0; w < words; w++) {
            uint64_t bits = au[w];
            while (bits) {
                unsigned tz = (unsigned)__builtin_ctzll(bits);
                uint32_t r = (uint32_t)(w * 64 + tz);
                if (r < n_roots) {
                    tot_casc[r]++;
                    last_bit = r;
                    pop++;
                }
                bits &= (bits - 1);
            }
        }
        if (pop == 1) excl_unb[last_bit]++;
    }
    free(anc);

    /* Shortest BFS path from target_name (if present) to every reachable declaration */
    uint32_t *bfs_parent = NULL;
    uint8_t *bfs_vis = NULL;
    uint32_t t_di = UINT32_MAX;
    if (target_name && *target_name) {
        uint32_t td1 = find_decl_by_str(db, target_name);
        if (td1) {
            t_di = td1 - 1;
            bfs_parent = (uint32_t *)xmalloc(n * sizeof(uint32_t));
            bfs_vis = (uint8_t *)xcalloc(n, 1);
            uint32_t *bq = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
            size_t qh = 0, qt = 0;
            bfs_vis[t_di] = 1;
            bfs_parent[t_di] = UINT32_MAX;
            bq[qt++] = t_di;
            while (qh < qt) {
                uint32_t u = bq[qh++];
                for (uint32_t e = offs[u]; e < offs[u + 1]; e++) {
                    uint32_t v = edges[e];
                    if (v < n && !bfs_vis[v]) {
                        bfs_vis[v] = 1;
                        bfs_parent[v] = u;
                        bq[qt++] = v;
                    }
                }
            }
            free(bq);
        }
    }

    ChokepointRec *ranked = (ChokepointRec *)xcalloc(n_roots, sizeof(ChokepointRec));
    uint32_t *path_buf = (uint32_t *)xmalloc((n + 1) * sizeof(uint32_t));
    for (size_t r = 0; r < n_roots; r++) {
        uint32_t di = root_dis[r];
        uint8_t dk = db->decls[di].kind;
        ChokepointRec *cp = &ranked[r];
        cp->decl_idx = di;
        cp->decl = xstrdup(resolve_name(db, db->decls[di].primary_nid));
        cp->kind = xstrdup(decl_kind_str(dk));
        cp->shimmable = (dk == DK_THM || dk == DK_DEF || dk == DK_OPAQUE);
        cp->status = xstrdup(root_st[di] == V_REJECTED ? "REJECTED" : "UNKNOWN");
        cp->category = xstrdup(root_cat[di] ? root_cat[di] : "OTHER");
        cp->total_cascade_count = tot_casc[r];
        cp->exclusive_unblock_count = excl_unb[r];
        if (bfs_vis && bfs_vis[di]) {
            size_t plen = 0;
            for (uint32_t cur = di; cur != UINT32_MAX; cur = bfs_parent[cur]) {
                path_buf[plen++] = cur;
                if (cur == t_di) break;
            }
            for (size_t pi = plen; pi-- > 0;)
                sl_push_unique(&cp->path_from_target, resolve_name(db, db->decls[path_buf[pi]].primary_nid));
        }
    }
    free(path_buf);
    free(bfs_vis); free(bfs_parent);
    free(excl_unb); free(tot_casc);
    free(root_slot); free(root_dis); free(root_cat); free(root_st); free(is_dep_blk); free(is_root);

    qsort(ranked, n_roots, sizeof(ChokepointRec), cmp_chokepoint);
    *out_ranked = ranked;
    return n_roots;
}

typedef struct {
    char *decl;
    char *kind;
    int round;
    char *reason;
    StrList violated_rules;
    uint32_t exclusive_unblock_count;
    uint32_t total_cascade_count;
    bool has_cascade_stats;
    StrList path_from_target;
    char *type_sha256;
    char *statement_sha256;
    char *canonical_signature;
} ShimEntry;

static void free_shim_entry(ShimEntry *s) {
    free(s->decl);
    free(s->kind);
    free(s->reason);
    sl_free(&s->violated_rules);
    sl_free(&s->path_from_target);
    free(s->type_sha256);
    free(s->statement_sha256);
    free(s->canonical_signature);
}

typedef struct {
    int round;
    uint32_t slice_decls;
    uint32_t accepted;
    uint32_t direct_rejected;
    uint32_t unknown_dependency;
    uint32_t unknown_resource;
    uint32_t root_failure_count;
    ChokepointRec *top_chokepoints;
    size_t n_top;
} RoundLogEntry;

typedef struct {
    char *decl;
    char *kind;
    char *status;
    char *category;
    StrList rules_or_axioms;
    bool is_axiom_blocker;
    bool is_type_level;
    uint32_t exclusive_unblock_count;
    uint32_t total_cascade_count;
} BlockerEntry;

static void free_blocker_entry(BlockerEntry *b) {
    free(b->decl);
    free(b->kind);
    free(b->status);
    free(b->category);
    sl_free(&b->rules_or_axioms);
    memset(b, 0, sizeof(*b));
}

static void json_write_blocker(FILE *f, const BlockerEntry *b, const char *indent) {
    fprintf(f, "{\n");
    fprintf(f, "%s  \"decl\": ", indent); json_write_str(f, b->decl); fprintf(f, ",\n");
    fprintf(f, "%s  \"kind\": ", indent); json_write_str(f, b->kind);
    if (b->is_axiom_blocker) {
        fprintf(f, ",\n%s  \"%s\": [", indent,
                b->is_type_level ? "forbidden_axioms_in_type" : "forbidden_axioms_in_body");
        for (size_t i = 0; i < b->rules_or_axioms.len; i++) {
            if (i > 0) fputs(", ", f);
            json_write_str(f, b->rules_or_axioms.items[i]);
        }
        fputs("]", f);
    } else {
        fprintf(f, ",\n%s  \"status\": ", indent); json_write_str(f, b->status);
        fprintf(f, ",\n%s  \"category\": ", indent); json_write_str(f, b->category);
        if (b->rules_or_axioms.len > 0) {
            fprintf(f, ",\n%s  \"violated_rules\": [", indent);
            for (size_t i = 0; i < b->rules_or_axioms.len; i++) {
                if (i > 0) fputs(", ", f);
                json_write_str(f, b->rules_or_axioms.items[i]);
            }
            fputs("]", f);
        } else {
            fprintf(f, ",\n%s  \"exclusive_unblock_count\": %u", indent, b->exclusive_unblock_count);
            fprintf(f, ",\n%s  \"total_cascade_count\": %u", indent, b->total_cascade_count);
        }
    }
    fprintf(f, "\n%s}", indent);
}

static void write_markdown_plan_c(const char *md_path,
                                  const char *disp_src, const char *target_name,
                                  const ProfileSpec *prof, const char *status,
                                  uint32_t initial_decls, uint32_t final_decls,
                                  const ShimEntry *shims, size_t n_shims,
                                  uint32_t thm_shims, uint32_t def_shims,
                                  bool target_ok, bool base_ok,
                                  const OpaquePruneInfo *op_info,
                                  const ChokepointRec *init_cps, size_t n_init_cps,
                                  const BlockerEntry *tgt_blk, bool has_tgt_blk,
                                  const BlockerEntry *struct_blks, size_t n_struct_blks) {
    ensure_parent_dir(md_path);
    FILE *f = fopen(md_path, "w");
    if (!f) { perror(md_path); return; }
    fprintf(f, "# Certified Portability Surgery Plan (`%s`)\n\n", prof->name);
    fprintf(f, "- **Source Export:** `%s`\n", disp_src);
    fprintf(f, "- **Target Declaration:** `%s`\n", (target_name && *target_name) ? target_name : "(entire export)");
    fprintf(f, "- **Target Profile:** `%s` — %s\n", prof->name, prof->description);
    fprintf(f, "- **Verdict:** **`%s`**\n", status);
    fprintf(f, "- **Declarations:** `%u` initial $\\rightarrow$ `%u` in ported slice\n", initial_decls, final_decls);
    fprintf(f, "- **Total Required Interface Shims:** **`%zu`** (`%u` theorem shims, `%u` definition shims)\n",
            n_shims, thm_shims, def_shims);
    fprintf(f, "- **Target-Profile Kernel Certified:** `%s`\n", target_ok ? "YES" : "NO");
    fprintf(f, "- **Canonical Lean 4 Kernel Certified:** `%s`\n\n", base_ok ? "YES" : "NO");

    if (op_info && op_info->active) {
        fprintf(f, "## Step 0: Conservative Opaque-Interface Pruning (`OP-1`)\n\n");
        fprintf(f, "- Sealed **`%zu`** non-unfolded definitions (`%u -> %u` declarations; provider slice `%u` declarations certified).\n\n",
                op_info->n_sealed_defs, op_info->decls_before, op_info->decls_after, op_info->provider_slice_decls);
    }

    if (n_init_cps > 0) {
        fprintf(f, "## Initial Round-1 Root Chokepoints (Ranked by Cascade Impact)\n\n");
        fprintf(f, "| Rank | Root Declaration | Kind | Exclusive Unblocks | Total Cascade | Shortest Path from Target |\n");
        fprintf(f, "|---:|---|---|---:|---:|---|\n");
        size_t lim = n_init_cps < 20 ? n_init_cps : 20;
        for (size_t i = 0; i < lim; i++) {
            const ChokepointRec *cp = &init_cps[i];
            fprintf(f, "| %zu | `%s` | `%s` | **%u** | %u | `",
                    i + 1, cp->decl, cp->kind, cp->exclusive_unblock_count, cp->total_cascade_count);
            if (cp->path_from_target.len == 0) {
                fputc('-', f);
            } else {
                size_t pl = cp->path_from_target.len < 5 ? cp->path_from_target.len : 5;
                for (size_t j = 0; j < pl; j++) {
                    if (j > 0) fputs(" -> ", f);
                    fputs(cp->path_from_target.items[j], f);
                }
                if (cp->path_from_target.len > 5) fputs(" -> ...", f);
            }
            fprintf(f, "` |\n");
        }
        fputc('\n', f);
    }

    if (n_shims > 0) {
        fprintf(f, "## Minimal What-If Shim Interface (Cryptographically Pinned)\n\n");
        fprintf(f, "| # | Round | Shim Declaration | Original Kind | Violated Rule(s) / Axiom(s) | `TYPE_SHA256` |\n");
        fprintf(f, "|---:|---:|---|---|---|---|\n");
        for (size_t i = 0; i < n_shims; i++) {
            const ShimEntry *s = &shims[i];
            fprintf(f, "| %zu | %d | `%s` | `%s` | ", i + 1, s->round, s->decl, s->kind);
            if (s->violated_rules.len > 0) {
                for (size_t j = 0; j < s->violated_rules.len; j++) {
                    if (j > 0) fputs(", ", f);
                    fprintf(f, "`%s`", s->violated_rules.items[j]);
                }
            } else {
                fprintf(f, "`%s`", s->reason ? s->reason : "-");
            }
            char sha16[20];
            if (s->type_sha256 && strlen(s->type_sha256) >= 16) {
                memcpy(sha16, s->type_sha256, 16);
                sha16[16] = '\0';
            } else {
                snprintf(sha16, sizeof(sha16), "%s", s->type_sha256 ? s->type_sha256 : "-");
            }
            fprintf(f, " | `%s...` |\n", sha16);
        }
        fputc('\n', f);
    }

    if (has_tgt_blk && tgt_blk) {
        fprintf(f, "## Target Proof Body Rewrite Required\n\n");
        fprintf(f, "- All upstream dependencies of `%s` are ported, but `%s`'s **own body** directly failed `%s`. Rewrite `%s`'s proof term against the certified ported interface.\n\n",
                target_name ? target_name : tgt_blk->decl,
                tgt_blk->decl, prof->name, tgt_blk->decl);
    }

    if (n_struct_blks > 0) {
        fprintf(f, "## Non-Shimmable Structural Blockers (`inductive` / `quot` / type-level axioms)\n\n");
        for (size_t i = 0; i < n_struct_blks; i++) {
            fprintf(f, "- `%s` (`%s`)\n", struct_blks[i].decl, struct_blks[i].kind);
        }
        fputc('\n', f);
    }
    fclose(f);
}

static uint64_t emit_work_slice_c(ExportDB *work_db, const char *out_path,
                                  const char *target_name,
                                  const uint8_t *shim_mask,
                                  const uint8_t *drop_mask) {
    if (target_name && *target_name) {
        uint32_t d1 = find_decl_by_str(work_db, target_name);
        if (!d1) { fprintf(stderr, "error: target %s missing from work_db\n", target_name); exit(1); }
        uint32_t root = d1 - 1;
        return emit_slice_from_masks(work_db, out_path, &root, 1, shim_mask, NULL, NULL, true);
    } else {
        uint32_t *roots = (uint32_t *)xmalloc((work_db->n_decls + 1) * sizeof(uint32_t));
        size_t nr = 0;
        for (uint32_t di = 0; di < work_db->n_decls; di++) {
            if (!(drop_mask && drop_mask[di])) roots[nr++] = di;
        }
        uint64_t cnt = emit_slice_from_masks(work_db, out_path, roots, nr, shim_mask, NULL, drop_mask, true);
        free(roots);
        return cnt;
    }
}

static int cmd_port_plan(int argc, char **argv) {
    const char *src_path = NULL;
    const char *target_name = NULL;
    const char *profile_name = "hott";
    bool opaque_prune = false;
    int max_opaque_cands = 64;
    const char *opaque_prefix = NULL;
    const char *allow_axioms_csv = NULL;
    bool allow_target_shim = false;
    int max_rounds = 16;
    int batch_size = 0;
    int max_shims = 256;
    const char *ported_out = NULL;
    const char *markdown_out = NULL;
    const char *json_out = NULL;
    const char *bin_dir_opt = NULL;
    int jobs = 16;

    for (int i = 2; i < argc; i++) {
        const char *a = argv[i];
        if (strcmp(a, "--target") == 0 && i + 1 < argc) target_name = argv[++i];
        else if (strcmp(a, "--profile") == 0 && i + 1 < argc) profile_name = argv[++i];
        else if (strcmp(a, "--opaque-prune") == 0) opaque_prune = true;
        else if (strcmp(a, "--max-opaque-candidates") == 0 && i + 1 < argc) max_opaque_cands = atoi(argv[++i]);
        else if (strcmp(a, "--opaque-prefix") == 0 && i + 1 < argc) opaque_prefix = argv[++i];
        else if (strcmp(a, "--allow-axioms") == 0 && i + 1 < argc) allow_axioms_csv = argv[++i];
        else if (strcmp(a, "--allow-target-shim") == 0) allow_target_shim = true;
        else if (strcmp(a, "--max-rounds") == 0 && i + 1 < argc) max_rounds = atoi(argv[++i]);
        else if (strcmp(a, "--batch-size") == 0 && i + 1 < argc) batch_size = atoi(argv[++i]);
        else if (strcmp(a, "--max-shims") == 0 && i + 1 < argc) max_shims = atoi(argv[++i]);
        else if (strcmp(a, "--ported-out") == 0 && i + 1 < argc) ported_out = argv[++i];
        else if (strcmp(a, "--markdown-out") == 0 && i + 1 < argc) markdown_out = argv[++i];
        else if ((strcmp(a, "-o") == 0 || strcmp(a, "--out") == 0) && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(a, "--jobs") == 0 && i + 1 < argc) jobs = atoi(argv[++i]);
        else if (strcmp(a, "--bin-dir") == 0 && i + 1 < argc) bin_dir_opt = argv[++i];
        else if (strcmp(a, "-h") == 0 || strcmp(a, "--help") == 0) {
            printf("usage: ndjson-fast port-plan FILE.ndjson [--target THM] [--profile hott|rocq|constructive|pure-mltt|no-*]\n"
                   "         [--opaque-prune] [--max-opaque-candidates N] [--opaque-prefix P] [--allow-axioms A,B]\n"
                   "         [--allow-target-shim] [--max-rounds N] [--batch-size B] [--max-shims M]\n"
                   "         [--ported-out PORTED.ndjson] [--markdown-out PLAN.md] [-o REPORT.json] [--jobs N]\n");
            return 0;
        } else if (a[0] == '-') {
            fprintf(stderr, "error: unknown flag: %s\n", a);
            return 4;
        } else if (!src_path) {
            src_path = a;
        } else {
            fprintf(stderr, "error: unexpected positional argument: %s\n", a);
            return 4;
        }
    }

    if (!src_path) {
        fprintf(stderr, "error: missing input NDJSON file\n");
        return 4;
    }
    struct stat src_st;
    if (stat(src_path, &src_st) != 0 || !S_ISREG(src_st.st_mode)) {
        fprintf(stderr, "error: file not found: %s\n", src_path);
        return 4;
    }
    if (opaque_prune && (!target_name || !*target_name)) {
        fprintf(stderr, "error: --opaque-prune requires --target THM\n");
        return 4;
    }

    const ProfileSpec *prof = NULL;
    for (int i = 0; PROFILES[i].name; i++) {
        if (strcmp(PROFILES[i].name, profile_name) == 0) { prof = &PROFILES[i]; break; }
    }
    if (!prof) {
        fprintf(stderr, "error: unknown --profile '%s'\n", profile_name);
        return 4;
    }

    double t_start = now_sec();
    L4LPaths lp;
    init_l4l_paths(&lp, argv[0], bin_dir_opt);

    char base_bin[PATH_MAX], target_bin[PATH_MAX];
    ensure_kc_native_c(&lp, base_bin, sizeof(base_bin));
    if (prof->variant)
        ensure_variant_bin_c(&lp, prof->variant, target_bin, sizeof(target_bin));
    else
        snprintf(target_bin, sizeof(target_bin), "%s", base_bin);

    char rule_bins[12][PATH_MAX];
    if (prof->n_rules > 1) {
        for (int r = 0; r < prof->n_rules; r++)
            ensure_variant_bin_c(&lp, prof->rules[r], rule_bins[r], sizeof(rule_bins[r]));
    }

    StrList allowed_axioms = {0}, forbidden_axioms = {0};
    if (allow_axioms_csv && *allow_axioms_csv) {
        char *cp = xstrdup(allow_axioms_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            while (*tok == ' ' || *tok == '\t') tok++;
            size_t tl = strlen(tok);
            while (tl > 0 && (tok[tl - 1] == ' ' || tok[tl - 1] == '\t')) tok[--tl] = '\0';
            if (*tok) sl_push_unique(&allowed_axioms, tok);
        }
        free(cp);
    }
    for (int i = 0; i < prof->n_forbidden; i++) {
        if (!sl_contains(&allowed_axioms, prof->forbidden[i]))
            sl_push_unique(&forbidden_axioms, prof->forbidden[i]);
    }

    printf("[port-plan] Source=%s target=%s profile=%s\n",
           src_path, (target_name && *target_name) ? target_name : "*", prof->name);
    fflush(stdout);

    const char *tmp_base = getenv("TMPDIR");
    if (!tmp_base || !*tmp_base) tmp_base = "/tmp";
    char td_dir[PATH_MAX];
    snprintf(td_dir, sizeof(td_dir), "%s/l4l-port-plan-XXXXXX", tmp_base);
    if (!mkdtemp(td_dir)) { perror("mkdtemp"); return 1; }

    StrList tmp_files = {0};
    char work_nd[PATH_MAX];
    path_join_c(work_nd, sizeof(work_nd), td_dir, "00-base.ndjson");
    sl_push_unique(&tmp_files, work_nd);

    if (target_name && *target_name) {
        ExportDB raw_db;
        load_export_ex(&raw_db, src_path, true, true);
        uint32_t td1 = find_decl_by_str(&raw_db, target_name);
        if (!td1) {
            fprintf(stderr, "error: target declaration '%s' not found in %s\n", target_name, src_path);
            free_export(&raw_db);
            (void)rmdir(td_dir);
            sl_free(&tmp_files); sl_free(&allowed_axioms); sl_free(&forbidden_axioms);
            return 1;
        }
        uint32_t root = td1 - 1;
        emit_slice_from_masks(&raw_db, work_nd, &root, 1, NULL, NULL, NULL, true);
        free_export(&raw_db);
    } else {
        if (!copy_file_bytes(src_path, work_nd)) {
            fprintf(stderr, "error: failed to stage %s\n", src_path);
            (void)rmdir(td_dir);
            sl_free(&tmp_files); sl_free(&allowed_axioms); sl_free(&forbidden_axioms);
            return 1;
        }
    }

    /* Certify baseline slice on canonical Lean 4 kernel first */
    SweepResult base_check;
    run_tsv_sweep_c(base_bin, work_nd, jobs, 0, true, false, &base_check);
    if (base_check.exit_code != 0) {
        fprintf(stderr, "error: input export is not accepted by baseline Lean 4 kernel (exit %d)\n",
                base_check.exit_code);
        free_sweep_result(&base_check);
        for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
        (void)rmdir(td_dir);
        sl_free(&tmp_files); sl_free(&allowed_axioms); sl_free(&forbidden_axioms);
        return 1;
    }
    uint32_t initial_decls = base_check.total;
    if (prof->n_forbidden > 0) {
        for (size_t i = 0; i < base_check.non_standard_axioms_used.len; i++) {
            const char *ca = base_check.non_standard_axioms_used.items[i];
            if (!sl_contains(&allowed_axioms, ca))
                sl_push_unique(&forbidden_axioms, ca);
        }
    }
    free_sweep_result(&base_check);
    sl_sort(&allowed_axioms);
    sl_sort(&forbidden_axioms);

    ExportDB work_db;
    load_export_ex(&work_db, work_nd, true, true);

    /* Step 0: Optional certified opaque-interface pre-pruning */
    OpaquePruneInfo opaque_info = {0};
    if (opaque_prune) {
        char upper_nd[PATH_MAX];
        int rc_op = run_opaque_pre_prune_c(&work_db, target_name, opaque_prefix, max_opaque_cands,
                                           base_bin, jobs, td_dir, upper_nd, sizeof(upper_nd), &opaque_info);
        if (rc_op != 0) {
            free_export(&work_db);
            free_opaque_prune_info(&opaque_info);
            for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
            (void)rmdir(td_dir);
            sl_free(&tmp_files); sl_free(&allowed_axioms); sl_free(&forbidden_axioms);
            return rc_op;
        }
        sl_push_unique(&tmp_files, upper_nd);
        snprintf(work_nd, sizeof(work_nd), "%s", upper_nd);
        free_export(&work_db);
        load_export_ex(&work_db, work_nd, true, true);
        printf("  [step 0] opaque-prune: %u -> %u decls (%zu defs sealed opaque).\n",
               opaque_info.decls_before, opaque_info.decls_after, opaque_info.n_sealed_defs);
        fflush(stdout);
    }

    struct stat w_st;
    bool is_large = (stat(work_nd, &w_st) == 0 && w_st.st_size > 50000000LL);
    int vfuel = (prof->needs_fuel_cap || is_large) ? 2000000 : 0;

    uint32_t wn = work_db.n_decls;
    uint8_t *shim_mask = (uint8_t *)xcalloc(wn + 1, 1);
    uint8_t *drop_mask = (uint8_t *)xcalloc(wn + 1, 1);

    ShimEntry *shims_ordered = NULL;
    size_t n_shims = 0, cap_shims = 0;

    BlockerEntry target_body_blk = {0};
    bool has_target_body_blk = false;
    BlockerEntry *struct_blks = NULL;
    size_t n_struct_blks = 0, cap_struct_blks = 0;

    /* Step 1: Forbidden-axiom boundary surgery (Round 0) */
    uint8_t *all_one_w = (uint8_t *)xmalloc(wn + 1);
    memset(all_one_w, 1, wn + 1);
    uint8_t *zero_w = (uint8_t *)xcalloc(wn + 1, 1);
    uint32_t *w_offs = NULL, *w_edges = NULL, *w_toffs = NULL, *w_tedges = NULL;
    extract_decl_adj(&work_db, all_one_w, zero_w, &w_offs, &w_edges, &w_toffs, &w_tedges);
    free(all_one_w); free(zero_w);

    uint8_t *is_forb_decl = (uint8_t *)xcalloc(wn + 1, 1);
    uint8_t *type_locked_forb = (uint8_t *)xcalloc(wn + 1, 1);
    size_t n_present_forb = 0;
    for (uint32_t di = 0; di < wn; di++) {
        if (work_db.decls[di].kind == DK_AXIOM) {
            const char *nm = resolve_name(&work_db, work_db.decls[di].primary_nid);
            if (sl_contains(&forbidden_axioms, nm)) {
                is_forb_decl[di] = 1;
                n_present_forb++;
            }
        }
    }

    size_t n_round0_shims = 0;
    if (n_present_forb > 0) {
        uint8_t *in_type_dep = (uint8_t *)xcalloc(wn + 1, 1);
        for (uint32_t di = 0; di < wn; di++) {
            if (is_forb_decl[di]) continue;
            StrList hit_type = {0}, hit_body = {0};
            for (uint32_t e = w_toffs[di]; e < w_toffs[di + 1]; e++) {
                uint32_t v = w_tedges[e];
                in_type_dep[v] = 1;
                if (is_forb_decl[v]) {
                    type_locked_forb[v] = 1;
                    sl_push_unique(&hit_type, resolve_name(&work_db, work_db.decls[v].primary_nid));
                }
            }
            for (uint32_t e = w_offs[di]; e < w_offs[di + 1]; e++) {
                uint32_t v = w_edges[e];
                if (is_forb_decl[v] && !in_type_dep[v]) {
                    sl_push_unique(&hit_body, resolve_name(&work_db, work_db.decls[v].primary_nid));
                }
            }
            for (uint32_t e = w_toffs[di]; e < w_toffs[di + 1]; e++) in_type_dep[w_tedges[e]] = 0;

            sl_sort(&hit_type);
            sl_sort(&hit_body);
            const char *pnm = resolve_name(&work_db, work_db.decls[di].primary_nid);
            uint8_t dk = work_db.decls[di].kind;

            if (hit_type.len > 0) {
                if (n_struct_blks == cap_struct_blks) {
                    cap_struct_blks = cap_struct_blks ? cap_struct_blks * 2 : 8;
                    struct_blks = (BlockerEntry *)xrealloc(struct_blks, cap_struct_blks * sizeof(BlockerEntry));
                }
                BlockerEntry *be = &struct_blks[n_struct_blks++];
                memset(be, 0, sizeof(*be));
                be->decl = xstrdup(pnm);
                be->kind = xstrdup(decl_kind_str(dk));
                be->is_axiom_blocker = true;
                be->is_type_level = true;
                be->rules_or_axioms = hit_type;
                memset(&hit_type, 0, sizeof(hit_type));
            }
            if (hit_body.len > 0) {
                if (target_name && strcmp(pnm, target_name) == 0 && !allow_target_shim) {
                    if (!has_target_body_blk) {
                        has_target_body_blk = true;
                        target_body_blk.decl = xstrdup(pnm);
                        target_body_blk.kind = xstrdup(decl_kind_str(dk));
                        target_body_blk.is_axiom_blocker = true;
                        target_body_blk.is_type_level = false;
                        target_body_blk.rules_or_axioms = hit_body;
                        memset(&hit_body, 0, sizeof(hit_body));
                    }
                } else if (dk == DK_THM || dk == DK_DEF || dk == DK_OPAQUE) {
                    if ((int)n_shims < max_shims) {
                        shim_mask[di] = 1;
                        if (n_shims == cap_shims) {
                            cap_shims = cap_shims ? cap_shims * 2 : 16;
                            shims_ordered = (ShimEntry *)xrealloc(shims_ordered, cap_shims * sizeof(ShimEntry));
                        }
                        ShimEntry *se = &shims_ordered[n_shims++];
                        memset(se, 0, sizeof(*se));
                        se->decl = xstrdup(pnm);
                        se->kind = xstrdup(decl_kind_str(dk));
                        se->round = 0;
                        se->reason = xstrdup("FORBIDDEN_AXIOM_BOUNDARY");
                        se->violated_rules = hit_body;
                        memset(&hit_body, 0, sizeof(hit_body));
                        n_round0_shims++;
                    }
                } else {
                    if (n_struct_blks == cap_struct_blks) {
                        cap_struct_blks = cap_struct_blks ? cap_struct_blks * 2 : 8;
                        struct_blks = (BlockerEntry *)xrealloc(struct_blks, cap_struct_blks * sizeof(BlockerEntry));
                    }
                    BlockerEntry *be = &struct_blks[n_struct_blks++];
                    memset(be, 0, sizeof(*be));
                    be->decl = xstrdup(pnm);
                    be->kind = xstrdup(decl_kind_str(dk));
                    be->is_axiom_blocker = true;
                    be->is_type_level = true;
                    be->rules_or_axioms = hit_body;
                    memset(&hit_body, 0, sizeof(hit_body));
                }
            }
            sl_free(&hit_type);
            sl_free(&hit_body);
        }
        free(in_type_dep);
    }
    free(w_tedges); free(w_toffs); free(w_edges); free(w_offs);

    bool any_droppable = false;
    if (!target_name || !*target_name) {
        for (uint32_t di = 0; di < wn; di++) {
            if (is_forb_decl[di] && !type_locked_forb[di]) {
                drop_mask[di] = 1;
                any_droppable = true;
            }
        }
    }

    char cur_nd[PATH_MAX];
    snprintf(cur_nd, sizeof(cur_nd), "%s", work_nd);
    if (n_round0_shims > 0 || any_droppable) {
        char r0_nd[PATH_MAX];
        path_join_c(r0_nd, sizeof(r0_nd), td_dir, "round-00.ndjson");
        sl_push_unique(&tmp_files, r0_nd);
        uint64_t n_r0 = emit_work_slice_c(&work_db, r0_nd, target_name, shim_mask, drop_mask);
        snprintf(cur_nd, sizeof(cur_nd), "%s", r0_nd);
        if (n_round0_shims > 0) {
            printf("  [round 0] shimmed %zu forbidden-axiom entry-point lemma(s) -> %" PRIu64 " decls.\n",
                   n_round0_shims, n_r0);
            fflush(stdout);
        }
    }

    /* Pre-compute single-rule failure bitmask per declaration in work_db when prof->n_rules > 1 */
    uint16_t *rule_fail_bits = (uint16_t *)xcalloc(wn + 1, sizeof(uint16_t));
    if (prof->n_rules > 1) {
        for (int r = 0; r < prof->n_rules; r++) {
            int rf = (strcmp(prof->rules[r], "no-natop") == 0 || is_large) ? 2000000 : 0;
            SweepResult rsw;
            run_tsv_sweep_c(rule_bins[r], work_nd, jobs, rf, false, true, &rsw);
            for (size_t i = 0; i < rsw.n_rows; i++) {
                const VerdictRow *vr = &rsw.rows[i];
                if (vr->status == V_REJECTED || (vr->status == V_UNKNOWN && strcmp(vr->category, "DEPENDENCY") != 0)) {
                    uint32_t d1 = find_decl_by_str(&work_db, vr->decl);
                    if (d1) rule_fail_bits[d1 - 1] |= (uint16_t)(1u << r);
                }
            }
            free_sweep_result(&rsw);
        }
    }

    /* Step 2: Iterative What-If Conversion Peeling Loop */
    ChokepointRec *initial_cps = NULL;
    size_t n_initial_cps = 0;
    RoundLogEntry *rounds_log = (RoundLogEntry *)xcalloc((size_t)(max_rounds > 0 ? max_rounds : 1) + 1, sizeof(RoundLogEntry));
    size_t n_rounds_log = 0;

    for (int rnd = 1; rnd <= max_rounds; rnd++) {
        ExportDB cur_db;
        load_export_ex(&cur_db, cur_nd, false, true);
        uint32_t cn = cur_db.n_decls;
        uint8_t *c_one = (uint8_t *)xmalloc(cn + 1);
        memset(c_one, 1, cn + 1);
        uint8_t *c_zero = (uint8_t *)xcalloc(cn + 1, 1);
        uint32_t *c_offs = NULL, *c_edges = NULL;
        extract_decl_adj(&cur_db, c_one, c_zero, &c_offs, &c_edges, NULL, NULL);
        free(c_one); free(c_zero);

        SweepResult sw;
        run_tsv_sweep_c(target_bin, cur_nd, jobs, vfuel, false, true, &sw);

        ChokepointRec *ranked = NULL;
        size_t n_ranked = compute_dag_cascade_c(&cur_db, c_offs, c_edges, &sw, target_name, &ranked);
        free(c_edges); free(c_offs);

        if (rnd == 1 && n_ranked > 0) {
            n_initial_cps = n_ranked < 32 ? n_ranked : 32;
            initial_cps = (ChokepointRec *)xcalloc(n_initial_cps, sizeof(ChokepointRec));
            for (size_t i = 0; i < n_initial_cps; i++) clone_chokepoint(&initial_cps[i], &ranked[i]);
        }

        RoundLogEntry *rle = &rounds_log[n_rounds_log++];
        rle->round = rnd;
        rle->slice_decls = sw.total;
        rle->accepted = sw.accepted;
        rle->direct_rejected = sw.direct_rejected;
        rle->unknown_dependency = sw.unknown_dependency;
        rle->unknown_resource = sw.unknown_resource;
        rle->root_failure_count = (uint32_t)n_ranked;
        rle->n_top = n_ranked < 10 ? n_ranked : 10;
        if (rle->n_top > 0) {
            rle->top_chokepoints = (ChokepointRec *)xcalloc(rle->n_top, sizeof(ChokepointRec));
            for (size_t i = 0; i < rle->n_top; i++) clone_chokepoint(&rle->top_chokepoints[i], &ranked[i]);
        }

        if (n_ranked == 0) {
            printf("  [round %d] 0 root failures remaining (%u/%u ACCEPTED)!\n", rnd, sw.accepted, sw.total);
            fflush(stdout);
            free_sweep_result(&sw);
            free_export(&cur_db);
            break;
        }

        size_t new_round_cnt = 0;
        bool need_cur_rule_probe = false;
        uint16_t *cur_rule_bits = NULL;

        for (size_t i = 0; i < n_ranked; i++) {
            const ChokepointRec *cp = &ranked[i];
            uint32_t wd1 = find_decl_by_str(&work_db, cp->decl);
            if (!wd1) continue;
            uint32_t wdi = wd1 - 1;
            if (shim_mask[wdi]) continue;

            if (target_name && strcmp(cp->decl, target_name) == 0 && !allow_target_shim) {
                if (!has_target_body_blk) {
                    has_target_body_blk = true;
                    target_body_blk.decl = xstrdup(cp->decl);
                    target_body_blk.kind = xstrdup(cp->kind);
                    target_body_blk.status = xstrdup(cp->status);
                    target_body_blk.category = xstrdup(cp->category);
                    target_body_blk.is_axiom_blocker = false;
                    if (rule_fail_bits[wdi]) {
                        for (int r = 0; r < prof->n_rules; r++)
                            if (rule_fail_bits[wdi] & (1u << r))
                                sl_push_unique(&target_body_blk.rules_or_axioms, rule_label_c(prof->rules[r]));
                    } else {
                        for (int r = 0; r < prof->n_rules; r++)
                            sl_push_unique(&target_body_blk.rules_or_axioms, rule_label_c(prof->rules[r]));
                    }
                }
                continue;
            }

            if (!cp->shimmable) {
                bool dup = false;
                for (size_t bi = 0; bi < n_struct_blks; bi++)
                    if (strcmp(struct_blks[bi].decl, cp->decl) == 0 && !struct_blks[bi].is_axiom_blocker) dup = true;
                if (!dup) {
                    if (n_struct_blks == cap_struct_blks) {
                        cap_struct_blks = cap_struct_blks ? cap_struct_blks * 2 : 8;
                        struct_blks = (BlockerEntry *)xrealloc(struct_blks, cap_struct_blks * sizeof(BlockerEntry));
                    }
                    BlockerEntry *be = &struct_blks[n_struct_blks++];
                    memset(be, 0, sizeof(*be));
                    be->decl = xstrdup(cp->decl);
                    be->kind = xstrdup(cp->kind);
                    be->status = xstrdup(cp->status);
                    be->category = xstrdup(cp->category);
                    be->is_axiom_blocker = false;
                    be->exclusive_unblock_count = cp->exclusive_unblock_count;
                    be->total_cascade_count = cp->total_cascade_count;
                }
                continue;
            }

            if (batch_size > 0 && (int)new_round_cnt >= batch_size) continue;
            if ((int)(n_shims + new_round_cnt) >= max_shims) break;

            uint16_t rbits = rule_fail_bits[wdi];
            if (!rbits && prof->n_rules == 1) {
                rbits = 1u;
            } else if (!rbits && prof->n_rules > 1) {
                if (!need_cur_rule_probe) {
                    need_cur_rule_probe = true;
                    cur_rule_bits = (uint16_t *)xcalloc(wn + 1, sizeof(uint16_t));
                    for (int r = 0; r < prof->n_rules; r++) {
                        int rf = (strcmp(prof->rules[r], "no-natop") == 0 || is_large) ? 2000000 : 0;
                        SweepResult rsw2;
                        run_tsv_sweep_c(rule_bins[r], cur_nd, jobs, rf, false, true, &rsw2);
                        for (size_t vi = 0; vi < rsw2.n_rows; vi++) {
                            const VerdictRow *vr2 = &rsw2.rows[vi];
                            if (vr2->status == V_REJECTED || (vr2->status == V_UNKNOWN && strcmp(vr2->category, "DEPENDENCY") != 0)) {
                                uint32_t d1_2 = find_decl_by_str(&work_db, vr2->decl);
                                if (d1_2) cur_rule_bits[d1_2 - 1] |= (uint16_t)(1u << r);
                            }
                        }
                        free_sweep_result(&rsw2);
                    }
                }
                rbits = cur_rule_bits[wdi];
                /* Joint multi-rule redundancy (e.g. True.casesOn only fails when
                 * C-PROOF-IRREL, R-IOTA-K, AND C-UNIT are all disabled together): */
                if (!rbits) rbits = (uint16_t)((1u << prof->n_rules) - 1u);
            }

            shim_mask[wdi] = 1;
            if (n_shims == cap_shims) {
                cap_shims = cap_shims ? cap_shims * 2 : 16;
                shims_ordered = (ShimEntry *)xrealloc(shims_ordered, cap_shims * sizeof(ShimEntry));
            }
            ShimEntry *se = &shims_ordered[n_shims++];
            memset(se, 0, sizeof(*se));
            se->decl = xstrdup(cp->decl);
            se->kind = xstrdup(cp->kind);
            se->round = rnd;
            char rsn[128];
            snprintf(rsn, sizeof(rsn), "%s:%s", cp->status, cp->category);
            se->reason = xstrdup(rsn);
            for (int r = 0; r < prof->n_rules; r++) {
                if (rbits & (1u << r))
                    sl_push_unique(&se->violated_rules, rule_label_c(prof->rules[r]));
            }
            se->has_cascade_stats = true;
            se->exclusive_unblock_count = cp->exclusive_unblock_count;
            se->total_cascade_count = cp->total_cascade_count;
            for (size_t pi = 0; pi < cp->path_from_target.len; pi++)
                sl_push_unique(&se->path_from_target, cp->path_from_target.items[pi]);
            new_round_cnt++;
        }
        free(cur_rule_bits);

        printf("  [round %d] %u/%u accepted, %zu root failure(s) -> shimming %zu declaration(s).\n",
               rnd, sw.accepted, sw.total, n_ranked, new_round_cnt);
        fflush(stdout);

        for (size_t i = 0; i < n_ranked; i++) free_chokepoint(&ranked[i]);
        free(ranked);
        free_sweep_result(&sw);
        free_export(&cur_db);

        if (new_round_cnt == 0) break;

        char next_nd[PATH_MAX], rrel[64];
        snprintf(rrel, sizeof(rrel), "round-%02d.ndjson", rnd);
        path_join_c(next_nd, sizeof(next_nd), td_dir, rrel);
        sl_push_unique(&tmp_files, next_nd);
        emit_work_slice_c(&work_db, next_nd, target_name, shim_mask, drop_mask);
        snprintf(cur_nd, sizeof(cur_nd), "%s", next_nd);
    }

    /* Step 3: Cryptographic TYPE_SHA256 pinning (against shimmed axiom signature in cur_nd) & final dual certification */
    for (size_t i = 0; i < n_shims; i++) {
        DeclHashInfo hi;
        query_decl_hash_c(base_bin, cur_nd, shims_ordered[i].decl, &hi);
        if (!hi.type_sha256) {
            free_decl_hash_info(&hi);
            query_decl_hash_c(base_bin, work_nd, shims_ordered[i].decl, &hi);
        }
        shims_ordered[i].type_sha256 = hi.type_sha256;
        shims_ordered[i].statement_sha256 = hi.statement_sha256;
        shims_ordered[i].canonical_signature = hi.canonical_signature;
        free(hi.type_only_sig);
    }

    SweepResult final_target_sw, final_base_sw;
    run_tsv_sweep_c(target_bin, cur_nd, jobs, vfuel, false, false, &final_target_sw);
    run_tsv_sweep_c(base_bin, cur_nd, jobs, 0, true, true, &final_base_sw);

    StrList surviving_forbidden = {0};
    char ax_dec[1024];
    for (size_t i = 0; i < final_base_sw.n_rows; i++) {
        const VerdictRow *vr = &final_base_sw.rows[i];
        if (vr->status == V_ACCEPTED && vr->axioms_csv && *vr->axioms_csv) {
            char *axcp = xstrdup(vr->axioms_csv);
            for (char *tok = strtok(axcp, ","); tok; tok = strtok(NULL, ",")) {
                if (!*tok || tok[0] == 'E') continue;
                decode_vkey_c(tok, ax_dec, sizeof(ax_dec));
                if (sl_contains(&forbidden_axioms, ax_dec))
                    sl_push_unique(&surviving_forbidden, ax_dec);
            }
            free(axcp);
        }
    }
    sl_sort(&surviving_forbidden);

    bool target_profile_ok = (
        final_target_sw.exit_code == 0 &&
        final_target_sw.accepted == final_target_sw.total &&
        surviving_forbidden.len == 0
    );
    bool baseline_ok = (
        final_base_sw.exit_code == 0 &&
        final_base_sw.accepted == final_base_sw.total
    );

    const char *status = NULL;
    int rc_out = 2;
    if (target_profile_ok && baseline_ok) {
        status = (n_shims == 0) ? "ALREADY_PORTABLE" : "PORTED_CERTIFIED";
        rc_out = 0;
    } else if (has_target_body_blk && n_struct_blks == 0) {
        status = "TARGET_BODY_NEEDS_REWRITE";
        rc_out = 2;
    } else if (n_struct_blks > 0) {
        status = "STRUCTURAL_BLOCKER";
        rc_out = 2;
    } else {
        status = "INCOMPLETE_SHIM_BUDGET";
        rc_out = 2;
    }

    if (ported_out && *ported_out) {
        if (!copy_file_bytes(cur_nd, ported_out)) {
            fprintf(stderr, "error: failed to write --ported-out %s\n", ported_out);
            rc_out = 1;
        }
    }

    uint32_t thm_shims = 0, def_shims = 0;
    for (size_t i = 0; i < n_shims; i++) {
        if (strcmp(shims_ordered[i].kind, "thm") == 0) thm_shims++;
        else if (strcmp(shims_ordered[i].kind, "def") == 0 || strcmp(shims_ordered[i].kind, "opaque") == 0) def_shims++;
    }
    double wall_total = now_sec() - t_start;

    if (json_out && *json_out) {
        ensure_parent_dir(json_out);
        FILE *jf = fopen(json_out, "w");
        if (!jf) {
            perror(json_out);
            rc_out = 1;
        } else {
            fprintf(jf, "{\n");
            fprintf(jf, "  \"engine\": \"ndjson-fast-c11\",\n");
            fprintf(jf, "  \"source_file\": "); json_write_str(jf, src_path); fprintf(jf, ",\n");
            fprintf(jf, "  \"target\": "); json_write_str(jf, target_name); fprintf(jf, ",\n");
            fprintf(jf, "  \"profile\": "); json_write_str(jf, prof->name); fprintf(jf, ",\n");
            fprintf(jf, "  \"profile_description\": "); json_write_str(jf, prof->description); fprintf(jf, ",\n");
            fprintf(jf, "  \"forbidden_axioms\": [");
            for (size_t i = 0; i < forbidden_axioms.len; i++) {
                if (i > 0) fputs(", ", jf);
                json_write_str(jf, forbidden_axioms.items[i]);
            }
            fprintf(jf, "],\n  \"allowed_axioms\": [");
            for (size_t i = 0; i < allowed_axioms.len; i++) {
                if (i > 0) fputs(", ", jf);
                json_write_str(jf, allowed_axioms.items[i]);
            }
            fprintf(jf, "],\n  \"status\": "); json_write_str(jf, status); fprintf(jf, ",\n");
            fprintf(jf, "  \"wall_sec\": %.3f,\n", wall_total);
            fprintf(jf, "  \"initial_slice_decls\": %u,\n", initial_decls);
            fprintf(jf, "  \"final_ported_decls\": %u,\n", final_target_sw.total);
            fprintf(jf, "  \"shim_count\": %zu,\n", n_shims);
            fprintf(jf, "  \"thm_shim_count\": %u,\n", thm_shims);
            fprintf(jf, "  \"def_shim_count\": %u,\n", def_shims);

            if (!opaque_info.active) {
                fprintf(jf, "  \"opaque_pre_prune\": null,\n");
            } else {
                fprintf(jf, "  \"opaque_pre_prune\": {\n");
                fprintf(jf, "    \"decls_before\": %u,\n", opaque_info.decls_before);
                fprintf(jf, "    \"decls_after\": %u,\n", opaque_info.decls_after);
                fprintf(jf, "    \"sealed_def_count\": %zu,\n", opaque_info.n_sealed_defs);
                fprintf(jf, "    \"provider_slice_decls\": %u,\n", opaque_info.provider_slice_decls);
                fprintf(jf, "    \"sealed_defs\": [");
                for (size_t i = 0; i < opaque_info.n_sealed_defs; i++) {
                    fprintf(jf, "%s\n      {\"name\": ", i ? "," : "");
                    json_write_str(jf, opaque_info.sealed_defs[i].name);
                    fputs(", \"type_sha256\": ", jf);
                    json_write_str(jf, opaque_info.sealed_defs[i].type_sha256);
                    fputc('}', jf);
                }
                fprintf(jf, "%s]\n  },\n", opaque_info.n_sealed_defs ? "\n    " : "");
            }

            fprintf(jf, "  \"initial_chokepoints\": [");
            for (size_t i = 0; i < n_initial_cps; i++) {
                fprintf(jf, "%s\n    ", i ? "," : "");
                json_write_chokepoint(jf, &initial_cps[i], "    ");
            }
            fprintf(jf, "%s],\n", n_initial_cps ? "\n  " : "");

            fprintf(jf, "  \"rounds\": [");
            for (size_t i = 0; i < n_rounds_log; i++) {
                const RoundLogEntry *rl = &rounds_log[i];
                fprintf(jf, "%s\n    {\n", i ? "," : "");
                fprintf(jf, "      \"round\": %d,\n", rl->round);
                fprintf(jf, "      \"slice_decls\": %u,\n", rl->slice_decls);
                fprintf(jf, "      \"accepted\": %u,\n", rl->accepted);
                fprintf(jf, "      \"direct_rejected\": %u,\n", rl->direct_rejected);
                fprintf(jf, "      \"unknown_dependency\": %u,\n", rl->unknown_dependency);
                fprintf(jf, "      \"unknown_resource\": %u,\n", rl->unknown_resource);
                fprintf(jf, "      \"root_failure_count\": %u,\n", rl->root_failure_count);
                fprintf(jf, "      \"top_chokepoints\": [");
                for (size_t j = 0; j < rl->n_top; j++) {
                    fprintf(jf, "%s\n        ", j ? "," : "");
                    json_write_chokepoint(jf, &rl->top_chokepoints[j], "        ");
                }
                fprintf(jf, "%s]\n    }", rl->n_top ? "\n      " : "");
            }
            fprintf(jf, "%s],\n", n_rounds_log ? "\n  " : "");

            fprintf(jf, "  \"shims\": [");
            for (size_t i = 0; i < n_shims; i++) {
                const ShimEntry *se = &shims_ordered[i];
                fprintf(jf, "%s\n    {\n", i ? "," : "");
                fprintf(jf, "      \"decl\": "); json_write_str(jf, se->decl); fprintf(jf, ",\n");
                fprintf(jf, "      \"kind\": "); json_write_str(jf, se->kind); fprintf(jf, ",\n");
                fprintf(jf, "      \"round\": %d,\n", se->round);
                fprintf(jf, "      \"reason\": "); json_write_str(jf, se->reason); fprintf(jf, ",\n");
                fprintf(jf, "      \"violated_rules\": [");
                for (size_t j = 0; j < se->violated_rules.len; j++) {
                    if (j > 0) fputs(", ", jf);
                    json_write_str(jf, se->violated_rules.items[j]);
                }
                fprintf(jf, "],\n");
                if (se->has_cascade_stats) {
                    fprintf(jf, "      \"exclusive_unblock_count\": %u,\n", se->exclusive_unblock_count);
                    fprintf(jf, "      \"total_cascade_count\": %u,\n", se->total_cascade_count);
                    if (se->path_from_target.len > 0) {
                        fprintf(jf, "      \"path_from_target\": [");
                        for (size_t j = 0; j < se->path_from_target.len; j++) {
                            if (j > 0) fputs(", ", jf);
                            json_write_str(jf, se->path_from_target.items[j]);
                        }
                        fprintf(jf, "],\n");
                    }
                }
                fprintf(jf, "      \"type_sha256\": "); json_write_str(jf, se->type_sha256); fprintf(jf, ",\n");
                fprintf(jf, "      \"statement_sha256\": "); json_write_str(jf, se->statement_sha256); fprintf(jf, ",\n");
                fprintf(jf, "      \"canonical_signature\": "); json_write_str(jf, se->canonical_signature); fprintf(jf, "\n");
                fprintf(jf, "    }");
            }
            fprintf(jf, "%s],\n", n_shims ? "\n  " : "");

            fprintf(jf, "  \"target_body_blocker\": ");
            if (!has_target_body_blk) fputs("null", jf);
            else json_write_blocker(jf, &target_body_blk, "  ");
            fprintf(jf, ",\n");

            fprintf(jf, "  \"structural_blockers\": [");
            for (size_t i = 0; i < n_struct_blks; i++) {
                fprintf(jf, "%s\n    ", i ? "," : "");
                json_write_blocker(jf, &struct_blks[i], "    ");
            }
            fprintf(jf, "%s],\n", n_struct_blks ? "\n  " : "");

            fprintf(jf, "  \"verification\": {\n");
            fprintf(jf, "    \"target_profile_accepted\": %s,\n", target_profile_ok ? "true" : "false");
            fprintf(jf, "    \"target_profile_summary\": ");
            json_write_sweep_summary(jf, &final_target_sw, "    ");
            fprintf(jf, ",\n    \"baseline_kernel_accepted\": %s,\n", baseline_ok ? "true" : "false");
            fprintf(jf, "    \"baseline_kernel_summary\": ");
            json_write_sweep_summary(jf, &final_base_sw, "    ");
            fprintf(jf, ",\n    \"surviving_forbidden_axioms\": [");
            for (size_t i = 0; i < surviving_forbidden.len; i++) {
                if (i > 0) fputs(", ", jf);
                json_write_str(jf, surviving_forbidden.items[i]);
            }
            fprintf(jf, "]\n  }\n}\n");
            fclose(jf);
        }
    }

    if (markdown_out && *markdown_out) {
        write_markdown_plan_c(markdown_out, src_path, target_name, prof, status,
                              initial_decls, final_target_sw.total,
                              shims_ordered, n_shims, thm_shims, def_shims,
                              target_profile_ok, baseline_ok,
                              &opaque_info, initial_cps, n_initial_cps,
                              &target_body_blk, has_target_body_blk,
                              struct_blks, n_struct_blks);
    }

    printf("[port-plan] RESULT %s: profile=%s decls=%u->%u shims=%zu (thm=%u, def=%u) "
           "target_certified=%s baseline_certified=%s (%.2fs)\n",
           status, prof->name, initial_decls, final_target_sw.total,
           n_shims, thm_shims, def_shims,
           target_profile_ok ? "true" : "false",
           baseline_ok ? "true" : "false",
           wall_total);

    /* Cleanup */
    sl_free(&surviving_forbidden);
    free_sweep_result(&final_target_sw);
    free_sweep_result(&final_base_sw);
    for (size_t i = 0; i < n_initial_cps; i++) free_chokepoint(&initial_cps[i]);
    free(initial_cps);
    for (size_t i = 0; i < n_rounds_log; i++) {
        for (size_t j = 0; j < rounds_log[i].n_top; j++) free_chokepoint(&rounds_log[i].top_chokepoints[j]);
        free(rounds_log[i].top_chokepoints);
    }
    free(rounds_log);
    free(rule_fail_bits);
    free(type_locked_forb);
    free(is_forb_decl);
    for (size_t i = 0; i < n_shims; i++) free_shim_entry(&shims_ordered[i]);
    free(shims_ordered);
    if (has_target_body_blk) free_blocker_entry(&target_body_blk);
    for (size_t i = 0; i < n_struct_blks; i++) free_blocker_entry(&struct_blks[i]);
    free(struct_blks);
    free(drop_mask);
    free(shim_mask);
    free_opaque_prune_info(&opaque_info);
    free_export(&work_db);
    for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
    (void)rmdir(td_dir);
    sl_free(&tmp_files);
    sl_free(&allowed_axioms);
    sl_free(&forbidden_axioms);
    return rc_out;
}

/* =========================================================================
 * Product Phase 4: Pure C11 CI Badge & Foundational Scorecard Emitter (badge)
 * ========================================================================= */

static void write_svg_badge_c(const char *path, const char *label, const char *val, const char *color_hex) {
    ensure_parent_dir(path);
    FILE *f = fopen(path, "w");
    if (!f) { perror(path); return; }
    int lw = (int)strlen(label) * 7 + 14;
    int vw = (int)strlen(val) * 7 + 14;
    int tw = lw + vw;
    fprintf(f,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"%d\" height=\"20\" role=\"img\" aria-label=\"%s: %s\">\n"
        "  <linearGradient id=\"s\" x2=\"0\" y2=\"100%%\">\n"
        "    <stop offset=\"0\" stop-color=\"#bbb\" stop-opacity=\".1\"/>\n"
        "    <stop offset=\"1\" stop-opacity=\".1\"/>\n"
        "  </linearGradient>\n"
        "  <clipPath id=\"r\"><rect width=\"%d\" height=\"20\" rx=\"3\" fill=\"#fff\"/></clipPath>\n"
        "  <g clip-path=\"url(#r)\">\n"
        "    <rect width=\"%d\" height=\"20\" fill=\"#555\"/>\n"
        "    <rect x=\"%d\" width=\"%d\" height=\"20\" fill=\"%s\"/>\n"
        "    <rect width=\"%d\" height=\"20\" fill=\"url(#s)\"/>\n"
        "  </g>\n"
        "  <g fill=\"#fff\" text-anchor=\"middle\" font-family=\"Verdana,Geneva,DejaVu Sans,sans-serif\" font-size=\"11\">\n"
        "    <text x=\"%d\" y=\"14\">%s</text>\n"
        "    <text x=\"%d\" y=\"14\">%s</text>\n"
        "  </g>\n"
        "</svg>\n",
        tw, label, val, tw, lw, lw, vw, color_hex, tw, lw / 2, label, lw + vw / 2, val);
    fclose(f);
}

static int cmd_badge(int argc, char **argv) {
    const char *src_path = NULL;
    const char *target_name = NULL;
    bool opaque_prune = false;
    int max_opaque_cands = 64;
    const char *opaque_prefix = NULL;
    int axiom_mode = 0; /* 0=any, 1=standard, 2=none, 3=custom_csv */
    const char *allow_axioms_csv = NULL;
    bool strict_names = false;
    const char *expect_stmt_sha = NULL;
    const char *expect_type_sha = NULL;
    const char *out_dir = NULL;
    const char *json_out = NULL;
    const char *bin_dir_opt = NULL;
    int jobs = 8;

    for (int i = 2; i < argc; i++) {
        const char *a = argv[i];
        if (strcmp(a, "--target") == 0 && i + 1 < argc) target_name = argv[++i];
        else if (strcmp(a, "--opaque-prune") == 0) opaque_prune = true;
        else if (strcmp(a, "--max-opaque-candidates") == 0 && i + 1 < argc) max_opaque_cands = atoi(argv[++i]);
        else if (strcmp(a, "--opaque-prefix") == 0 && i + 1 < argc) opaque_prefix = argv[++i];
        else if (strcmp(a, "--allow-standard-axioms") == 0) axiom_mode = 1;
        else if (strcmp(a, "--no-axioms") == 0) axiom_mode = 2;
        else if (strcmp(a, "--allow-axioms") == 0 && i + 1 < argc) { axiom_mode = 3; allow_axioms_csv = argv[++i]; }
        else if (strcmp(a, "--strict-names") == 0) strict_names = true;
        else if (strcmp(a, "--expect-statement-sha256") == 0 && i + 1 < argc) expect_stmt_sha = argv[++i];
        else if (strcmp(a, "--expect-type-sha256") == 0 && i + 1 < argc) expect_type_sha = argv[++i];
        else if (strcmp(a, "--out-dir") == 0 && i + 1 < argc) out_dir = argv[++i];
        else if ((strcmp(a, "-o") == 0 || strcmp(a, "--out") == 0) && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(a, "--jobs") == 0 && i + 1 < argc) jobs = atoi(argv[++i]);
        else if (strcmp(a, "--bin-dir") == 0 && i + 1 < argc) bin_dir_opt = argv[++i];
        else if (strcmp(a, "-h") == 0 || strcmp(a, "--help") == 0) {
            printf("usage: ndjson-fast badge FILE.ndjson [--target THM] [--opaque-prune]\n"
                   "         [--allow-standard-axioms | --no-axioms | --allow-axioms A,B] [--strict-names]\n"
                   "         [--expect-statement-sha256 HEX] [--expect-type-sha256 HEX]\n"
                   "         [--out-dir BADGE_DIR] [-o SCORECARD.json] [--jobs N]\n");
            return 0;
        } else if (a[0] == '-') {
            fprintf(stderr, "error: unknown flag: %s\n", a);
            return 4;
        } else if (!src_path) {
            src_path = a;
        } else {
            fprintf(stderr, "error: unexpected positional argument: %s\n", a);
            return 4;
        }
    }

    if (!src_path) { fprintf(stderr, "error: missing input NDJSON file\n"); return 4; }
    struct stat src_st;
    if (stat(src_path, &src_st) != 0 || !S_ISREG(src_st.st_mode)) {
        fprintf(stderr, "error: file not found: %s\n", src_path);
        return 4;
    }
    if (opaque_prune && (!target_name || !*target_name)) {
        fprintf(stderr, "error: --opaque-prune requires --target THM\n");
        return 4;
    }
    if ((expect_stmt_sha || expect_type_sha) && (!target_name || !*target_name)) {
        fprintf(stderr, "error: --expect-statement-sha256 / --expect-type-sha256 requires --target THM\n");
        return 4;
    }

    static const char *const SINGLE_VARIANTS[9] = {
        "no-proof-irrel",
        "no-eta",
        "no-k-iota",
        "no-struct-eta",
        "no-unit-eta",
        "no-natop",
        "no-quot-reduce",
        "no-impredicative-prop",
        "no-prop-singleton-elim"
    };

    double t_start = now_sec();
    L4LPaths lp;
    init_l4l_paths(&lp, argv[0], bin_dir_opt);
    char base_bin[PATH_MAX], vbins[9][PATH_MAX];
    ensure_kc_native_c(&lp, base_bin, sizeof(base_bin));
    for (int v = 0; v < 9; v++)
        ensure_variant_bin_c(&lp, SINGLE_VARIANTS[v], vbins[v], sizeof(vbins[v]));

    const char *tmp_base = getenv("TMPDIR");
    if (!tmp_base || !*tmp_base) tmp_base = "/tmp";
    char td_dir[PATH_MAX];
    snprintf(td_dir, sizeof(td_dir), "%s/l4l-badge-XXXXXX", tmp_base);
    if (!mkdtemp(td_dir)) { perror("mkdtemp"); return 1; }

    StrList tmp_files = {0};
    char base_slice[PATH_MAX], work_nd[PATH_MAX];
    path_join_c(base_slice, sizeof(base_slice), td_dir, "00-base.ndjson");
    sl_push_unique(&tmp_files, base_slice);

    if (target_name && *target_name) {
        ExportDB raw_db;
        load_export_ex(&raw_db, src_path, true, true);
        uint32_t td1 = find_decl_by_str(&raw_db, target_name);
        if (!td1) {
            fprintf(stderr, "error: target declaration '%s' not found in %s\n", target_name, src_path);
            free_export(&raw_db);
            (void)rmdir(td_dir);
            sl_free(&tmp_files);
            return 1;
        }
        uint32_t root = td1 - 1;
        emit_slice_from_masks(&raw_db, base_slice, &root, 1, NULL, NULL, NULL, true);
        free_export(&raw_db);
    } else {
        if (!copy_file_bytes(src_path, base_slice)) {
            fprintf(stderr, "error: failed to stage %s\n", src_path);
            (void)rmdir(td_dir);
            sl_free(&tmp_files);
            return 1;
        }
    }

    /* 1. Certified No-Trusted-Prelude check + axiom-policy & --strict-names enforcement on unpruned slice */
    char jobs_s[32];
    snprintf(jobs_s, sizeof(jobs_s), "%d", jobs > 0 ? jobs : 1);
    char *chk_argv[16];
    int ca = 0;
    chk_argv[ca++] = base_bin;
    chk_argv[ca++] = "--check-export";
    chk_argv[ca++] = base_slice;
    chk_argv[ca++] = "--jobs";
    chk_argv[ca++] = jobs_s;
    chk_argv[ca++] = "--shelve-theorems";
    if (strict_names) chk_argv[ca++] = "--strict-names";
    if (axiom_mode == 1) chk_argv[ca++] = "--allow-standard-axioms";
    else if (axiom_mode == 2) chk_argv[ca++] = "--no-axioms";
    else if (axiom_mode == 3) { chk_argv[ca++] = "--allow-axioms"; chk_argv[ca++] = (char *)allow_axioms_csv; }
    chk_argv[ca] = NULL;

    char *chk_out = NULL;
    int chk_rc = run_process_capture(chk_argv, NULL, &chk_out, NULL, false);
    if (chk_rc != 0) {
        fprintf(stderr, "[badge] KERNEL_OR_POLICY_REJECTED (exit %d):\n%s\n", chk_rc, chk_out ? chk_out : "");
        free(chk_out);
        for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
        (void)rmdir(td_dir);
        sl_free(&tmp_files);
        return 1;
    }
    free(chk_out);

    /* 2. Query canonical STATEMENT_SHA256 & TYPE_SHA256 on unpruned slice + check Pollack pin */
    DeclHashInfo target_hi = {0};
    if (target_name && *target_name) {
        query_decl_hash_c(base_bin, base_slice, target_name, &target_hi);
        if (expect_stmt_sha && *expect_stmt_sha) {
            if (!target_hi.statement_sha256 || strcmp(target_hi.statement_sha256, expect_stmt_sha) != 0) {
                fprintf(stderr, "[badge] SPOOF_DETECTED: STATEMENT_SHA256 mismatch for %s\n  expected: %s\n  actual:   %s\n",
                        target_name, expect_stmt_sha, target_hi.statement_sha256 ? target_hi.statement_sha256 : "(none)");
                free_decl_hash_info(&target_hi);
                for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
                (void)rmdir(td_dir);
                sl_free(&tmp_files);
                return 1;
            }
        }
        if (expect_type_sha && *expect_type_sha) {
            if (!target_hi.type_sha256 || strcmp(target_hi.type_sha256, expect_type_sha) != 0) {
                fprintf(stderr, "[badge] SPOOF_DETECTED: TYPE_SHA256 mismatch for %s\n  expected: %s\n  actual:   %s\n",
                        target_name, expect_type_sha, target_hi.type_sha256 ? target_hi.type_sha256 : "(none)");
                free_decl_hash_info(&target_hi);
                for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
                (void)rmdir(td_dir);
                sl_free(&tmp_files);
                return 1;
            }
        }
    }

    /* Compute baseline axiom strata on unpruned slice (so sealed opaque defs aren't miscounted as axioms) */
    SweepResult unpruned_sw;
    run_tsv_sweep_c(base_bin, base_slice, jobs, 0, true, false, &unpruned_sw);

    snprintf(work_nd, sizeof(work_nd), "%s", base_slice);
    OpaquePruneInfo opaque_info = {0};
    if (opaque_prune) {
        ExportDB bdb;
        load_export_ex(&bdb, base_slice, true, true);
        char upper_nd[PATH_MAX];
        int rc_op = run_opaque_pre_prune_c(&bdb, target_name, opaque_prefix, max_opaque_cands,
                                           base_bin, jobs, td_dir, upper_nd, sizeof(upper_nd), &opaque_info);
        free_export(&bdb);
        if (rc_op != 0) {
            free_sweep_result(&unpruned_sw);
            free_decl_hash_info(&target_hi);
            free_opaque_prune_info(&opaque_info);
            for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
            (void)rmdir(td_dir);
            sl_free(&tmp_files);
            return rc_op;
        }
        sl_push_unique(&tmp_files, upper_nd);
        snprintf(work_nd, sizeof(work_nd), "%s", upper_nd);
    }

    /* 3. Sweep all 9 single-rule variants on work_nd */
    struct stat w_st;
    bool is_large = (stat(work_nd, &w_st) == 0 && w_st.st_size > 50000000LL);
    SweepResult vsw[9];
    for (int v = 0; v < 9; v++) {
        int vf = (strcmp(SINGLE_VARIANTS[v], "no-natop") == 0 || is_large) ? 2000000 : 0;
        run_tsv_sweep_c(vbins[v], work_nd, jobs, vf, false, false, &vsw[v]);
    }

    /* Compute axiom strata excluding sealed opaque interface defs when --opaque-prune is active */
    bool axiom_free = (unpruned_sw.accepted == unpruned_sw.pure_0_axiom);
    bool choice_free = (unpruned_sw.classical_choice == 0 && unpruned_sw.non_standard_axiom_decls == 0);
    if (opaque_prune && opaque_info.n_sealed_defs > 0) {
        SweepResult upper_base;
        run_tsv_sweep_c(base_bin, work_nd, jobs, 0, true, true, &upper_base);
        StrList sealed_names = {0};
        for (size_t i = 0; i < opaque_info.n_sealed_defs; i++)
            sl_push_unique(&sealed_names, opaque_info.sealed_defs[i].name);
        bool any_real_ax = false, any_choice_or_custom = false;
        char axdec[1024];
        for (size_t i = 0; i < upper_base.n_rows; i++) {
            const VerdictRow *vr = &upper_base.rows[i];
            if (vr->status == V_ACCEPTED && vr->axioms_csv && *vr->axioms_csv) {
                char *cp = xstrdup(vr->axioms_csv);
                for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
                    if (!*tok || tok[0] == 'E') continue;
                    decode_vkey_c(tok, axdec, sizeof(axdec));
                    if (sl_contains(&sealed_names, axdec)) continue;
                    any_real_ax = true;
                    if (strcmp(axdec, "Classical.choice") == 0 || !is_std_axiom_name(axdec))
                        any_choice_or_custom = true;
                }
                free(cp);
            }
        }
        axiom_free = !any_real_ax;
        choice_free = !any_choice_or_custom;
        sl_free(&sealed_names);
        free_sweep_result(&upper_base);
    }

    bool b_proof_irrel = (vsw[0].direct_rejected == 0);
    bool b_fun_eta     = (vsw[1].direct_rejected == 0);
    bool b_hott_k      = (vsw[2].direct_rejected == 0);
    bool b_struct_eta  = (vsw[3].direct_rejected == 0);
    bool b_unit_eta    = (vsw[4].direct_rejected == 0);
    bool b_natop       = (vsw[5].direct_rejected == 0 && vsw[5].unknown_resource == 0);
    bool b_quot_red    = (vsw[6].direct_rejected == 0);
    bool b_pred_prop   = (vsw[7].direct_rejected == 0);
    bool b_large_elim  = (vsw[8].direct_rejected == 0);

    bool hott_ready = axiom_free && b_hott_k && b_proof_irrel;
    bool rocq_ready = choice_free && b_hott_k && b_proof_irrel && b_unit_eta && b_quot_red;
    bool agda_ready = axiom_free && b_hott_k && b_proof_irrel && b_pred_prop && b_quot_red;

    double wall_total = now_sec() - t_start;

    char auto_json[PATH_MAX];
    const char *eff_json = json_out;
    if (!eff_json && out_dir && *out_dir) {
        path_join_c(auto_json, sizeof(auto_json), out_dir, "scorecard.json");
        eff_json = auto_json;
    }

    if (eff_json && *eff_json) {
        ensure_parent_dir(eff_json);
        FILE *jf = fopen(eff_json, "w");
        if (!jf) { perror(eff_json); }
        else {
            fprintf(jf, "{\n");
            fprintf(jf, "  \"engine\": \"ndjson-fast-c11\",\n");
            fprintf(jf, "  \"verdict\": \"CERTIFIED\",\n");
            fprintf(jf, "  \"no_trusted_prelude_certified\": true,\n");
            fprintf(jf, "  \"strict_names\": %s,\n", strict_names ? "true" : "false");
            fprintf(jf, "  \"source_file\": "); json_write_str(jf, src_path); fprintf(jf, ",\n");
            fprintf(jf, "  \"target\": "); json_write_str(jf, target_name); fprintf(jf, ",\n");
            fprintf(jf, "  \"statement_sha256\": "); json_write_str(jf, target_hi.statement_sha256); fprintf(jf, ",\n");
            fprintf(jf, "  \"type_sha256\": "); json_write_str(jf, target_hi.type_sha256); fprintf(jf, ",\n");
            fprintf(jf, "  \"canonical_signature\": "); json_write_str(jf, target_hi.canonical_signature); fprintf(jf, ",\n");
            fprintf(jf, "  \"wall_sec\": %.3f,\n", wall_total);
            fprintf(jf, "  \"declarations_checked\": %u,\n", vsw[0].total);
            fprintf(jf, "  \"badges\": {\n");
            fprintf(jf, "    \"axiom_free\": %s,\n", axiom_free ? "true" : "false");
            fprintf(jf, "    \"choice_free\": %s,\n", choice_free ? "true" : "false");
            fprintf(jf, "    \"hott_k_free\": %s,\n", b_hott_k ? "true" : "false");
            fprintf(jf, "    \"proof_irrel_free\": %s,\n", b_proof_irrel ? "true" : "false");
            fprintf(jf, "    \"fun_eta_free\": %s,\n", b_fun_eta ? "true" : "false");
            fprintf(jf, "    \"struct_eta_free\": %s,\n", b_struct_eta ? "true" : "false");
            fprintf(jf, "    \"unit_eta_free\": %s,\n", b_unit_eta ? "true" : "false");
            fprintf(jf, "    \"natop_free\": %s,\n", b_natop ? "true" : "false");
            fprintf(jf, "    \"quot_reduce_free\": %s,\n", b_quot_red ? "true" : "false");
            fprintf(jf, "    \"predicative_prop\": %s,\n", b_pred_prop ? "true" : "false");
            fprintf(jf, "    \"prop_singleton_elim_free\": %s,\n", b_large_elim ? "true" : "false");
            fprintf(jf, "    \"hott_ready\": %s,\n", hott_ready ? "true" : "false");
            fprintf(jf, "    \"rocq_ready\": %s,\n", rocq_ready ? "true" : "false");
            fprintf(jf, "    \"agda_ready\": %s\n", agda_ready ? "true" : "false");
            fprintf(jf, "  },\n");
            fprintf(jf, "  \"baseline_summary\": ");
            json_write_sweep_summary(jf, &unpruned_sw, "  ");
            fprintf(jf, ",\n  \"variants\": {\n");
            for (int v = 0; v < 9; v++) {
                fprintf(jf, "    \"%s\": ", SINGLE_VARIANTS[v]);
                json_write_sweep_summary(jf, &vsw[v], "    ");
                fprintf(jf, "%s\n", (v + 1 < 9) ? "," : "");
            }
            fprintf(jf, "  }\n}\n");
            fclose(jf);
        }
    }

    if (out_dir && *out_dir) {
        char p_svg[PATH_MAX], p_md[PATH_MAX];
        path_join_c(p_svg, sizeof(p_svg), out_dir, "kernel.svg");
        write_svg_badge_c(p_svg, "lean4lisp kernel", "certified (no-trusted-prelude)", "#2ea44f");

        path_join_c(p_svg, sizeof(p_svg), out_dir, "axioms.svg");
        write_svg_badge_c(p_svg, "axioms",
                          axiom_free ? "0 (pure)" : (choice_free ? "constructive" : "classical"),
                          axiom_free ? "#2ea44f" : (choice_free ? "#0969da" : "#bf8700"));

        path_join_c(p_svg, sizeof(p_svg), out_dir, "hott.svg");
        write_svg_badge_c(p_svg, "HoTT / K-free", hott_ready ? "portable" : (b_hott_k ? "K-free" : "needs shims"),
                          hott_ready ? "#2ea44f" : (b_hott_k ? "#0969da" : "#cf222e"));

        path_join_c(p_svg, sizeof(p_svg), out_dir, "rocq.svg");
        write_svg_badge_c(p_svg, "Rocq", rocq_ready ? "portable" : "needs shims",
                          rocq_ready ? "#2ea44f" : "#bf8700");

        path_join_c(p_svg, sizeof(p_svg), out_dir, "agda.svg");
        write_svg_badge_c(p_svg, "Predicative Agda", agda_ready ? "portable" : (b_pred_prop ? "predicative" : "impredicative"),
                          agda_ready ? "#2ea44f" : (b_pred_prop ? "#0969da" : "#bf8700"));

        path_join_c(p_svg, sizeof(p_svg), out_dir, "large-elim.svg");
        write_svg_badge_c(p_svg, "Prop->Type elim", b_large_elim ? "none" : "uses large-elim",
                          b_large_elim ? "#2ea44f" : "#0969da");

        path_join_c(p_md, sizeof(p_md), out_dir, "BADGES.md");
        ensure_parent_dir(p_md);
        FILE *mf = fopen(p_md, "w");
        if (mf) {
            fprintf(mf, "## Lean4Lisp Certified Foundational Scorecard\n\n");
            fprintf(mf, "![kernel](./kernel.svg) ![axioms](./axioms.svg) ![hott](./hott.svg) ![rocq](./rocq.svg) ![agda](./agda.svg) ![large-elim](./large-elim.svg)\n\n");
            fprintf(mf, "- **Source:** `%s` (`%u` declarations checked in `%.2fs`)\n", src_path, vsw[0].total, wall_total);
            if (target_name && *target_name) {
                fprintf(mf, "- **Target Declaration:** `%s`\n", target_name);
                if (target_hi.canonical_signature)
                    fprintf(mf, "- **Canonical Kernel Signature:** `%s`\n", target_hi.canonical_signature);
                if (target_hi.statement_sha256)
                    fprintf(mf, "- **Pinned `STATEMENT_SHA256`:** `%s`\n", target_hi.statement_sha256);
                if (target_hi.type_sha256)
                    fprintf(mf, "- **Pinned `TYPE_SHA256`:** `%s`\n", target_hi.type_sha256);
            }
            fprintf(mf, "\n| Foundational Property / Assistant Profile | Certified Badge |\n|---|---|\n");
            fprintf(mf, "| Zero Axioms (`axiom_free`) | **%s** |\n", axiom_free ? "PASS" : "NO");
            fprintf(mf, "| Constructive / Zero Choice (`choice_free`) | **%s** |\n", choice_free ? "PASS" : "NO");
            fprintf(mf, "| K-Iota Free (`hott_k_free`, `R-IOTA-K`) | **%s** |\n", b_hott_k ? "PASS" : "NO");
            fprintf(mf, "| Proof-Irrelevance Free (`proof_irrel_free`, `C-PROOF-IRREL`) | **%s** |\n", b_proof_irrel ? "PASS" : "NO");
            fprintf(mf, "| Predicative `Prop` (`predicative_prop`, `IMax -> Max`) | **%s** |\n", b_pred_prop ? "PASS" : "NO");
            fprintf(mf, "| No `Prop -> Type` Singleton Elim (`prop_singleton_elim_free`) | **%s** |\n", b_large_elim ? "PASS" : "NO");
            fprintf(mf, "| Quotient-Reduction Free (`quot_reduce_free`, `R-QUOT`) | **%s** |\n", b_quot_red ? "PASS" : "NO");
            fprintf(mf, "| Hardware `Nat.*` Reflection Free (`natop_free`, `R-NATOP`) | **%s** |\n", b_natop ? "PASS" : "NO");
            fprintf(mf, "| Function / Struct / Unit Eta Free | `%s` / `%s` / `%s` |\n",
                    b_fun_eta ? "PASS" : "NO", b_struct_eta ? "PASS" : "NO", b_unit_eta ? "PASS" : "NO");
            fprintf(mf, "| **HoTT / Cubical Ready** (`hott_ready`) | **%s** |\n", hott_ready ? "YES" : "needs port-plan");
            fprintf(mf, "| **Rocq Ready** (`rocq_ready`) | **%s** |\n", rocq_ready ? "YES" : "needs port-plan");
            fprintf(mf, "| **Predicative Agda Ready** (`agda_ready`) | **%s** |\n", agda_ready ? "YES" : "needs port-plan");
            fclose(mf);
        }
    }

    printf("[badge] CERTIFIED: source=%s target=%s decls=%u axiom_free=%s choice_free=%s hott_ready=%s rocq_ready=%s agda_ready=%s (%.2fs)\n",
           src_path, (target_name && *target_name) ? target_name : "*", vsw[0].total,
           axiom_free ? "true" : "false", choice_free ? "true" : "false",
           hott_ready ? "true" : "false", rocq_ready ? "true" : "false",
           agda_ready ? "true" : "false", wall_total);

    for (int v = 0; v < 9; v++) free_sweep_result(&vsw[v]);
    free_opaque_prune_info(&opaque_info);
    free_sweep_result(&unpruned_sw);
    free_decl_hash_info(&target_hi);
    for (size_t i = 0; i < tmp_files.len; i++) (void)unlink(tmp_files.items[i]);
    (void)rmdir(td_dir);
    sl_free(&tmp_files);
    return 0;
}

/* =========================================================================
 * Pure C11 Foundational Census & Target Opaque-Prune Profiler (census)
 * ========================================================================= */

typedef struct {
    const char *name;
    const char *rule;
    const char *desc;
} VariantMeta;

static const VariantMeta CENSUS_VARIANTS[9] = {
    { "no-proof-irrel",         "C-PROOF-IRREL (SPEC §6.4)", "Definitional proof irrelevance in Prop" },
    { "no-eta",                 "C-ETA (SPEC §6.3)",         "Function eta conversion (fun x => f x == f)" },
    { "no-k-iota",              "R-IOTA-K (SPEC §5.1)",      "K-like singleton iota reduction on non-constructor major premises" },
    { "no-struct-eta",          "C-ETA-STRUCT / R-IOTA-ETA", "Structure eta conversion and recursor major expansion" },
    { "no-unit-eta",            "C-UNIT (SPEC §6.3)",        "Zero-field structure definitional uniqueness" },
    { "no-natop",               "R-NATOP (SPEC §5.3)",       "Hardware Bignum Nat.* reduction vs pure unary Nat.rec" },
    { "no-quot-reduce",         "R-QUOT (SPEC §5.1)",        "Computational Quot.lift beta reduction on Quot.mk" },
    { "no-impredicative-prop",  "T-PI-IMax / I-UNIV",        "Impredicative Prop quantification & impredicative Prop inductive fields" },
    { "no-prop-singleton-elim", "I-ELIM (SPEC §7.7)",        "Large elimination from 1-constructor Prop singletons into Type" }
};

static const char *const BADGE_KEYS[11] = {
    "choice_free", "axiom_free", "hott_k_free", "proof_irrel_free",
    "fun_eta_free", "struct_eta_free", "unit_eta_free", "natop_free",
    "quot_reduce_free", "predicative_prop", "prop_singleton_elim_free"
};

static void json_write_badges_obj(FILE *f, const bool b[11], const char *indent) {
    fprintf(f, "{\n");
    for (int i = 0; i < 11; i++) {
        fprintf(f, "%s  \"%s\": %s%s\n", indent, BADGE_KEYS[i], b[i] ? "true" : "false", (i < 10) ? "," : "");
    }
    fprintf(f, "%s}", indent);
}

static void file_stem_c(const char *path, char *out, size_t out_sz) {
    const char *slash = strrchr(path, '/');
    const char *base = slash ? (slash + 1) : path;
    const char *dot = strrchr(base, '.');
    size_t len = dot ? (size_t)(dot - base) : strlen(base);
    if (len >= out_sz) len = out_sz - 1;
    memcpy(out, base, len);
    out[len] = '\0';
}

static void profile_one_corpus_json_c(FILE *jf, const char *label, const char *cpath,
                                      const char *disp_file, const char *target_name,
                                      const char *base_bin, char vbins[9][PATH_MAX],
                                      int jobs, const StrList *interface_axioms,
                                      const OpaquePruneInfo *sealed_meta,
                                      bool out_badges[11], uint32_t *out_total) {
    struct stat st;
    bool is_large = (stat(cpath, &st) == 0 && st.st_size > 50000000LL);
    printf("[OP-7] Sweeping corpus %s (%s)...\n", label, disp_file);
    fflush(stdout);

    SweepResult base_sw;
    run_tsv_sweep_c(base_bin, cpath, jobs, 0, true, true, &base_sw);

    /* Compute census.py-compatible axiom strata excluding interface_axioms */
    uint32_t st_ax_free = 0, st_prop_only = 0, st_prop_quot = 0, st_class_std = 0, st_other = 0;
    StrList nonstd_used = {0};
    char axname[1024];
    for (size_t i = 0; i < base_sw.n_rows; i++) {
        const VerdictRow *vr = &base_sw.rows[i];
        if (vr->status != V_ACCEPTED) continue;
        bool hp = false, hq = false, hc = false, ho = false, any = false;
        if (vr->axioms_csv && *vr->axioms_csv) {
            char *cp = xstrdup(vr->axioms_csv);
            for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
                if (!*tok || tok[0] == 'E') continue;
                decode_vkey_c(tok, axname, sizeof(axname));
                if (interface_axioms && sl_contains(interface_axioms, axname)) continue;
                any = true;
                if (strcmp(axname, "propext") == 0) hp = true;
                else if (strcmp(axname, "Quot.sound") == 0) hq = true;
                else if (strcmp(axname, "Classical.choice") == 0) hc = true;
                else { ho = true; sl_push_unique(&nonstd_used, axname); }
            }
            free(cp);
        }
        if (!any) st_ax_free++;
        else if (ho) st_other++;
        else if (hc) st_class_std++;
        else if (hq) st_prop_quot++;
        else if (hp) st_prop_only++;
    }
    sl_sort(&nonstd_used);
    printf("  baseline: %u/%u accepted in %.2fs (axiom_free=%u, classical=%u, other=%u)\n",
           base_sw.accepted, base_sw.total, base_sw.wall_sec, st_ax_free, st_class_std, st_other);
    fflush(stdout);

    ExportDB dag_db;
    uint32_t *dag_offs = NULL, *dag_edges = NULL;
    if (!is_large) {
        load_export_ex(&dag_db, cpath, false, true);
        uint8_t *a1 = (uint8_t *)xmalloc(dag_db.n_decls + 1);
        memset(a1, 1, dag_db.n_decls + 1);
        uint8_t *z0 = (uint8_t *)xcalloc(dag_db.n_decls + 1, 1);
        extract_decl_adj(&dag_db, a1, z0, &dag_offs, &dag_edges, NULL, NULL);
        free(a1); free(z0);
    }

    SweepResult vsw[9];
    ChokepointRec *vrk[9] = {0};
    size_t vnrk[9] = {0};
    for (int v = 0; v < 9; v++) {
        int vf = (strcmp(CENSUS_VARIANTS[v].name, "no-natop") == 0 || is_large) ? 2000000 : 0;
        run_tsv_sweep_c(vbins[v], cpath, jobs, vf, false, !is_large, &vsw[v]);
        if (!is_large && (vsw[v].direct_rejected > 0 || vsw[v].unknown_resource > 0 || vsw[v].unknown_other > 0)) {
            vnrk[v] = compute_dag_cascade_c(&dag_db, dag_offs, dag_edges, &vsw[v], target_name, &vrk[v]);
        }
        double pct = vsw[v].total ? (100.0 * (double)vsw[v].accepted / (double)vsw[v].total) : 0.0;
        const char *top_nm = (vnrk[v] > 0) ? vrk[v][0].decl : "none";
        printf("  %-22s: %6u/%u (%6.2f%%) rej=%4u dep=%5u res=%4u top=%s (%.2fs)\n",
               CENSUS_VARIANTS[v].name, vsw[v].accepted, vsw[v].total, pct,
               vsw[v].direct_rejected, vsw[v].unknown_dependency, vsw[v].unknown_resource,
               top_nm, vsw[v].wall_sec);
        fflush(stdout);
    }

    out_badges[0]  = (st_class_std == 0 && st_other == 0);                     /* choice_free */
    out_badges[1]  = (base_sw.accepted == st_ax_free);                         /* axiom_free */
    out_badges[2]  = (vsw[2].direct_rejected == 0);                            /* hott_k_free */
    out_badges[3]  = (vsw[0].direct_rejected == 0);                            /* proof_irrel_free */
    out_badges[4]  = (vsw[1].direct_rejected == 0);                            /* fun_eta_free */
    out_badges[5]  = (vsw[3].direct_rejected == 0);                            /* struct_eta_free */
    out_badges[6]  = (vsw[4].direct_rejected == 0);                            /* unit_eta_free */
    out_badges[7]  = (vsw[5].direct_rejected == 0 && vsw[5].unknown_resource == 0); /* natop_free */
    out_badges[8]  = (vsw[6].direct_rejected == 0);                            /* quot_reduce_free */
    out_badges[9]  = (vsw[7].direct_rejected == 0);                            /* predicative_prop */
    out_badges[10] = (vsw[8].direct_rejected == 0);                            /* prop_singleton_elim_free */
    if (out_total) *out_total = base_sw.total;

    if (jf) {
        double bpct = base_sw.total ? (100.0 * (double)base_sw.accepted / (double)base_sw.total) : 0.0;
        fprintf(jf, "    {\n");
        fprintf(jf, "      \"corpus\": "); json_write_str(jf, label); fprintf(jf, ",\n");
        fprintf(jf, "      \"file\": "); json_write_str(jf, disp_file); fprintf(jf, ",\n");
        if (target_name && *target_name) {
            fprintf(jf, "      \"target\": "); json_write_str(jf, target_name); fprintf(jf, ",\n");
        }
        if (sealed_meta && sealed_meta->active) {
            fprintf(jf, "      \"provider_slice_decls\": %u,\n", sealed_meta->provider_slice_decls);
            fprintf(jf, "      \"sealed_defs\": [");
            for (size_t i = 0; i < sealed_meta->n_sealed_defs; i++) {
                fprintf(jf, "%s{\"name\": ", i ? ", " : "");
                json_write_str(jf, sealed_meta->sealed_defs[i].name);
                fputs(", \"type_sha256\": ", jf);
                json_write_str(jf, sealed_meta->sealed_defs[i].type_sha256);
                fputc('}', jf);
            }
            fprintf(jf, "],\n");
        }
        fprintf(jf, "      \"badges\": ");
        json_write_badges_obj(jf, out_badges, "      ");
        fprintf(jf, ",\n      \"baseline\": {\n");
        fprintf(jf, "        \"exit_code\": %d,\n", base_sw.exit_code);
        fprintf(jf, "        \"wall_sec\": %.3f,\n", base_sw.wall_sec);
        fprintf(jf, "        \"total\": %u,\n", base_sw.total);
        fprintf(jf, "        \"accepted\": %u,\n", base_sw.accepted);
        fprintf(jf, "        \"accepted_pct\": %.2f,\n", bpct);
        fprintf(jf, "        \"direct_rejected\": %u,\n", base_sw.direct_rejected);
        fprintf(jf, "        \"unknown_dependency\": %u,\n", base_sw.unknown_dependency);
        fprintf(jf, "        \"unknown_resource\": %u,\n", base_sw.unknown_resource);
        fprintf(jf, "        \"unknown_other\": %u,\n", base_sw.unknown_other);
        fprintf(jf, "        \"axiom_strata\": {\n");
        fprintf(jf, "          \"axiom_free\": %u,\n", st_ax_free);
        fprintf(jf, "          \"propext_only\": %u,\n", st_prop_only);
        fprintf(jf, "          \"propext_quot\": %u,\n", st_prop_quot);
        fprintf(jf, "          \"classical_std\": %u,\n", st_class_std);
        fprintf(jf, "          \"other_axioms\": %u\n", st_other);
        fprintf(jf, "        },\n");
        fprintf(jf, "        \"non_standard_axioms_used\": [");
        for (size_t i = 0; i < nonstd_used.len; i++) {
            if (i > 0) fputs(", ", jf);
            json_write_str(jf, nonstd_used.items[i]);
        }
        fprintf(jf, "]\n      },\n");
        fprintf(jf, "      \"variants\": {\n");
        for (int v = 0; v < 9; v++) {
            double vpct = vsw[v].total ? (100.0 * (double)vsw[v].accepted / (double)vsw[v].total) : 0.0;
            fprintf(jf, "        \"%s\": {\n", CENSUS_VARIANTS[v].name);
            fprintf(jf, "          \"rule\": "); json_write_str(jf, CENSUS_VARIANTS[v].rule); fprintf(jf, ",\n");
            fprintf(jf, "          \"description\": "); json_write_str(jf, CENSUS_VARIANTS[v].desc); fprintf(jf, ",\n");
            fprintf(jf, "          \"exit_code\": %d,\n", vsw[v].exit_code);
            fprintf(jf, "          \"wall_sec\": %.3f,\n", vsw[v].wall_sec);
            fprintf(jf, "          \"total\": %u,\n", vsw[v].total);
            fprintf(jf, "          \"accepted\": %u,\n", vsw[v].accepted);
            fprintf(jf, "          \"accepted_pct\": %.2f,\n", vpct);
            fprintf(jf, "          \"direct_rejected\": %u,\n", vsw[v].direct_rejected);
            fprintf(jf, "          \"unknown_dependency\": %u,\n", vsw[v].unknown_dependency);
            fprintf(jf, "          \"unknown_resource\": %u,\n", vsw[v].unknown_resource);
            fprintf(jf, "          \"unknown_other\": %u,\n", vsw[v].unknown_other);
            fprintf(jf, "          \"total_root_chokepoints\": %zu,\n", vnrk[v]);
            size_t lim = vnrk[v] < 32 ? vnrk[v] : 32;
            fprintf(jf, "          \"root_chokepoints\": [");
            for (size_t i = 0; i < lim; i++) {
                if (i > 0) fputs(", ", jf);
                json_write_str(jf, vrk[v][i].decl);
            }
            fprintf(jf, "],\n          \"ranked_chokepoints\": [");
            for (size_t i = 0; i < lim; i++) {
                fprintf(jf, "%s\n            ", i ? "," : "");
                json_write_chokepoint(jf, &vrk[v][i], "            ");
            }
            fprintf(jf, "%s]\n        }%s\n", lim ? "\n          " : "", (v < 8) ? "," : "");
        }
        fprintf(jf, "      }\n    }");
    }

    for (int v = 0; v < 9; v++) {
        for (size_t i = 0; i < vnrk[v]; i++) free_chokepoint(&vrk[v][i]);
        free(vrk[v]);
        free_sweep_result(&vsw[v]);
    }
    if (!is_large) {
        free(dag_edges); free(dag_offs);
        free_export(&dag_db);
    }
    sl_free(&nonstd_used);
    free_sweep_result(&base_sw);
}

static int cmd_census(int argc, char **argv) {
    StrList files = {0};
    const char *target_name = NULL;
    bool opaque_prune = false;
    int max_opaque_cands = 64;
    const char *opaque_prefix = NULL;
    bool quick = false;
    const char *json_out = NULL;
    const char *bin_dir_opt = NULL;
    int jobs = 16;

    for (int i = 2; i < argc; i++) {
        const char *a = argv[i];
        if (strcmp(a, "--target") == 0 && i + 1 < argc) target_name = argv[++i];
        else if (strcmp(a, "--opaque-prune") == 0) opaque_prune = true;
        else if (strcmp(a, "--max-opaque-candidates") == 0 && i + 1 < argc) max_opaque_cands = atoi(argv[++i]);
        else if (strcmp(a, "--opaque-prefix") == 0 && i + 1 < argc) opaque_prefix = argv[++i];
        else if (strcmp(a, "--skip-controls") == 0) { /* pure C11 mode skips Python control builder */ }
        else if (strcmp(a, "--quick") == 0) quick = true;
        else if ((strcmp(a, "-o") == 0 || strcmp(a, "--out") == 0) && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(a, "--jobs") == 0 && i + 1 < argc) jobs = atoi(argv[++i]);
        else if (strcmp(a, "--bin-dir") == 0 && i + 1 < argc) bin_dir_opt = argv[++i];
        else if (strcmp(a, "-h") == 0 || strcmp(a, "--help") == 0) {
            printf("usage: ndjson-fast census [FILE.ndjson ...] [--target THM [--opaque-prune]] [-o OUT.json] [--quick] [--jobs N]\n");
            sl_free(&files);
            return 0;
        } else if (a[0] == '-') {
            fprintf(stderr, "error: unknown flag: %s\n", a);
            sl_free(&files);
            return 4;
        } else {
            sl_push_unique(&files, a);
        }
    }

    if (opaque_prune && (!target_name || !*target_name)) {
        fprintf(stderr, "error: --opaque-prune requires --target THM\n");
        sl_free(&files);
        return 4;
    }
    if (target_name && *target_name && files.len != 1) {
        fprintf(stderr, "error: --target THM requires exactly one input NDJSON file\n");
        sl_free(&files);
        return 4;
    }

    if (files.len == 0) {
        const char *defs[4] = {
            "test/data/export/poly-id.ndjson",
            "corpus/arena/good/init-prelude.ndjson",
            "build/O_LVL_2.ndjson",
            quick ? NULL : "corpus/modules/Init.ndjson"
        };
        for (int i = 0; i < 4; i++) {
            struct stat st;
            if (defs[i] && stat(defs[i], &st) == 0 && S_ISREG(st.st_mode))
                sl_push_unique(&files, defs[i]);
        }
        if (!json_out) json_out = "build/census-report.json";
    }

    for (size_t i = 0; i < files.len; i++) {
        struct stat st;
        if (stat(files.items[i], &st) != 0 || !S_ISREG(st.st_mode)) {
            fprintf(stderr, "error: file not found: %s\n", files.items[i]);
            sl_free(&files);
            return 4;
        }
    }

    L4LPaths lp;
    init_l4l_paths(&lp, argv[0], bin_dir_opt);
    char base_bin[PATH_MAX], vbins[9][PATH_MAX];
    ensure_kc_native_c(&lp, base_bin, sizeof(base_bin));
    for (int v = 0; v < 9; v++)
        ensure_variant_bin_c(&lp, CENSUS_VARIANTS[v].name, vbins[v], sizeof(vbins[v]));

    FILE *jf = NULL;
    if (json_out && *json_out) {
        ensure_parent_dir(json_out);
        jf = fopen(json_out, "w");
        if (!jf) { perror(json_out); sl_free(&files); return 1; }
        fprintf(jf, "{\n  \"engine\": \"ndjson-fast-c11\",\n  \"variants\": [\n");
        for (int v = 0; v < 9; v++) {
            fprintf(jf, "    {\"name\": "); json_write_str(jf, CENSUS_VARIANTS[v].name);
            fputs(", \"rule\": ", jf); json_write_str(jf, CENSUS_VARIANTS[v].rule);
            fputs(", \"description\": ", jf); json_write_str(jf, CENSUS_VARIANTS[v].desc);
            fprintf(jf, "}%s\n", (v < 8) ? "," : "");
        }
        fprintf(jf, "  ],\n  \"target\": ");
        json_write_str(jf, target_name);
        fprintf(jf, ",\n  \"corpora\": [\n");
    }

    if (target_name && *target_name) {
        const char *src_path = files.items[0];
        const char *tmp_base = getenv("TMPDIR");
        if (!tmp_base || !*tmp_base) tmp_base = "/tmp";
        char td_dir[PATH_MAX];
        snprintf(td_dir, sizeof(td_dir), "%s/l4l-census-XXXXXX", tmp_base);
        if (!mkdtemp(td_dir)) { perror("mkdtemp"); if (jf) fclose(jf); sl_free(&files); return 1; }

        char tslice[PATH_MAX];
        path_join_c(tslice, sizeof(tslice), td_dir, "target.slice.ndjson");
        {
            ExportDB raw_db;
            load_export_ex(&raw_db, src_path, true, true);
            uint32_t td1 = find_decl_by_str(&raw_db, target_name);
            if (!td1) {
                fprintf(stderr, "error: target '%s' not found in %s\n", target_name, src_path);
                free_export(&raw_db);
                (void)rmdir(td_dir);
                if (jf) fclose(jf);
                sl_free(&files);
                return 1;
            }
            uint32_t root = td1 - 1;
            uint64_t sdecls = emit_slice_from_masks(&raw_db, tslice, &root, 1, NULL, NULL, NULL, true);
            free_export(&raw_db);
            printf("[OP-7] Target slice %s: %" PRIu64 " reachable declarations.\n", target_name, sdecls);
        }

        char stem[256], lbl1[512], lbl2[560];
        file_stem_c(src_path, stem, sizeof(stem));
        snprintf(lbl1, sizeof(lbl1), "%s:%s", stem, target_name);

        bool b_before[11] = {0}, b_after[11] = {0};
        uint32_t tot_before = 0, tot_after = 0;
        profile_one_corpus_json_c(jf, lbl1, tslice, src_path, target_name,
                                  base_bin, vbins, jobs, NULL, NULL, b_before, &tot_before);

        OpaquePruneInfo op_info = {0};
        if (opaque_prune) {
            ExportDB bdb;
            load_export_ex(&bdb, tslice, true, true);
            char upper_nd[PATH_MAX];
            int rc_op = run_opaque_pre_prune_c(&bdb, target_name, opaque_prefix, max_opaque_cands,
                                               base_bin, jobs, td_dir, upper_nd, sizeof(upper_nd), &op_info);
            free_export(&bdb);
            if (rc_op != 0) {
                (void)unlink(tslice); (void)rmdir(td_dir);
                if (jf) fclose(jf);
                sl_free(&files);
                return rc_op;
            }
            StrList iface_axs = {0};
            for (size_t i = 0; i < op_info.n_sealed_defs; i++)
                sl_push_unique(&iface_axs, op_info.sealed_defs[i].name);
            if (jf) fputs(",\n", jf);
            snprintf(lbl2, sizeof(lbl2), "%s:%s:opaque-pruned", stem, target_name);
            profile_one_corpus_json_c(jf, lbl2, upper_nd, src_path, target_name,
                                      base_bin, vbins, jobs, &iface_axs, &op_info, b_after, &tot_after);
            sl_free(&iface_axs);
            (void)unlink(upper_nd);
        }

        if (jf) {
            fputs("\n  ]", jf);
            if (opaque_prune) {
                fprintf(jf, ",\n  \"opaque_prune_comparison\": {\n");
                fprintf(jf, "    \"target\": "); json_write_str(jf, target_name); fprintf(jf, ",\n");
                fprintf(jf, "    \"base_slice_decls\": %u,\n", tot_before);
                fprintf(jf, "    \"opaque_upper_decls\": %u,\n", tot_after);
                fprintf(jf, "    \"provider_slice_decls\": %u,\n", op_info.provider_slice_decls);
                fprintf(jf, "    \"sealed_def_count\": %zu,\n", op_info.n_sealed_defs);
                fprintf(jf, "    \"sealed_defs\": [");
                for (size_t i = 0; i < op_info.n_sealed_defs; i++) {
                    fprintf(jf, "%s{\"name\": ", i ? ", " : "");
                    json_write_str(jf, op_info.sealed_defs[i].name);
                    fputs(", \"type_sha256\": ", jf);
                    json_write_str(jf, op_info.sealed_defs[i].type_sha256);
                    fputc('}', jf);
                }
                fprintf(jf, "],\n    \"badges_before\": ");
                json_write_badges_obj(jf, b_before, "    ");
                fprintf(jf, ",\n    \"badges_after_opaque_prune\": ");
                json_write_badges_obj(jf, b_after, "    ");
                fprintf(jf, ",\n    \"badges_unlocked\": [");
                bool first = true;
                for (int i = 0; i < 11; i++) {
                    if (b_after[i] && !b_before[i]) {
                        if (!first) fputs(", ", jf);
                        json_write_str(jf, BADGE_KEYS[i]);
                        first = false;
                    }
                }
                fprintf(jf, "]\n  }");
            }
            fputs("\n}\n", jf);
            fclose(jf);
            printf("[OP-7] Wrote target foundational census to %s.\n", json_out);
        }
        free_opaque_prune_info(&op_info);
        (void)unlink(tslice);
        (void)rmdir(td_dir);
        sl_free(&files);
        return 0;
    }

    for (size_t i = 0; i < files.len; i++) {
        char stem[256];
        file_stem_c(files.items[i], stem, sizeof(stem));
        bool b_cur[11] = {0};
        if (jf && i > 0) fputs(",\n", jf);
        profile_one_corpus_json_c(jf, stem, files.items[i], files.items[i], NULL,
                                  base_bin, vbins, jobs, NULL, NULL, b_cur, NULL);
    }
    if (jf) {
        fputs("\n  ]\n}\n", jf);
        fclose(jf);
        printf("[OP-7] Wrote certified foundational census to %s.\n", json_out);
    }
    sl_free(&files);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "port-plan") == 0) {
        return cmd_port_plan(argc, argv);
    }
    if (argc >= 2 && strcmp(argv[1], "badge") == 0) {
        return cmd_badge(argc, argv);
    }
    if (argc >= 2 && strcmp(argv[1], "census") == 0) {
        return cmd_census(argc, argv);
    }
    if (argc < 3) {
        fprintf(stderr, "usage: ndjson-fast (stats FILE | spine FILE [TOP_N] | slice FILE TARGET[,T2...] OUT.ndjson [--stop-axioms A,B] [--opaque D1,D2] | port-plan FILE [OPTS...] | badge FILE [OPTS...] | census [FILE...] [OPTS...])\n");
        return 1;
    }
    ExportDB db;
    if (strcmp(argv[1], "stats") == 0) {
        load_export(&db, argv[2], false);
        return cmd_stats(&db);
    } else if (strcmp(argv[1], "spine") == 0) {
        int top_n = (argc >= 4) ? atoi(argv[3]) : 30;
        load_export(&db, argv[2], false);
        return cmd_spine(&db, top_n);
    } else if (strcmp(argv[1], "slice") == 0 && argc >= 5) {
        const char *stop = NULL, *opaque = NULL, *stop_file = NULL, *opaque_file = NULL;
        for (int i = 5; i < argc; i++) {
            if (strcmp(argv[i], "--stop-axioms") == 0 && i + 1 < argc) stop = argv[++i];
            else if (strcmp(argv[i], "--opaque") == 0 && i + 1 < argc) opaque = argv[++i];
            else if (strcmp(argv[i], "--stop-axioms-file") == 0 && i + 1 < argc) stop_file = argv[++i];
            else if (strcmp(argv[i], "--opaque-file") == 0 && i + 1 < argc) opaque_file = argv[++i];
        }
        load_export(&db, argv[2], true);
        return cmd_slice(&db, argv[3], argv[4], stop, opaque, stop_file, opaque_file);
    } else if ((strcmp(argv[1], "opaque-candidates") == 0 || strcmp(argv[1], "bottlenecks") == 0) && argc >= 4) {
        int mode = (strcmp(argv[1], "opaque-candidates") == 0) ? 1 : 0;
        const char *stop = NULL, *prefix = NULL, *emit_out = NULL;
        int top_n = 30;
        for (int i = 4; i < argc; i++) {
            if (strcmp(argv[i], "--stop-axioms") == 0 && i + 1 < argc) stop = argv[++i];
            else if (strcmp(argv[i], "--prefix") == 0 && i + 1 < argc) prefix = argv[++i];
            else if (strcmp(argv[i], "--top") == 0 && i + 1 < argc) top_n = atoi(argv[++i]);
            else if (strcmp(argv[i], "--emit-outline") == 0 && i + 1 < argc) emit_out = argv[++i];
        }
        load_export(&db, argv[2], false);
        return cmd_graph_analyze(&db, argv[3], stop, prefix, top_n, mode, emit_out, NULL);
    } else if (strcmp(argv[1], "propose-outline") == 0 && argc >= 5) {
        const char *stop = NULL, *prefix = NULL, *emit_out = argv[4];
        ProposeOpts popts = { 8, 8, 0, false, false };
        for (int i = 5; i < argc; i++) {
            if (strcmp(argv[i], "--stop-axioms") == 0 && i + 1 < argc) stop = argv[++i];
            else if (strcmp(argv[i], "--prefix") == 0 && i + 1 < argc) prefix = argv[++i];
            else if (strcmp(argv[i], "--milestones") == 0 && i + 1 < argc) popts.max_milestones = atoi(argv[++i]);
            else if (strcmp(argv[i], "--max-fan-in") == 0 && i + 1 < argc) popts.max_fan_in = (uint32_t)atoi(argv[++i]);
            else if (strcmp(argv[i], "--min-dom") == 0 && i + 1 < argc) popts.min_dom = (uint32_t)atoi(argv[++i]);
            else if (strcmp(argv[i], "--include-defs") == 0) popts.include_defs = true;
            else if (strcmp(argv[i], "--allow-internal") == 0) popts.allow_internal = true;
        }
        load_export(&db, argv[2], false);
        return cmd_graph_analyze(&db, argv[3], stop, prefix, 0, 2, emit_out, &popts);
    }
    fprintf(stderr, "unknown command: %s\n", argv[1]);
    return 1;
}
