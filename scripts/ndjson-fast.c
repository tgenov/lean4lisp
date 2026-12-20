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
 */
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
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
    ET_STRLIT = 10, ET_MDATA = 11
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

static void load_export(ExportDB *db, const char *path, bool keep_expr_lines) {
    double t0 = now_sec();
    memset(db, 0, sizeof(*db));
    db->has_expr_lines = keep_expr_lines;
    int fd = open(path, O_RDONLY);
    if (fd < 0) { perror(path); exit(1); }
    struct stat st;
    if (fstat(fd, &st) != 0) { perror("fstat"); exit(1); }
    db->size = (size_t)st.st_size;
    db->base = (const char *)mmap(NULL, db->size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (db->base == MAP_FAILED) { perror("mmap"); exit(1); }
    posix_madvise((void *)db->base, db->size, POSIX_MADV_SEQUENTIAL);
    close(fd);

    db->cap_in = 2000000;
    db->names = (NameEntry *)xcalloc(db->cap_in, sizeof(NameEntry));
    db->cap_il = 500000;
    db->levels = (LevelEntry *)xcalloc(db->cap_il, sizeof(LevelEntry));
    db->cap_ie = 100000000;
    db->exprs = (ExprNode *)xcalloc(db->cap_ie, sizeof(ExprNode));
    if (keep_expr_lines) {
        db->expr_line_off = (uint64_t *)xcalloc(db->cap_ie, sizeof(uint64_t));
        db->expr_line_len = (uint32_t *)xcalloc(db->cap_ie, sizeof(uint32_t));
    }
    db->cap_decls = 500000;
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
    fprintf(stderr, "[ndjson-fast] loaded %" PRIu64 " lines in %.2fs (names=%u, levels=%u, exprs=%u, decls=%u)\n",
            line_no, now_sec() - t0, db->max_in, db->max_il, db->max_ie, db->n_decls);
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

static int cmd_slice(ExportDB *db, const char *target_csv, const char *out_path,
                     const char *stop_csv, const char *opaque_csv) {
    double t0 = now_sec();
    uint8_t *need_decl = (uint8_t *)xcalloc(db->n_decls, 1);
    uint8_t *is_stop = (uint8_t *)xcalloc(db->n_decls, 1);
    uint8_t *is_opaque = (uint8_t *)xcalloc(db->n_decls, 1);
    uint8_t *need_ie = (uint8_t *)xcalloc((size_t)db->max_ie + 1, 1);
    uint8_t *need_il = (uint8_t *)xcalloc((size_t)db->max_il + 1, 1);
    uint8_t *need_in = (uint8_t *)xcalloc((size_t)db->max_in + 1, 1);

    uint32_t *dq = (uint32_t *)xmalloc(db->n_decls * sizeof(uint32_t));
    size_t dq_h = 0, dq_t = 0;

    /* Mark stop axioms */
    if (stop_csv && *stop_csv) {
        char *cp = strdup(stop_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (!d1) { fprintf(stderr, "warning: stop-axiom %s not found\n", tok); continue; }
            is_stop[d1 - 1] = 1;
        }
        free(cp);
    }
    /* Mark opaque overrides */
    if (opaque_csv && *opaque_csv) {
        char *cp = strdup(opaque_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (d1) is_opaque[d1 - 1] = 1;
        }
        free(cp);
    }
    /* Seed targets */
    {
        char *cp = strdup(target_csv);
        for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t d1 = find_decl_by_str(db, tok);
            if (!d1) { fprintf(stderr, "error: target %s not found\n", tok); exit(1); }
            if (!need_decl[d1 - 1]) { need_decl[d1 - 1] = 1; dq[dq_t++] = d1 - 1; }
        }
        free(cp);
    }

    uint32_t *estk = (uint32_t *)xmalloc(4096 * sizeof(uint32_t));
    size_t estk_cap = 4096;
    bool saw_nat = false, saw_str = false;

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
        if (_d1 && !need_decl[_d1 - 1]) { need_decl[_d1 - 1] = 1; dq[dq_t++] = _d1 - 1; } \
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
            if (!is_stop[di] && de->val_eid != UINT32_MAX) PUSH_E(de->val_eid);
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
            /* Inductive records also reference "induct", "ctor", "all", "ctors" name ids */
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
    /* For letE binder names */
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

    /* Close name prefix chains */
    for (uint32_t i = 1; i <= db->max_in; i++) {
        if (need_in[i]) mark_name_chain(db, db->names[i].pre, need_in);
    }

    /* Emit kept lines in strict original order: meta, needed in, needed il, needed ie, needed decls */
    FILE *out = fopen(out_path, "wb");
    if (!out) { perror(out_path); exit(1); }
    static char io_buf[1 << 20];
    setvbuf(out, io_buf, _IOFBF, sizeof(io_buf));

    fwrite(db->base + db->meta_off, 1, db->meta_len, out);
    fputc('\n', out);

    uint64_t c_in = 0, c_il = 0, c_ie = 0, c_decl = 0, c_stop = 0;
    for (uint32_t i = 1; i <= db->max_in; i++) {
        if (need_in[i] && db->names[i].line_len) {
            fwrite(db->base + db->names[i].line_off, 1, db->names[i].line_len, out);
            fputc('\n', out); c_in++;
        }
    }
    for (uint32_t i = 1; i <= db->max_il; i++) {
        if (need_il[i] && db->levels[i].line_len) {
            fwrite(db->base + db->levels[i].line_off, 1, db->levels[i].line_len, out);
            fputc('\n', out); c_il++;
        }
    }
    for (uint32_t i = 0; i <= db->max_ie; i++) {
        if (need_ie[i] && db->expr_line_len[i]) {
            fwrite(db->base + db->expr_line_off[i], 1, db->expr_line_len[i], out);
            fputc('\n', out); c_ie++;
        }
    }
    for (uint32_t i = 0; i < db->n_decls; i++) {
        if (!need_decl[i]) continue;
        DeclEntry *de = &db->decls[i];
        if (is_stop[i] && de->kind != DK_IND && de->kind != DK_QUOT) {
            fprintf(out, "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[");
            for (uint32_t j = 0; j < de->uparams_len; j++) {
                if (j > 0) fputc(',', out);
                fprintf(out, "%" PRIu32, db->uparams_pool[de->uparams_off + j]);
            }
            fprintf(out, "],\"name\":%" PRIu32 ",\"type\":%" PRIu32 "}}\n", de->primary_nid, de->type_eid);
            c_stop++;
        } else if (is_opaque[i] && de->kind == DK_DEF) {
            fprintf(out, "{\"opaque\":{\"all\":[%" PRIu32 "],\"isUnsafe\":false,\"levelParams\":[", de->primary_nid);
            for (uint32_t j = 0; j < de->uparams_len; j++) {
                if (j > 0) fputc(',', out);
                fprintf(out, "%" PRIu32, db->uparams_pool[de->uparams_off + j]);
            }
            fprintf(out, "],\"name\":%" PRIu32 ",\"type\":%" PRIu32 ",\"value\":%" PRIu32 "}}\n",
                    de->primary_nid, de->type_eid, de->val_eid);
        } else {
            fwrite(db->base + de->line_off, 1, de->line_len, out);
            fputc('\n', out);
        }
        c_decl++;
    }
    fclose(out);
    printf("SLICE: %u -> %" PRIu64 " decls (%" PRIu64 " stop-axioms, %" PRIu64 " names, %" PRIu64 " levels, %" PRIu64 " exprs) in %.2fs -> %s\n",
           db->n_decls, c_decl, c_stop, c_in, c_il, c_ie, now_sec() - t0, out_path);
    free(estk); free(dq); free(need_decl); free(is_stop); free(is_opaque);
    free(need_ie); free(need_il); free(need_in);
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

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: ndjson-fast (stats FILE | spine FILE [TOP_N] | slice FILE TARGET[,T2...] OUT.ndjson [--stop-axioms A,B] [--opaque D1,D2])\n");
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
        const char *stop = NULL, *opaque = NULL;
        for (int i = 5; i < argc; i++) {
            if (strcmp(argv[i], "--stop-axioms") == 0 && i + 1 < argc) stop = argv[++i];
            else if (strcmp(argv[i], "--opaque") == 0 && i + 1 < argc) opaque = argv[++i];
        }
        load_export(&db, argv[2], true);
        return cmd_slice(&db, argv[3], argv[4], stop, opaque);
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
