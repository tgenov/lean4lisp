/* kc/ref/interp.c -- standalone C11 reference interpreter for KC.
 *
 * Implements doc/design/calculus.md §1-§4 and §10-§11 with zero external
 * libraries (C11 standard library only).  Removes SBCL from the certified
 * trust chain when used for certification.
 *
 * Parts:
 *   (0) Arena, symbol table, tagged values, arbitrary-precision BigInt
 *   (a) Reader (C-1)
 *   (b) Desugaring (§2, C-6)
 *   (c) Static check (§2, C-2..C-6, C-10, C-11)
 *   (d) Explicit-stack CEK machine (§4, §7, C-9, C-12)
 *   (e) Primitives (§3, C-7, C-8)
 *   (f) Canonical printer (§11, C-12)
 *   (g) Strategies S-1 (hash-consing) and S-2 (define-memo) (ADR-016, C-13)
 *   (i) JSON step (C-14, assumption A-JSON)
 *   (h) Command line (matches kc/ref/interp.py)
 */
#include <ctype.h>
#include <inttypes.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#ifdef KC_NATIVE_GENERATED
#include <sys/resource.h>
#endif
#include <time.h>
#include <unistd.h>

#define MAX_JOBS     64
#define MAX_ACTIVE   256
#define BATCH_SIZE   8

#define DEFAULT_FUEL 10000000000LL
#ifndef MAX_SYMS
#ifdef KC_TEST_SMALL_LIMITS
#define MAX_SYMS     4096U
#else
#define MAX_SYMS     (1U << 28)
#endif
#endif
#ifndef MAX_LIMBS
#ifdef KC_TEST_SMALL_LIMITS
#define MAX_LIMBS    64U
#else
#define MAX_LIMBS    (1U << 24)
#endif
#endif
#ifndef MAX_CON_ARITY
#define MAX_CON_ARITY (1U << 20)
#endif
#ifndef HC_LIMIT
#ifdef KC_TEST_SMALL_LIMITS
#define HC_LIMIT     64U
#else
#define HC_LIMIT     2000000U
#endif
#endif
#ifndef HC_CAP
#ifdef KC_TEST_SMALL_LIMITS
#define HC_CAP       64U
#else
#define HC_CAP       (1U << 16)
#endif
#endif
#ifndef HC_LASTING_CAP
#ifdef KC_TEST_SMALL_LIMITS
#define HC_LASTING_CAP 64U
#else
#define HC_LASTING_CAP (1U << 15)
#endif
#endif
#ifndef DRAFT_GC_THRESHOLD
#define DRAFT_GC_THRESHOLD ((GC_THRESHOLD < (128ULL << 20)) ? GC_THRESHOLD : (128ULL << 20))
#endif
#ifndef READ_DRAFT_THRESHOLD
#define READ_DRAFT_THRESHOLD ((GC_THRESHOLD < (16ULL << 20)) ? GC_THRESHOLD : (16ULL << 20))
#endif
#ifndef MEMO_LIMIT
#ifdef KC_TEST_SMALL_LIMITS
#define MEMO_LIMIT   64U
#else
#define MEMO_LIMIT   2000000U
#endif
#endif
#ifndef GC_THRESHOLD
#ifdef KC_TEST_SMALL_LIMITS
#define GC_THRESHOLD (64ULL << 10)
#else
#define GC_THRESHOLD (256ULL << 20)
#endif
#endif
#ifndef READ_CHUNK
#define READ_CHUNK   20000U
#endif

static void fatal_check(const char *msg) {
    fprintf(stderr, "KC fatal invariant/limit: %s\n", msg);
    exit(3);
}
#define CHECK(cond, msg) do { if (!(cond)) fatal_check(msg); } while (0)

static jmp_buf g_err_jmp;
static void fail(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "KC static error: ");
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    va_end(ap);
    longjmp(g_err_jmp, 1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(3); }
    return p;
}
static void *xcalloc(size_t c, size_t n) {
    void *p = calloc(c ? c : 1, n ? n : 1);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(3); }
    return p;
}
static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1);
    if (!q) { fprintf(stderr, "out of memory\n"); exit(3); }
    return q;
}

/* Two bump arenas: g_arena (permanent program/AST) and g_varena (reclaimable runtime values). */
typedef struct ArenaChunk {
    struct ArenaChunk *next;
    size_t cap, used;
    uint8_t data[];
} ArenaChunk;

static ArenaChunk *g_arena = NULL;
static ArenaChunk *g_lasting = NULL;
static size_t g_lasting_bytes = 0;
static ArenaChunk *g_read_lasting = NULL;
static size_t g_read_lasting_bytes = 0;
static _Thread_local ArenaChunk *g_varena = NULL;
static _Thread_local size_t g_vbytes = 0;
static _Thread_local size_t g_gc_threshold = GC_THRESHOLD;
static _Thread_local bool g_no_midrun_gc = false;
static _Thread_local uint32_t g_alloc_pad = 0; /* 0 = parent draft, 1 = lasting/permanent, 2 = worker draft, 3 = reader lasting */

static void *arena_alloc_slow(ArenaChunk **head, size_t n, size_t *counter) {
    size_t cap = n > (1U << 20) ? n : (1U << 20);
    CHECK(cap <= SIZE_MAX - sizeof(ArenaChunk), "arena chunk size overflow");
    ArenaChunk *c = (ArenaChunk *)xmalloc(sizeof(ArenaChunk) + cap);
    c->next = *head;
    c->cap = cap;
    c->used = n;
    *head = c;
    if (counter) *counter += n;
    return c->data;
}
static inline void *arena_alloc(ArenaChunk **head, size_t n, size_t *counter) {
    CHECK(n <= SIZE_MAX - 7U, "arena alloc size overflow");
    n = (n + 7U) & ~(size_t)7U;
    ArenaChunk *h = *head;
    if (h && n <= h->cap - h->used) {
        void *p = h->data + h->used;
        h->used += n;
        if (counter) *counter += n;
        return p;
    }
    return arena_alloc_slow(head, n, counter);
}
static inline void *aalloc(size_t n) { return arena_alloc(&g_arena, n, NULL); }
static inline void *valloc(size_t n) { return arena_alloc(&g_varena, n, &g_vbytes); }
static void arena_free(ArenaChunk *c) {
    while (c) { ArenaChunk *nx = c->next; free(c); c = nx; }
}

/* Free overflow chunks while keeping the head chunk (up to 4 MB) reusable
 * so worker threads avoid repeated mmap/munmap page-fault churn. */
static void arena_reset(ArenaChunk **head) {
    ArenaChunk *c = *head;
    if (!c) return;
    if (c->next) { arena_free(c->next); c->next = NULL; }
    if (c->cap > (4U << 20)) { free(c); *head = NULL; }
    else c->used = 0;
}

/* Hash mixing (splitmix64 finalizer). */
static inline uint64_t mix64(uint64_t h, uint64_t x) {
    h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
    return h ^ (h >> 31);
}

/* =====================================================================
 * (0a) Symbol table
 * ===================================================================== */
typedef struct {
    char *name;
    size_t len;
    uint64_t hash;
    uint64_t con0;
    bool no_hc;
} SymEntry;

static SymEntry *g_syms = NULL;
static uint32_t g_nsyms = 0, g_syms_cap = 0;
static uint32_t *g_sym_ht = NULL;
static uint32_t g_sym_ht_cap = 0;

static uint64_t hash_bytes(const char *s, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint8_t)s[i];
        h *= 1099511628211ULL;
    }
    return h ? h : 1;
}

static void sym_rehash(uint32_t new_cap) {
    uint32_t *ht = (uint32_t *)xmalloc(new_cap * sizeof(uint32_t));
    memset(ht, 0xFF, new_cap * sizeof(uint32_t));
    uint32_t mask = new_cap - 1;
    for (uint32_t id = 0; id < g_nsyms; id++) {
        uint32_t slot = (uint32_t)g_syms[id].hash & mask;
        while (ht[slot] != UINT32_MAX) slot = (slot + 1) & mask;
        ht[slot] = id;
    }
    free(g_sym_ht);
    g_sym_ht = ht;
    g_sym_ht_cap = new_cap;
}

static uint32_t intern_n(const char *s, size_t len) {
    if ((uint64_t)g_nsyms * 2 >= g_sym_ht_cap) {
        CHECK(g_sym_ht_cap <= (1U << 30), "symbol hash table overflow");
        sym_rehash(g_sym_ht_cap ? g_sym_ht_cap * 2 : 256);
    }
    uint64_t h = hash_bytes(s, len);
    uint32_t mask = g_sym_ht_cap - 1;
    uint32_t slot = (uint32_t)h & mask;
    while (g_sym_ht[slot] != UINT32_MAX) {
        uint32_t id = g_sym_ht[slot];
        if (g_syms[id].len == len && memcmp(g_syms[id].name, s, len) == 0) return id;
        slot = (slot + 1) & mask;
    }
    CHECK(g_nsyms < MAX_SYMS, "symbol table limit exceeded");
    if (g_nsyms == g_syms_cap) {
        CHECK(g_syms_cap <= (1U << 30), "symbol array capacity overflow");
        g_syms_cap = g_syms_cap ? g_syms_cap * 2 : 128;
        g_syms = (SymEntry *)xrealloc(g_syms, (size_t)g_syms_cap * sizeof(SymEntry));
    }
    uint32_t id = g_nsyms++;
    CHECK(len < SIZE_MAX, "symbol length overflow");
    char *copy = (char *)aalloc(len + 1);
    memcpy(copy, s, len);
    copy[len] = '\0';
    g_syms[id].name = copy;
    g_syms[id].len = len;
    g_syms[id].hash = h;
    g_syms[id].con0 = 0;
    g_syms[id].no_hc = false;
    g_sym_ht[slot] = id;
    return id;
}

static uint32_t intern(const char *s) { return intern_n(s, strlen(s)); }

/* Pre-interned built-in symbols */
static uint32_t S_FALSE, S_TRUE, S_NIL, S_CONS, S_TYPEERR, S_MATCHFAIL, S_OOF;
static uint32_t S_DATA, S_DEFINE, S_DEF_MEMO, S_LAMBDA, S_CALL, S_LET, S_MATCH, S_ABORT;
static uint32_t S_IF, S_LETSTAR, S_AND, S_OR, S_COND, S_ELSE, S_LIST, S_UNDER;
static uint32_t S_ADD, S_SUB, S_MUL, S_DIV, S_MOD, S_LT, S_EQ, S_EQUAL, S_INTP;
static uint32_t S_JNULL, S_JTRUE, S_JFALSE, S_JINT, S_JSTR, S_JARR, S_JOBJ, S_JBAD, S_JFIELD;
static uint32_t S_CONSTANT_SH, S_THMK_SH, S_SOME_SH, S_SHELVED_BODY;

/* IP-7: In-run theorem-body shelving (single-run in-memory packed DAG bytes). */
typedef struct {
    uint8_t *buf;
    size_t len;
} ShelfBlob;
static bool g_shelve_theorems = false;
static bool g_verify_shelf = false;
static bool g_plain_mode = false;
static ShelfBlob *g_shelf = NULL;
static size_t g_shelf_count = 0, g_shelf_cap = 0;
static size_t g_shelf_bytes = 0;
static size_t g_shelf_unshelved = 0;

/* =====================================================================
 * (0b) Tagged Values & Arbitrary-Precision BigInt
 *
 * Val (uint64_t):
 *   bit 0 == 0: signed 63-bit small int: (int64_t)v >> 1, range [-2^62, 2^62 - 1]
 *   bit 0 == 1: Obj* pointer: (Obj*)(v & ~1ULL) (8-byte aligned)
 *
 * Obj.info:
 *   bits 0..62: structural hash (63-bit)
 *   bit 63:     1 iff value contains a closure at any depth
 * ===================================================================== */
typedef uint64_t Val;

#define SMALL_INT_MIN (-(1LL << 62))
#define SMALL_INT_MAX ((1LL << 62) - 1LL)
#define VAL_IS_SMALL(v) (((v) & 1ULL) == 0ULL)
#define VAL_SMALL(x)    ((Val)((uint64_t)(int64_t)(x) << 1))
#define VAL_TO_SMALL(v) ((int64_t)(v) >> 1)
#define VAL_OBJ(p)      ((Val)((uintptr_t)(p) | 1ULL))
#define VAL_TO_OBJ(v)   ((Obj *)(uintptr_t)((v) & ~1ULL))
#define INFO_CLOSURE_BIT (1ULL << 63)

enum { OBJ_BIGINT = 1, OBJ_CON = 2, OBJ_CLOSURE = 3, OBJ_FWD = 4 };

typedef struct {
    uint8_t  kind;       /* OBJ_BIGINT..OBJ_FWD */
    uint8_t  pad;        /* 0 = parent, 1 = permanent, 2 = worker */
    uint16_t expr_flags; /* 1 = inline Expr bvar_range/fvar_bound valid */
    uint32_t tag;        /* OBJ_CON: ctor sym; OBJ_BIGINT: neg flag (0/1); OBJ_CLOSURE: arity */
    uint32_t len;        /* OBJ_CON: arity; OBJ_BIGINT: nlimbs; OBJ_CLOSURE: ncaps */
    uint32_t meta;       /* low 16 bits = bvar_range, high 16 bits = fvar_bound */
    uint64_t info;
} Obj;

typedef struct {
    Obj hdr;
    uint32_t limbs[];
} BigInt;

typedef struct {
    Obj hdr;
    Val fields[];
} ConObj;

typedef struct Expr Expr;
typedef struct Env {
    struct Env *next;
    struct Env *fwd;
    uint32_t len;
    Val vals[];
} Env;

#ifdef KC_NATIVE_GENERATED
typedef Val (*KcNativeLam)(const Val *caps, const Val *args);
typedef struct {
    Obj hdr; /* hdr.tag = arity, hdr.len = ncaps, hdr.info = INFO_CLOSURE_BIT */
    KcNativeLam fn;
    Val caps[];
} ClosureObj;
#else
typedef struct {
    Obj hdr;
    uint32_t *params;
    Expr *body;
    Env *env;
} ClosureObj;
#endif

static inline bool val_is_int(Val v) {
    return VAL_IS_SMALL(v) || VAL_TO_OBJ(v)->kind == OBJ_BIGINT;
}
static inline bool val_is_con(Val v) {
    return !VAL_IS_SMALL(v) && VAL_TO_OBJ(v)->kind == OBJ_CON;
}
static inline bool val_is_closure(Val v) {
    return !VAL_IS_SMALL(v) && VAL_TO_OBJ(v)->kind == OBJ_CLOSURE;
}
static inline uint64_t val_info(Val v) {
    if (VAL_IS_SMALL(v)) return mix64(0x123456789abcdef0ULL, v) & ~INFO_CLOSURE_BIT;
    return VAL_TO_OBJ(v)->info;
}
static inline bool val_has_closure(Val v) {
    return !VAL_IS_SMALL(v) && ((VAL_TO_OBJ(v)->info & INFO_CLOSURE_BIT) != 0);
}

/* ---- BigInt helpers ---- */
static Val val_from_limbs(int neg, const uint32_t *limbs, uint32_t len) {
    while (len > 0 && limbs[len - 1] == 0) len--;
    if (len == 0) return VAL_SMALL(0);
    CHECK(len <= MAX_LIMBS, "bigint limb limit exceeded");
    if (len <= 2) {
        uint64_t mag = (uint64_t)limbs[0] | (len == 2 ? ((uint64_t)limbs[1] << 32) : 0ULL);
        if (!neg && mag <= (uint64_t)SMALL_INT_MAX) return VAL_SMALL((int64_t)mag);
        if (neg && mag <= (1ULL << 62)) return VAL_SMALL(-(int64_t)mag);
    }
    BigInt *b = (BigInt *)valloc(sizeof(BigInt) + (size_t)len * sizeof(uint32_t));
    b->hdr.kind = OBJ_BIGINT;
    b->hdr.tag = (uint32_t)(neg ? 1 : 0);
    b->hdr.len = len;
    b->hdr.pad = g_alloc_pad;
    memcpy(b->limbs, limbs, (size_t)len * sizeof(uint32_t));
    uint64_t h = mix64(0x5555555555555555ULL, (uint64_t)b->hdr.tag);
    for (uint32_t i = 0; i < len; i++) h = mix64(h, limbs[i]);
    b->hdr.info = h & ~INFO_CLOSURE_BIT;
    return VAL_OBJ(b);
}

static Val val_from_i64(int64_t x) {
    if (x >= SMALL_INT_MIN && x <= SMALL_INT_MAX) return VAL_SMALL(x);
    int neg = x < 0;
    uint64_t mag = neg ? (uint64_t)(-(x + 1)) + 1ULL : (uint64_t)x;
    uint32_t limbs[2] = { (uint32_t)mag, (uint32_t)(mag >> 32) };
    return val_from_limbs(neg, limbs, limbs[1] ? 2 : 1);
}

static void val_to_mag(Val v, int *neg, const uint32_t **limbs, uint32_t *len, uint32_t tmp[2]) {
    if (VAL_IS_SMALL(v)) {
        int64_t x = VAL_TO_SMALL(v);
        if (x == 0) { *neg = 0; *limbs = tmp; *len = 0; return; }
        *neg = x < 0;
        uint64_t mag = *neg ? (uint64_t)(-x) : (uint64_t)x;
        tmp[0] = (uint32_t)mag;
        tmp[1] = (uint32_t)(mag >> 32);
        *limbs = tmp;
        *len = tmp[1] ? 2 : 1;
    } else {
        BigInt *b = (BigInt *)VAL_TO_OBJ(v);
        *neg = (int)b->hdr.tag;
        *limbs = b->limbs;
        *len = b->hdr.len;
    }
}

static int u_cmp(const uint32_t *a, uint32_t al, const uint32_t *b, uint32_t bl) {
    if (al != bl) return al < bl ? -1 : 1;
    for (uint32_t i = al; i-- > 0;) {
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    }
    return 0;
}

static uint32_t *u_add(const uint32_t *a, uint32_t al, const uint32_t *b, uint32_t bl, uint32_t *out_len) {
    uint32_t m = al > bl ? al : bl;
    CHECK(m < MAX_LIMBS, "bigint add limb overflow");
    uint32_t *r = (uint32_t *)xmalloc((size_t)(m + 1) * sizeof(uint32_t));
    uint64_t carry = 0;
    for (uint32_t i = 0; i < m; i++) {
        uint64_t s = carry + (i < al ? a[i] : 0ULL) + (i < bl ? b[i] : 0ULL);
        r[i] = (uint32_t)s;
        carry = s >> 32;
    }
    r[m] = (uint32_t)carry;
    *out_len = m + (carry ? 1 : 0);
    return r;
}

/* Precondition: a >= b */
static uint32_t *u_sub(const uint32_t *a, uint32_t al, const uint32_t *b, uint32_t bl, uint32_t *out_len) {
    uint32_t *r = (uint32_t *)xmalloc((size_t)(al ? al : 1) * sizeof(uint32_t));
    int64_t borrow = 0;
    for (uint32_t i = 0; i < al; i++) {
        int64_t d = (int64_t)a[i] - (i < bl ? (int64_t)b[i] : 0LL) - borrow;
        if (d < 0) { d += (1LL << 32); borrow = 1; } else borrow = 0;
        r[i] = (uint32_t)d;
    }
    uint32_t rl = al;
    while (rl > 0 && r[rl - 1] == 0) rl--;
    *out_len = rl;
    return r;
}

static uint32_t *u_mul(const uint32_t *a, uint32_t al, const uint32_t *b, uint32_t bl, uint32_t *out_len) {
    if (al == 0 || bl == 0) { *out_len = 0; return (uint32_t *)xcalloc(1, sizeof(uint32_t)); }
    CHECK((uint64_t)al + (uint64_t)bl <= (uint64_t)MAX_LIMBS, "bigint mul limb overflow");
    uint32_t rl = al + bl;
    uint32_t *r = (uint32_t *)xcalloc(rl, sizeof(uint32_t));
    for (uint32_t i = 0; i < al; i++) {
        uint64_t carry = 0, ai = a[i];
        for (uint32_t j = 0; j < bl; j++) {
            uint64_t p = ai * b[j] + r[i + j] + carry;
            r[i + j] = (uint32_t)p;
            carry = p >> 32;
        }
        r[i + bl] = (uint32_t)carry;
    }
    while (rl > 0 && r[rl - 1] == 0) rl--;
    *out_len = rl;
    return r;
}

static uint32_t clz32(uint32_t x) {
    uint32_t n = 0;
    if (x == 0) return 32;
    while ((x & 0x80000000U) == 0) { n++; x <<= 1; }
    return n;
}

/* Knuth Algorithm D: unsigned division a = q*b + r, b > 0. */
static void u_divmod(const uint32_t *a, uint32_t al, const uint32_t *b, uint32_t bl,
                     uint32_t **q_out, uint32_t *ql_out, uint32_t **r_out, uint32_t *rl_out) {
    int cmp = u_cmp(a, al, b, bl);
    if (cmp < 0) {
        *q_out = (uint32_t *)xcalloc(1, sizeof(uint32_t)); *ql_out = 0;
        *r_out = (uint32_t *)xmalloc((size_t)(al ? al : 1) * sizeof(uint32_t));
        if (al) memcpy(*r_out, a, (size_t)al * sizeof(uint32_t));
        *rl_out = al;
        return;
    }
    if (bl == 1) {
        uint32_t *q = (uint32_t *)xmalloc((size_t)al * sizeof(uint32_t));
        uint64_t rem = 0, d = b[0];
        for (uint32_t i = al; i-- > 0;) {
            uint64_t cur = (rem << 32) | a[i];
            q[i] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        uint32_t ql = al;
        while (ql > 0 && q[ql - 1] == 0) ql--;
        uint32_t *r = (uint32_t *)xmalloc(sizeof(uint32_t));
        r[0] = (uint32_t)rem;
        *q_out = q; *ql_out = ql;
        *r_out = r; *rl_out = rem ? 1 : 0;
        return;
    }
    uint32_t s = clz32(b[bl - 1]);
    CHECK(al < MAX_LIMBS, "bigint divmod limb overflow");
    uint32_t *u = (uint32_t *)xcalloc((size_t)(al + 1), sizeof(uint32_t));
    uint32_t *v = (uint32_t *)xcalloc((size_t)bl, sizeof(uint32_t));
    if (s > 0) {
        for (uint32_t i = bl - 1; i > 0; i--) v[i] = (b[i] << s) | (b[i - 1] >> (32 - s));
        v[0] = b[0] << s;
        u[al] = a[al - 1] >> (32 - s);
        for (uint32_t i = al - 1; i > 0; i--) u[i] = (a[i] << s) | (a[i - 1] >> (32 - s));
        u[0] = a[0] << s;
    } else {
        memcpy(v, b, (size_t)bl * sizeof(uint32_t));
        memcpy(u, a, (size_t)al * sizeof(uint32_t));
    }
    uint32_t m = al - bl;
    uint32_t *q = (uint32_t *)xcalloc((size_t)(m + 1), sizeof(uint32_t));
    uint64_t vn1 = v[bl - 1], vn2 = v[bl - 2];
    for (int64_t j = (int64_t)m; j >= 0; j--) {
        uint64_t num = ((uint64_t)u[j + bl] << 32) | u[j + bl - 1];
        uint64_t qhat = num / vn1, rhat = num % vn1;
        while (qhat >= (1ULL << 32) || qhat * vn2 > ((rhat << 32) | u[j + bl - 2])) {
            qhat--;
            rhat += vn1;
            if (rhat >= (1ULL << 32)) break;
        }
        int64_t borrow = 0;
        for (uint32_t i = 0; i < bl; i++) {
            uint64_t p = qhat * v[i];
            int64_t t = (int64_t)u[j + i] - borrow - (int64_t)(p & 0xFFFFFFFFULL);
            u[j + i] = (uint32_t)t;
            borrow = (int64_t)(p >> 32) - (t >> 32);
        }
        int64_t t = (int64_t)u[j + bl] - borrow;
        u[j + bl] = (uint32_t)t;
        if (t < 0) {
            qhat--;
            uint64_t carry = 0;
            for (uint32_t i = 0; i < bl; i++) {
                uint64_t sum = (uint64_t)u[j + i] + v[i] + carry;
                u[j + i] = (uint32_t)sum;
                carry = sum >> 32;
            }
            u[j + bl] += (uint32_t)carry;
        }
        q[j] = (uint32_t)qhat;
    }
    uint32_t ql = m + 1;
    while (ql > 0 && q[ql - 1] == 0) ql--;
    uint32_t *r = (uint32_t *)xcalloc((size_t)bl, sizeof(uint32_t));
    if (s > 0) {
        for (uint32_t i = 0; i < bl - 1; i++) r[i] = (u[i] >> s) | (u[i + 1] << (32 - s));
        r[bl - 1] = u[bl - 1] >> s;
    } else {
        memcpy(r, u, (size_t)bl * sizeof(uint32_t));
    }
    uint32_t rl = bl;
    while (rl > 0 && r[rl - 1] == 0) rl--;
    free(u); free(v);
    *q_out = q; *ql_out = ql;
    *r_out = r; *rl_out = rl;
}

static int int_cmp(Val va, Val vb) {
    if (VAL_IS_SMALL(va) && VAL_IS_SMALL(vb)) {
        int64_t a = VAL_TO_SMALL(va), b = VAL_TO_SMALL(vb);
        return (a > b) - (a < b);
    }
    int na, nb; const uint32_t *la, *lb; uint32_t al, bl, ta[2], tb[2];
    val_to_mag(va, &na, &la, &al, ta);
    val_to_mag(vb, &nb, &lb, &bl, tb);
    if (na != nb) return na ? -1 : 1;
    int c = u_cmp(la, al, lb, bl);
    return na ? -c : c;
}

static Val int_add_sub(Val va, Val vb, int sub) {
    if (VAL_IS_SMALL(va) && VAL_IS_SMALL(vb)) {
        int64_t a = VAL_TO_SMALL(va), b = VAL_TO_SMALL(vb);
        int64_t res = sub ? (a - b) : (a + b); /* safe: |a|,|b| <= 2^62, |res| <= 2^63 */
        if (res >= SMALL_INT_MIN && res <= SMALL_INT_MAX) return VAL_SMALL(res);
        /* res is in (-2^63, -2^62) or [2^62, 2^63) - wait: (-2^62) - (2^62 - 1) = -2^63 + 1, safe! */
        return val_from_i64(res);
    }
    int na, nb; const uint32_t *la, *lb; uint32_t al, bl, ta[2], tb[2];
    val_to_mag(va, &na, &la, &al, ta);
    val_to_mag(vb, &nb, &lb, &bl, tb);
    if (sub && bl > 0) nb = !nb;
    uint32_t rl, *r; int rneg;
    if (na == nb) {
        r = u_add(la, al, lb, bl, &rl);
        rneg = na;
    } else {
        int c = u_cmp(la, al, lb, bl);
        if (c == 0) return VAL_SMALL(0);
        if (c > 0) { r = u_sub(la, al, lb, bl, &rl); rneg = na; }
        else       { r = u_sub(lb, bl, la, al, &rl); rneg = nb; }
    }
    Val out = val_from_limbs(rneg, r, rl);
    free(r);
    return out;
}

static Val int_mul(Val va, Val vb) {
    if (VAL_IS_SMALL(va) && VAL_IS_SMALL(vb)) {
        int64_t a = VAL_TO_SMALL(va), b = VAL_TO_SMALL(vb);
        __int128 p = (__int128)a * (__int128)b;
        if (p >= SMALL_INT_MIN && p <= SMALL_INT_MAX) return VAL_SMALL((int64_t)p);
    }
    int na, nb; const uint32_t *la, *lb; uint32_t al, bl, ta[2], tb[2];
    val_to_mag(va, &na, &la, &al, ta);
    val_to_mag(vb, &nb, &lb, &bl, tb);
    uint32_t rl, *r = u_mul(la, al, lb, bl, &rl);
    Val out = val_from_limbs(na ^ nb, r, rl);
    free(r);
    return out;
}

static Val int_divmod(Val va, Val vb, int want_mod) {
    if (VAL_IS_SMALL(va) && VAL_IS_SMALL(vb)) {
        int64_t a = VAL_TO_SMALL(va), b = VAL_TO_SMALL(vb);
        int64_t q = a / b, r = a % b;
        if (r != 0 && ((r < 0) != (b < 0))) { q -= 1; r += b; }
        return want_mod ? val_from_i64(r) : val_from_i64(q);
    }
    int na, nb; const uint32_t *la, *lb; uint32_t al, bl, ta[2], tb[2];
    val_to_mag(va, &na, &la, &al, ta);
    val_to_mag(vb, &nb, &lb, &bl, tb);
    uint32_t *q, ql, *r, rl;
    u_divmod(la, al, lb, bl, &q, &ql, &r, &rl);
    Val out;
    if (na == nb) {
        out = want_mod ? val_from_limbs(nb, r, rl) : val_from_limbs(0, q, ql);
    } else if (rl == 0) {
        out = want_mod ? VAL_SMALL(0) : val_from_limbs(1, q, ql);
    } else if (want_mod) {
        uint32_t ml, *m = u_sub(lb, bl, r, rl, &ml);
        out = val_from_limbs(nb, m, ml);
        free(m);
    } else {
        uint32_t one = 1, ql2, *q2 = u_add(q, ql, &one, 1, &ql2);
        out = val_from_limbs(1, q2, ql2);
        free(q2);
    }
    free(q); free(r);
    return out;
}

static Val parse_int_str(const char *s, size_t len) {
    int neg = 0;
    size_t i = 0;
    if (i < len && s[i] == '-') { neg = 1; i++; }
    while (i < len && s[i] == '0') i++;
    if (i == len) return VAL_SMALL(0);
    if (len - i <= 18) {
        int64_t v = 0;
        for (; i < len; i++) v = v * 10 + (s[i] - '0');
        return val_from_i64(neg ? -v : v);
    }
    size_t cap = (len - i) / 9 + 4;
    uint32_t *limbs = (uint32_t *)xcalloc(cap, sizeof(uint32_t));
    uint32_t nl = 0;
    while (i < len) {
        uint64_t chunk = 0, base = 1;
        for (int k = 0; k < 9 && i < len; k++, i++) { chunk = chunk * 10 + (uint64_t)(s[i] - '0'); base *= 10; }
        uint64_t carry = chunk;
        for (uint32_t j = 0; j < nl; j++) {
            uint64_t v = (uint64_t)limbs[j] * base + carry;
            limbs[j] = (uint32_t)v;
            carry = v >> 32;
        }
        if (carry) {
            CHECK(nl < MAX_LIMBS, "bigint decimal limb limit exceeded");
            limbs[nl++] = (uint32_t)carry;
        }
    }
    Val out = val_from_limbs(neg, limbs, nl);
    free(limbs);
    return out;
}

static void print_int(Val v, FILE *out) {
    if (VAL_IS_SMALL(v)) { fprintf(out, "%" PRId64, VAL_TO_SMALL(v)); return; }
    BigInt *b = (BigInt *)VAL_TO_OBJ(v);
    if (b->hdr.tag) fputc('-', out);
    uint32_t nl = b->hdr.len;
    uint32_t *tmp = (uint32_t *)xmalloc((size_t)nl * sizeof(uint32_t));
    memcpy(tmp, b->limbs, (size_t)nl * sizeof(uint32_t));
    size_t cap = (size_t)nl * 2 + 4, nchunks = 0;
    uint32_t *chunks = (uint32_t *)xmalloc(cap * sizeof(uint32_t));
    while (nl > 0) {
        uint64_t rem = 0;
        for (uint32_t i = nl; i-- > 0;) {
            uint64_t cur = (rem << 32) | tmp[i];
            tmp[i] = (uint32_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        while (nl > 0 && tmp[nl - 1] == 0) nl--;
        if (nchunks == cap) { cap *= 2; chunks = (uint32_t *)xrealloc(chunks, cap * sizeof(uint32_t)); }
        chunks[nchunks++] = (uint32_t)rem;
    }
    if (nchunks == 0) { fputc('0', out); }
    else {
        fprintf(out, "%u", chunks[nchunks - 1]);
        for (size_t i = nchunks - 1; i-- > 0;) fprintf(out, "%09u", chunks[i]);
    }
    free(tmp); free(chunks);
}

/* =====================================================================
 * (g) Strategies S-1 (hash-consing) and S-2 (define-memo)
 * ===================================================================== */
typedef struct {
    ConObj *c;
    uint32_t gen;
} HcEntry;
static _Thread_local HcEntry *g_hc_tab = NULL;
static _Thread_local uint32_t g_hc_gen = 1;
static _Thread_local bool g_hc_dirty = false;
/* Persistent S-1 hash-cons cache for immutable g_lasting (pad == 1) objects.
 * Written strictly when N_ACTIVE() == 0 during gc_drain(dest_pad == 1);
 * read-only while any worker threads are active. */
static ConObj **g_hc_lasting = NULL;

static void hc_init(void) {
    g_hc_tab = (HcEntry *)xcalloc(HC_CAP, sizeof(HcEntry));
    g_hc_gen = 1;
    g_hc_dirty = false;
}

static void init_no_hc_syms(void) {
    const char *no_hc_names[] = {
        "Node", "JObj", "JArr", "Ok", "RdState",
        "Constant", "Declaration", "Check", "Pending", "LocalDecl", "LocalDef",
        "IndType", "IndCtor", "TypeInfo", "CtorInfo", "Block", "GenRec",
        "Some", "MkPair", "Scope"
    };
    for (size_t i = 0; i < sizeof(no_hc_names) / sizeof(no_hc_names[0]); i++) {
        g_syms[intern(no_hc_names[i])].no_hc = true;
    }
}

static Val mk_perm_con(uint32_t sym);

#ifdef KC_NATIVE_GENERATED
static uint32_t S_EX_BVAR, S_EX_FVAR, S_EX_SORT, S_EX_CONST, S_EX_APP, S_EX_LAM, S_EX_PI, S_EX_LET, S_EX_NATLIT, S_EX_STRLIT, S_EX_BYTEARRAYLIT, S_EX_PROJ;
static uint32_t S_NM_ANON, S_NM_STR, S_NM_NUM, S_NM_EXT;
static uint32_t S_ORD_LT, S_ORD_EQ, S_ORD_GT;
static uint32_t S_TR_LEAF, S_TR_NODE, S_OPT_NONE, S_OPT_SOME;
static uint32_t S_LVL_ZERO, S_LVL_SUCC, S_LVL_MAX, S_LVL_IMAX, S_LVL_PARAM;
static uint32_t S_RD_FAST_TBL;
static Val g_val_lt, g_val_eq, g_val_gt, g_val_none, g_val_anon, g_val_zero;
static bool g_ex_syms_init = false;

/* Dense-array fast NDJSON index tables (kc-native only, 0 LOC in kernel KC files). */
#define RD_MAX_DENSE (32U << 20)
typedef struct { uint64_t key; Val val; } RdOvf;
static bool g_rd_active = false;
static Val *g_rd_tbl[3] = { NULL, NULL, NULL };
static size_t g_rd_cap[3] = { 0, 0, 0 };
static size_t g_rd_max[3] = { 0, 0, 0 };
static RdOvf *g_rd_ovf[3] = { NULL, NULL, NULL };
static size_t g_rd_ovf_len[3] = { 0, 0, 0 }, g_rd_ovf_cap[3] = { 0, 0, 0 };

static inline bool rd_key_to_u64(Val name, uint64_t *out) {
    if (!val_is_con(name)) return false;
    ConObj *c = (ConObj *)VAL_TO_OBJ(name);
    if (c->hdr.tag != S_NM_NUM || c->hdr.len != 2) return false;
    if (!val_is_con(c->fields[0]) || VAL_TO_OBJ(c->fields[0])->tag != S_NM_ANON) return false;
    if (!VAL_IS_SMALL(c->fields[1])) return false;
    int64_t i = VAL_TO_SMALL(c->fields[1]);
    if (i < 0) return false;
    *out = (uint64_t)i;
    return true;
}

static inline Val rd_tbl_get(int tid, uint64_t idx) {
    if (idx < g_rd_cap[tid]) return g_rd_tbl[tid][idx];
    for (size_t k = 0; k < g_rd_ovf_len[tid]; k++) {
        if (g_rd_ovf[tid][k].key == idx) return g_rd_ovf[tid][k].val;
    }
    return 0;
}

static inline void rd_tbl_set(int tid, uint64_t idx, Val v) {
    if (idx < RD_MAX_DENSE) {
        if (idx >= g_rd_cap[tid]) {
            size_t nc = g_rd_cap[tid] ? g_rd_cap[tid] : 4096;
            while (nc <= idx) nc *= 2;
            if (nc > RD_MAX_DENSE) nc = RD_MAX_DENSE;
            Val *nt = (Val *)xrealloc(g_rd_tbl[tid], nc * sizeof(Val));
            memset(nt + g_rd_cap[tid], 0, (nc - g_rd_cap[tid]) * sizeof(Val));
            g_rd_tbl[tid] = nt;
            g_rd_cap[tid] = nc;
        }
        g_rd_tbl[tid][idx] = v;
        if (idx + 1 > g_rd_max[tid]) g_rd_max[tid] = (size_t)(idx + 1);
        return;
    }
    for (size_t k = 0; k < g_rd_ovf_len[tid]; k++) {
        if (g_rd_ovf[tid][k].key == idx) { g_rd_ovf[tid][k].val = v; return; }
    }
    if (g_rd_ovf_len[tid] == g_rd_ovf_cap[tid]) {
        g_rd_ovf_cap[tid] = g_rd_ovf_cap[tid] ? g_rd_ovf_cap[tid] * 2 : 16;
        g_rd_ovf[tid] = (RdOvf *)xrealloc(g_rd_ovf[tid], g_rd_ovf_cap[tid] * sizeof(RdOvf));
    }
    g_rd_ovf[tid][g_rd_ovf_len[tid]++] = (RdOvf){ idx, v };
}

static void rd_fast_free(void) {
    for (int t = 0; t < 3; t++) {
        free(g_rd_tbl[t]); g_rd_tbl[t] = NULL; g_rd_cap[t] = g_rd_max[t] = 0;
        free(g_rd_ovf[t]); g_rd_ovf[t] = NULL; g_rd_ovf_len[t] = g_rd_ovf_cap[t] = 0;
    }
    g_rd_active = false;
}

static inline void init_expr_meta_syms(void) {
    S_EX_BVAR = intern("BVar"); S_EX_FVAR = intern("FVar");
    S_EX_SORT = intern("Sort"); S_EX_CONST = intern("Const");
    S_EX_APP  = intern("App");  S_EX_LAM   = intern("Lam");
    S_EX_PI   = intern("Pi");   S_EX_LET   = intern("Let");
    S_EX_NATLIT = intern("NatLit"); S_EX_STRLIT = intern("StrLit"); S_EX_BYTEARRAYLIT = intern("ByteArrayLit");
    S_EX_PROJ = intern("Proj");
    S_NM_ANON = intern("Anon"); S_NM_STR = intern("Str");
    S_NM_NUM  = intern("Num");  S_NM_EXT = intern("Ext");
    S_ORD_LT  = intern("LT");   S_ORD_EQ = intern("EQ"); S_ORD_GT = intern("GT");
    S_TR_LEAF = intern("Leaf"); S_TR_NODE = intern("Node");
    S_OPT_NONE = intern("None"); S_OPT_SOME = intern("Some");
    S_LVL_ZERO = intern("Zero"); S_LVL_SUCC = intern("Succ");
    S_LVL_MAX  = intern("Max");  S_LVL_IMAX = intern("IMax"); S_LVL_PARAM = intern("Param");
    S_RD_FAST_TBL = intern("__RdFastTbl");
    g_val_lt = mk_perm_con(S_ORD_LT);
    g_val_eq = mk_perm_con(S_ORD_EQ);
    g_val_gt = mk_perm_con(S_ORD_GT);
    g_val_none = mk_perm_con(S_OPT_NONE);
    g_val_anon = mk_perm_con(S_NM_ANON);
    g_val_zero = mk_perm_con(S_LVL_ZERO);
    const char *no_hc_names[] = {
        "Node", "JObj", "JArr", "Ok", "RdState",
        "Constant", "Declaration", "Check", "Pending", "LocalDecl", "LocalDef",
        "IndType", "IndCtor", "TypeInfo", "CtorInfo", "Block", "GenRec",
        "Some", "MkPair", "Scope"
    };
    for (size_t i = 0; i < sizeof(no_hc_names) / sizeof(no_hc_names[0]); i++) {
        g_syms[intern(no_hc_names[i])].no_hc = true;
    }
    g_ex_syms_init = true;
}

static inline bool kc_fast_length(Val xs, Val *out) {
    int64_t n = 0;
    for (;;) {
        if (!val_is_con(xs)) return false;
        Obj *o = VAL_TO_OBJ(xs);
        if (o->tag == S_NIL && o->len == 0) { *out = VAL_SMALL(n); return true; }
        if (o->tag != S_CONS || o->len != 2) return false;
        n++;
        xs = ((ConObj *)o)->fields[1];
    }
}

static inline bool kc_fast_nth(Val xs, Val iv, Val *out) {
    if (!VAL_IS_SMALL(iv)) return false;
    int64_t i = VAL_TO_SMALL(iv);
    if (i < 0) return false;
    for (;;) {
        if (!val_is_con(xs)) return false;
        Obj *o = VAL_TO_OBJ(xs);
        if (o->tag != S_CONS || o->len != 2) return false;
        if (i == 0) { *out = ((ConObj *)o)->fields[0]; return true; }
        i--;
        xs = ((ConObj *)o)->fields[1];
    }
}

static inline bool kc_fast_drop(Val nv, Val xs, Val *out) {
    if (!VAL_IS_SMALL(nv)) return false;
    int64_t n = VAL_TO_SMALL(nv);
    if (n < 0) return false;
    while (n > 0) {
        if (!val_is_con(xs)) return false;
        Obj *o = VAL_TO_OBJ(xs);
        if (o->tag == S_NIL && o->len == 0) { *out = xs; return true; }
        if (o->tag != S_CONS || o->len != 2) return false;
        n--;
        xs = ((ConObj *)o)->fields[1];
    }
    *out = xs;
    return true;
}

static Val mk_con(uint32_t sym, uint32_t n, const Val *fields);
static inline bool kc_fast_apply_args(Val f, Val args, Val *out) {
    if (!g_ex_syms_init) return false;
    for (;;) {
        if (!val_is_con(args)) return false;
        Obj *o = VAL_TO_OBJ(args);
        if (o->tag == S_NIL && o->len == 0) { *out = f; return true; }
        if (o->tag != S_CONS || o->len != 2) return false;
        Val pair[2] = { f, ((ConObj *)o)->fields[0] };
        f = mk_con(S_EX_APP, 2, pair);
        args = ((ConObj *)o)->fields[1];
    }
}

static inline Val kc_ord_val(int c) {
    return c < 0 ? g_val_lt : (c > 0 ? g_val_gt : g_val_eq);
}

static inline int kc_name_rank_fast(Val v) {
    if (!val_is_con(v)) return -1;
    Obj *o = VAL_TO_OBJ(v);
    if (o->tag == S_NM_ANON && o->len == 0) return 0;
    if (o->tag == S_NM_STR  && o->len == 2) return 1;
    if (o->tag == S_NM_NUM  && o->len == 2) return 2;
    if (o->tag == S_NM_EXT  && o->len == 1) return 3;
    return -1;
}

static inline bool kc_fast_codepoints_cmp(Val a, Val b, int *out) {
    for (;;) {
        if (a == b && val_is_con(a) && (VAL_TO_OBJ(a)->tag == S_NIL || VAL_TO_OBJ(a)->tag == S_CONS)) {
            *out = 0; return true;
        }
        if (!val_is_con(a) || !val_is_con(b)) return false;
        Obj *oa = VAL_TO_OBJ(a), *ob = VAL_TO_OBJ(b);
        bool anil = (oa->tag == S_NIL && oa->len == 0);
        bool bnil = (ob->tag == S_NIL && ob->len == 0);
        if (anil && bnil) { *out = 0; return true; }
        if (anil) { *out = -1; return true; }
        if (bnil) { *out = 1; return true; }
        if (oa->tag != S_CONS || oa->len != 2 || ob->tag != S_CONS || ob->len != 2) return false;
        ConObj *ca = (ConObj *)oa, *cb = (ConObj *)ob;
        Val x = ca->fields[0], y = cb->fields[0];
        if (x != y) {
            if (!val_is_int(x) || !val_is_int(y)) return false;
            int c = int_cmp(x, y);
            if (c != 0) { *out = c; return true; }
        }
        a = ca->fields[1];
        b = cb->fields[1];
    }
}

static inline bool kc_fast_name_cmp(Val a, Val b, int *out) {
    for (;;) {
        int ra = kc_name_rank_fast(a);
        if (ra < 0) return false;
        if (a == b) { *out = 0; return true; }
        int rb = kc_name_rank_fast(b);
        if (rb < 0) return false;
        if (ra != rb) { *out = (ra < rb) ? -1 : 1; return true; }
        if (ra == 0) { *out = 0; return true; }
        ConObj *ca = (ConObj *)VAL_TO_OBJ(a), *cb = (ConObj *)VAL_TO_OBJ(b);
        if (ra == 3) { /* Ext */
            a = ca->fields[0]; b = cb->fields[0];
            continue;
        }
        if (ra == 2) { /* Num: compare k vs m first, then prefix */
            Val k = ca->fields[1], m = cb->fields[1];
            if (k != m) {
                if (!val_is_int(k) || !val_is_int(m)) return false;
                int c = int_cmp(k, m);
                if (c != 0) { *out = c; return true; }
            }
            a = ca->fields[0]; b = cb->fields[0];
            continue;
        }
        /* Str: compare codepoints first, then prefix */
        int c = 0;
        if (!kc_fast_codepoints_cmp(ca->fields[1], cb->fields[1], &c)) return false;
        if (c != 0) { *out = c; return true; }
        a = ca->fields[0]; b = cb->fields[0];
    }
}

static inline bool kc_fast_tree_lookup(Val t, Val name, Val *out) {
    if (!g_ex_syms_init) return false;
    if (g_rd_active && val_is_con(t) && VAL_TO_OBJ(t)->tag == S_RD_FAST_TBL) {
        int tid = (int)VAL_TO_SMALL(((ConObj *)VAL_TO_OBJ(t))->fields[0]);
        uint64_t idx = 0;
        if (!rd_key_to_u64(name, &idx)) return false;
        Val v = rd_tbl_get(tid, idx);
        *out = v ? mk_con(S_OPT_SOME, 1, &v) : g_val_none;
        return true;
    }
    for (;;) {
        if (!val_is_con(t)) return false;
        Obj *o = VAL_TO_OBJ(t);
        if (o->tag == S_TR_LEAF && o->len == 0) { *out = g_val_none; return true; }
        if (o->tag != S_TR_NODE || o->len != 5) return false;
        ConObj *nd = (ConObj *)o;
        int c = 0;
        if (!kc_fast_name_cmp(name, nd->fields[2], &c)) return false;
        if (c < 0) { t = nd->fields[1]; }
        else if (c > 0) { t = nd->fields[4]; }
        else { *out = mk_con(S_OPT_SOME, 1, &nd->fields[3]); return true; }
    }
}
static inline bool kc_fast_tree_insert(Val t, Val name, Val val, Val *out) {
    if (g_rd_active && val_is_con(t) && VAL_TO_OBJ(t)->tag == S_RD_FAST_TBL) {
        int tid = (int)VAL_TO_SMALL(((ConObj *)VAL_TO_OBJ(t))->fields[0]);
        uint64_t idx = 0;
        if (rd_key_to_u64(name, &idx)) {
            rd_tbl_set(tid, idx, val);
            *out = t;
            return true;
        }
    }
    return false;
}
static inline void fill_expr_meta(ConObj *c, uint32_t sym, uint32_t n, const Val *fields) {
    c->hdr.expr_flags = 0;
    c->hdr.meta = 0;
    if (!g_ex_syms_init) return;
    if (sym == S_EX_SORT || sym == S_EX_CONST || sym == S_EX_NATLIT || sym == S_EX_STRLIT || sym == S_EX_BYTEARRAYLIT) {
        c->hdr.expr_flags = 1;
        return;
    }
    if (sym == S_EX_BVAR && n == 1) {
        if (VAL_IS_SMALL(fields[0])) {
            int64_t i = VAL_TO_SMALL(fields[0]);
            if (i >= 0 && i < 65534) {
                c->hdr.meta = (uint32_t)(i + 1);
                c->hdr.expr_flags = 1;
            }
        }
        return;
    }
    if (sym == S_EX_FVAR && n == 1) {
        if (VAL_IS_SMALL(fields[0])) {
            int64_t k = VAL_TO_SMALL(fields[0]);
            if (k >= 0 && k < 65534) {
                c->hdr.meta = ((uint32_t)(k + 1)) << 16;
                c->hdr.expr_flags = 1;
            }
        }
        return;
    }
    if (sym == S_EX_APP && n == 2) {
        if (val_is_con(fields[0]) && val_is_con(fields[1])) {
            Obj *o0 = VAL_TO_OBJ(fields[0]), *o1 = VAL_TO_OBJ(fields[1]);
            if (o0->expr_flags == 1 && o1->expr_flags == 1) {
                uint32_t bv0 = o0->meta & 0xFFFFU, bv1 = o1->meta & 0xFFFFU;
                uint32_t fv0 = o0->meta >> 16,     fv1 = o1->meta >> 16;
                c->hdr.meta = (bv0 > bv1 ? bv0 : bv1) | ((fv0 > fv1 ? fv0 : fv1) << 16);
                c->hdr.expr_flags = 1;
            }
        }
        return;
    }
    if ((sym == S_EX_LAM || sym == S_EX_PI) && n == 2) {
        if (val_is_con(fields[0]) && val_is_con(fields[1])) {
            Obj *o0 = VAL_TO_OBJ(fields[0]), *o1 = VAL_TO_OBJ(fields[1]);
            if (o0->expr_flags == 1 && o1->expr_flags == 1) {
                uint32_t bv0 = o0->meta & 0xFFFFU, bv1 = o1->meta & 0xFFFFU;
                if (bv1 > 0) bv1--;
                uint32_t fv0 = o0->meta >> 16, fv1 = o1->meta >> 16;
                c->hdr.meta = (bv0 > bv1 ? bv0 : bv1) | ((fv0 > fv1 ? fv0 : fv1) << 16);
                c->hdr.expr_flags = 1;
            }
        }
        return;
    }
    if (sym == S_EX_LET && n == 3) {
        if (val_is_con(fields[0]) && val_is_con(fields[1]) && val_is_con(fields[2])) {
            Obj *o0 = VAL_TO_OBJ(fields[0]), *o1 = VAL_TO_OBJ(fields[1]), *o2 = VAL_TO_OBJ(fields[2]);
            if (o0->expr_flags == 1 && o1->expr_flags == 1 && o2->expr_flags == 1) {
                uint32_t bv0 = o0->meta & 0xFFFFU, bv1 = o1->meta & 0xFFFFU, bv2 = o2->meta & 0xFFFFU;
                if (bv2 > 0) bv2--;
                uint32_t bv = bv0 > bv1 ? bv0 : bv1;
                if (bv2 > bv) bv = bv2;
                uint32_t fv0 = o0->meta >> 16, fv1 = o1->meta >> 16, fv2 = o2->meta >> 16;
                uint32_t fv = fv0 > fv1 ? fv0 : fv1;
                if (fv2 > fv) fv = fv2;
                c->hdr.meta = bv | (fv << 16);
                c->hdr.expr_flags = 1;
            }
        }
        return;
    }
    if (sym == S_EX_PROJ && n == 3) {
        if (val_is_con(fields[2])) {
            Obj *o2 = VAL_TO_OBJ(fields[2]);
            if (o2->expr_flags == 1) {
                c->hdr.meta = o2->meta;
                c->hdr.expr_flags = 1;
            }
        }
    }
}
#endif

static Val mk_con(uint32_t sym, uint32_t n, const Val *fields) {
    if (n == 0) {
        Val v = g_syms[sym].con0;
        if (v) return v;
        v = mk_perm_con(sym);
        g_syms[sym].con0 = v;
        return v;
    }
    CHECK(n <= MAX_CON_ARITY, "constructor arity limit exceeded");
#ifdef KC_NATIVE_GENERATED
    uint64_t h = g_syms[sym].hash ^ 0x9e3779b97f4a7c15ULL;
    uint64_t cbit = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint64_t fi = val_info(fields[i]);
        h = (h ^ fi) * 0x9e3779b97f4a7c15ULL;
        cbit |= (fi & INFO_CLOSURE_BIT);
    }
    h ^= h >> 32;
#else
    uint64_t h = mix64(0x9e3779b97f4a7c15ULL, g_syms[sym].hash);
    uint64_t cbit = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint64_t fi = val_info(fields[i]);
        h = mix64(h, fi);
        cbit |= (fi & INFO_CLOSURE_BIT);
    }
#endif
    uint64_t info = (h & ~INFO_CLOSURE_BIT) | cbit;
    if (g_plain_mode || g_syms[sym].no_hc) {
        ConObj *c = (ConObj *)valloc(sizeof(ConObj) + (size_t)n * sizeof(Val));
        c->hdr.kind = OBJ_CON;
        c->hdr.tag = sym;
        c->hdr.len = n;
        c->hdr.pad = (uint8_t)g_alloc_pad;
        c->hdr.info = info;
#ifdef KC_NATIVE_GENERATED
        fill_expr_meta(c, sym, n, fields);
#else
        c->hdr.expr_flags = 0;
        c->hdr.meta = 0;
#endif
        for (uint32_t i = 0; i < n; i++) c->fields[i] = fields[i];
        return VAL_OBJ(c);
    }
    uint32_t slot = (uint32_t)info & (HC_CAP - 1);
    HcEntry *e = &g_hc_tab[slot];
    if (e->gen == g_hc_gen) {
        ConObj *c = e->c;
        if (c->hdr.info == info && c->hdr.tag == sym && c->hdr.len == n) {
            bool eq = true;
            for (uint32_t i = 0; i < n; i++) {
                if (c->fields[i] != fields[i]) { eq = false; break; }
            }
            if (eq) return VAL_OBJ(c);
        }
    }
#ifndef KC_NATIVE_GENERATED
    if (g_hc_lasting) {
        ConObj *lc = g_hc_lasting[(uint32_t)info & (HC_LASTING_CAP - 1)];
        if (lc && lc->hdr.info == info && lc->hdr.tag == sym && lc->hdr.len == n) {
            bool eq = true;
            for (uint32_t i = 0; i < n; i++) {
                if (lc->fields[i] != fields[i]) { eq = false; break; }
            }
            if (eq) return VAL_OBJ(lc);
        }
    }
#endif
    ConObj *c = (ConObj *)valloc(sizeof(ConObj) + (size_t)n * sizeof(Val));
    c->hdr.kind = OBJ_CON;
    c->hdr.tag = sym;
    c->hdr.len = n;
    c->hdr.pad = (uint8_t)g_alloc_pad;
    c->hdr.info = info;
#ifdef KC_NATIVE_GENERATED
    fill_expr_meta(c, sym, n, fields);
#else
    c->hdr.expr_flags = 0;
    c->hdr.meta = 0;
#endif
    for (uint32_t i = 0; i < n; i++) c->fields[i] = fields[i];
    e->c = c;
    e->gen = g_hc_gen;
    g_hc_dirty = true;
    return VAL_OBJ(c);
}

static Val g_val_false, g_val_true, g_val_nil, g_val_typeerr, g_val_matchfail, g_val_oof;
static Val mk_perm_con(uint32_t sym) {
    if (g_syms[sym].con0) return g_syms[sym].con0;
    ConObj *c = (ConObj *)aalloc(sizeof(ConObj));
    c->hdr.kind = OBJ_CON;
    c->hdr.tag = sym;
    c->hdr.len = 0;
    c->hdr.pad = 1; /* permanent: never moved by gc_collect */
    c->hdr.expr_flags = 0;
    c->hdr.meta = 0;
    c->hdr.info = mix64(0x9e3779b97f4a7c15ULL, g_syms[sym].hash) & ~INFO_CLOSURE_BIT;
    Val v = VAL_OBJ(c);
    g_syms[sym].con0 = v;
    return v;
}

static void hc_insert_existing(ConObj *c) {
    if (g_plain_mode || g_syms[c->hdr.tag].no_hc) return;
    if (c->hdr.pad == 1 && g_hc_lasting) {
        g_hc_lasting[(uint32_t)c->hdr.info & (HC_LASTING_CAP - 1)] = c;
    }
    HcEntry *e = &g_hc_tab[(uint32_t)c->hdr.info & (HC_CAP - 1)];
    e->c = c;
    e->gen = g_hc_gen;
    g_hc_dirty = true;
}

static void hc_reseed_builtins(void) {
    if (g_hc_dirty) {
        g_hc_gen++;
        if (g_hc_gen == 0) {
            memset(g_hc_tab, 0, HC_CAP * sizeof(HcEntry));
            g_hc_gen = 1;
        }
        g_hc_dirty = false;
    }
}

static void memo_clear(void);

typedef struct {
    ArenaChunk *new_arena;
    size_t new_bytes;
    uint8_t dest_pad;
    uint8_t copy_mask;
    ConObj **con_wk; size_t con_len, con_cap;
    ClosureObj **cl_wk; size_t cl_len, cl_cap;
    Env **env_wk; size_t env_len, env_cap;
} GcState;

static Val gc_copy_one(Val v, GcState *gs) {
    if (VAL_IS_SMALL(v)) return v;
    Obj *o = VAL_TO_OBJ(v);
    uint8_t mask = gs->copy_mask ? gs->copy_mask : (uint8_t)(1U << g_alloc_pad);
    if (((1U << o->pad) & mask) == 0) return v;
    if (o->kind == OBJ_FWD) return (Val)o->info;
    if (o->kind == OBJ_BIGINT) {
        size_t sz = sizeof(BigInt) + (size_t)o->len * sizeof(uint32_t);
        BigInt *nb = (BigInt *)arena_alloc(&gs->new_arena, sz, &gs->new_bytes);
        memcpy(nb, o, sz);
        nb->hdr.pad = gs->dest_pad;
        Val nv = VAL_OBJ(nb);
        o->kind = OBJ_FWD;
        o->info = nv;
        return nv;
    }
    if (o->kind == OBJ_CON) {
        size_t sz = sizeof(ConObj) + (size_t)o->len * sizeof(Val);
        ConObj *nc = (ConObj *)arena_alloc(&gs->new_arena, sz, &gs->new_bytes);
        memcpy(nc, o, sz);
        nc->hdr.pad = gs->dest_pad;
        Val nv = VAL_OBJ(nc);
        o->kind = OBJ_FWD;
        o->info = nv;
        if (gs->con_len == gs->con_cap) {
            gs->con_cap = gs->con_cap ? gs->con_cap * 2 : 1024;
            gs->con_wk = (ConObj **)xrealloc(gs->con_wk, gs->con_cap * sizeof(ConObj *));
        }
        gs->con_wk[gs->con_len++] = nc;
        return nv;
    }
    if (o->kind == OBJ_CLOSURE) {
#ifdef KC_NATIVE_GENERATED
        size_t sz = sizeof(ClosureObj) + (size_t)o->len * sizeof(Val);
        ClosureObj *ncl = (ClosureObj *)arena_alloc(&gs->new_arena, sz, &gs->new_bytes);
        memcpy(ncl, o, sz);
#else
        ClosureObj *ncl = (ClosureObj *)arena_alloc(&gs->new_arena, sizeof(ClosureObj), &gs->new_bytes);
        memcpy(ncl, o, sizeof(ClosureObj));
#endif
        ncl->hdr.pad = gs->dest_pad;
        Val nv = VAL_OBJ(ncl);
        o->kind = OBJ_FWD;
        o->info = nv;
        if (gs->cl_len == gs->cl_cap) {
            gs->cl_cap = gs->cl_cap ? gs->cl_cap * 2 : 256;
            gs->cl_wk = (ClosureObj **)xrealloc(gs->cl_wk, gs->cl_cap * sizeof(ClosureObj *));
        }
        gs->cl_wk[gs->cl_len++] = ncl;
        return nv;
    }
    return v;
}

#ifndef KC_NATIVE_GENERATED
static Env *gc_copy_env(Env *e, GcState *gs) {
    if (!e) return NULL;
    if (e->fwd) return e->fwd;
    Env *head = NULL, *prev = NULL;
    while (e && !e->fwd) {
        size_t sz = sizeof(Env) + (size_t)e->len * sizeof(Val);
        Env *ne = (Env *)arena_alloc(&gs->new_arena, sz, &gs->new_bytes);
        ne->next = NULL;
        ne->fwd = NULL;
        ne->len = e->len;
        memcpy(ne->vals, e->vals, (size_t)e->len * sizeof(Val));
        e->fwd = ne;
        if (gs->env_len == gs->env_cap) {
            gs->env_cap = gs->env_cap ? gs->env_cap * 2 : 1024;
            gs->env_wk = (Env **)xrealloc(gs->env_wk, gs->env_cap * sizeof(Env *));
        }
        gs->env_wk[gs->env_len++] = ne;
        if (!head) head = ne;
        if (prev) prev->next = ne;
        prev = ne;
        e = e->next;
    }
    if (prev && e) prev->next = e->fwd;
    return head;
}
#endif

static inline Val shelf_deref(Val v) {
    while (!VAL_IS_SMALL(v) && VAL_TO_OBJ(v)->kind == OBJ_FWD) v = VAL_TO_OBJ(v)->info;
    return v;
}

static void shelf_put_uvar(uint8_t **buf, size_t *len, size_t *cap, uint64_t n) {
    for (;;) {
        if (*len >= *cap) {
            *cap = *cap ? (*cap * 2) : 256;
            *buf = (uint8_t *)xrealloc(*buf, *cap);
        }
        uint8_t b = (uint8_t)(n & 0x7FU);
        n >>= 7;
        if (n == 0) { (*buf)[(*len)++] = b; return; }
        (*buf)[(*len)++] = (uint8_t)(b | 0x80U);
    }
}

static uint64_t shelf_get_uvar(const uint8_t *buf, size_t len, size_t *pos) {
    uint64_t acc = 0;
    unsigned shift = 0;
    for (;;) {
        CHECK(*pos < len, "shelf truncated uvarint");
        uint8_t b = buf[(*pos)++];
        acc |= ((uint64_t)(b & 0x7FU)) << shift;
        if ((b & 0x80U) == 0) return acc;
        shift += 7;
        CHECK(shift < 64, "shelf uvarint overflow");
    }
}

typedef struct { Val key; uint32_t id; } ShelfMapEnt;
typedef struct { Val v; uint32_t next_child; } ShelfFrame;

static bool shelf_map_find(const ShelfMapEnt *ht, size_t mask, Val key, uint32_t *out) {
    size_t slot = (size_t)mix64(0x9e3779b97f4a7c15ULL, (uint64_t)key) & mask;
    while (ht[slot].key != 0) {
        if (ht[slot].key == key) { *out = ht[slot].id; return true; }
        slot = (slot + 1) & mask;
    }
    return false;
}

static void shelf_map_put(ShelfMapEnt **ht_p, size_t *cap_p, size_t *cnt_p, Val key, uint32_t id) {
    if ((*cnt_p + 1) * 2 >= *cap_p) {
        size_t ocap = *cap_p, ncap = ocap ? (ocap * 2) : 64;
        ShelfMapEnt *oht = *ht_p;
        ShelfMapEnt *nht = (ShelfMapEnt *)xcalloc(ncap, sizeof(ShelfMapEnt));
        size_t mask = ncap - 1;
        for (size_t i = 0; i < ocap; i++) {
            if (oht[i].key != 0) {
                size_t s = (size_t)mix64(0x9e3779b97f4a7c15ULL, (uint64_t)oht[i].key) & mask;
                while (nht[s].key != 0) s = (s + 1) & mask;
                nht[s] = oht[i];
            }
        }
        free(oht);
        *ht_p = nht;
        *cap_p = ncap;
    }
    size_t mask = *cap_p - 1;
    size_t s = (size_t)mix64(0x9e3779b97f4a7c15ULL, (uint64_t)key) & mask;
    while ((*ht_p)[s].key != 0) s = (s + 1) & mask;
    (*ht_p)[s].key = key;
    (*ht_p)[s].id = id;
    (*cnt_p)++;
}

static Val shelf_unpack(size_t sid);

static bool shelf_equal_fwd(Val a, Val b) {
    a = shelf_deref(a); b = shelf_deref(b);
    if (a == b) return true;
    typedef struct { Val x, y; } Pair;
    size_t cap = 64, top = 0;
    Pair *stk = (Pair *)xmalloc(cap * sizeof(Pair));
    stk[top++] = (Pair){ a, b };
    bool ok = true;
    while (top > 0) {
        Pair p = stk[--top];
        Val x = shelf_deref(p.x), y = shelf_deref(p.y);
        if (x == y) continue;
        if (VAL_IS_SMALL(x) || VAL_IS_SMALL(y)) { ok = false; break; }
        Obj *ox = VAL_TO_OBJ(x), *oy = VAL_TO_OBJ(y);
        if (ox->kind != oy->kind || ox->tag != oy->tag || ox->len != oy->len) { ok = false; break; }
        if (ox->kind == OBJ_BIGINT) {
            if (memcmp(((BigInt *)ox)->limbs, ((BigInt *)oy)->limbs, (size_t)ox->len * sizeof(uint32_t)) != 0) {
                ok = false; break;
            }
        } else if (ox->kind == OBJ_CON) {
            ConObj *cx = (ConObj *)ox, *cy = (ConObj *)oy;
            if (top + ox->len > cap) {
                while (top + ox->len > cap) cap *= 2;
                stk = (Pair *)xrealloc(stk, cap * sizeof(Pair));
            }
            for (uint32_t i = 0; i < ox->len; i++) stk[top++] = (Pair){ cx->fields[i], cy->fields[i] };
        } else {
            ok = false; break;
        }
    }
    free(stk);
    return ok;
}

static size_t shelf_pack(Val root) {
    root = shelf_deref(root);
    ShelfMapEnt *ht = (ShelfMapEnt *)xcalloc(64, sizeof(ShelfMapEnt));
    size_t ht_cap = 64, ht_cnt = 0;
    uint8_t *body = NULL;
    size_t blen = 0, bcap = 0;
    uint32_t nnodes = 0;

    size_t fcap = 64, ftop = 0;
    ShelfFrame *fstk = (ShelfFrame *)xmalloc(fcap * sizeof(ShelfFrame));
    fstk[ftop++] = (ShelfFrame){ root, 0 };

    while (ftop > 0) {
        ShelfFrame *fr = &fstk[ftop - 1];
        Val v = shelf_deref(fr->v);
        if (VAL_IS_SMALL(v)) {
            int64_t x = VAL_TO_SMALL(v);
            uint64_t zz = ((uint64_t)x << 1) ^ (uint64_t)(x >> 63);
            shelf_put_uvar(&body, &blen, &bcap, 0);
            shelf_put_uvar(&body, &blen, &bcap, zz);
            nnodes++;
            ftop--;
            continue;
        }
        uint32_t existing = 0;
        if (shelf_map_find(ht, ht_cap - 1, v, &existing)) {
            ftop--;
            continue;
        }
        Obj *o = VAL_TO_OBJ(v);
        if (o->kind == OBJ_BIGINT) {
            BigInt *bi = (BigInt *)o;
            shelf_put_uvar(&body, &blen, &bcap, 1);
            shelf_put_uvar(&body, &blen, &bcap, bi->hdr.tag);
            shelf_put_uvar(&body, &blen, &bcap, bi->hdr.len);
            for (uint32_t i = 0; i < bi->hdr.len; i++) shelf_put_uvar(&body, &blen, &bcap, bi->limbs[i]);
            shelf_map_put(&ht, &ht_cap, &ht_cnt, v, nnodes++);
            ftop--;
            continue;
        }
        CHECK(o->kind == OBJ_CON, "shelf_pack: unexpected closure in theorem body");
        ConObj *c = (ConObj *)o;
        if (fr->next_child < c->hdr.len) {
            Val ch = shelf_deref(c->fields[fr->next_child++]);
            if (!VAL_IS_SMALL(ch)) {
                uint32_t cid = 0;
                if (!shelf_map_find(ht, ht_cap - 1, ch, &cid)) {
                    if (ftop == fcap) { fcap *= 2; fstk = (ShelfFrame *)xrealloc(fstk, fcap * sizeof(ShelfFrame)); }
                    fstk[ftop++] = (ShelfFrame){ ch, 0 };
                }
            }
            continue;
        }
        /* All children emitted; emit this ConObj. */
        shelf_put_uvar(&body, &blen, &bcap, 2);
        shelf_put_uvar(&body, &blen, &bcap, c->hdr.tag);
        shelf_put_uvar(&body, &blen, &bcap, c->hdr.len);
        for (uint32_t i = 0; i < c->hdr.len; i++) {
            Val ch = shelf_deref(c->fields[i]);
            if (VAL_IS_SMALL(ch)) {
                /* Tag 0x1 = inline small int child, 0x0 = node id reference */
                int64_t x = VAL_TO_SMALL(ch);
                uint64_t zz = ((uint64_t)x << 1) ^ (uint64_t)(x >> 63);
                shelf_put_uvar(&body, &blen, &bcap, 1);
                shelf_put_uvar(&body, &blen, &bcap, zz);
            } else {
                uint32_t cid = 0;
                bool ok = shelf_map_find(ht, ht_cap - 1, ch, &cid);
                CHECK(ok, "shelf_pack: missing child id");
                shelf_put_uvar(&body, &blen, &bcap, 0);
                shelf_put_uvar(&body, &blen, &bcap, cid);
            }
        }
        shelf_map_put(&ht, &ht_cap, &ht_cnt, v, nnodes++);
        ftop--;
    }

    uint8_t *hdr = NULL;
    size_t hlen = 0, hcap = 0;
    shelf_put_uvar(&hdr, &hlen, &hcap, nnodes);
    uint8_t *final_buf = (uint8_t *)xmalloc(hlen + blen);
    memcpy(final_buf, hdr, hlen);
    if (blen) memcpy(final_buf + hlen, body, blen);
    free(hdr); free(body); free(ht); free(fstk);

    if (g_shelf_count == g_shelf_cap) {
        g_shelf_cap = g_shelf_cap ? (g_shelf_cap * 2) : 256;
        g_shelf = (ShelfBlob *)xrealloc(g_shelf, g_shelf_cap * sizeof(ShelfBlob));
    }
    size_t sid = g_shelf_count++;
    g_shelf[sid].buf = final_buf;
    g_shelf[sid].len = hlen + blen;
    g_shelf_bytes += hlen + blen;

#if defined(KC_SAN_CHECKS) || defined(__SANITIZE_ADDRESS__)
    {
        /* Do not insert round-trip verification nodes (allocated in the old
         * draft arena about to be freed by gc_finish) into g_hc_tab! */
        bool saved_plain = g_plain_mode;
        g_plain_mode = true;
        Val unpacked = shelf_unpack(sid);
        g_plain_mode = saved_plain;
        CHECK(shelf_equal_fwd(unpacked, root), "C shelf round-trip mismatch");
    }
#else
    if (g_verify_shelf) {
        bool saved_plain = g_plain_mode;
        g_plain_mode = true;
        Val unpacked = shelf_unpack(sid);
        g_plain_mode = saved_plain;
        CHECK(shelf_equal_fwd(unpacked, root), "C shelf round-trip mismatch");
    }
#endif
    return sid;
}

static Val shelf_unpack(size_t sid) {
    CHECK(sid < g_shelf_count, "shelf_unpack: invalid shelf id");
    const uint8_t *buf = g_shelf[sid].buf;
    size_t len = g_shelf[sid].len;
    size_t pos = 0;
    uint32_t nnodes = (uint32_t)shelf_get_uvar(buf, len, &pos);
    CHECK(nnodes > 0, "shelf_unpack: empty blob");
    Val *nodes = (Val *)xmalloc((size_t)nnodes * sizeof(Val));
    Val small_fields[16];
    Val *heap_fields = NULL;
    size_t heap_fcap = 0;
    for (uint32_t i = 0; i < nnodes; i++) {
        uint64_t tag = shelf_get_uvar(buf, len, &pos);
        if (tag == 0) {
            uint64_t zz = shelf_get_uvar(buf, len, &pos);
            int64_t x = (int64_t)((zz >> 1) ^ (uint64_t)(-(int64_t)(zz & 1ULL)));
            nodes[i] = VAL_SMALL(x);
        } else if (tag == 1) {
            int neg = (int)shelf_get_uvar(buf, len, &pos);
            uint32_t nl = (uint32_t)shelf_get_uvar(buf, len, &pos);
            CHECK(nl <= MAX_LIMBS, "shelf_unpack: bigint limb limit exceeded");
            uint32_t *limbs = (uint32_t *)xmalloc((size_t)(nl ? nl : 1) * sizeof(uint32_t));
            for (uint32_t k = 0; k < nl; k++) limbs[k] = (uint32_t)shelf_get_uvar(buf, len, &pos);
            nodes[i] = val_from_limbs(neg, limbs, nl);
            free(limbs);
        } else {
            CHECK(tag == 2, "shelf_unpack: bad node tag");
            uint32_t sym = (uint32_t)shelf_get_uvar(buf, len, &pos);
            uint32_t ar = (uint32_t)shelf_get_uvar(buf, len, &pos);
            CHECK(ar <= MAX_CON_ARITY, "shelf_unpack: arity limit exceeded");
            Val *fs = small_fields;
            if (ar > 16) {
                if (ar > heap_fcap) {
                    heap_fcap = ar;
                    heap_fields = (Val *)xrealloc(heap_fields, heap_fcap * sizeof(Val));
                }
                fs = heap_fields;
            }
            for (uint32_t k = 0; k < ar; k++) {
                uint64_t is_sm = shelf_get_uvar(buf, len, &pos);
                if (is_sm == 1) {
                    uint64_t zz = shelf_get_uvar(buf, len, &pos);
                    int64_t x = (int64_t)((zz >> 1) ^ (uint64_t)(-(int64_t)(zz & 1ULL)));
                    fs[k] = VAL_SMALL(x);
                } else {
                    uint32_t cid = (uint32_t)shelf_get_uvar(buf, len, &pos);
                    CHECK(cid < i, "shelf_unpack: forward ref");
                    fs[k] = nodes[cid];
                }
            }
            nodes[i] = mk_con(sym, ar, fs);
        }
    }
    Val root = nodes[nnodes - 1];
    free(heap_fields);
    free(nodes);
    return root;
}

static Val shelf_unpack_val(Val v) {
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    size_t sid = (size_t)VAL_TO_SMALL(c->fields[0]);
    __atomic_fetch_add(&g_shelf_unshelved, 1, __ATOMIC_RELAXED);
    return shelf_unpack(sid);
}

static inline bool kc_fast_constant_value(Val c, Val *out) {
    if (!val_is_con(c)) return false;
    ConObj *co = (ConObj *)VAL_TO_OBJ(c);
    if (co->hdr.tag != S_CONSTANT_SH || co->hdr.len != 9) return false;
    Val opt = co->fields[4];
    if (!val_is_con(opt)) return false;
    ConObj *so = (ConObj *)VAL_TO_OBJ(opt);
    if (so->hdr.tag != S_SOME_SH || so->hdr.len != 1) return false;
    Val v = so->fields[0];
    if (g_shelve_theorems && val_is_con(v) && VAL_TO_OBJ(v)->tag == S_SHELVED_BODY)
        v = shelf_unpack_val(v);
    *out = v;
    return true;
}

static void shelf_free_all(void) {
    for (size_t i = 0; i < g_shelf_count; i++) free(g_shelf[i].buf);
    free(g_shelf);
    g_shelf = NULL;
    g_shelf_count = g_shelf_cap = g_shelf_bytes = g_shelf_unshelved = 0;
}

static void gc_drain(GcState *gs) {
    size_t ci = 0, li = 0, ei = 0;
    while (ci < gs->con_len || li < gs->cl_len || ei < gs->env_len) {
        while (ci < gs->con_len) {
            ConObj *nc = gs->con_wk[ci++];
            bool shelved_f4 = false;
            if (gs->dest_pad == 1 && g_shelve_theorems &&
                nc->hdr.tag == S_CONSTANT_SH && nc->hdr.len == 9) {
                Val kv = shelf_deref(nc->fields[1]);
                Val vv = shelf_deref(nc->fields[4]);
                if (val_is_con(kv) && VAL_TO_OBJ(kv)->tag == S_THMK_SH &&
                    val_is_con(vv) && VAL_TO_OBJ(vv)->tag == S_SOME_SH && VAL_TO_OBJ(vv)->len == 1) {
                    Val bv = shelf_deref(((ConObj *)VAL_TO_OBJ(vv))->fields[0]);
                    if (!(val_is_con(bv) && VAL_TO_OBJ(bv)->tag == S_SHELVED_BODY)) {
                        size_t sid = shelf_pack(bv);
                        ConObj *sb = (ConObj *)arena_alloc(&gs->new_arena, sizeof(ConObj) + sizeof(Val), &gs->new_bytes);
                        sb->hdr.kind = OBJ_CON; sb->hdr.tag = S_SHELVED_BODY; sb->hdr.len = 1;
                        sb->hdr.pad = 1; sb->hdr.expr_flags = 0; sb->hdr.meta = 0;
                        sb->fields[0] = VAL_SMALL((int64_t)sid);
                        sb->hdr.info = mix64(0x9e3779b97f4a7c15ULL, g_syms[S_SHELVED_BODY].hash ^ (uint64_t)sid) & ~INFO_CLOSURE_BIT;
                        ConObj *so = (ConObj *)arena_alloc(&gs->new_arena, sizeof(ConObj) + sizeof(Val), &gs->new_bytes);
                        so->hdr.kind = OBJ_CON; so->hdr.tag = S_SOME_SH; so->hdr.len = 1;
                        so->hdr.pad = 1; so->hdr.expr_flags = 0; so->hdr.meta = 0;
                        so->fields[0] = VAL_OBJ(sb);
                        so->hdr.info = mix64(0x9e3779b97f4a7c15ULL, g_syms[S_SOME_SH].hash ^ sb->hdr.info) & ~INFO_CLOSURE_BIT;
                        nc->fields[4] = VAL_OBJ(so);
                        shelved_f4 = true;
                    }
                }
            }
            for (uint32_t f = 0; f < nc->hdr.len; f++) {
                if (shelved_f4 && f == 4) continue;
                nc->fields[f] = gc_copy_one(nc->fields[f], gs);
            }
            hc_insert_existing(nc);
        }
        while (li < gs->cl_len) {
            ClosureObj *ncl = gs->cl_wk[li++];
#ifdef KC_NATIVE_GENERATED
            for (uint32_t f = 0; f < ncl->hdr.len; f++)
                ncl->caps[f] = gc_copy_one(ncl->caps[f], gs);
#else
            ncl->env = gc_copy_env(ncl->env, gs);
#endif
        }
        while (ei < gs->env_len) {
            Env *ne = gs->env_wk[ei++];
            for (uint32_t f = 0; f < ne->len; f++)
                ne->vals[f] = gc_copy_one(ne->vals[f], gs);
        }
    }
}

static void gc_finish_with_base(GcState *gs, size_t base) {
    free(gs->con_wk); free(gs->cl_wk); free(gs->env_wk);
    if (gs->new_arena == NULL) {
        arena_reset(&g_varena);
        g_vbytes = 0;
    } else {
        arena_free(g_varena);
        g_varena = gs->new_arena;
        g_vbytes = gs->new_bytes;
    }
    g_gc_threshold = (gs->new_bytes * 2 > base) ? (gs->new_bytes * 2) : base;
}

static void gc_finish(GcState *gs) {
    size_t base = (g_alloc_pad == 2) ? (128ULL << 20) : GC_THRESHOLD;
    gc_finish_with_base(gs, base);
}

#ifdef KC_NATIVE_GENERATED
static void rd_fast_gc_update(GcState *gs) {
    if (!g_rd_active || gs->dest_pad != 0) return;
    for (int t = 0; t < 3; t++) {
        size_t m = g_rd_max[t];
        Val *arr = g_rd_tbl[t];
        for (size_t i = 0; i < m; i++) {
            if (arr[i]) arr[i] = gc_copy_one(arr[i], gs);
        }
        for (size_t k = 0; k < g_rd_ovf_len[t]; k++) {
            if (g_rd_ovf[t][k].val) g_rd_ovf[t][k].val = gc_copy_one(g_rd_ovf[t][k].val, gs);
        }
    }
}

static void gc_collect(Val *roots, size_t nroots) {
    GcState gs = { 0 };
    gs.dest_pad = (uint8_t)g_alloc_pad;
    memo_clear();
    hc_reseed_builtins();
    for (size_t i = 0; i < nroots; i++) roots[i] = gc_copy_one(roots[i], &gs);
    rd_fast_gc_update(&gs);
    gc_drain(&gs);
    gc_finish(&gs);
}
#endif

/* IP-6 / OP-4: Two-generation collection — promote newly created draft nodes reachable
 * from *lasting_root (committed Env) into g_lasting (pad = 1, never scanned again),
 * populate g_hc_lasting for O(1) cross-declaration S-1 sharing, and compact/reset
 * remaining draft_roots in g_varena (pad = 0). */
static void gc_ensure_hc_lasting(void) {
    if (!g_hc_lasting && !g_plain_mode) {
        g_hc_lasting = (ConObj **)xcalloc(HC_LASTING_CAP, sizeof(ConObj *));
    }
}

static void gc_verify_lasting_invariants(const GcState *gl) {
#if defined(KC_SAN_CHECKS) || defined(__SANITIZE_ADDRESS__)
    for (size_t i = 0; i < gl->con_len; i++) {
        ConObj *c = gl->con_wk[i];
        CHECK(c->hdr.pad == 1, "lasting ConObj pad != 1");
        for (uint32_t f = 0; f < c->hdr.len; f++) {
            Val fv = c->fields[f];
            if (!VAL_IS_SMALL(fv)) CHECK(VAL_TO_OBJ(fv)->pad == 1, "lasting->draft pointer violation");
        }
    }
    if (g_hc_lasting) {
        for (size_t s = 0; s < HC_LASTING_CAP; s++) {
            if (g_hc_lasting[s]) CHECK(g_hc_lasting[s]->hdr.pad == 1, "hc_lasting pad != 1");
        }
    }
#else
    (void)gl;
#endif
}

/* External root pointers active during a kc_run (for mid-run GC and promotion). */
static _Thread_local Val **g_ext_roots = NULL;
static _Thread_local size_t g_next_roots = 0;

static void gc_collect_promote_ex(Val *lasting_root, Val *extra_lasting,
                                  Val *draft_roots, size_t n_draft, uint8_t copy_mask) {
    memo_clear();
    hc_reseed_builtins();
    gc_ensure_hc_lasting();
    GcState gl = { 0 };
    gl.new_arena = g_lasting;
    gl.new_bytes = g_lasting_bytes;
    gl.dest_pad = 1;
    gl.copy_mask = copy_mask;
    *lasting_root = gc_copy_one(*lasting_root, &gl);
    if (extra_lasting) *extra_lasting = gc_copy_one(*extra_lasting, &gl);
    gc_drain(&gl);
    gc_verify_lasting_invariants(&gl);
    free(gl.con_wk); free(gl.cl_wk); free(gl.env_wk);
    g_lasting = gl.new_arena;
    g_lasting_bytes = gl.new_bytes;

    GcState gd = { 0 };
    gd.dest_pad = (uint8_t)g_alloc_pad;
    gd.copy_mask = copy_mask;
    for (size_t i = 0; i < n_draft; i++) draft_roots[i] = gc_copy_one(draft_roots[i], &gd);
    for (size_t i = 0; i < g_next_roots; i++) {
        Val *rp = g_ext_roots[i];
        if (rp && rp != lasting_root && rp != extra_lasting) *rp = gc_copy_one(*rp, &gd);
    }
#ifdef KC_NATIVE_GENERATED
    rd_fast_gc_update(&gd);
#endif
    gc_drain(&gd);
    gc_finish_with_base(&gd, DRAFT_GC_THRESHOLD);
}

static void gc_collect_promote(Val *lasting_root, Val *draft_roots, size_t n_draft) {
    gc_collect_promote_ex(lasting_root, NULL, draft_roots, n_draft, (uint8_t)(1U << g_alloc_pad));
}

#ifndef KC_NATIVE_GENERATED
/* Reader two-generation promotion (pad 0 -> pad 3 in g_read_lasting): avoids O(N^2)
 * re-copying of accumulated RdState AVL trees across 20k-line JSON chunks. */
static void gc_promote_read_state(Val *st_root) {
    memo_clear();
    hc_reseed_builtins();
    GcState gr = { 0 };
    gr.new_arena = g_read_lasting;
    gr.new_bytes = g_read_lasting_bytes;
    gr.dest_pad = 3;
    gr.copy_mask = (1U << 0);
    *st_root = gc_copy_one(*st_root, &gr);
    gc_drain(&gr);
#if defined(KC_SAN_CHECKS) || defined(__SANITIZE_ADDRESS__)
    for (size_t i = 0; i < gr.con_len; i++) {
        ConObj *c = gr.con_wk[i];
        CHECK(c->hdr.pad == 3, "read_lasting ConObj pad != 3");
        for (uint32_t f = 0; f < c->hdr.len; f++) {
            Val fv = c->fields[f];
            if (!VAL_IS_SMALL(fv)) {
                uint8_t fp = VAL_TO_OBJ(fv)->pad;
                CHECK(fp == 1 || fp == 3, "read_lasting->draft pointer violation");
            }
        }
    }
#endif
    free(gr.con_wk); free(gr.cl_wk); free(gr.env_wk);
    g_read_lasting = gr.new_arena;
    g_read_lasting_bytes = gr.new_bytes;
    arena_reset(&g_varena);
    g_vbytes = 0;
    g_gc_threshold = READ_DRAFT_THRESHOLD;
}
#endif

static void free_read_lasting(void) {
    arena_free(g_read_lasting);
    g_read_lasting = NULL;
    g_read_lasting_bytes = 0;
}

static inline Val kc_bool(bool b) { return b ? g_val_true : g_val_false; }
static Val kc_list(const Val *items, size_t n) {
    Val acc = g_val_nil;
    for (size_t i = n; i-- > 0;) {
        Val pair[2] = { items[i], acc };
        acc = mk_con(S_CONS, 2, pair);
    }
    return acc;
}

/* Explicit-worklist structural equality on closure-free values (C-8, C-12). */
typedef struct { Val a, b; } ValPair;
static bool kc_equal(Val a, Val b) {
    if (g_shelve_theorems) {
        if (val_is_con(a) && VAL_TO_OBJ(a)->tag == S_SHELVED_BODY) a = shelf_unpack_val(a);
        if (val_is_con(b) && VAL_TO_OBJ(b)->tag == S_SHELVED_BODY) b = shelf_unpack_val(b);
    }
    if (a == b) return true;
    if (val_info(a) != val_info(b)) return false;
    ValPair sbuf[64];
    size_t cap = 64, top = 0;
    ValPair *stk = sbuf;
    stk[top++] = (ValPair){ a, b };
    bool res = true;
    while (top > 0) {
        Val x = stk[--top].a, y = stk[top].b;
        if (x == y) continue;
        if (val_info(x) != val_info(y)) { res = false; break; }
        if (VAL_IS_SMALL(x) || VAL_IS_SMALL(y)) { res = false; break; }
        Obj *ox = VAL_TO_OBJ(x), *oy = VAL_TO_OBJ(y);
        if (ox->kind != oy->kind || ox->tag != oy->tag || ox->len != oy->len) { res = false; break; }
        if (ox->kind == OBJ_BIGINT) {
            BigInt *bx = (BigInt *)ox, *by = (BigInt *)oy;
            if (memcmp(bx->limbs, by->limbs, (size_t)ox->len * sizeof(uint32_t)) != 0) { res = false; break; }
        } else if (ox->kind == OBJ_CON) {
            ConObj *cx = (ConObj *)ox, *cy = (ConObj *)oy;
            if (top + ox->len > cap) {
                size_t ncap = cap;
                while (top + ox->len > ncap) ncap *= 2;
                if (stk == sbuf) {
                    stk = (ValPair *)xmalloc(ncap * sizeof(ValPair));
                    memcpy(stk, sbuf, top * sizeof(ValPair));
                } else {
                    stk = (ValPair *)xrealloc(stk, ncap * sizeof(ValPair));
                }
                cap = ncap;
            }
            for (uint32_t i = 0; i < ox->len; i++) stk[top++] = (ValPair){ cx->fields[i], cy->fields[i] };
        } else {
            res = false; break;
        }
    }
    if (stk != sbuf) free(stk);
    return res;
}

/* S-2 Memo table: open addressing with generation counter (O(1) clear) and
 * dynamic growth up to 4M slots / MEMO_LIMIT (2M). */
typedef struct {
    uint64_t hash;
    uint32_t gen;
    uint32_t gsym;
    Val res;
    union {
        Val a[4];  /* inline up to 4 args (covers all kernel define-memo) */
        Val *args; /* only used when arity > 4 */
    } u;
    uint32_t arity;
} MemoEntry; /* 64 bytes: 1 cache line */

#ifdef KC_NATIVE_GENERATED
/* Fast L3-resident 2-way set-associative generation-tagged memo cache (kc-native).
 * S-2 is a pure cache: 2-way eviction never affects soundness and eliminates
 * 256 MB DRAM-bound linear probing, memo_grow(), and mid-run cache wipes. */
#define NATIVE_MEMO_SETS (1U << 16) /* 65,536 sets x 2 ways = 131,072 entries (8 MB/thread) */
static _Thread_local MemoEntry *g_memo = NULL;
static _Thread_local uint32_t g_memo_gen = 1, g_memo_rr = 0;
static _Thread_local bool g_memo_dirty = false;

static void memo_clear(void) {
    if (!g_memo) {
        g_memo = (MemoEntry *)xcalloc(NATIVE_MEMO_SETS * 2, sizeof(MemoEntry));
        g_memo_gen = 1;
    } else if (g_memo_dirty) {
        g_memo_gen++;
        if (g_memo_gen == 0) {
            memset(g_memo, 0, (size_t)NATIVE_MEMO_SETS * 2 * sizeof(MemoEntry));
            g_memo_gen = 1;
        }
        g_memo_dirty = false;
    }
}

static inline bool memo_entry_eq(const MemoEntry *e, uint32_t n, const Val *vals) {
    if (n <= 4) {
        for (uint32_t i = 0; i < n; i++) {
            if (e->u.a[i] != vals[i] && !kc_equal(e->u.a[i], vals[i])) return false;
        }
    } else {
        for (uint32_t i = 0; i < n; i++) {
            if (e->u.args[i] != vals[i] && !kc_equal(e->u.args[i], vals[i])) return false;
        }
    }
    return true;
}

static bool memo_find(uint32_t gsym, uint32_t n, const Val *vals, uint64_t *h_out, Val *res_out) {
    if (g_plain_mode) { *h_out = 0; return false; }
    uint64_t h = g_syms[gsym].hash ^ 0x243f6a8885a308d3ULL;
    for (uint32_t i = 0; i < n; i++) {
        Val v = vals[i];
        if (val_has_closure(v)) { *h_out = 0; return false; }
        h = (h ^ val_info(v)) * 0x9e3779b97f4a7c15ULL;
    }
    h ^= h >> 32;
    if (h == 0) h = 1;
    *h_out = h;
    uint32_t base = ((uint32_t)h & (NATIVE_MEMO_SETS - 1)) << 1;
    uint32_t gen = g_memo_gen;
    MemoEntry *e0 = &g_memo[base];
    if (e0->gen == gen && e0->hash == h && e0->gsym == gsym && e0->arity == n && memo_entry_eq(e0, n, vals)) {
        *res_out = e0->res;
        return true;
    }
    MemoEntry *e1 = e0 + 1;
    if (e1->gen == gen && e1->hash == h && e1->gsym == gsym && e1->arity == n && memo_entry_eq(e1, n, vals)) {
        *res_out = e1->res;
        return true;
    }
    return false;
}

static void memo_store(uint32_t gsym, uint32_t n, const Val *vals, uint64_t h, Val res) {
    uint32_t base = ((uint32_t)h & (NATIVE_MEMO_SETS - 1)) << 1;
    uint32_t gen = g_memo_gen;
    MemoEntry *e0 = &g_memo[base];
    MemoEntry *e1 = e0 + 1;
    MemoEntry *e;
    if (e0->gen != gen || (e0->hash == h && e0->gsym == gsym)) e = e0;
    else if (e1->gen != gen || (e1->hash == h && e1->gsym == gsym)) e = e1;
    else e = (g_memo_rr++ & 1U) ? e1 : e0;
    e->hash = h;
    e->gen = gen;
    e->gsym = gsym;
    e->res = res;
    e->arity = n;
    if (n <= 4) {
        for (uint32_t i = 0; i < n; i++) e->u.a[i] = vals[i];
    } else {
        Val *copy = (Val *)valloc((size_t)n * sizeof(Val));
        memcpy(copy, vals, (size_t)n * sizeof(Val));
        e->u.args = copy;
    }
    g_memo_dirty = true;
}
#else
static _Thread_local MemoEntry *g_memo = NULL;
static _Thread_local uint32_t g_memo_cap = 0, g_memo_count = 0, g_memo_gen = 1;

static void memo_clear(void) {
    if (!g_memo) {
        g_memo_cap = 1U << 14;
        g_memo = (MemoEntry *)xcalloc(g_memo_cap, sizeof(MemoEntry));
        g_memo_gen = 1;
    } else if (g_memo_count > 0) {
        g_memo_gen++;
        if (g_memo_gen == 0) {
            memset(g_memo, 0, g_memo_cap * sizeof(MemoEntry));
            g_memo_gen = 1;
        }
    }
    g_memo_count = 0;
}

static void memo_grow(void) {
    uint32_t old_cap = g_memo_cap;
    CHECK(old_cap <= (1U << 30), "memo table capacity overflow");
    MemoEntry *old_tab = g_memo;
    uint32_t new_cap = old_cap << 1;
    MemoEntry *new_tab = (MemoEntry *)xcalloc(new_cap, sizeof(MemoEntry));
    uint32_t mask = new_cap - 1;
    uint32_t gen = g_memo_gen;
    for (uint32_t i = 0; i < old_cap; i++) {
        if (old_tab[i].gen == gen) {
            uint32_t slot = (uint32_t)old_tab[i].hash & mask;
            while (new_tab[slot].gen == gen) slot = (slot + 1) & mask;
            new_tab[slot] = old_tab[i];
        }
    }
    free(old_tab);
    g_memo = new_tab;
    g_memo_cap = new_cap;
}

static bool memo_find(uint32_t gsym, uint32_t n, const Val *vals, uint64_t *h_out, Val *res_out) {
    if (g_plain_mode) { *h_out = 0; return false; }
    for (uint32_t i = 0; i < n; i++) {
        if (val_has_closure(vals[i])) { *h_out = 0; return false; }
    }
    uint64_t h = mix64(0x243f6a8885a308d3ULL, g_syms[gsym].hash);
    for (uint32_t i = 0; i < n; i++) h = mix64(h, val_info(vals[i]));
    if (h == 0) h = 1;
    *h_out = h;
    uint32_t mask = g_memo_cap - 1;
    uint32_t slot = (uint32_t)h & mask;
    uint32_t gen = g_memo_gen;
    while (g_memo[slot].gen == gen) {
        MemoEntry *e = &g_memo[slot];
        if (e->hash == h && e->gsym == gsym && e->arity == n) {
            bool eq = true;
            if (n <= 4) {
                for (uint32_t i = 0; i < n; i++) {
                    if (e->u.a[i] != vals[i] && !kc_equal(e->u.a[i], vals[i])) { eq = false; break; }
                }
            } else {
                for (uint32_t i = 0; i < n; i++) {
                    if (e->u.args[i] != vals[i] && !kc_equal(e->u.args[i], vals[i])) { eq = false; break; }
                }
            }
            if (eq) { *res_out = e->res; return true; }
        }
        slot = (slot + 1) & mask;
    }
    return false;
}

static void memo_store(uint32_t gsym, uint32_t n, const Val *vals, uint64_t h, Val res) {
    if (g_memo_count >= MEMO_LIMIT || (uint64_t)g_memo_count * 2 >= (1ULL << 22)) memo_clear();
    else if ((uint64_t)g_memo_count * 2 >= g_memo_cap && g_memo_cap < (1U << 22)) memo_grow();
    uint32_t mask = g_memo_cap - 1;
    uint32_t slot = (uint32_t)h & mask;
    uint32_t gen = g_memo_gen;
    while (g_memo[slot].gen == gen) slot = (slot + 1) & mask;
    MemoEntry *e = &g_memo[slot];
    e->hash = h;
    e->gen = gen;
    e->gsym = gsym;
    e->res = res;
    e->arity = n;
    if (n <= 4) {
        for (uint32_t i = 0; i < n; i++) e->u.a[i] = vals[i];
    } else {
        Val *copy = (Val *)valloc((size_t)n * sizeof(Val));
        memcpy(copy, vals, (size_t)n * sizeof(Val));
        e->u.args = copy;
    }
    g_memo_count++;
}
#endif

/* =====================================================================
 * UTF-8 decoding helper (strict, shared by KC source and JSON step)
 * ===================================================================== */
static uint32_t *utf8_decode_buf(const uint8_t *buf, size_t start, size_t end,
                                 uint32_t *sbuf, size_t scap, size_t *out_len) {
    size_t cap = (end - start) + 1, n = 0;
    uint32_t *out = (cap <= scap) ? sbuf : (uint32_t *)xmalloc(cap * sizeof(uint32_t));
    size_t i = start;
    while (i < end) {
        uint8_t b = buf[i];
        if (b < 0x80) {
            out[n++] = b;
            i++;
            continue;
        }
        int k; uint32_t c, min_c;
        if (b >= 0xC2 && b <= 0xDF) { k = 1; c = b & 0x1F; min_c = 0x80; }
        else if (b >= 0xE0 && b <= 0xEF) { k = 2; c = b & 0x0F; min_c = 0x800; }
        else if (b >= 0xF0 && b <= 0xF4) { k = 3; c = b & 0x07; min_c = 0x10000; }
        else { if (out != sbuf) free(out); return NULL; }
        for (int j = 1; j <= k; j++) {
            if (i + (size_t)j >= end || (buf[i + j] & 0xC0) != 0x80) {
                if (out != sbuf) free(out);
                return NULL;
            }
            c = (c << 6) | (buf[i + j] & 0x3F);
        }
        if (c < min_c || c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF)) {
            if (out != sbuf) free(out);
            return NULL;
        }
        out[n++] = c;
        i += (size_t)(k + 1);
    }
    *out_len = n;
    return out;
}

static uint32_t *utf8_decode(const uint8_t *buf, size_t start, size_t end, size_t *out_len) {
    return utf8_decode_buf(buf, start, end, NULL, 0, out_len);
}

static uint8_t *read_octets(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) fail("cannot open %s", path);
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); fail("cannot seek %s", path); }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); fail("cannot tell %s", path); }
    rewind(f);
    uint8_t *buf = (uint8_t *)xmalloc((size_t)sz + 1);
    size_t got = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    buf[got] = 0;
    *out_len = got;
    return buf;
}

/* =====================================================================
 * (a) Reader (C-1)
 * ===================================================================== */
enum { SX_INT = 1, SX_SYM = 2, SX_STR = 3, SX_LIST = 4 };

typedef struct Sexpr {
    int kind;
    Val ival;
    uint32_t sym;
    uint32_t *cps;
    size_t len;
    struct Sexpr **items;
} Sexpr;

static bool sym_char(uint32_t c) {
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) return true;
    return c == '_' || c == '!' || c == '?' || c == '*' || c == '<' || c == '>' || c == '=' || c == '+' || c == '-';
}

static Val perm_int_val(Val v) {
    if (VAL_IS_SMALL(v)) return v;
    Obj *o = VAL_TO_OBJ(v);
    if (o->kind != OBJ_BIGINT) return v;
    size_t sz = sizeof(BigInt) + (size_t)o->len * sizeof(uint32_t);
    BigInt *nb = (BigInt *)aalloc(sz);
    memcpy(nb, o, sz);
    nb->hdr.pad = 1; /* permanent: never moved or freed by GC */
    return VAL_OBJ(nb);
}

static Sexpr *parse_token(const uint32_t *cps, size_t len) {
    char *buf = (char *)xmalloc(len + 1);
    for (size_t i = 0; i < len; i++) buf[i] = (char)cps[i];
    buf[len] = '\0';
    size_t ds = (buf[0] == '-') ? 1 : 0;
    bool all_digits = (len > ds);
    for (size_t i = ds; i < len; i++) if (buf[i] < '0' || buf[i] > '9') { all_digits = false; break; }
    Sexpr *s = (Sexpr *)aalloc(sizeof(Sexpr));
    if (all_digits) {
        s->kind = SX_INT;
        s->ival = perm_int_val(parse_int_str(buf, len));
    } else if ((buf[0] >= '0' && buf[0] <= '9') ||
               (len > 1 && (buf[0] == '+' || buf[0] == '-') && buf[1] >= '0' && buf[1] <= '9')) {
        free(buf);
        fail("bad token");
    } else {
        s->kind = SX_SYM;
        s->sym = intern_n(buf, len);
    }
    free(buf);
    return s;
}

typedef struct { Sexpr **items; size_t len, cap; } SxVec;
static void sxvec_push(SxVec *v, Sexpr *x) {
    if (v->len == v->cap) { v->cap = v->cap ? v->cap * 2 : 8; v->items = (Sexpr **)xrealloc(v->items, v->cap * sizeof(Sexpr *)); }
    v->items[v->len++] = x;
}

static SxVec read_source(const uint8_t *bytes, size_t blen) {
    size_t n = 0;
    uint32_t *cps = utf8_decode(bytes, 0, blen, &n);
    if (!cps) fail("invalid UTF-8 in source");
    size_t scap = 64, stop = 0;
    SxVec *stk = (SxVec *)xcalloc(scap, sizeof(SxVec));
    SxVec top = { NULL, 0, 0 };
    size_t i = 0;
    while (i < n) {
        uint32_t c = cps[i];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f') { i++; }
        else if (c == ';') { while (i < n && cps[i] != '\n') i++; }
        else if (c == '(') {
            if (stop == scap) { scap *= 2; stk = (SxVec *)xrealloc(stk, scap * sizeof(SxVec)); }
            stk[stop++] = top;
            top = (SxVec){ NULL, 0, 0 };
            i++;
        } else if (c == ')') {
            if (stop == 0) { free(cps); fail("unbalanced )"); }
            Sexpr *lst = (Sexpr *)aalloc(sizeof(Sexpr));
            lst->kind = SX_LIST;
            lst->len = top.len;
            lst->items = top.len ? (Sexpr **)aalloc(top.len * sizeof(Sexpr *)) : NULL;
            if (top.len) memcpy(lst->items, top.items, top.len * sizeof(Sexpr *));
            free(top.items);
            top = stk[--stop];
            sxvec_push(&top, lst);
            i++;
        } else if (c == '"') {
            size_t cap = 32, slen = 0;
            uint32_t *sc = (uint32_t *)xmalloc(cap * sizeof(uint32_t));
            i++;
            for (;;) {
                if (i >= n) { free(sc); free(cps); fail("unterminated string"); }
                if (cps[i] == '"') { i++; break; }
                if (cps[i] == '\\') {
                    i++;
                    if (i >= n || (cps[i] != '"' && cps[i] != '\\')) { free(sc); free(cps); fail("bad string escape"); }
                }
                if (slen == cap) { cap *= 2; sc = (uint32_t *)xrealloc(sc, cap * sizeof(uint32_t)); }
                sc[slen++] = cps[i++];
            }
            Sexpr *str = (Sexpr *)aalloc(sizeof(Sexpr));
            str->kind = SX_STR;
            str->len = slen;
            str->cps = slen ? (uint32_t *)aalloc(slen * sizeof(uint32_t)) : NULL;
            if (slen) memcpy(str->cps, sc, slen * sizeof(uint32_t));
            free(sc);
            sxvec_push(&top, str);
        } else if (sym_char(c)) {
            size_t j = i;
            while (j < n && sym_char(cps[j])) j++;
            sxvec_push(&top, parse_token(cps + i, j - i));
            i = j;
        } else {
            free(cps);
            fail("character U+%04X is not allowed", c);
        }
    }
    free(cps);
    if (stop != 0) fail("unbalanced (");
    free(stk);
    return top;
}

/* =====================================================================
 * (b) & (c) Desugaring and Static Check (§2, C-2..C-6, C-10, C-11)
 * ===================================================================== */
enum {
    ENT_NONE = 0, ENT_KEYWORD, ENT_PRIM, ENT_TYPE, ENT_CTOR, ENT_GLOBAL
};

typedef struct {
    int kind;
    uint32_t arity;
    uint32_t *params;
    Sexpr *raw_body;
    Expr *body;
    bool memo;
} ProgEntry;

static ProgEntry *g_prog = NULL;
static uint32_t g_prog_cap = 0;

static ProgEntry *prog_get(uint32_t sym) {
    if (sym >= g_prog_cap) {
        uint32_t nc = g_prog_cap ? g_prog_cap : 256;
        while (nc <= sym) nc *= 2;
        g_prog = (ProgEntry *)xrealloc(g_prog, nc * sizeof(ProgEntry));
        memset(g_prog + g_prog_cap, 0, (nc - g_prog_cap) * sizeof(ProgEntry));
        g_prog_cap = nc;
    }
    return &g_prog[sym];
}

enum {
    EX_INT = 1, EX_VAR, EX_CON, EX_GLOBAL, EX_PRIM, EX_LAM, EX_CALL, EX_LET, EX_ABORT, EX_MATCH
};

typedef struct {
    bool is_default;
    uint32_t ctor;
    uint32_t nvars;
    uint32_t *vars;
    Expr *body;
} Clause;

struct Expr {
    int kind;
    Val ival;
    uint32_t sym;
    uint32_t n;
    uint32_t depth;
    uint32_t slot;
    uint32_t *params;
    Expr **args;
    Expr *e1, *e2;
    Clause *clauses;
    ProgEntry *def;
};

static Expr *mk_expr(int kind) {
    Expr *e = (Expr *)aalloc(sizeof(Expr));
    memset(e, 0, sizeof(Expr));
    e->kind = kind;
    return e;
}

static bool sx_head_is(Sexpr *s, uint32_t sym) {
    return s->kind == SX_LIST && s->len > 0 && s->items[0]->kind == SX_SYM && s->items[0]->sym == sym;
}

static uint32_t *check_params(Sexpr *s, uint32_t *out_n) {
    if (s->kind != SX_LIST) fail("bad parameter list");
    uint32_t n = (uint32_t)s->len;
    uint32_t *ps = n ? (uint32_t *)aalloc(n * sizeof(uint32_t)) : NULL;
    for (uint32_t i = 0; i < n; i++) {
        if (s->items[i]->kind != SX_SYM) fail("parameter is not a symbol");
        uint32_t sym = s->items[i]->sym;
        if (prog_get(sym)->kind != ENT_NONE) fail("%s cannot be a variable", g_syms[sym].name);
        for (uint32_t j = 0; j < i; j++) if (ps[j] == sym) fail("%s occurs twice", g_syms[sym].name);
        ps[i] = sym;
    }
    *out_n = n;
    return ps;
}

typedef struct Scope {
    const uint32_t *syms;
    uint32_t n;
    const struct Scope *next;
} Scope;

static bool scope_find(uint32_t sym, const Scope *sc, uint32_t *depth_out, uint32_t *slot_out) {
    uint32_t d = 0;
    while (sc) {
        for (uint32_t i = sc->n; i-- > 0;) {
            if (sc->syms[i] == sym) { *depth_out = d; *slot_out = i; return true; }
        }
        sc = sc->next;
        d++;
    }
    return false;
}

static Expr *check_expr(Sexpr *s, const Scope *sc);

static Expr *check_list_of_exprs(Expr **es, size_t n) {
    Expr *acc = mk_expr(EX_CON);
    acc->sym = S_NIL; acc->n = 0;
    for (size_t i = n; i-- > 0;) {
        Expr *c = mk_expr(EX_CON);
        c->sym = S_CONS; c->n = 2;
        c->args = (Expr **)aalloc(2 * sizeof(Expr *));
        c->args[0] = es[i];
        c->args[1] = acc;
        acc = c;
    }
    return acc;
}

static Expr *mk_if_expr(Expr *cond, Expr *then_e, Expr *else_e) {
    Expr *m = mk_expr(EX_MATCH);
    m->e1 = cond;
    m->n = 2;
    m->clauses = (Clause *)aalloc(2 * sizeof(Clause));
    m->clauses[0] = (Clause){ false, S_TRUE, 0, NULL, then_e };
    m->clauses[1] = (Clause){ false, S_FALSE, 0, NULL, else_e };
    return m;
}

static Expr *mk_bool_expr(uint32_t sym) {
    Expr *c = mk_expr(EX_CON);
    c->sym = sym; c->n = 0;
    return c;
}

static Expr *check_expr(Sexpr *s, const Scope *sc) {
    if (s->kind == SX_INT) {
        Expr *e = mk_expr(EX_INT);
        e->ival = s->ival;
        return e;
    }
    if (s->kind == SX_STR) {
        /* Desugar string iteratively into Cons/Nil of code points (C-12 safe!). */
        Expr *acc = mk_expr(EX_CON);
        acc->sym = S_NIL; acc->n = 0;
        for (size_t i = s->len; i-- > 0;) {
            Expr *ch = mk_expr(EX_INT);
            ch->ival = VAL_SMALL((int64_t)s->cps[i]);
            Expr *c = mk_expr(EX_CON);
            c->sym = S_CONS; c->n = 2;
            c->args = (Expr **)aalloc(2 * sizeof(Expr *));
            c->args[0] = ch;
            c->args[1] = acc;
            acc = c;
        }
        return acc;
    }
    if (s->kind == SX_SYM) {
        uint32_t depth = 0, slot = 0;
        if (!scope_find(s->sym, sc, &depth, &slot)) fail("unbound variable %s", g_syms[s->sym].name);
        Expr *e = mk_expr(EX_VAR);
        e->sym = s->sym;
        e->depth = depth;
        e->slot = slot;
        return e;
    }
    /* SX_LIST */
    if (s->len == 0 || s->items[0]->kind != SX_SYM) fail("not an expression");
    uint32_t h = s->items[0]->sym;
    size_t nargs = s->len - 1;
    Sexpr **args = s->items + 1;
    ProgEntry *ent = prog_get(h);
    if (ent->kind == ENT_CTOR || ent->kind == ENT_GLOBAL || ent->kind == ENT_PRIM) {
        if (nargs != ent->arity) fail("%s needs %u arguments", g_syms[h].name, ent->arity);
        Expr *e = mk_expr(ent->kind == ENT_CTOR ? EX_CON : (ent->kind == ENT_GLOBAL ? EX_GLOBAL : EX_PRIM));
        e->sym = h;
        e->n = (uint32_t)nargs;
        e->args = nargs ? (Expr **)aalloc(nargs * sizeof(Expr *)) : NULL;
        for (size_t i = 0; i < nargs; i++) e->args[i] = check_expr(args[i], sc);
        return e;
    }
    if (ent->kind != ENT_KEYWORD) fail("%s is not a constructor or function", g_syms[h].name);

    /* Core keywords and derived forms (§2, C-6) */
    if (h == S_IF) {
        if (nargs != 3) fail("if needs 3 arguments");
        return mk_if_expr(check_expr(args[0], sc),
                          check_expr(args[1], sc),
                          check_expr(args[2], sc));
    }
    if (h == S_AND) {
        if (nargs != 2) fail("and needs 2 arguments");
        return mk_if_expr(check_expr(args[0], sc),
                          check_expr(args[1], sc),
                          mk_bool_expr(S_FALSE));
    }
    if (h == S_OR) {
        if (nargs != 2) fail("or needs 2 arguments");
        return mk_if_expr(check_expr(args[0], sc),
                          mk_bool_expr(S_TRUE),
                          check_expr(args[1], sc));
    }
    if (h == S_LIST) {
        Expr **es = nargs ? (Expr **)xmalloc(nargs * sizeof(Expr *)) : NULL;
        for (size_t i = 0; i < nargs; i++) es[i] = check_expr(args[i], sc);
        Expr *r = check_list_of_exprs(es, nargs);
        free(es);
        return r;
    }
    if (h == S_COND) {
        if (nargs < 1) fail("cond needs clauses");
        for (size_t i = 0; i < nargs; i++) {
            if (args[i]->kind != SX_LIST || args[i]->len != 2) fail("bad cond clause");
            if (sx_head_is(args[i], S_ELSE)) {
                if (i + 1 != nargs) fail("else must be last");
            } else if (i + 1 == nargs) {
                fail("cond must end with else");
            }
        }
        Expr *acc = check_expr(args[nargs - 1]->items[1], sc);
        for (size_t i = nargs - 1; i-- > 0;) {
            acc = mk_if_expr(check_expr(args[i]->items[0], sc),
                             check_expr(args[i]->items[1], sc), acc);
        }
        return acc;
    }
    if (h == S_LETSTAR) {
        if (nargs != 2 || args[0]->kind != SX_LIST) fail("bad let*");
        Sexpr *bs = args[0];
        size_t nb = bs->len;
        uint32_t *bvars = nb ? (uint32_t *)xmalloc(nb * sizeof(uint32_t)) : NULL;
        Expr **bvals = nb ? (Expr **)xmalloc(nb * sizeof(Expr *)) : NULL;
        Scope *scs = nb ? (Scope *)xmalloc(nb * sizeof(Scope)) : NULL;
        const Scope *cur = sc;
        for (size_t i = 0; i < nb; i++) {
            if (bs->items[i]->kind != SX_LIST || bs->items[i]->len != 2 || bs->items[i]->items[0]->kind != SX_SYM)
                fail("bad let* binding");
            uint32_t vsym = bs->items[i]->items[0]->sym;
            if (prog_get(vsym)->kind != ENT_NONE) fail("%s cannot be a variable", g_syms[vsym].name);
            bvars[i] = vsym;
            bvals[i] = check_expr(bs->items[i]->items[1], cur);
            scs[i] = (Scope){ &bvars[i], 1, cur };
            cur = &scs[i];
        }
        Expr *acc = check_expr(args[1], cur);
        for (size_t i = nb; i-- > 0;) {
            Expr *le = mk_expr(EX_LET);
            le->sym = bvars[i];
            le->e1 = bvals[i];
            le->e2 = acc;
            acc = le;
        }
        free(scs); free(bvars); free(bvals);
        return acc;
    }
    if (h == S_LAMBDA) {
        if (nargs != 2) fail("lambda needs 2 arguments");
        uint32_t np = 0;
        uint32_t *ps = check_params(args[0], &np);
        Scope lsc = { ps, np, sc };
        Expr *e = mk_expr(EX_LAM);
        e->n = np; e->params = ps;
        e->e1 = check_expr(args[1], np ? &lsc : sc);
        return e;
    }
    if (h == S_CALL) {
        if (nargs < 1) fail("call needs a function");
        Expr *e = mk_expr(EX_CALL);
        e->n = (uint32_t)nargs;
        e->args = (Expr **)aalloc(nargs * sizeof(Expr *));
        for (size_t i = 0; i < nargs; i++) e->args[i] = check_expr(args[i], sc);
        return e;
    }
    if (h == S_LET) {
        if (nargs != 3 || args[0]->kind != SX_SYM) fail("bad let");
        uint32_t vsym = args[0]->sym;
        if (prog_get(vsym)->kind != ENT_NONE) fail("%s cannot be a variable", g_syms[vsym].name);
        Expr *e = mk_expr(EX_LET);
        e->sym = vsym;
        e->e1 = check_expr(args[1], sc);
        Scope lsc = { &vsym, 1, sc };
        e->e2 = check_expr(args[2], &lsc);
        return e;
    }
    if (h == S_ABORT) {
        if (nargs != 2) fail("abort needs 2 arguments");
        Expr *e = mk_expr(EX_ABORT);
        e->n = 2;
        e->args = (Expr **)aalloc(2 * sizeof(Expr *));
        e->args[0] = check_expr(args[0], sc);
        e->args[1] = check_expr(args[1], sc);
        return e;
    }
    if (h == S_MATCH) {
        if (nargs < 1) fail("match needs an expression");
        Expr *e = mk_expr(EX_MATCH);
        e->e1 = check_expr(args[0], sc);
        e->n = (uint32_t)(nargs - 1);
        e->clauses = e->n ? (Clause *)aalloc(e->n * sizeof(Clause)) : NULL;
        for (uint32_t i = 0; i < e->n; i++) {
            Sexpr *cl = args[i + 1];
            if (cl->kind != SX_LIST || cl->len != 2) fail("bad match clause");
            Sexpr *pat = cl->items[0];
            if (pat->kind == SX_SYM && pat->sym == S_UNDER) {
                e->clauses[i] = (Clause){ true, 0, 0, NULL, check_expr(cl->items[1], sc) };
            } else if (pat->kind == SX_LIST && pat->len >= 1 && pat->items[0]->kind == SX_SYM) {
                uint32_t csym = pat->items[0]->sym;
                ProgEntry *ce = prog_get(csym);
                if (ce->kind != ENT_CTOR) fail("bad pattern constructor");
                Sexpr tmp = { SX_LIST, 0, 0, NULL, pat->len - 1, pat->items + 1 };
                uint32_t nv = 0;
                uint32_t *vs = check_params(&tmp, &nv);
                if (nv != ce->arity) fail("bad pattern arity");
                Scope csc = { vs, nv, sc };
                e->clauses[i] = (Clause){ false, csym, nv, vs, check_expr(cl->items[1], nv ? &csc : sc) };
            } else {
                fail("bad pattern");
            }
        }
        return e;
    }
    fail("%s is not allowed here", g_syms[h].name);
    return NULL;
}

static void declare_name(uint32_t sym, ProgEntry info) {
    ProgEntry *e = prog_get(sym);
    if (e->kind != ENT_NONE) fail("%s is declared twice", g_syms[sym].name);
    *e = info;
}

static void declare_decl(Sexpr *d) {
    if (sx_head_is(d, S_DATA) && d->len >= 3) {
        if (d->items[1]->kind != SX_SYM) fail("bad data name");
        declare_name(d->items[1]->sym, (ProgEntry){ ENT_TYPE, 0, NULL, NULL, NULL, false });
        for (size_t i = 2; i < d->len; i++) {
            Sexpr *c = d->items[i];
            if (c->kind != SX_LIST || c->len < 1) fail("bad constructor");
            for (size_t j = 0; j < c->len; j++) if (c->items[j]->kind != SX_SYM) fail("bad constructor field");
            for (size_t j = 1; j < c->len; j++)
                for (size_t k = j + 1; k < c->len; k++)
                    if (c->items[j]->sym == c->items[k]->sym) fail("duplicate constructor field");
            declare_name(c->items[0]->sym, (ProgEntry){ ENT_CTOR, (uint32_t)(c->len - 1), NULL, NULL, NULL, false });
        }
    } else if ((sx_head_is(d, S_DEFINE) || sx_head_is(d, S_DEF_MEMO)) && d->len == 3 &&
               d->items[1]->kind == SX_LIST && d->items[1]->len >= 1 && d->items[1]->items[0]->kind == SX_SYM) {
        uint32_t gsym = d->items[1]->items[0]->sym;
        Sexpr *hdr = d->items[1];
        Sexpr *plist = (Sexpr *)aalloc(sizeof(Sexpr));
        *plist = (Sexpr){ SX_LIST, 0, 0, NULL, hdr->len - 1, hdr->items + 1 };
        declare_name(gsym, (ProgEntry){ ENT_GLOBAL, (uint32_t)(hdr->len - 1), (uint32_t *)plist, d->items[2], NULL,
                                        sx_head_is(d, S_DEF_MEMO) });
    } else {
        fail("bad declaration");
    }
}

static void init_builtins(void) {
    S_FALSE = intern("False"); S_TRUE = intern("True");
    S_NIL = intern("Nil"); S_CONS = intern("Cons");
    S_TYPEERR = intern("TypeError"); S_MATCHFAIL = intern("MatchFailure"); S_OOF = intern("OutOfFuel");
    S_DATA = intern("data"); S_DEFINE = intern("define"); S_DEF_MEMO = intern("define-memo");
    S_LAMBDA = intern("lambda"); S_CALL = intern("call"); S_LET = intern("let");
    S_MATCH = intern("match"); S_ABORT = intern("abort"); S_IF = intern("if");
    S_LETSTAR = intern("let*"); S_AND = intern("and"); S_OR = intern("or");
    S_COND = intern("cond"); S_ELSE = intern("else"); S_LIST = intern("list"); S_UNDER = intern("_");
    S_ADD = intern("+"); S_SUB = intern("-"); S_MUL = intern("*"); S_DIV = intern("div"); S_MOD = intern("mod");
    S_LT = intern("<"); S_EQ = intern("="); S_EQUAL = intern("equal"); S_INTP = intern("int?");
    S_JNULL = intern("JNull"); S_JTRUE = intern("JTrue"); S_JFALSE = intern("JFalse");
    S_JINT = intern("JInt"); S_JSTR = intern("JStr"); S_JARR = intern("JArr");
    S_JOBJ = intern("JObj"); S_JBAD = intern("JBad"); S_JFIELD = intern("JField");
    S_CONSTANT_SH = intern("Constant"); S_THMK_SH = intern("ThmK");
    S_SOME_SH = intern("Some"); S_SHELVED_BODY = intern("__ShelvedBody");

    hc_init();
    g_val_false = mk_perm_con(S_FALSE);
    g_val_true  = mk_perm_con(S_TRUE);
    g_val_nil   = mk_perm_con(S_NIL);
    g_val_typeerr = mk_perm_con(S_TYPEERR);
    g_val_matchfail = mk_perm_con(S_MATCHFAIL);
    g_val_oof = mk_perm_con(S_OOF);
    hc_reseed_builtins();
#ifdef KC_NATIVE_GENERATED
    init_expr_meta_syms();
#endif

    uint32_t kws[] = { S_DATA, S_DEFINE, S_DEF_MEMO, S_LAMBDA, S_CALL, S_LET, S_MATCH, S_ABORT,
                       S_IF, S_LETSTAR, S_AND, S_OR, S_COND, S_ELSE, S_LIST, S_UNDER };
    for (size_t i = 0; i < sizeof(kws) / sizeof(kws[0]); i++)
        prog_get(kws[i])->kind = ENT_KEYWORD;

    struct { uint32_t s; uint32_t a; } prims[] = {
        { S_ADD, 2 }, { S_SUB, 2 }, { S_MUL, 2 }, { S_DIV, 2 }, { S_MOD, 2 },
        { S_LT, 2 }, { S_EQ, 2 }, { S_EQUAL, 2 }, { S_INTP, 1 }
    };
    for (size_t i = 0; i < sizeof(prims) / sizeof(prims[0]); i++) {
        ProgEntry *e = prog_get(prims[i].s);
        e->kind = ENT_PRIM; e->arity = prims[i].a;
    }

    const char *builtin_src =
        "(data Bool (False) (True)) (data List (Nil) (Cons head tail)) "
        "(data Fault (TypeError) (MatchFailure) (OutOfFuel))";
    SxVec ds = read_source((const uint8_t *)builtin_src, strlen(builtin_src));
    for (size_t i = 0; i < ds.len; i++) declare_decl(ds.items[i]);
    free(ds.items);
}

#ifndef KC_NATIVE_GENERATED
static void kc_load_program(char **files, int nfiles) {
    init_builtins();
    for (int f = 0; f < nfiles; f++) {
        size_t len = 0;
        uint8_t *bytes = read_octets(files[f], &len);
        SxVec ds = read_source(bytes, len);
        free(bytes);
        for (size_t i = 0; i < ds.len; i++) declare_decl(ds.items[i]);
        free(ds.items);
    }
    for (uint32_t sym = 0; sym < g_nsyms; sym++) {
        ProgEntry *e = prog_get(sym);
        if (e->kind == ENT_GLOBAL) {
            Sexpr *plist = (Sexpr *)e->params;
            uint32_t np = 0;
            e->params = check_params(plist, &np);
            e->arity = np;
            Scope gsc = { e->params, np, NULL };
            e->body = check_expr(e->raw_body, np ? &gsc : NULL);
        }
    }
}
#endif

static Val eval_const_expr(Expr *e) {
    if (e->kind == EX_INT) return e->ival;
    if (e->kind == EX_CON) {
        Val *fs = e->n ? (Val *)xmalloc(e->n * sizeof(Val)) : NULL;
        for (uint32_t i = 0; i < e->n; i++) fs[i] = eval_const_expr(e->args[i]);
        Val r = mk_con(e->sym, e->n, fs);
        free(fs);
        return r;
    }
    fail("an argument must be a constant value");
    return 0;
}

static Val *kc_parse_values(const uint8_t *bytes, size_t blen, size_t *out_n) {
    SxVec forms = read_source(bytes, blen);
    Val *vals = forms.len ? (Val *)xmalloc(forms.len * sizeof(Val)) : NULL;
    for (size_t i = 0; i < forms.len; i++) {
        Expr *e = check_expr(forms.items[i], NULL);
        vals[i] = eval_const_expr(e);
    }
    *out_n = forms.len;
    free(forms.items);
    return vals;
}

/* =====================================================================
 * (e) Primitives (§3, C-7, C-8)
 * ===================================================================== */
typedef struct { bool is_abort; Val v1, v2; } Result;

static inline Result apply_prim(uint32_t sym, uint32_t n, const Val *vals) {
    if (sym == S_INTP) return (Result){ false, kc_bool(val_is_int(vals[0])), 0 };
    if (sym == S_EQUAL) {
        Val a = vals[0], b = vals[1];
        if (val_has_closure(a) || val_has_closure(b))
            return (Result){ true, g_val_typeerr, kc_list(vals, 2) };
        return (Result){ false, kc_bool(a == b || kc_equal(a, b)), 0 };
    }
    Val a = vals[0], b = vals[1];
    if (VAL_IS_SMALL(a) && VAL_IS_SMALL(b)) {
        if (sym == S_EQ) return (Result){ false, kc_bool(a == b), 0 };
        if (sym == S_LT) return (Result){ false, kc_bool(VAL_TO_SMALL(a) < VAL_TO_SMALL(b)), 0 };
        if (sym == S_ADD) {
            int64_t r = VAL_TO_SMALL(a) + VAL_TO_SMALL(b);
            if (r >= SMALL_INT_MIN && r <= SMALL_INT_MAX) return (Result){ false, VAL_SMALL(r), 0 };
            return (Result){ false, val_from_i64(r), 0 };
        }
        if (sym == S_SUB) {
            int64_t r = VAL_TO_SMALL(a) - VAL_TO_SMALL(b);
            if (r >= SMALL_INT_MIN && r <= SMALL_INT_MAX) return (Result){ false, VAL_SMALL(r), 0 };
            return (Result){ false, val_from_i64(r), 0 };
        }
    }
    if (!val_is_int(a) || !val_is_int(b))
        return (Result){ true, g_val_typeerr, kc_list(vals, n) };
    if (sym == S_ADD) return (Result){ false, int_add_sub(a, b, 0), 0 };
    if (sym == S_SUB) return (Result){ false, int_add_sub(a, b, 1), 0 };
    if (sym == S_MUL) return (Result){ false, int_mul(a, b), 0 };
    if (sym == S_LT)  return (Result){ false, kc_bool(int_cmp(a, b) < 0), 0 };
    if (sym == S_EQ)  return (Result){ false, kc_bool(int_cmp(a, b) == 0), 0 };
    if (sym == S_DIV || sym == S_MOD) {
        if (b == VAL_SMALL(0)) return (Result){ true, g_val_typeerr, kc_list(vals, 2) };
        return (Result){ false, int_divmod(a, b, sym == S_MOD), 0 };
    }
    return (Result){ true, g_val_typeerr, kc_list(vals, n) };
}

/* =====================================================================
 * (d) Explicit-stack CEK machine (§4, §7, C-9, C-12)
 *     or KC-to-C native compiled backend (when KC_NATIVE_GENERATED set)
 * ===================================================================== */
#ifdef KC_NATIVE_GENERATED

static _Thread_local int64_t g_native_fuel;
static _Thread_local jmp_buf g_abort_jmp;
static _Thread_local Result g_abort_res;
static _Thread_local uintptr_t g_stack_limit = 0;

static void init_native_stack_limit(size_t stack_bytes) {
    volatile char probe = 0;
    uintptr_t sp = (uintptr_t)&probe;
    size_t margin = 2ULL << 20;
    size_t usable = (stack_bytes > margin) ? (stack_bytes - margin) : (1ULL << 20);
    g_stack_limit = (sp > usable) ? (sp - usable) : 0;
}

static _Noreturn void kc_native_abort(Val tag, Val payload) {
    g_abort_res = (Result){ true, tag, payload };
    longjmp(g_abort_jmp, 1);
}

#define KC_TICK() do { \
    volatile char _sp_probe; \
    if (__builtin_expect(g_native_fuel <= 0 || (g_stack_limit && (uintptr_t)&_sp_probe < g_stack_limit), 0)) \
        kc_native_abort(g_val_oof, VAL_SMALL(0)); \
    g_native_fuel--; \
} while (0)

static __attribute__((unused)) Val mk_perm_bigint(const char *s) {
    Val v = parse_int_str(s, strlen(s));
    if (VAL_IS_SMALL(v)) return v;
    BigInt *b = (BigInt *)VAL_TO_OBJ(v);
    size_t sz = sizeof(BigInt) + (size_t)b->hdr.len * sizeof(uint32_t);
    BigInt *p = (BigInt *)aalloc(sz);
    memcpy(p, b, sz);
    p->hdr.pad = 1;
    return VAL_OBJ(p);
}

static inline Val mk_con1(uint32_t sym, Val a0) {
    Val f[1] = { a0 };
    return mk_con(sym, 1, f);
}
static inline Val mk_con2(uint32_t sym, Val a0, Val a1) {
    Val f[2] = { a0, a1 };
    return mk_con(sym, 2, f);
}
static inline Val mk_con3(uint32_t sym, Val a0, Val a1, Val a2) {
    Val f[3] = { a0, a1, a2 };
    return mk_con(sym, 3, f);
}

static inline Val kc_add(Val a, Val b) {
    if (__builtin_expect(VAL_IS_SMALL(a) && VAL_IS_SMALL(b), 1)) {
        int64_t r = VAL_TO_SMALL(a) + VAL_TO_SMALL(b);
        if (__builtin_expect(r >= SMALL_INT_MIN && r <= SMALL_INT_MAX, 1)) return VAL_SMALL(r);
        return val_from_i64(r);
    }
    if (!val_is_int(a) || !val_is_int(b)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return int_add_sub(a, b, 0);
}
static inline Val kc_sub(Val a, Val b) {
    if (__builtin_expect(VAL_IS_SMALL(a) && VAL_IS_SMALL(b), 1)) {
        int64_t r = VAL_TO_SMALL(a) - VAL_TO_SMALL(b);
        if (__builtin_expect(r >= SMALL_INT_MIN && r <= SMALL_INT_MAX, 1)) return VAL_SMALL(r);
        return val_from_i64(r);
    }
    if (!val_is_int(a) || !val_is_int(b)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return int_add_sub(a, b, 1);
}
static inline Val kc_mul(Val a, Val b) {
    if (!val_is_int(a) || !val_is_int(b)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return int_mul(a, b);
}
static inline Val kc_div(Val a, Val b) {
    if (!val_is_int(a) || !val_is_int(b) || b == VAL_SMALL(0)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return int_divmod(a, b, 0);
}
static inline Val kc_mod(Val a, Val b) {
    if (!val_is_int(a) || !val_is_int(b) || b == VAL_SMALL(0)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return int_divmod(a, b, 1);
}
static inline Val kc_lt(Val a, Val b) {
    if (__builtin_expect(VAL_IS_SMALL(a) && VAL_IS_SMALL(b), 1))
        return kc_bool(VAL_TO_SMALL(a) < VAL_TO_SMALL(b));
    if (!val_is_int(a) || !val_is_int(b)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return kc_bool(int_cmp(a, b) < 0);
}
static inline Val kc_eq(Val a, Val b) {
    if (__builtin_expect(VAL_IS_SMALL(a) && VAL_IS_SMALL(b), 1))
        return kc_bool(a == b);
    if (!val_is_int(a) || !val_is_int(b)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return kc_bool(int_cmp(a, b) == 0);
}
static inline Val kc_equal_p(Val a, Val b) {
    if (val_has_closure(a) || val_has_closure(b)) {
        Val vs[2] = { a, b };
        kc_native_abort(g_val_typeerr, kc_list(vs, 2));
    }
    return kc_bool(a == b || kc_equal(a, b));
}
static inline Val kc_intp(Val a) {
    return kc_bool(val_is_int(a));
}

static Val kc_mk_closure(uint32_t arity, KcNativeLam fn, uint32_t ncaps, const Val *caps) {
    ClosureObj *cl = (ClosureObj *)valloc(sizeof(ClosureObj) + (size_t)ncaps * sizeof(Val));
    cl->hdr.kind = OBJ_CLOSURE;
    cl->hdr.tag = arity;
    cl->hdr.len = ncaps;
    cl->hdr.pad = g_alloc_pad;
    cl->hdr.info = INFO_CLOSURE_BIT;
    cl->fn = fn;
    if (ncaps) memcpy(cl->caps, caps, (size_t)ncaps * sizeof(Val));
    return VAL_OBJ(cl);
}

static inline Val kc_call_closure(Val f, uint32_t nargs, const Val *args) {
    if (!val_is_closure(f) || VAL_TO_OBJ(f)->tag != nargs)
        kc_native_abort(g_val_typeerr, f);
    ClosureObj *cl = (ClosureObj *)VAL_TO_OBJ(f);
    return cl->fn(cl->caps, args);
}

#include KC_NATIVE_GENERATED

static Result kc_run_sym(uint32_t sym, const Val *args, size_t nargs, int64_t fuel) {
    ProgEntry *def = prog_get(sym);
    if (def->kind != ENT_GLOBAL || def->arity != nargs) fail("bad entry call #%u/%zu", sym, nargs);
    memo_clear();
    g_native_fuel = fuel;
    if (setjmp(g_abort_jmp) != 0) return g_abort_res;
    Val res = kc_native_dispatch(sym, args);
    return (Result){ false, res, 0 };
}

static Result kc_run(const char *fn_name, const Val *args, size_t nargs, int64_t fuel) {
    return kc_run_sym(intern(fn_name), args, nargs, fuel);
}

#else /* !KC_NATIVE_GENERATED */
/* =====================================================================
 * (d) Explicit-stack CEK machine (§4, §7, C-9, C-12)
 * ===================================================================== */
enum { FR_ARGS = 1, FR_LET = 2, FR_MATCH = 3, FR_MEMO = 4 };
enum { MODE_EVAL = 1, MODE_NEXT = 2, MODE_RETURN = 3 };

typedef struct {
    int kind;
    Expr *node;
    Env *env;
    uint32_t idx;
    size_t vbase;
    uint32_t gsym;
    uint64_t mhash;
} Frame;

static inline Env *env_push(Env *next, Val val) {
    Env *e = (Env *)valloc(sizeof(Env) + sizeof(Val));
    e->next = next; e->fwd = NULL; e->len = 1; e->vals[0] = val;
    return e;
}

static inline Env *env_bind(Env *base, uint32_t n, const Val *vals) {
    if (n == 0) return base;
    Env *e = (Env *)valloc(sizeof(Env) + (size_t)n * sizeof(Val));
    e->next = base; e->fwd = NULL; e->len = n;
    for (uint32_t i = 0; i < n; i++) e->vals[i] = vals[i];
    return e;
}

static inline Val env_lookup(Env *e, uint32_t depth, uint32_t slot) {
    while (depth--) e = e->next;
    return e->vals[slot];
}

static void gc_collect_midrun(Env **env_p, Frame *stk, size_t sp, Val *vstk) {
    GcState gs = { 0 };
    gs.dest_pad = (uint8_t)g_alloc_pad;
    hc_reseed_builtins();
    for (size_t i = 0; i < g_next_roots; i++) *g_ext_roots[i] = gc_copy_one(*g_ext_roots[i], &gs);
    *env_p = gc_copy_env(*env_p, &gs);
    for (size_t i = 0; i < sp; i++) {
        Frame *fr = &stk[i];
        if (fr->kind == FR_ARGS) {
            fr->env = gc_copy_env(fr->env, &gs);
            for (uint32_t j = 0; j < fr->idx; j++) vstk[fr->vbase + j] = gc_copy_one(vstk[fr->vbase + j], &gs);
        } else if (fr->kind == FR_LET || fr->kind == FR_MATCH) {
            fr->env = gc_copy_env(fr->env, &gs);
        } else if (fr->kind == FR_MEMO) {
            for (uint32_t j = 0; j < fr->idx; j++) vstk[fr->vbase + j] = gc_copy_one(vstk[fr->vbase + j], &gs);
        }
    }
    if (g_memo && g_memo_count > 0) {
        uint32_t gen = g_memo_gen;
        for (uint32_t i = 0; i < g_memo_cap; i++) {
            if (g_memo[i].gen == gen) {
                uint32_t ar = g_memo[i].arity;
                if (ar <= 4) {
                    for (uint32_t j = 0; j < ar; j++) g_memo[i].u.a[j] = gc_copy_one(g_memo[i].u.a[j], &gs);
                } else {
                    Val *na = (Val *)arena_alloc(&gs.new_arena, (size_t)ar * sizeof(Val), &gs.new_bytes);
                    for (uint32_t j = 0; j < ar; j++) na[j] = gc_copy_one(g_memo[i].u.args[j], &gs);
                    g_memo[i].u.args = na;
                }
                g_memo[i].res = gc_copy_one(g_memo[i].res, &gs);
            }
        }
    }
    gc_drain(&gs);
    gc_finish(&gs);
}

static _Thread_local Frame *g_stk = NULL;
static _Thread_local size_t g_stk_cap = 0;
static _Thread_local Val *g_vstk = NULL;
static _Thread_local size_t g_vstk_cap = 0;

static Result machine(Expr *ctl, Env *env, int64_t fuel) {
    int mode = MODE_EVAL;
    Val val = 0;
    if (!g_stk) { g_stk_cap = 1024; g_stk = (Frame *)xmalloc(g_stk_cap * sizeof(Frame)); }
    if (!g_vstk) { g_vstk_cap = 4096; g_vstk = (Val *)xmalloc(g_vstk_cap * sizeof(Val)); }
    Frame *stk = g_stk;
    size_t cap = g_stk_cap, sp = 0;
    Val *vstk = g_vstk;
    size_t vcap = g_vstk_cap, vsp = 0;
    Expr *app_node = NULL;
    size_t app_vbase = 0;
    Val *app_vals = NULL;
    uint32_t app_n = 0;

    #define PUSH_FRAME(f) do { \
        if (sp == cap) { cap *= 2; g_stk = stk = (Frame *)xrealloc(stk, cap * sizeof(Frame)); g_stk_cap = cap; } \
        stk[sp++] = (f); \
    } while (0)
    #define ENSURE_VSTK(need) do { \
        if (vsp + (need) > vcap) { \
            while (vsp + (need) > vcap) vcap *= 2; \
            g_vstk = vstk = (Val *)xrealloc(vstk, vcap * sizeof(Val)); g_vstk_cap = vcap; \
        } \
    } while (0)

    for (;;) {
        if (mode == MODE_EVAL) {
            if (!g_no_midrun_gc && g_vbytes > g_gc_threshold) gc_collect_midrun(&env, stk, sp, vstk);
            switch (ctl->kind) {
            case EX_INT:
                val = ctl->ival; mode = MODE_RETURN; break;
            case EX_VAR:
                val = env_lookup(env, ctl->depth, ctl->slot); mode = MODE_RETURN; break;
            case EX_LAM: {
                ClosureObj *cl = (ClosureObj *)valloc(sizeof(ClosureObj));
                cl->hdr.kind = OBJ_CLOSURE;
                cl->hdr.tag = ctl->n;
                cl->hdr.len = 0;
                cl->hdr.pad = g_alloc_pad;
                cl->hdr.info = INFO_CLOSURE_BIT | 7ULL;
                cl->params = ctl->params;
                cl->body = ctl->e1;
                cl->env = env;
                val = VAL_OBJ(cl);
                mode = MODE_RETURN;
                break;
            }
            case EX_LET:
                if (ctl->e1->kind == EX_VAR) {
                    env = env_push(env, env_lookup(env, ctl->e1->depth, ctl->e1->slot));
                    ctl = ctl->e2;
                } else if (ctl->e1->kind == EX_INT) {
                    env = env_push(env, ctl->e1->ival);
                    ctl = ctl->e2;
                } else {
                    PUSH_FRAME(((Frame){ FR_LET, ctl, env, 0, 0, 0, 0 }));
                    ctl = ctl->e1;
                }
                break;
            case EX_MATCH:
                if (ctl->e1->kind == EX_VAR) {
                    val = env_lookup(env, ctl->e1->depth, ctl->e1->slot);
                    goto do_match_inline;
                }
                PUSH_FRAME(((Frame){ FR_MATCH, ctl, env, 0, 0, 0, 0 }));
                ctl = ctl->e1;
                break;
            default: {
                uint32_t n = ctl->n;
                ENSURE_VSTK(n);
                size_t vbase = vsp;
                uint32_t idx = 0;
                while (idx < n) {
                    Expr *a = ctl->args[idx];
                    if (a->kind == EX_VAR) vstk[vbase + idx++] = env_lookup(env, a->depth, a->slot);
                    else if (a->kind == EX_INT) vstk[vbase + idx++] = a->ival;
                    else break;
                }
                if (idx == n) {
                    app_node = ctl;
                    app_vbase = vbase;
                    app_vals = vstk + vbase;
                    app_n = n;
                    goto do_apply;
                }
                vsp = vbase + n;
                PUSH_FRAME(((Frame){ FR_ARGS, ctl, env, idx, vbase, 0, 0 }));
                ctl = ctl->args[idx];
                break;
            }
            }
            continue;
        do_match_inline: {
                if (g_shelve_theorems && val_is_con(val) && VAL_TO_OBJ(val)->tag == S_SHELVED_BODY)
                    val = shelf_unpack_val(val);
                Expr *node = ctl;
                Clause *hit = NULL;
                bool is_c = val_is_con(val);
                uint32_t ctag = is_c ? VAL_TO_OBJ(val)->tag : 0;
                for (uint32_t i = 0; i < node->n; i++) {
                    if (node->clauses[i].is_default || (is_c && node->clauses[i].ctor == ctag)) {
                        hit = &node->clauses[i];
                        break;
                    }
                }
                if (!hit) return (Result){ true, g_val_matchfail, val };
                if (hit->is_default) {
                    ctl = hit->body;
                } else {
                    ConObj *co = (ConObj *)VAL_TO_OBJ(val);
                    env = env_bind(env, hit->nvars, co->fields);
                    ctl = hit->body;
                }
                continue;
            }
        } else if (mode == MODE_NEXT) {
            Frame *fr = &stk[sp - 1];
            Expr *node = fr->node;
            while (fr->idx < node->n) {
                Expr *a = node->args[fr->idx];
                if (a->kind == EX_VAR) vstk[fr->vbase + fr->idx++] = env_lookup(fr->env, a->depth, a->slot);
                else if (a->kind == EX_INT) vstk[fr->vbase + fr->idx++] = a->ival;
                else break;
            }
            if (fr->idx < node->n) {
                ctl = node->args[fr->idx];
                env = fr->env;
                mode = MODE_EVAL;
                continue;
            }
            app_node = node;
            app_vbase = fr->vbase;
            app_vals = vstk + app_vbase;
            app_n = node->n;
            vsp = app_vbase;
            sp--;
        do_apply:
            switch (app_node->kind) {
            case EX_CON:
                val = mk_con(app_node->sym, app_n, app_vals);
                mode = MODE_RETURN;
                break;
            case EX_PRIM: {
                Result r = apply_prim(app_node->sym, app_n, app_vals);
                if (r.is_abort) return r;
                val = r.v1; mode = MODE_RETURN;
                break;
            }
            case EX_ABORT:
                return (Result){ true, app_vals[0], app_vals[1] };
            case EX_GLOBAL: {
                ProgEntry *def = app_node->def;
                if (!def) app_node->def = def = prog_get(app_node->sym);
                if (fuel <= 0) return (Result){ true, g_val_oof, VAL_SMALL(0) };
                fuel--;
                uint64_t mh = 0;
                if (def->memo) {
                    if (memo_find(app_node->sym, app_n, app_vals, &mh, &val)) {
                        mode = MODE_RETURN;
                        break;
                    }
                    if (mh != 0) {
                        vsp = app_vbase + app_n;
                        PUSH_FRAME(((Frame){ FR_MEMO, NULL, NULL, app_n, app_vbase, app_node->sym, mh }));
                        env = env_bind(NULL, app_n, app_vals);
                        ctl = def->body;
                        mode = MODE_EVAL;
                        break;
                    }
                }
                env = env_bind(NULL, app_n, app_vals);
                ctl = def->body;
                mode = MODE_EVAL;
                break;
            }
            case EX_CALL: {
                Val fv = app_vals[0];
                uint32_t nxs = app_n - 1;
                if (!val_is_closure(fv) || VAL_TO_OBJ(fv)->tag != nxs)
                    return (Result){ true, g_val_typeerr, fv };
                if (fuel <= 0) return (Result){ true, g_val_oof, VAL_SMALL(0) };
                fuel--;
                ClosureObj *cl = (ClosureObj *)VAL_TO_OBJ(fv);
                env = env_bind(cl->env, nxs, app_vals + 1);
                ctl = cl->body;
                mode = MODE_EVAL;
                break;
            }
            }
        } else { /* MODE_RETURN */
            if (sp == 0) return (Result){ false, val, 0 };
            Frame *fr = &stk[sp - 1];
            if (fr->kind == FR_ARGS) {
                vstk[fr->vbase + fr->idx++] = val;
                mode = MODE_NEXT;
            } else if (fr->kind == FR_LET) {
                Expr *node = fr->node;
                Env *fenv = fr->env;
                sp--;
                env = env_push(fenv, val);
                ctl = node->e2;
                mode = MODE_EVAL;
            } else if (fr->kind == FR_MEMO) {
                memo_store(fr->gsym, fr->idx, vstk + fr->vbase, fr->mhash, val);
                vsp = fr->vbase;
                sp--;
            } else { /* FR_MATCH */
                if (g_shelve_theorems && val_is_con(val) && VAL_TO_OBJ(val)->tag == S_SHELVED_BODY)
                    val = shelf_unpack_val(val);
                Expr *node = fr->node;
                Env *fenv = fr->env;
                sp--;
                Clause *hit = NULL;
                bool is_c = val_is_con(val);
                uint32_t ctag = is_c ? VAL_TO_OBJ(val)->tag : 0;
                for (uint32_t i = 0; i < node->n; i++) {
                    if (node->clauses[i].is_default || (is_c && node->clauses[i].ctor == ctag)) {
                        hit = &node->clauses[i];
                        break;
                    }
                }
                if (!hit) return (Result){ true, g_val_matchfail, val };
                if (hit->is_default) {
                    env = fenv; ctl = hit->body; mode = MODE_EVAL;
                } else {
                    ConObj *co = (ConObj *)VAL_TO_OBJ(val);
                    env = env_bind(fenv, hit->nvars, co->fields);
                    ctl = hit->body; mode = MODE_EVAL;
                }
            }
        }
    }
    #undef PUSH_FRAME
    #undef ENSURE_VSTK
}

static Result kc_run_sym(uint32_t sym, const Val *args, size_t nargs, int64_t fuel) {
    ProgEntry *def = prog_get(sym);
    if (def->kind != ENT_GLOBAL || def->arity != nargs) fail("bad entry call #%u/%zu", sym, nargs);
    memo_clear();
    if (fuel <= 0) return (Result){ true, g_val_oof, VAL_SMALL(0) };
    Env *env = env_bind(NULL, (uint32_t)nargs, args);
    return machine(def->body, env, fuel - 1);
}

static Result kc_run(const char *fn_name, const Val *args, size_t nargs, int64_t fuel) {
    return kc_run_sym(intern(fn_name), args, nargs, fuel);
}
#endif /* KC_NATIVE_GENERATED */

/* =====================================================================
 * (f) Canonical printer (§11, C-12 explicit worklist)
 * ===================================================================== */
typedef struct { int is_str; const char *s; Val v; } PrintItem;

static void kc_print_value(Val v, FILE *out) {
    size_t cap = 128, top = 0;
    PrintItem *stk = (PrintItem *)xmalloc(cap * sizeof(PrintItem));
    stk[top++] = (PrintItem){ 0, NULL, v };
    while (top > 0) {
        PrintItem it = stk[--top];
        if (it.is_str) { fputs(it.s, out); continue; }
        Val x = it.v;
        if (val_is_int(x)) {
            print_int(x, out);
        } else if (val_is_closure(x)) {
            fprintf(out, "#<closure %u>", VAL_TO_OBJ(x)->tag);
        } else {
            ConObj *c = (ConObj *)VAL_TO_OBJ(x);
            fprintf(out, "(%s", g_syms[c->hdr.tag].name);
            size_t need = 1 + (size_t)c->hdr.len * 2;
            if (top + need > cap) { while (top + need > cap) cap *= 2; stk = (PrintItem *)xrealloc(stk, cap * sizeof(PrintItem)); }
            stk[top++] = (PrintItem){ 1, ")", 0 };
            for (uint32_t i = c->hdr.len; i-- > 0;) {
                stk[top++] = (PrintItem){ 0, NULL, c->fields[i] };
                stk[top++] = (PrintItem){ 1, " ", 0 };
            }
        }
    }
    free(stk);
}

static void kc_print_result(Result r, FILE *out) {
    if (!r.is_abort) {
        fputs("(value ", out); kc_print_value(r.v1, out); fputs(")\n", out);
    } else {
        fputs("(abort ", out); kc_print_value(r.v1, out); fputc(' ', out); kc_print_value(r.v2, out); fputs(")\n", out);
    }
}

/* =====================================================================
 * (i) JSON step (C-14, assumption A-JSON)
 * ===================================================================== */
typedef struct {
    const uint32_t *s;
    size_t i, n;
    jmp_buf bad;
} JParser;

static void j_bad(JParser *p) { longjmp(p->bad, 1); }
static inline int32_t j_peek(JParser *p) { return p->i < p->n ? (int32_t)p->s[p->i] : -1; }
static inline uint32_t j_next(JParser *p) { if (p->i >= p->n) j_bad(p); return p->s[p->i++]; }
static inline void j_expect(JParser *p, uint32_t c) { if (j_next(p) != c) j_bad(p); }
static void j_ws(JParser *p) {
    while (p->i < p->n) {
        uint32_t c = p->s[p->i];
        if (c == 32 || c == 9 || c == 10 || c == 13) p->i++; else break;
    }
}
static uint32_t j_hex4(JParser *p) {
    uint32_t v = 0;
    for (int k = 0; k < 4; k++) {
        uint32_t c = j_next(p);
        uint32_t d;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
        else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
        else j_bad(p);
        v = (v << 4) | d;
    }
    return v;
}
static uint32_t j_escape_u(JParser *p) {
    uint32_t hi = j_hex4(p);
    if (hi >= 0xDC00 && hi <= 0xDFFF) j_bad(p);
    if (hi < 0xD800 || hi > 0xDBFF) return hi;
    j_expect(p, '\\'); j_expect(p, 'u');
    uint32_t lo = j_hex4(p);
    if (lo < 0xDC00 || lo > 0xDFFF) j_bad(p);
    return 0x10000U + ((hi - 0xD800U) << 10) + (lo - 0xDC00U);
}
static Val j_str(JParser *p) {
    j_expect(p, '"');
    Val sbuf[128];
    size_t cap = 128, len = 0;
    Val *out = sbuf;
    for (;;) {
        uint32_t c = j_next(p);
        if (c == '"') break;
        if (c < 32) { if (out != sbuf) free(out); j_bad(p); }
        if (c == '\\') {
            uint32_t e = j_next(p);
            switch (e) {
            case '"':  c = '"'; break;
            case '\\': c = '\\'; break;
            case '/':  c = '/'; break;
            case 'b':  c = 8; break;
            case 'f':  c = 12; break;
            case 'n':  c = 10; break;
            case 'r':  c = 13; break;
            case 't':  c = 9; break;
            case 'u':  c = j_escape_u(p); break;
            default:   if (out != sbuf) free(out); j_bad(p);
            }
        }
        if (len == cap) {
            size_t ncap = cap * 2;
            if (out == sbuf) {
                out = (Val *)xmalloc(ncap * sizeof(Val));
                memcpy(out, sbuf, len * sizeof(Val));
            } else {
                out = (Val *)xrealloc(out, ncap * sizeof(Val));
            }
            cap = ncap;
        }
        out[len++] = VAL_SMALL((int64_t)c);
    }
    Val r = kc_list(out, len);
    if (out != sbuf) free(out);
    return r;
}
static Val j_num(JParser *p) {
    size_t start = p->i;
    if (j_peek(p) == '-') p->i++;
    if (j_peek(p) == '0') { p->i++; }
    else if (j_peek(p) >= '1' && j_peek(p) <= '9') {
        while (j_peek(p) >= '0' && j_peek(p) <= '9') p->i++;
    } else j_bad(p);
    size_t len = p->i - start;
    char sbuf[64];
    char *buf = (len < sizeof(sbuf)) ? sbuf : (char *)xmalloc(len + 1);
    for (size_t k = 0; k < len; k++) buf[k] = (char)p->s[start + k];
    buf[len] = '\0';
    Val iv = parse_int_str(buf, len);
    if (buf != sbuf) free(buf);
    return mk_con(S_JINT, 1, &iv);
}
static Val j_value(JParser *p, int depth);
static Val j_arr(JParser *p, int depth) {
    p->i++; j_ws(p);
    Val sbuf[64];
    size_t cap = 64, len = 0;
    Val *items = sbuf;
    if (j_peek(p) != ']') {
        for (;;) {
            Val v = j_value(p, depth + 1);
            if (len == cap) {
                size_t ncap = cap * 2;
                if (items == sbuf) {
                    items = (Val *)xmalloc(ncap * sizeof(Val));
                    memcpy(items, sbuf, len * sizeof(Val));
                } else {
                    items = (Val *)xrealloc(items, ncap * sizeof(Val));
                }
                cap = ncap;
            }
            items[len++] = v;
            if (j_peek(p) == ',') p->i++; else break;
        }
    }
    if (j_peek(p) != ']') { if (items != sbuf) free(items); j_bad(p); }
    p->i++;
    Val lst = kc_list(items, len);
    if (items != sbuf) free(items);
    return mk_con(S_JARR, 1, &lst);
}
static Val j_obj(JParser *p, int depth) {
    p->i++; j_ws(p);
    Val sbuf[32];
    size_t cap = 32, len = 0;
    Val *fields = sbuf;
    if (j_peek(p) != '}') {
        for (;;) {
            j_ws(p);
            if (j_peek(p) != '"') { if (fields != sbuf) free(fields); j_bad(p); }
            Val k = j_str(p);
            j_ws(p);
            if (j_peek(p) != ':') { if (fields != sbuf) free(fields); j_bad(p); }
            p->i++;
            Val v = j_value(p, depth + 1);
            Val kv[2] = { k, v };
            Val fld = mk_con(S_JFIELD, 2, kv);
            if (len == cap) {
                size_t ncap = cap * 2;
                if (fields == sbuf) {
                    fields = (Val *)xmalloc(ncap * sizeof(Val));
                    memcpy(fields, sbuf, len * sizeof(Val));
                } else {
                    fields = (Val *)xrealloc(fields, ncap * sizeof(Val));
                }
                cap = ncap;
            }
            fields[len++] = fld;
            if (j_peek(p) == ',') p->i++; else break;
        }
    }
    if (j_peek(p) != '}') { if (fields != sbuf) free(fields); j_bad(p); }
    p->i++;
    Val lst = kc_list(fields, len);
    if (fields != sbuf) free(fields);
    return mk_con(S_JOBJ, 1, &lst);
}
static Val j_word(JParser *p, const char *w, uint32_t sym) {
    for (size_t k = 0; w[k]; k++) j_expect(p, (uint8_t)w[k]);
    return mk_con(sym, 0, NULL);
}
static Val j_value(JParser *p, int depth) {
    if (depth > 512) j_bad(p);
    j_ws(p);
    int32_t c = j_peek(p);
    Val v;
    if (c == '{') v = j_obj(p, depth);
    else if (c == '[') v = j_arr(p, depth);
    else if (c == '"') { Val s = j_str(p); v = mk_con(S_JSTR, 1, &s); }
    else if (c == 't') v = j_word(p, "true", S_JTRUE);
    else if (c == 'f') v = j_word(p, "false", S_JFALSE);
    else if (c == 'n') v = j_word(p, "null", S_JNULL);
    else if (c == '-' || (c >= '0' && c <= '9')) v = j_num(p);
    else j_bad(p);
    j_ws(p);
    return v;
}
static Val json_line(const uint8_t *buf, size_t start, size_t end) {
    uint32_t cps_buf[512];
    size_t n = 0;
    uint32_t *cps = utf8_decode_buf(buf, start, end, cps_buf, 512, &n);
    if (!cps) return mk_con(S_JBAD, 0, NULL);
    JParser p;
    p.s = cps; p.i = 0; p.n = n;
    Val v;
    if (setjmp(p.bad) != 0) {
        v = mk_con(S_JBAD, 0, NULL);
    } else {
        v = j_value(&p, 0);
        if (p.i < p.n) v = mk_con(S_JBAD, 0, NULL);
    }
    if (cps != cps_buf) free(cps);
    return v;
}
static Val kc_json_lines(const uint8_t *octets, size_t len) {
    size_t cap = 64, nlines = 0, start = 0;
    Val *lines = (Val *)xmalloc(cap * sizeof(Val));
    while (start < len) {
        size_t end = start;
        while (end < len && octets[end] != 10) end++;
        if (nlines == cap) { cap *= 2; lines = (Val *)xrealloc(lines, cap * sizeof(Val)); }
        lines[nlines++] = json_line(octets, start, end);
        start = end + 1;
    }
    Val r = kc_list(lines, nlines);
    free(lines);
    return r;
}

/* =====================================================================
 * Standalone export checker (--check-export FILE.ndjson)
 *   Runs kernel/export.kc (read-header, chunked read-lines, read-items)
 *   and kernel/decl.kc (empty-env, check-declaration) completely outside SBCL.
 * ===================================================================== */
static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void kc_name_buf(Val v, char **buf, size_t *len, size_t *cap) {
    uint32_t S_ANON = intern("Anon"), S_STR = intern("Str"), S_NUM = intern("Num");
    #define NB_PUT(ch) do { \
        if (*len + 2 > *cap) { *cap = *cap ? (*cap) * 2 : 64; *buf = (char *)xrealloc(*buf, *cap); } \
        (*buf)[(*len)++] = (char)(ch); \
    } while (0)
    if (!val_is_con(v)) { NB_PUT('?'); return; }
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    if (c->hdr.tag == S_ANON) {
        const char *s = "[anonymous]";
        while (*s) NB_PUT(*s++);
        return;
    }
    if (c->hdr.tag == S_STR && c->hdr.len == 2) {
        Val p = c->fields[0], cs = c->fields[1];
        if (!val_is_con(p) || VAL_TO_OBJ(p)->tag != S_ANON) {
            kc_name_buf(p, buf, len, cap);
            NB_PUT('.');
        }
        bool needs_quote = false;
        Val scan = cs;
        while (val_is_con(scan) && VAL_TO_OBJ(scan)->tag == S_CONS) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(scan);
            if (VAL_IS_SMALL(cell->fields[0])) {
                uint32_t cp = (uint32_t)VAL_TO_SMALL(cell->fields[0]);
                if (cp == '.' || cp == ',' || cp == 0xAB || cp == 0xBB || cp <= 0x20) {
                    needs_quote = true; break;
                }
            }
            scan = cell->fields[1];
        }
        if (needs_quote) { NB_PUT(0xC2); NB_PUT(0xAB); } /* « */
        while (val_is_con(cs) && VAL_TO_OBJ(cs)->tag == S_CONS) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(cs);
            if (VAL_IS_SMALL(cell->fields[0])) {
                uint32_t cp = (uint32_t)VAL_TO_SMALL(cell->fields[0]);
                if (cp < 0x80) { NB_PUT(cp); }
                else if (cp < 0x800) { NB_PUT(0xC0 | (cp >> 6)); NB_PUT(0x80 | (cp & 0x3F)); }
                else if (cp < 0x10000) { NB_PUT(0xE0 | (cp >> 12)); NB_PUT(0x80 | ((cp >> 6) & 0x3F)); NB_PUT(0x80 | (cp & 0x3F)); }
                else { NB_PUT(0xF0 | (cp >> 18)); NB_PUT(0x80 | ((cp >> 12) & 0x3F)); NB_PUT(0x80 | ((cp >> 6) & 0x3F)); NB_PUT(0x80 | (cp & 0x3F)); }
            }
            cs = cell->fields[1];
        }
        if (needs_quote) { NB_PUT(0xC2); NB_PUT(0xBB); } /* » */
        return;
    }
    if (c->hdr.tag == S_NUM && c->hdr.len == 2) {
        Val p = c->fields[0], k = c->fields[1];
        if (!val_is_con(p) || VAL_TO_OBJ(p)->tag != S_ANON) {
            kc_name_buf(p, buf, len, cap);
            NB_PUT('.');
        }
        char tmp[32];
        int n = VAL_IS_SMALL(k) ? snprintf(tmp, sizeof(tmp), "%" PRId64, VAL_TO_SMALL(k)) : snprintf(tmp, sizeof(tmp), "?");
        for (int i = 0; i < n; i++) NB_PUT(tmp[i]);
        return;
    }
    NB_PUT('?');
    #undef NB_PUT
}

static char *kc_name_to_str(Val v) {
    char *buf = NULL; size_t len = 0, cap = 0;
    kc_name_buf(v, &buf, &len, &cap);
    if (!buf) { buf = (char *)xmalloc(1); }
    buf[len] = '\0';
    return buf;
}

/* Injective, ASCII, TSV/comma-safe canonical key for structured KC Name values.
 * Grammar (uniquely decodable):
 *   (Anon)       -> "A"
 *   (Str p cs)   -> "S" <key(p)> "(" <cp0> "_" <cp1> ... ")"
 *   (Num p k)    -> "N" <key(p)> "[" <k> "]"
 *   (Ext op)     -> "E" <key(op)>
 * Used by FailSet (V-4/V-5/V-6) and --certify-export TSV interchange so
 * distinct structured names (e.g. (Str (Anon) "A.B") vs (Str (Str (Anon) "A") "B"))
 * never collide. */
static void kc_name_key_buf(Val v, char **buf, size_t *len, size_t *cap) {
    uint32_t S_ANON = intern("Anon"), S_STR = intern("Str"), S_NUM = intern("Num"), S_EXT = intern("Ext");
    #define NK_PUT(ch) do { \
        if (*len + 1 >= *cap) { *cap = *cap ? (*cap) * 2 : 64; *buf = (char *)xrealloc(*buf, *cap); } \
        (*buf)[(*len)++] = (char)(ch); \
    } while (0)
    if (!val_is_con(v)) { NK_PUT('?'); return; }
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    if (c->hdr.tag == S_ANON && c->hdr.len == 0) { NK_PUT('A'); return; }
    if (c->hdr.tag == S_STR && c->hdr.len == 2) {
        NK_PUT('S');
        kc_name_key_buf(c->fields[0], buf, len, cap);
        NK_PUT('(');
        Val cs = c->fields[1];
        bool first = true;
        while (val_is_con(cs) && VAL_TO_OBJ(cs)->tag == S_CONS) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(cs);
            if (!first) NK_PUT('_');
            first = false;
            char tmp[32];
            int n = VAL_IS_SMALL(cell->fields[0])
                ? snprintf(tmp, sizeof(tmp), "%" PRId64, VAL_TO_SMALL(cell->fields[0]))
                : snprintf(tmp, sizeof(tmp), "?");
            for (int i = 0; i < n; i++) NK_PUT(tmp[i]);
            cs = cell->fields[1];
        }
        NK_PUT(')');
        return;
    }
    if (c->hdr.tag == S_NUM && c->hdr.len == 2) {
        NK_PUT('N');
        kc_name_key_buf(c->fields[0], buf, len, cap);
        NK_PUT('[');
        Val k = c->fields[1];
        if (VAL_IS_SMALL(k)) {
            char tmp[32];
            int n = snprintf(tmp, sizeof(tmp), "%" PRId64, VAL_TO_SMALL(k));
            for (int i = 0; i < n; i++) NK_PUT(tmp[i]);
        } else if (!VAL_IS_SMALL(k) && VAL_TO_OBJ(k)->kind == OBJ_BIGINT) {
            BigInt *b = (BigInt *)VAL_TO_OBJ(k);
            if (b->hdr.tag) NK_PUT('-');
            NK_PUT('0'); NK_PUT('x');
            for (uint32_t i = b->hdr.len; i > 0; i--) {
                char tmp[16];
                int n = snprintf(tmp, sizeof(tmp), "%08" PRIx32, b->limbs[i - 1]);
                for (int j = 0; j < n; j++) NK_PUT(tmp[j]);
            }
        } else {
            NK_PUT('?');
        }
        NK_PUT(']');
        return;
    }
    if (c->hdr.tag == S_EXT && c->hdr.len == 1) {
        NK_PUT('E');
        kc_name_key_buf(c->fields[0], buf, len, cap);
        return;
    }
    NK_PUT('?');
    #undef NK_PUT
}

static char *kc_name_key(Val v) {
    char *buf = NULL; size_t len = 0, cap = 0;
    kc_name_key_buf(v, &buf, &len, &cap);
    if (!buf) { buf = (char *)xmalloc(1); }
    buf[len] = '\0';
    return buf;
}

static void axiom_set_add(char ***arr, size_t *n, size_t *cap, const char *name) {
    for (size_t i = 0; i < *n; i++) {
        if (strcmp((*arr)[i], name) == 0) return;
    }
    if (*n == *cap) {
        *cap = *cap ? (*cap) * 2 : 16;
        *arr = (char **)xrealloc(*arr, (*cap) * sizeof(char *));
    }
    size_t slen = strlen(name) + 1;
    char *copy = (char *)xmalloc(slen);
    memcpy(copy, name, slen);
    (*arr)[(*n)++] = copy;
}

static int cmp_cstr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

/* Read up to max_lines newline-terminated lines from f into a growable buffer.
 * Exact byte-for-byte equivalent of slicing read_octets() at byte 10. */
static void read_chunk_lines(FILE *f, uint8_t **buf, size_t *cap, size_t max_lines,
                             size_t *out_len, size_t *out_nlines) {
    size_t len = 0, nlines = 0;
    char *line = NULL;
    size_t lcap = 0;
    ssize_t n;
    while (nlines < max_lines && (n = getline(&line, &lcap, f)) > 0) {
        size_t un = (size_t)n;
        if (len + un > *cap) {
            size_t ncap = *cap ? *cap : 65536;
            while (len + un > ncap) ncap *= 2;
            *buf = (uint8_t *)xrealloc(*buf, ncap);
            *cap = ncap;
        }
        memcpy(*buf + len, line, un);
        len += un;
        nlines++;
    }
    free(line);
    *out_len = len;
    *out_nlines = nlines;
}

/* Simple open-addressing table mapping failed/unsafe KC declaration names
 * (rendered as C strings) to status: 1 = FAILED (V-4/V-5), 2 = UNSAFE (V-6). */
typedef struct { char *key; uint8_t kind; } FailSlot;
typedef struct { FailSlot *slots; size_t cap, len; } FailSet;

static uint64_t cstr_hash(const char *s) {
    uint64_t h = 1469598103934665603ULL;
    while (*s) { h ^= (uint8_t)*s++; h *= 1099511628211ULL; }
    return h;
}

static void failset_grow(FailSet *fs) {
    size_t ncap = fs->cap ? fs->cap * 2 : 256;
    FailSlot *ns = (FailSlot *)xcalloc(ncap, sizeof(FailSlot));
    size_t mask = ncap - 1;
    for (size_t i = 0; i < fs->cap; i++) {
        if (!fs->slots[i].key) continue;
        size_t pos = (size_t)cstr_hash(fs->slots[i].key) & mask;
        while (ns[pos].key) pos = (pos + 1) & mask;
        ns[pos] = fs->slots[i];
    }
    free(fs->slots);
    fs->slots = ns; fs->cap = ncap;
}

static void failset_put(FailSet *fs, const char *name, uint8_t kind) {
    if (fs->len * 2 >= fs->cap) failset_grow(fs);
    size_t mask = fs->cap - 1;
    size_t pos = (size_t)cstr_hash(name) & mask;
    while (fs->slots[pos].key) {
        if (strcmp(fs->slots[pos].key, name) == 0) {
            if (kind > fs->slots[pos].kind) fs->slots[pos].kind = kind;
            return;
        }
        pos = (pos + 1) & mask;
    }
    size_t slen = strlen(name) + 1;
    char *cp = (char *)xmalloc(slen);
    memcpy(cp, name, slen);
    fs->slots[pos].key = cp;
    fs->slots[pos].kind = kind;
    fs->len++;
}

static uint8_t failset_get(const FailSet *fs, const char *name) {
    if (!fs->cap) return 0;
    size_t mask = fs->cap - 1;
    size_t pos = (size_t)cstr_hash(name) & mask;
    while (fs->slots[pos].key) {
        if (strcmp(fs->slots[pos].key, name) == 0) return fs->slots[pos].kind;
        pos = (pos + 1) & mask;
    }
    return 0;
}

static void failset_free(FailSet *fs) {
    for (size_t i = 0; i < fs->cap; i++) free(fs->slots[i].key);
    free(fs->slots);
    fs->slots = NULL; fs->cap = fs->len = 0;
}

static void failset_mark_list(FailSet *fs, Val names, uint8_t kind) {
    while (val_is_con(names) && VAL_TO_OBJ(names)->tag == S_CONS) {
        ConObj *c = (ConObj *)VAL_TO_OBJ(names);
        char *s = kc_name_key(c->fields[0]);
        failset_put(fs, s, kind);
        free(s);
        names = c->fields[1];
    }
}

static bool failset_any_in_list(const FailSet *fs, Val names) {
    if (fs->len == 0) return false;
    while (val_is_con(names) && VAL_TO_OBJ(names)->tag == S_CONS) {
        ConObj *c = (ConObj *)VAL_TO_OBJ(names);
        char *s = kc_name_key(c->fields[0]);
        uint8_t k = failset_get(fs, s);
        free(s);
        if (k != 0) return true;
        names = c->fields[1];
    }
    return false;
}

/* Iterative scan of a KC Decl value for any referenced Const name in FailSet.
 * Returns 2 if any referenced name is UNSAFE (V-6), 1 if FAILED (V-4), else 0. */
static uint8_t decl_failed_dep(const FailSet *fs, Val decl, uint32_t s_const) {
    if (fs->len == 0) return 0;
    size_t cap = 256, sp = 0;
    Val *stk = (Val *)xmalloc(cap * sizeof(Val));
    stk[sp++] = decl;
    /* Simple pointer-visited hash set so DAGs are walked linearly. */
    size_t vcap = 1024, vlen = 0;
    Val *vis = (Val *)xcalloc(vcap, sizeof(Val));
    uint8_t worst = 0;
    while (sp > 0) {
        Val cur = stk[--sp];
        if (!val_is_con(cur)) continue;
        if (vlen * 2 >= vcap) {
            size_t ncap = vcap * 2;
            Val *nvis = (Val *)xcalloc(ncap, sizeof(Val));
            size_t nmask = ncap - 1;
            for (size_t i = 0; i < vcap; i++) {
                if (!vis[i]) continue;
                size_t p = (size_t)mix64(0x9e3779b97f4a7c15ULL, vis[i]) & nmask;
                while (nvis[p]) p = (p + 1) & nmask;
                nvis[p] = vis[i];
            }
            free(vis); vis = nvis; vcap = ncap;
        }
        size_t mask = vcap - 1;
        size_t p = (size_t)mix64(0x9e3779b97f4a7c15ULL, cur) & mask;
        bool seen = false;
        while (vis[p]) { if (vis[p] == cur) { seen = true; break; } p = (p + 1) & mask; }
        if (seen) continue;
        vis[p] = cur; vlen++;
        ConObj *c = (ConObj *)VAL_TO_OBJ(cur);
        if (c->hdr.tag == s_const && c->hdr.len == 2) {
            char *nm = kc_name_key(c->fields[0]);
            uint8_t k = failset_get(fs, nm);
            free(nm);
            if (k > worst) { worst = k; if (worst == 2) break; }
            continue;
        }
        if (sp + c->hdr.len > cap) {
            while (sp + c->hdr.len > cap) cap *= 2;
            stk = (Val *)xrealloc(stk, cap * sizeof(Val));
        }
        for (uint32_t i = 0; i < c->hdr.len; i++) stk[sp++] = c->fields[i];
    }
    free(vis); free(stk);
    return worst;
}

typedef struct {
    Val env_before;
    Val decl;
    Val cval;
    char *tsv_line;
    bool policy_fail;
} BatchEntry;

typedef struct {
    int state; /* 0 = queued/running, 1 = done Ok, 2 = done fail */
    uint64_t gen;
    uint64_t idx;
    size_t chunk_idx;
    Val env_before;
    Val items_at;
    int count;
    BatchEntry entries[BATCH_SIZE];
} ParJob;

typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t work_cv;
    pthread_cond_t done_cv;
    ParJob *active;
    uint64_t q_head, q_tail, next_dispatch, cancel_gen;
    int in_flight;
    bool shutdown;
    bool progress;
    int64_t fuel;
    uint32_t sym_check_decl;
    uint32_t sym_ok;
} ParPool;

static void *par_worker_main(void *arg) {
    ParPool *pool = (ParPool *)arg;
#ifdef KC_NATIVE_GENERATED
    init_native_stack_limit(32ULL << 20);
#endif
    g_alloc_pad = 2;
    g_no_midrun_gc = false;
    g_gc_threshold = (128ULL << 20);
    hc_init();
    for (;;) {
        pthread_mutex_lock(&pool->mu);
        while (!pool->shutdown && pool->next_dispatch >= pool->q_tail) {
            pthread_cond_wait(&pool->work_cv, &pool->mu);
        }
        if (pool->shutdown) {
            pthread_mutex_unlock(&pool->mu);
            break;
        }
        uint64_t seq = pool->next_dispatch++;
        ParJob *job = &pool->active[seq % MAX_ACTIVE];
        uint64_t my_gen = job->gen;
        pool->in_flight++;
        pthread_mutex_unlock(&pool->mu);

        bool ok = true;
        for (int j = 0; j < job->count; j++) {
            if (pool->cancel_gen != my_gen) { ok = false; break; }
            double wt0 = pool->progress ? now_sec() : 0.0;
            Val ca[2] = { job->entries[j].env_before, job->entries[j].decl };
            Result rc = kc_run_sym(pool->sym_check_decl, ca, 2, pool->fuel);
            bool decl_ok = (!rc.is_abort && val_is_con(rc.v1) && VAL_TO_OBJ(rc.v1)->tag == pool->sym_ok);
            if (pool->progress) {
                double wdt = now_sec() - wt0;
                if (wdt >= 3.0) {
                    Val dn = ((ConObj *)VAL_TO_OBJ(job->entries[j].decl))->fields[1];
                    char *ds = kc_name_to_str(dn);
                    fprintf(stderr, "[kc-c] slow worker decl #%" PRIu64 " (%.2fs, %s, %.1f MB): %s\n",
                            job->idx + (uint64_t)j, wdt, decl_ok ? "ok" : "abort/fail",
                            (double)g_vbytes / (1024.0 * 1024.0), ds);
                    fflush(stderr);
                    free(ds);
                }
            }
            arena_reset(&g_varena);
            g_vbytes = 0;
            hc_reseed_builtins();
            memo_clear();
            if (!decl_ok) { ok = false; break; }
        }

        pthread_mutex_lock(&pool->mu);
        job->state = ok ? 1 : 2;
        pool->in_flight--;
        pthread_cond_signal(&pool->done_cv);
        pthread_mutex_unlock(&pool->mu);
    }
    arena_free(g_varena);
    g_varena = NULL;
    free(g_hc_tab); g_hc_tab = NULL; g_hc_dirty = false;
#ifdef KC_NATIVE_GENERATED
    free(g_memo); g_memo = NULL; g_memo_dirty = false;
#else
    free(g_memo); g_memo = NULL; g_memo_cap = g_memo_count = 0;
#endif
#ifndef KC_NATIVE_GENERATED
    free(g_stk); g_stk = NULL; g_stk_cap = 0;
    free(g_vstk); g_vstk = NULL; g_vstk_cap = 0;
#endif
    return NULL;
}

/* Bounded DFS over Expr structure (ignoring Name/Level payloads inside Const/Sort)
 * to detect genuinely large proof terms so they get their own worker instead of
 * sharing a batch with other heavy proofs. */
static bool expr_is_heavy(Val root, int limit, uint32_t s_app, uint32_t s_lam,
                          uint32_t s_pi, uint32_t s_let, uint32_t s_proj, uint32_t s_some) {
    Val stk[512];
    int sp = 0, seen = 0;
    if (val_is_con(root) && VAL_TO_OBJ(root)->tag == s_some && VAL_TO_OBJ(root)->len == 1)
        root = ((ConObj *)VAL_TO_OBJ(root))->fields[0];
    stk[sp++] = root;
    while (sp > 0) {
        Val cur = stk[--sp];
        if (!val_is_con(cur)) continue;
        ConObj *c = (ConObj *)VAL_TO_OBJ(cur);
        uint32_t t = c->hdr.tag;
        if (t == s_app || t == s_lam || t == s_pi || t == s_let || t == s_proj) {
            if (++seen >= limit) return true;
            for (uint32_t i = 0; i < c->hdr.len && sp < 512; i++) stk[sp++] = c->fields[i];
        }
    }
    return false;
}

static char *format_tsv_line(Val vname, const char *st_str, const char *cat_str,
                             char **decl_ax, size_t n_dax) {
    char *vkey = kc_name_key(vname);
    size_t len = 8 + strlen(vkey) + 1 + strlen(st_str) + 1 + strlen(cat_str) + 2;
    if (n_dax > 0) {
        qsort(decl_ax, n_dax, sizeof(char *), cmp_cstr);
        for (size_t i = 0; i < n_dax; i++) len += strlen(decl_ax[i]) + 1;
    }
    char *buf = (char *)xmalloc(len + 1);
    size_t pos = (size_t)sprintf(buf, "VERDICT\t%s\t%s\t%s\t", vkey, st_str, cat_str);
    free(vkey);
    for (size_t i = 0; i < n_dax; i++) {
        if (i > 0) buf[pos++] = ',';
        size_t al = strlen(decl_ax[i]);
        memcpy(buf + pos, decl_ax[i], al);
        pos += al;
    }
    buf[pos++] = '\n';
    buf[pos] = '\0';
    return buf;
}

static char *xstrdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)xmalloc(n);
    memcpy(p, s, n);
    return p;
}

typedef struct {
    char **lines;
    size_t len, cap;
} TsvBuf;

static void tsv_emit(TsvBuf *tb, char *line, bool direct) {
    if (!line) return;
    if (direct) {
        fputs(line, stdout);
        free(line);
        return;
    }
    if (tb->len == tb->cap) {
        tb->cap = tb->cap ? tb->cap * 2 : 256;
        tb->lines = (char **)xrealloc(tb->lines, tb->cap * sizeof(char *));
    }
    tb->lines[tb->len++] = line;
}

static void tsv_flush(TsvBuf *tb) {
    for (size_t i = 0; i < tb->len; i++) {
        fputs(tb->lines[i], stdout);
        free(tb->lines[i]);
    }
    free(tb->lines);
    tb->lines = NULL; tb->len = tb->cap = 0;
}

static void tsv_discard(TsvBuf *tb) {
    for (size_t i = 0; i < tb->len; i++) free(tb->lines[i]);
    free(tb->lines);
    tb->lines = NULL; tb->len = tb->cap = 0;
}

static Val kc_reverse_list(Val xs) {
    Val acc = g_val_nil;
    while (val_is_con(xs) && VAL_TO_OBJ(xs)->tag == S_CONS) {
        ConObj *c = (ConObj *)VAL_TO_OBJ(xs);
        Val pair[2] = { c->fields[0], acc };
        acc = mk_con(S_CONS, 2, pair);
        xs = c->fields[1];
    }
    return acc;
}

/* =====================================================================
 * Certified statement inspection (--show NAME, --hashes, --strict-names)
 * and axiom allowlist policy (--allow-axioms, --allow-standard-axioms).
 * Only reads already-checked Constant entries from the verified KC Env.
 * ===================================================================== */
typedef struct { char *data; size_t len, cap; } StrBuf;
static void sb_put(StrBuf *sb, char ch) {
    if (sb->len + 2 > sb->cap) {
        sb->cap = sb->cap ? sb->cap * 2 : 128;
        sb->data = (char *)xrealloc(sb->data, sb->cap);
    }
    sb->data[sb->len++] = ch;
    sb->data[sb->len] = '\0';
}
static void sb_puts(StrBuf *sb, const char *s) {
    size_t n = strlen(s);
    while (sb->len + n + 1 > sb->cap) {
        sb->cap = sb->cap ? sb->cap * 2 : 128;
        sb->data = (char *)xrealloc(sb->data, sb->cap);
    }
    memcpy(sb->data + sb->len, s, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}
static void sb_put_utf8(StrBuf *sb, uint32_t cp) {
    if (cp < 0x80) sb_put(sb, (char)cp);
    else if (cp < 0x800) {
        sb_put(sb, (char)(0xC0 | (cp >> 6)));
        sb_put(sb, (char)(0x80 | (cp & 0x3F)));
    } else if (cp < 0x10000) {
        sb_put(sb, (char)(0xE0 | (cp >> 12)));
        sb_put(sb, (char)(0x80 | ((cp >> 6) & 0x3F)));
        sb_put(sb, (char)(0x80 | (cp & 0x3F)));
    } else {
        sb_put(sb, (char)(0xF0 | (cp >> 18)));
        sb_put(sb, (char)(0x80 | ((cp >> 12) & 0x3F)));
        sb_put(sb, (char)(0x80 | ((cp >> 6) & 0x3F)));
        sb_put(sb, (char)(0x80 | (cp & 0x3F)));
    }
}
static void sb_put_intval(StrBuf *sb, Val v) {
    if (VAL_IS_SMALL(v)) {
        char tmp[32];
        snprintf(tmp, sizeof(tmp), "%" PRId64, VAL_TO_SMALL(v));
        sb_puts(sb, tmp);
    } else if (!VAL_IS_SMALL(v) && VAL_TO_OBJ(v)->kind == OBJ_BIGINT) {
        BigInt *b = (BigInt *)VAL_TO_OBJ(v);
        if (b->hdr.len == 0) { sb_put(sb, '0'); return; }
        if (b->hdr.tag) sb_put(sb, '-');
        uint32_t n = b->hdr.len;
        uint32_t *tmp = (uint32_t *)xmalloc(n * sizeof(uint32_t));
        memcpy(tmp, b->limbs, n * sizeof(uint32_t));
        size_t dcap = (size_t)n * 2 + 4, dn = 0;
        uint32_t *chunks = (uint32_t *)xmalloc(dcap * sizeof(uint32_t));
        while (n > 0) {
            uint64_t rem = 0;
            for (uint32_t i = n; i > 0; i--) {
                uint64_t cur = (rem << 32) | tmp[i - 1];
                tmp[i - 1] = (uint32_t)(cur / 1000000000ULL);
                rem = cur % 1000000000ULL;
            }
            if (dn == dcap) { dcap *= 2; chunks = (uint32_t *)xrealloc(chunks, dcap * sizeof(uint32_t)); }
            chunks[dn++] = (uint32_t)rem;
            while (n > 0 && tmp[n - 1] == 0) n--;
        }
        if (dn == 0) {
            sb_put(sb, '0');
        } else {
            char buf[16];
            snprintf(buf, sizeof(buf), "%" PRIu32, chunks[dn - 1]);
            sb_puts(sb, buf);
            for (size_t i = dn - 1; i > 0; i--) {
                snprintf(buf, sizeof(buf), "%09" PRIu32, chunks[i - 1]);
                sb_puts(sb, buf);
            }
        }
        free(chunks); free(tmp);
    } else {
        sb_put(sb, '?');
    }
}

static bool cp_is_suspicious(uint32_t cp) {
    return (cp <= 0x1F) || (cp >= 0x7F && cp <= 0x9F) ||
           cp == 0x00AD || cp == 0x034F || cp == 0x061C ||
           (cp >= 0x115F && cp <= 0x1160) || (cp >= 0x17B4 && cp <= 0x17B5) || cp == 0x180E ||
           (cp >= 0x200B && cp <= 0x200F) || (cp >= 0x202A && cp <= 0x202E) ||
           (cp >= 0x2060 && cp <= 0x2064) || (cp >= 0x2066 && cp <= 0x2069) ||
           cp == 0x2800 || cp == 0x3164 || cp == 0xFEFF || cp == 0xFFA0 || cp == 0xFFFC ||
           (cp >= 0xE000 && cp <= 0xF8FF) || (cp >= 0xF0000 && cp <= 0xFFFFD) ||
           (cp >= 0x100000 && cp <= 0x10FFFD);
}

static void kc_canon_name_buf(Val v, StrBuf *sb) {
    uint32_t S_ANON = intern("Anon"), S_STR = intern("Str"), S_NUM = intern("Num");
    if (!val_is_con(v)) { sb_put(sb, '?'); return; }
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    if (c->hdr.tag == S_ANON) { sb_puts(sb, "[anonymous]"); return; }
    if (c->hdr.tag == S_STR && c->hdr.len == 2) {
        Val p = c->fields[0], cs = c->fields[1];
        if (!val_is_con(p) || VAL_TO_OBJ(p)->tag != S_ANON) {
            kc_canon_name_buf(p, sb);
            sb_put(sb, '.');
        }
        bool quote = false;
        for (Val scan = cs; val_is_con(scan) && VAL_TO_OBJ(scan)->tag == S_CONS; ) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(scan);
            if (VAL_IS_SMALL(cell->fields[0])) {
                uint32_t cp = (uint32_t)VAL_TO_SMALL(cell->fields[0]);
                if (cp == '.' || cp == ',' || cp == 0xAB || cp == 0xBB || cp <= 0x20 || cp == 0x7F) {
                    quote = true; break;
                }
            }
            scan = cell->fields[1];
        }
        if (quote) sb_put_utf8(sb, 0xAB);
        for (Val scan = cs; val_is_con(scan) && VAL_TO_OBJ(scan)->tag == S_CONS; ) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(scan);
            if (VAL_IS_SMALL(cell->fields[0])) {
                uint32_t cp = (uint32_t)VAL_TO_SMALL(cell->fields[0]);
                if (cp <= 0x1F || cp == 0x7F) {
                    char tmp[8];
                    snprintf(tmp, sizeof(tmp), "\\x%02X", cp);
                    sb_puts(sb, tmp);
                } else {
                    sb_put_utf8(sb, cp);
                }
            }
            scan = cell->fields[1];
        }
        if (quote) sb_put_utf8(sb, 0xBB);
        return;
    }
    if (c->hdr.tag == S_NUM && c->hdr.len == 2) {
        Val p = c->fields[0], k = c->fields[1];
        if (!val_is_con(p) || VAL_TO_OBJ(p)->tag != S_ANON) {
            kc_canon_name_buf(p, sb);
            sb_put(sb, '.');
        }
        sb_put_intval(sb, k);
        return;
    }
    sb_put(sb, '?');
}

static char *kc_canon_name(Val v) {
    StrBuf sb = { NULL, 0, 0 };
    kc_canon_name_buf(v, &sb);
    return sb.data ? sb.data : xstrdup("");
}

static void kc_name_collect_hygiene(Val v, uint32_t **out, size_t *n, size_t *cap) {
    uint32_t S_STR = intern("Str"), S_NUM = intern("Num");
    if (!val_is_con(v)) return;
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    if ((c->hdr.tag == S_STR || c->hdr.tag == S_NUM) && c->hdr.len == 2) {
        kc_name_collect_hygiene(c->fields[0], out, n, cap);
        if (c->hdr.tag == S_STR) {
            for (Val scan = c->fields[1]; val_is_con(scan) && VAL_TO_OBJ(scan)->tag == S_CONS; ) {
                ConObj *cell = (ConObj *)VAL_TO_OBJ(scan);
                if (VAL_IS_SMALL(cell->fields[0])) {
                    uint32_t cp = (uint32_t)VAL_TO_SMALL(cell->fields[0]);
                    if (cp_is_suspicious(cp)) {
                        bool dup = false;
                        for (size_t i = 0; i < *n; i++) if ((*out)[i] == cp) { dup = true; break; }
                        if (!dup) {
                            if (*n == *cap) { *cap = *cap ? *cap * 2 : 8; *out = (uint32_t *)xrealloc(*out, *cap * sizeof(uint32_t)); }
                            (*out)[(*n)++] = cp;
                        }
                    }
                }
                scan = cell->fields[1];
            }
        }
    }
}

/* FIPS 180-4 SHA-256 (zero external dependencies) */
static const uint32_t SHA256_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};
static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }
static void sha256_hex(const uint8_t *data, size_t len, char out[65]) {
    uint64_t bit_len = (uint64_t)len * 8ULL;
    size_t rem = (len + 9) % 64;
    size_t pad_len = len + 9 + (rem == 0 ? 0 : (64 - rem));
    uint8_t *buf = (uint8_t *)xcalloc(pad_len, 1);
    if (len > 0) memcpy(buf, data, len);
    buf[len] = 0x80;
    for (int i = 0; i < 8; i++) buf[pad_len - 1 - i] = (uint8_t)((bit_len >> (8 * i)) & 0xFFu);
    uint32_t h[8] = { 0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
                      0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u };
    uint32_t w[64];
    for (size_t off = 0; off < pad_len; off += 64) {
        for (int i = 0; i < 16; i++) {
            size_t p = off + (size_t)i * 4;
            w[i] = ((uint32_t)buf[p] << 24) | ((uint32_t)buf[p+1] << 16) |
                   ((uint32_t)buf[p+2] << 8) | (uint32_t)buf[p+3];
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + s1 + ch + SHA256_K[i] + w[i];
            uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = s0 + maj;
            hh=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    free(buf);
    for (int i = 0; i < 8; i++) snprintf(out + i * 8, 9, "%08x", h[i]);
    out[64] = '\0';
}

typedef struct {
    uint32_t zero, succ, lmax, limax, lparam;
    uint32_t bvar, fvar, sort, cnst, app, lam, pi, letx, natlit, strlit, proj;
    uint32_t axiomk, defk, thmk, opaquek, indk, ctork, reck, quotk;
    uint32_t env, node, some, constant, ext;
} ShowSyms;

static ShowSyms make_show_syms(void) {
    ShowSyms s;
    s.zero = intern("Zero"); s.succ = intern("Succ"); s.lmax = intern("Max");
    s.limax = intern("IMax"); s.lparam = intern("Param");
    s.bvar = intern("BVar"); s.fvar = intern("FVar"); s.sort = intern("Sort");
    s.cnst = intern("Const"); s.app = intern("App"); s.lam = intern("Lam");
    s.pi = intern("Pi"); s.letx = intern("Let"); s.natlit = intern("NatLit");
    s.strlit = intern("StrLit"); s.proj = intern("Proj");
    s.axiomk = intern("AxiomK"); s.defk = intern("DefK"); s.thmk = intern("ThmK");
    s.opaquek = intern("OpaqueK"); s.indk = intern("InductiveK");
    s.ctork = intern("CtorK"); s.reck = intern("RecK"); s.quotk = intern("QuotK");
    s.env = intern("Env"); s.node = intern("Node"); s.some = intern("Some");
    s.constant = intern("Constant"); s.ext = intern("Ext");
    return s;
}

static void kc_canon_level(Val v, const ShowSyms *s, StrBuf *sb) {
    if (!val_is_con(v)) { sb_put(sb, '?'); return; }
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    if (c->hdr.tag == s->zero) sb_put(sb, '0');
    else if (c->hdr.tag == s->succ) { sb_puts(sb, "(S "); kc_canon_level(c->fields[0], s, sb); sb_put(sb, ')'); }
    else if (c->hdr.tag == s->lmax) { sb_puts(sb, "(max "); kc_canon_level(c->fields[0], s, sb); sb_put(sb, ' '); kc_canon_level(c->fields[1], s, sb); sb_put(sb, ')'); }
    else if (c->hdr.tag == s->limax) { sb_puts(sb, "(imax "); kc_canon_level(c->fields[0], s, sb); sb_put(sb, ' '); kc_canon_level(c->fields[1], s, sb); sb_put(sb, ')'); }
    else if (c->hdr.tag == s->lparam) { sb_puts(sb, "(param "); kc_canon_name_buf(c->fields[0], sb); sb_put(sb, ')'); }
    else sb_put(sb, '?');
}

static void kc_canon_expr(Val v, const ShowSyms *s, StrBuf *sb) {
    if (!val_is_con(v)) { sb_put(sb, '?'); return; }
    ConObj *c = (ConObj *)VAL_TO_OBJ(v);
    uint32_t t = c->hdr.tag;
    if (t == s->bvar) { sb_put(sb, '#'); sb_put_intval(sb, c->fields[0]); }
    else if (t == s->fvar) { sb_put(sb, '$'); sb_put_intval(sb, c->fields[0]); }
    else if (t == s->sort) { sb_puts(sb, "(Sort "); kc_canon_level(c->fields[0], s, sb); sb_put(sb, ')'); }
    else if (t == s->cnst) {
        sb_puts(sb, "(const "); kc_canon_name_buf(c->fields[0], sb);
        for (Val ls = c->fields[1]; val_is_con(ls) && VAL_TO_OBJ(ls)->tag == S_CONS; ) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(ls);
            sb_put(sb, ' '); kc_canon_level(cell->fields[0], s, sb);
            ls = cell->fields[1];
        }
        sb_put(sb, ')');
    } else if (t == s->app) {
        sb_put(sb, '('); kc_canon_expr(c->fields[0], s, sb); sb_put(sb, ' '); kc_canon_expr(c->fields[1], s, sb); sb_put(sb, ')');
    } else if (t == s->lam) {
        sb_puts(sb, "(lam "); kc_canon_expr(c->fields[0], s, sb); sb_put(sb, ' '); kc_canon_expr(c->fields[1], s, sb); sb_put(sb, ')');
    } else if (t == s->pi) {
        sb_puts(sb, "(pi "); kc_canon_expr(c->fields[0], s, sb); sb_put(sb, ' '); kc_canon_expr(c->fields[1], s, sb); sb_put(sb, ')');
    } else if (t == s->letx) {
        sb_puts(sb, "(let "); kc_canon_expr(c->fields[0], s, sb); sb_put(sb, ' '); kc_canon_expr(c->fields[1], s, sb);
        sb_put(sb, ' '); kc_canon_expr(c->fields[2], s, sb); sb_put(sb, ')');
    } else if (t == s->natlit) {
        sb_puts(sb, "(nat "); sb_put_intval(sb, c->fields[0]); sb_put(sb, ')');
    } else if (t == s->strlit) {
        sb_puts(sb, "(str \"");
        for (Val cs = c->fields[0]; val_is_con(cs) && VAL_TO_OBJ(cs)->tag == S_CONS; ) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(cs);
            uint32_t cp = VAL_IS_SMALL(cell->fields[0]) ? (uint32_t)VAL_TO_SMALL(cell->fields[0]) : 0;
            if (cp >= 0x20 && cp <= 0x7E && cp != '"' && cp != '\\') sb_put(sb, (char)cp);
            else { char tmp[24]; snprintf(tmp, sizeof(tmp), "\\u{%x}", cp); sb_puts(sb, tmp); }
            cs = cell->fields[1];
        }
        sb_puts(sb, "\")");
    } else if (t == s->proj) {
        sb_puts(sb, "(proj "); kc_canon_name_buf(c->fields[0], sb); sb_put(sb, ' ');
        sb_put_intval(sb, c->fields[1]); sb_put(sb, ' '); kc_canon_expr(c->fields[2], s, sb); sb_put(sb, ')');
    } else sb_put(sb, '?');
}

static char *kc_canon_constant(Val cval, const ShowSyms *s) {
    ConObj *co = (ConObj *)VAL_TO_OBJ(cval);
    Val name = co->fields[0], kind = co->fields[1], ups = co->fields[2], ty = co->fields[3], val = co->fields[4];
    ConObj *ko = (ConObj *)VAL_TO_OBJ(kind);
    uint32_t kt = ko->hdr.tag;
    StrBuf sb = { NULL, 0, 0 };
    if (kt == s->axiomk) sb_puts(&sb, "axiom");
    else if (kt == s->thmk) sb_puts(&sb, "theorem");
    else if (kt == s->opaquek) sb_puts(&sb, "opaque");
    else if (kt == s->defk) sb_puts(&sb, "def");
    else if (kt == s->indk) sb_puts(&sb, "inductive");
    else if (kt == s->ctork) sb_puts(&sb, "ctor");
    else if (kt == s->reck) sb_puts(&sb, "recursor");
    else if (kt == s->quotk) sb_puts(&sb, "quot");
    else sb_puts(&sb, "?");
    sb_put(&sb, ' ');
    kc_canon_name_buf(name, &sb);
    if (val_is_con(ups) && VAL_TO_OBJ(ups)->tag == S_CONS) {
        sb_puts(&sb, " [");
        bool first = true;
        for (Val u = ups; val_is_con(u) && VAL_TO_OBJ(u)->tag == S_CONS; ) {
            ConObj *cell = (ConObj *)VAL_TO_OBJ(u);
            if (!first) sb_put(&sb, ' ');
            first = false;
            kc_canon_name_buf(cell->fields[0], &sb);
            u = cell->fields[1];
        }
        sb_put(&sb, ']');
    }
    if (kt == s->indk && ko->hdr.len >= 2) {
        sb_puts(&sb, " (params="); sb_put_intval(&sb, ko->fields[0]);
        sb_puts(&sb, " indices="); sb_put_intval(&sb, ko->fields[1]); sb_put(&sb, ')');
    } else if (kt == s->ctork && ko->hdr.len >= 4) {
        sb_puts(&sb, " (induct="); kc_canon_name_buf(ko->fields[0], &sb);
        sb_puts(&sb, " cidx="); sb_put_intval(&sb, ko->fields[1]);
        sb_puts(&sb, " params="); sb_put_intval(&sb, ko->fields[2]);
        sb_puts(&sb, " fields="); sb_put_intval(&sb, ko->fields[3]); sb_put(&sb, ')');
    } else if (kt == s->reck && ko->hdr.len >= 1) {
        sb_puts(&sb, " (induct="); kc_canon_name_buf(ko->fields[0], &sb); sb_put(&sb, ')');
    }
    sb_puts(&sb, " : ");
    kc_canon_expr(ty, s, &sb);
    if (kt == s->defk && val_is_con(val) && VAL_TO_OBJ(val)->tag == s->some) {
        sb_puts(&sb, " := ");
        kc_canon_expr(((ConObj *)VAL_TO_OBJ(val))->fields[0], s, &sb);
    }
    return sb.data ? sb.data : xstrdup("");
}

static Val kc_tree_find_by_str(Val tree, const char *target, uint32_t S_NODE) {
    if (!val_is_con(tree) || VAL_TO_OBJ(tree)->tag != S_NODE) return 0;
    ConObj *n = (ConObj *)VAL_TO_OBJ(tree);
    Val left = kc_tree_find_by_str(n->fields[1], target, S_NODE);
    if (left) return left;
    char *s1 = kc_name_to_str(n->fields[2]);
    char *s2 = kc_canon_name(n->fields[2]);
    bool hit = (strcmp(s1, target) == 0 || strcmp(s2, target) == 0);
    free(s1); free(s2);
    if (hit) return n->fields[3];
    return kc_tree_find_by_str(n->fields[4], target, S_NODE);
}

typedef struct { char *key; Val cval; } EnvSlot;
typedef struct { EnvSlot *tab; size_t cap, len; } EnvIndex;

static void env_index_grow(EnvIndex *ei) {
    size_t ncap = ei->cap ? ei->cap * 2 : 1024;
    EnvSlot *nt = (EnvSlot *)xcalloc(ncap, sizeof(EnvSlot));
    for (size_t i = 0; i < ei->cap; i++) {
        if (!ei->tab[i].key) continue;
        uint64_t h = 1469598103934665603ULL;
        for (const char *p = ei->tab[i].key; *p; p++) { h ^= (uint8_t)*p; h *= 1099511628211ULL; }
        size_t idx = (size_t)(h & (ncap - 1));
        while (nt[idx].key) idx = (idx + 1) & (ncap - 1);
        nt[idx] = ei->tab[i];
    }
    free(ei->tab);
    ei->tab = nt; ei->cap = ncap;
}

static void env_index_put(EnvIndex *ei, char *key, Val cval) {
    if (ei->len * 2 >= ei->cap) env_index_grow(ei);
    uint64_t h = 1469598103934665603ULL;
    for (const char *p = key; *p; p++) { h ^= (uint8_t)*p; h *= 1099511628211ULL; }
    size_t idx = (size_t)(h & (ei->cap - 1));
    while (ei->tab[idx].key) {
        if (strcmp(ei->tab[idx].key, key) == 0) { free(key); ei->tab[idx].cval = cval; return; }
        idx = (idx + 1) & (ei->cap - 1);
    }
    ei->tab[idx].key = key;
    ei->tab[idx].cval = cval;
    ei->len++;
}

static Val env_index_get(const EnvIndex *ei, const char *key) {
    if (!ei->cap) return 0;
    uint64_t h = 1469598103934665603ULL;
    for (const char *p = key; *p; p++) { h ^= (uint8_t)*p; h *= 1099511628211ULL; }
    size_t idx = (size_t)(h & (ei->cap - 1));
    while (ei->tab[idx].key) {
        if (strcmp(ei->tab[idx].key, key) == 0) return ei->tab[idx].cval;
        idx = (idx + 1) & (ei->cap - 1);
    }
    return 0;
}

static void env_index_free(EnvIndex *ei) {
    for (size_t i = 0; i < ei->cap; i++) free(ei->tab[i].key);
    free(ei->tab);
    ei->tab = NULL; ei->cap = ei->len = 0;
}

static void env_index_build(EnvIndex *ei, Val tree, uint32_t S_NODE) {
    if (!val_is_con(tree) || VAL_TO_OBJ(tree)->tag != S_NODE) return;
    ConObj *n = (ConObj *)VAL_TO_OBJ(tree);
    env_index_build(ei, n->fields[1], S_NODE);
    env_index_put(ei, kc_name_key(n->fields[2]), n->fields[3]);
    env_index_build(ei, n->fields[4], S_NODE);
}

typedef struct {
    const EnvIndex *ei;
    const ShowSyms *s;
    FailSet visited;
    Val *order;
    size_t len, cap;
} ShowClosure;

static void sc_visit(ShowClosure *sc, Val name);
static void sc_walk_expr(ShowClosure *sc, Val e) {
    if (!val_is_con(e)) return;
    ConObj *c = (ConObj *)VAL_TO_OBJ(e);
    uint32_t t = c->hdr.tag;
    if (t == sc->s->cnst) sc_visit(sc, c->fields[0]);
    else if (t == sc->s->app || t == sc->s->lam || t == sc->s->pi) {
        sc_walk_expr(sc, c->fields[0]);
        sc_walk_expr(sc, c->fields[1]);
    } else if (t == sc->s->letx) {
        sc_walk_expr(sc, c->fields[0]);
        sc_walk_expr(sc, c->fields[1]);
        sc_walk_expr(sc, c->fields[2]);
    } else if (t == sc->s->proj) {
        sc_visit(sc, c->fields[0]);
        sc_walk_expr(sc, c->fields[2]);
    }
}
static void sc_visit(ShowClosure *sc, Val name) {
    char *k = kc_name_key(name);
    if (failset_get(&sc->visited, k)) { free(k); return; }
    failset_put(&sc->visited, k, 1);
    Val cval = env_index_get(sc->ei, k);
    free(k);
    if (!cval) return;
    ConObj *co = (ConObj *)VAL_TO_OBJ(cval);
    sc_walk_expr(sc, co->fields[3]); /* type */
    ConObj *ko = (ConObj *)VAL_TO_OBJ(co->fields[1]);
    uint32_t kt = ko->hdr.tag;
    if (kt == sc->s->defk && val_is_con(co->fields[4]) && VAL_TO_OBJ(co->fields[4])->tag == sc->s->some) {
        sc_walk_expr(sc, ((ConObj *)VAL_TO_OBJ(co->fields[4]))->fields[0]);
    } else if (kt == sc->s->indk && ko->hdr.len >= 4) {
        for (Val xs = ko->fields[2]; val_is_con(xs) && VAL_TO_OBJ(xs)->tag == S_CONS; xs = ((ConObj *)VAL_TO_OBJ(xs))->fields[1])
            sc_visit(sc, ((ConObj *)VAL_TO_OBJ(xs))->fields[0]);
        for (Val xs = ko->fields[3]; val_is_con(xs) && VAL_TO_OBJ(xs)->tag == S_CONS; xs = ((ConObj *)VAL_TO_OBJ(xs))->fields[1])
            sc_visit(sc, ((ConObj *)VAL_TO_OBJ(xs))->fields[0]);
    } else if ((kt == sc->s->ctork || kt == sc->s->reck) && ko->hdr.len >= 1) {
        sc_visit(sc, ko->fields[0]);
    }
    if (sc->len == sc->cap) { sc->cap = sc->cap ? sc->cap * 2 : 32; sc->order = (Val *)xrealloc(sc->order, sc->cap * sizeof(Val)); }
    sc->order[sc->len++] = cval;
}

typedef struct { char *sort_key; Val cval; } AxEntry;
static int cmp_ax_entry(const void *a, const void *b) {
    return strcmp(((const AxEntry *)a)->sort_key, ((const AxEntry *)b)->sort_key);
}

static bool is_std_axiom_name(const char *s) {
    return strcmp(s, "propext") == 0 || strcmp(s, "Quot.sound") == 0 || strcmp(s, "Classical.choice") == 0;
}

static int kc_show_declaration(Val env, const char *target_str, int64_t fuel, bool hashes, bool strict_names) {
    (void)fuel;
    ShowSyms s = make_show_syms();
    if (!val_is_con(env) || VAL_TO_OBJ(env)->tag != s.env) {
        fprintf(stderr, "error: invalid environment\n");
        return 3;
    }
    Val tree = ((ConObj *)VAL_TO_OBJ(env))->fields[0];
    Val tval = kc_tree_find_by_str(tree, target_str, s.node);
    if (!tval) {
        fprintf(stderr, "error: declaration %s not found in checked environment\n", target_str);
        return 1;
    }
    EnvIndex ei = { NULL, 0, 0 };
    env_index_build(&ei, tree, s.node);
    Val tname = ((ConObj *)VAL_TO_OBJ(tval))->fields[0];
    ShowClosure sc = { &ei, &s, { NULL, 0, 0 }, NULL, 0, 0 };
    sc_visit(&sc, tname);
    size_t n_closure = (sc.len > 0) ? (sc.len - 1) : 0;

    bool hygiene_hit = false;
    StrBuf block = { NULL, 0, 0 };
    #define CHECK_HYGIENE(v_name) do { \
        uint32_t *_bad = NULL; size_t _nb = 0, _cb = 0; \
        kc_name_collect_hygiene((v_name), &_bad, &_nb, &_cb); \
        if (_nb > 0) { \
            hygiene_hit = true; \
            char *_cn = kc_canon_name((v_name)); \
            fprintf(stderr, "WARNING [name-hygiene]: suspicious character%s", _nb == 1 ? "" : "s"); \
            for (size_t _i = 0; _i < _nb; _i++) fprintf(stderr, " U+%04X", _bad[_i]); \
            fprintf(stderr, " in name %s\n", _cn); \
            free(_cn); \
        } \
        free(_bad); \
    } while (0)

    printf("=== CLOSURE (%zu declarations) ===\n", n_closure);
    for (size_t i = 0; i < sc.len; i++) {
        if (sc.order[i] == tval) continue;
        CHECK_HYGIENE(((ConObj *)VAL_TO_OBJ(sc.order[i]))->fields[0]);
        char *line = kc_canon_constant(sc.order[i], &s);
        sb_puts(&block, line); sb_put(&block, '\n');
        printf("%s\n", line);
        if (hashes) {
            char hex[65];
            sha256_hex((const uint8_t *)line, strlen(line), hex);
            printf("  sha256: %s\n", hex);
        }
        free(line);
    }
    printf("=== TARGET ===\n");
    CHECK_HYGIENE(tname);
    {
        char *tline = kc_canon_constant(tval, &s);
        sb_puts(&block, tline); sb_put(&block, '\n');
        printf("%s\n", tline);
        if (hashes) {
            char hex[65];
            sha256_hex((const uint8_t *)tline, strlen(tline), hex);
            printf("  sha256: %s\n", hex);
        }
        free(tline);
    }
    AxEntry *axs = NULL; size_t n_ax = 0, cap_ax = 0;
    for (Val ax = ((ConObj *)VAL_TO_OBJ(tval))->fields[7]; val_is_con(ax) && VAL_TO_OBJ(ax)->tag == S_CONS; ax = ((ConObj *)VAL_TO_OBJ(ax))->fields[1]) {
        Val an = ((ConObj *)VAL_TO_OBJ(ax))->fields[0];
        if (val_is_con(an) && VAL_TO_OBJ(an)->tag == s.ext) continue;
        char *ak = kc_name_key(an);
        Val acval = env_index_get(&ei, ak);
        free(ak);
        if (acval) {
            if (n_ax == cap_ax) { cap_ax = cap_ax ? cap_ax * 2 : 8; axs = (AxEntry *)xrealloc(axs, cap_ax * sizeof(AxEntry)); }
            axs[n_ax].sort_key = kc_canon_name(an);
            axs[n_ax].cval = acval;
            n_ax++;
        }
    }
    if (n_ax > 1) qsort(axs, n_ax, sizeof(AxEntry), cmp_ax_entry);
    printf("=== AXIOMS (%zu) ===\n", n_ax);
    for (size_t i = 0; i < n_ax; i++) {
        Val an = ((ConObj *)VAL_TO_OBJ(axs[i].cval))->fields[0];
        CHECK_HYGIENE(an);
        char *aline = kc_canon_constant(axs[i].cval, &s);
        char *raw = kc_name_to_str(an);
        sb_puts(&block, aline); sb_put(&block, '\n');
        printf("%s [%s]\n", aline, is_std_axiom_name(raw) ? "standard" : "non-standard");
        if (hashes) {
            char hex[65];
            sha256_hex((const uint8_t *)aline, strlen(aline), hex);
            printf("  sha256: %s\n", hex);
        }
        free(raw); free(aline); free(axs[i].sort_key);
    }
    free(axs);
    if (hashes) {
        char hex[65];
        sha256_hex((const uint8_t *)(block.data ? block.data : ""), block.len, hex);
        printf("STATEMENT_SHA256: %s\n", hex);
    }
    #undef CHECK_HYGIENE
    free(block.data);
    free(sc.order);
    failset_free(&sc.visited);
    env_index_free(&ei);
    return (strict_names && hygiene_hit) ? 1 : 0;
}

/* Build a KC String (list of Unicode codepoint small-ints) from a UTF-8 C string. */
static Val kc_utf8_str(const char *s) {
    size_t blen = strlen(s);
    Val sbuf[64];
    Val *arr = (blen <= 64) ? sbuf : (Val *)xmalloc(blen * sizeof(Val));
    size_t n = 0;
    const uint8_t *p = (const uint8_t *)s;
    const uint8_t *end = p + blen;
    while (p < end) {
        uint8_t b0 = *p;
        uint32_t cp = b0;
        if (b0 < 0x80) {
            p += 1;
        } else if ((b0 & 0xE0) == 0xC0 && p + 1 < end && (p[1] & 0xC0) == 0x80) {
            uint32_t c = ((uint32_t)(b0 & 0x1F) << 6) | (uint32_t)(p[1] & 0x3F);
            if (c >= 0x80) { cp = c; p += 2; } else { p += 1; }
        } else if ((b0 & 0xF0) == 0xE0 && p + 2 < end &&
                   (p[1] & 0xC0) == 0x80 && (p[2] & 0xC0) == 0x80) {
            uint32_t c = ((uint32_t)(b0 & 0x0F) << 12) | ((uint32_t)(p[1] & 0x3F) << 6) |
                         (uint32_t)(p[2] & 0x3F);
            if (c >= 0x800 && (c < 0xD800 || c > 0xDFFF)) { cp = c; p += 3; } else { p += 1; }
        } else if ((b0 & 0xF8) == 0xF0 && p + 3 < end &&
                   (p[1] & 0xC0) == 0x80 && (p[2] & 0xC0) == 0x80 && (p[3] & 0xC0) == 0x80) {
            uint32_t c = ((uint32_t)(b0 & 0x07) << 18) | ((uint32_t)(p[1] & 0x3F) << 12) |
                         ((uint32_t)(p[2] & 0x3F) << 6) | (uint32_t)(p[3] & 0x3F);
            if (c >= 0x10000 && c <= 0x10FFFF) { cp = c; p += 4; } else { p += 1; }
        } else {
            p += 1;
        }
        arr[n++] = VAL_SMALL((int64_t)cp);
    }
    Val r = kc_list(arr, n);
    if (arr != sbuf) free(arr);
    return r;
}

/* Parse a dotted UTF-8 Lean name ("Classical.choice", "Complex.Gammaℝ") into structured
 * KC Name (Str (Str (Anon) "Classical") "choice"), matching CL's name-from-string. */
static Val kc_parse_name_str(const char *s) {
    uint32_t S_ANON = intern("Anon"), S_STR = intern("Str");
    Val cur = mk_con(S_ANON, 0, NULL);
    const char *p = s;
    while (*p) {
        const char *dot = strchr(p, '.');
        size_t len = dot ? (size_t)(dot - p) : strlen(p);
        char sbuf[64];
        char *comp = (len < sizeof(sbuf)) ? sbuf : (char *)xmalloc(len + 1);
        memcpy(comp, p, len); comp[len] = '\0';
        Val cs = kc_utf8_str(comp);
        if (comp != sbuf) free(comp);
        Val pair[2] = { cur, cs };
        cur = mk_con(S_STR, 2, pair);
        if (!dot) break;
        p = dot + 1;
    }
    return cur;
}

/* Helpers for canonical standard-axiom validation (--allow-standard-axioms).
 * Mirrors src/shell/verdict.lisp (%std-axiom-type, %std-inductive-types,
 * %kc-inductive-shape-p, %standard-axiom-prereqs-p). */
static Val kc_mk_sort(Val lvl) { return mk_con(intern("Sort"), 1, &lvl); }
static Val kc_mk_bvar(int64_t i) { Val iv = VAL_SMALL(i); return mk_con(intern("BVar"), 1, &iv); }
static Val kc_mk_pi(Val d, Val b) { Val p[2] = { d, b }; return mk_con(intern("Pi"), 2, p); }
static Val kc_mk_app(Val f, Val a) { Val p[2] = { f, a }; return mk_con(intern("App"), 2, p); }
static Val kc_mk_const(const char *name, Val lvls) {
    Val p[2] = { kc_parse_name_str(name), lvls };
    return mk_con(intern("Const"), 2, p);
}
static Val kc_mk_param(Val uname) { return mk_con(intern("Param"), 1, &uname); }

static bool kc_list_len1(Val xs, Val *out0) {
    if (!val_is_con(xs) || VAL_TO_OBJ(xs)->tag != S_CONS) return false;
    ConObj *c = (ConObj *)VAL_TO_OBJ(xs);
    if (!val_is_con(c->fields[1]) || VAL_TO_OBJ(c->fields[1])->tag != S_NIL) return false;
    *out0 = c->fields[0];
    return true;
}

static bool kc_env_lookup_cval(Val env, const char *name, int64_t fuel, Val *out) {
    Val args[2] = { env, kc_parse_name_str(name) };
    Result r = kc_run("env-lookup", args, 2, fuel);
    uint32_t S_SOME = intern("Some"), S_CONSTANT = intern("Constant");
    if (r.is_abort || !val_is_con(r.v1) || VAL_TO_OBJ(r.v1)->tag != S_SOME) return false;
    Val cv = ((ConObj *)VAL_TO_OBJ(r.v1))->fields[0];
    if (!val_is_con(cv) || VAL_TO_OBJ(cv)->tag != S_CONSTANT || VAL_TO_OBJ(cv)->len < 8) return false;
    *out = cv;
    return true;
}

static bool kc_std_inductive_shape_ok(Val env, const char *name, int64_t np, int64_t ni,
                                      const char *ctor_name, int64_t fuel) {
    Val c = 0, ct = 0;
    if (!kc_env_lookup_cval(env, name, fuel, &c)) return false;
    if (!kc_env_lookup_cval(env, ctor_name, fuel, &ct)) return false;
    ConObj *co = (ConObj *)VAL_TO_OBJ(c), *cto = (ConObj *)VAL_TO_OBJ(ct);
    uint32_t S_INDK = intern("InductiveK"), S_CTORK = intern("CtorK");
    if (!val_is_con(co->fields[1]) || VAL_TO_OBJ(co->fields[1])->tag != S_INDK || VAL_TO_OBJ(co->fields[1])->len < 4) return false;
    if (!val_is_con(cto->fields[1]) || VAL_TO_OBJ(cto->fields[1])->tag != S_CTORK) return false;
    ConObj *ik = (ConObj *)VAL_TO_OBJ(co->fields[1]);
    if (ik->fields[0] != VAL_SMALL(np) || ik->fields[1] != VAL_SMALL(ni)) return false;
    Val all0 = 0, ct0 = 0;
    if (!kc_list_len1(ik->fields[2], &all0) || !kc_equal(all0, kc_parse_name_str(name))) return false;
    if (!kc_list_len1(ik->fields[3], &ct0) || !kc_equal(ct0, kc_parse_name_str(ctor_name))) return false;

    Val zero = mk_con(intern("Zero"), 0, NULL);
    Val prop = kc_mk_sort(zero);
    Val ind_ty = 0, ctor_ty = 0;
    if (strcmp(name, "Eq") == 0) {
        Val u1 = 0, u2 = 0;
        if (!kc_list_len1(co->fields[2], &u1) || !kc_list_len1(cto->fields[2], &u2)) return false;
        Val w = kc_mk_param(u1), w2 = kc_mk_param(u2);
        Val w2l = kc_list(&w2, 1);
        ind_ty = kc_mk_pi(kc_mk_sort(w), kc_mk_pi(kc_mk_bvar(0), kc_mk_pi(kc_mk_bvar(1), prop)));
        ctor_ty = kc_mk_pi(kc_mk_sort(w2),
                    kc_mk_pi(kc_mk_bvar(0),
                      kc_mk_app(kc_mk_app(kc_mk_app(kc_mk_const("Eq", w2l), kc_mk_bvar(1)),
                                          kc_mk_bvar(0)),
                                kc_mk_bvar(0))));
    } else if (strcmp(name, "Nonempty") == 0) {
        Val u1 = 0, u2 = 0;
        if (!kc_list_len1(co->fields[2], &u1) || !kc_list_len1(cto->fields[2], &u2)) return false;
        Val w = kc_mk_param(u1), w2 = kc_mk_param(u2);
        Val w2l = kc_list(&w2, 1);
        ind_ty = kc_mk_pi(kc_mk_sort(w), prop);
        ctor_ty = kc_mk_pi(kc_mk_sort(w2),
                    kc_mk_pi(kc_mk_bvar(0),
                      kc_mk_app(kc_mk_const("Nonempty", w2l), kc_mk_bvar(1))));
    } else if (strcmp(name, "Iff") == 0) {
        if (!val_is_con(co->fields[2]) || VAL_TO_OBJ(co->fields[2])->tag != S_NIL) return false;
        if (!val_is_con(cto->fields[2]) || VAL_TO_OBJ(cto->fields[2])->tag != S_NIL) return false;
        ind_ty = kc_mk_pi(prop, kc_mk_pi(prop, prop));
        ctor_ty = kc_mk_pi(prop,
                    kc_mk_pi(prop,
                      kc_mk_pi(kc_mk_pi(kc_mk_bvar(1), kc_mk_bvar(1)),
                        kc_mk_pi(kc_mk_pi(kc_mk_bvar(1), kc_mk_bvar(3)),
                          kc_mk_app(kc_mk_app(kc_mk_const("Iff", g_val_nil), kc_mk_bvar(3)),
                                    kc_mk_bvar(2))))));
    } else {
        return false;
    }
    return kc_equal(co->fields[3], ind_ty) && kc_equal(cto->fields[3], ctor_ty);
}

static bool kc_std_quot_kind_ok(Val env, const char *name, const char *qtag, int64_t fuel) {
    Val c = 0;
    if (!kc_env_lookup_cval(env, name, fuel, &c)) return false;
    ConObj *co = (ConObj *)VAL_TO_OBJ(c);
    if (!val_is_con(co->fields[1]) || VAL_TO_OBJ(co->fields[1])->tag != intern("QuotK") || VAL_TO_OBJ(co->fields[1])->len < 1)
        return false;
    Val qk = ((ConObj *)VAL_TO_OBJ(co->fields[1]))->fields[0];
    return val_is_con(qk) && VAL_TO_OBJ(qk)->tag == intern(qtag);
}

/* Validate that an AxiomK constant matches one of the three canonical Lean 4
 * standard axioms (propext, Classical.choice, Quot.sound) and its prerequisite
 * inductive/quotient shapes in env. */
static bool kc_std_axiom_valid(Val env, Val cval, int64_t fuel) {
    ConObj *co = (ConObj *)VAL_TO_OBJ(cval);
    Val name = co->fields[0], us = co->fields[2], ty = co->fields[3];
    Val zero = mk_con(intern("Zero"), 0, NULL);
    Val one = mk_con(intern("Succ"), 1, &zero);
    Val prop = kc_mk_sort(zero);

    if (kc_equal(name, kc_parse_name_str("propext"))) {
        if (!val_is_con(us) || VAL_TO_OBJ(us)->tag != S_NIL) return false;
        Val onel = kc_list(&one, 1);
        Val expected = kc_mk_pi(prop,
                         kc_mk_pi(prop,
                           kc_mk_pi(kc_mk_app(kc_mk_app(kc_mk_const("Iff", g_val_nil), kc_mk_bvar(1)), kc_mk_bvar(0)),
                             kc_mk_app(kc_mk_app(kc_mk_app(kc_mk_const("Eq", onel), prop), kc_mk_bvar(2)), kc_mk_bvar(1)))));
        return kc_equal(ty, expected) &&
               kc_std_inductive_shape_ok(env, "Eq", 2, 1, "Eq.refl", fuel) &&
               kc_std_inductive_shape_ok(env, "Iff", 2, 0, "Iff.intro", fuel);
    }
    if (kc_equal(name, kc_parse_name_str("Classical.choice"))) {
        Val u0 = 0;
        if (!kc_list_len1(us, &u0)) return false;
        Val u = kc_mk_param(u0);
        Val ul = kc_list(&u, 1);
        Val expected = kc_mk_pi(kc_mk_sort(u),
                         kc_mk_pi(kc_mk_app(kc_mk_const("Nonempty", ul), kc_mk_bvar(0)),
                           kc_mk_bvar(1)));
        return kc_equal(ty, expected) &&
               kc_std_inductive_shape_ok(env, "Nonempty", 1, 0, "Nonempty.intro", fuel);
    }
    if (kc_equal(name, kc_parse_name_str("Quot.sound"))) {
        Val u0 = 0;
        if (!kc_list_len1(us, &u0)) return false;
        Val u = kc_mk_param(u0);
        Val ul = kc_list(&u, 1);
        Val eq_lvl = u;
        Val eq_c = 0;
        if (kc_env_lookup_cval(env, "Eq", fuel, &eq_c)) {
            ConObj *eq_co = (ConObj *)VAL_TO_OBJ(eq_c);
            if (val_is_con(eq_co->fields[1]) && VAL_TO_OBJ(eq_co->fields[1])->len >= 6) {
                Val fl = ((ConObj *)VAL_TO_OBJ(eq_co->fields[1]))->fields[5];
                if (val_is_con(fl) && VAL_TO_OBJ(fl)->tag == intern("IndFlags")) {
                    Val mp[2] = { one, u };
                    eq_lvl = mk_con(intern("Max"), 2, mp);
                }
            }
        }
        Val eq_ul = kc_list(&eq_lvl, 1);
        Val q = kc_mk_app(kc_mk_app(kc_mk_const("Quot", ul), kc_mk_bvar(4)), kc_mk_bvar(3));
        Val qmk_a = kc_mk_app(kc_mk_app(kc_mk_app(kc_mk_const("Quot.mk", ul), kc_mk_bvar(4)), kc_mk_bvar(3)), kc_mk_bvar(2));
        Val qmk_b = kc_mk_app(kc_mk_app(kc_mk_app(kc_mk_const("Quot.mk", ul), kc_mk_bvar(4)), kc_mk_bvar(3)), kc_mk_bvar(1));
        Val expected = kc_mk_pi(kc_mk_sort(u),
                         kc_mk_pi(kc_mk_pi(kc_mk_bvar(0), kc_mk_pi(kc_mk_bvar(1), prop)),
                           kc_mk_pi(kc_mk_bvar(1),
                             kc_mk_pi(kc_mk_bvar(2),
                               kc_mk_pi(kc_mk_app(kc_mk_app(kc_mk_bvar(2), kc_mk_bvar(1)), kc_mk_bvar(0)),
                                 kc_mk_app(kc_mk_app(kc_mk_app(kc_mk_const("Eq", eq_ul), q), qmk_a), qmk_b))))));
        return kc_equal(ty, expected) &&
               kc_std_inductive_shape_ok(env, "Eq", 2, 1, "Eq.refl", fuel) &&
               kc_std_quot_kind_ok(env, "Quot", "QType", fuel) &&
               kc_std_quot_kind_ok(env, "Quot.mk", "QCtor", fuel);
    }
    return false;
}

static bool axiom_is_allowed(Val a, bool restrict_axioms, char **allowed_keys, size_t n_allowed,
                             const FailSet *bad_std_axioms, uint32_t S_EXT) {
    if (!restrict_axioms) return true;
    if (val_is_con(a) && VAL_TO_OBJ(a)->tag == S_EXT) return false;
    char *key = kc_name_key(a);
    bool ok = false;
    if (!bad_std_axioms || failset_get(bad_std_axioms, key) == 0) {
        for (size_t i = 0; i < n_allowed; i++) {
            if (strcmp(key, allowed_keys[i]) == 0) { ok = true; break; }
        }
    }
    free(key);
    return ok;
}

#ifdef KC_NATIVE_GENERATED
/* Fast dense-array NDJSON index-line parser (kc-native only).
 * Parses standard lean4export {"in":...}, {"il":...}, {"ie":...} lines directly
 * into ConObj values in g_rd_tbl[0..2] with zero JObj/JArr/JField or AVL allocations.
 * Conservatively returns false on any non-standard/escaped/malformed/duplicate/declaration
 * line so kernel/export.kc handles all edge cases identically. */
typedef struct { const uint8_t *p, *end; } FastP;

static inline bool fp_lit(FastP *fp, const char *s, size_t n) {
    if ((size_t)(fp->end - fp->p) < n || memcmp(fp->p, s, n) != 0) return false;
    fp->p += n;
    return true;
}

static inline bool fp_u64(FastP *fp, uint64_t *out) {
    if (fp->p >= fp->end) return false;
    uint8_t c = *fp->p;
    if (c < '0' || c > '9') return false;
    if (c == '0') {
        fp->p++;
        if (fp->p < fp->end && *fp->p >= '0' && *fp->p <= '9') return false;
        *out = 0;
        return true;
    }
    uint64_t v = 0;
    while (fp->p < fp->end && *fp->p >= '0' && *fp->p <= '9') {
        if (v > (UINT64_MAX - 9) / 10) return false;
        v = v * 10 + (uint64_t)(*fp->p++ - '0');
    }
    *out = v;
    return true;
}

static inline bool fp_binfo(FastP *fp) {
    if (fp_lit(fp, "\"default\"", 9)) return true;
    if (fp_lit(fp, "\"implicit\"", 10)) return true;
    if (fp_lit(fp, "\"instImplicit\"", 14)) return true;
    if (fp_lit(fp, "\"strictImplicit\"", 16)) return true;
    return false;
}

static inline bool fp_ascii_str_list(FastP *fp, Val *out) {
    if (fp->p >= fp->end || *fp->p != '"') return false;
    fp->p++;
    const uint8_t *s = fp->p;
    while (fp->p < fp->end && *fp->p != '"') {
        uint8_t c = *fp->p;
        if (c < 0x20 || c >= 0x80 || c == '\\') return false;
        fp->p++;
    }
    if (fp->p >= fp->end) return false;
    size_t len = (size_t)(fp->p - s);
    fp->p++; /* closing '"' */
    Val acc = g_val_nil;
    for (size_t i = len; i-- > 0;) {
        Val pair[2] = { VAL_SMALL((int64_t)s[i]), acc };
        acc = mk_con(S_CONS, 2, pair);
    }
    *out = acc;
    return true;
}

static bool rd_fast_try_index_line(const uint8_t *line, size_t len) {
    if (len < 10 || line[0] != '{' || line[len - 1] != '}') return false;
    FastP fp = { line + 1, line + len - 1 };
    /* Alphabetical-key lean4export formats (keys < "ie" come first). */
    if (fp_lit(&fp, "\"app\":{\"arg\":", 13)) {
        uint64_t a = 0, f = 0, idx = 0;
        if (!fp_u64(&fp, &a) || !fp_lit(&fp, ",\"fn\":", 6) || !fp_u64(&fp, &f) ||
            !fp_lit(&fp, "},\"ie\":", 7) || !fp_u64(&fp, &idx) || fp.p != fp.end) return false;
        if (idx >= RD_MAX_DENSE || rd_tbl_get(2, idx) != 0) return false;
        Val fv = rd_tbl_get(2, f), av = rd_tbl_get(2, a);
        if (!fv || !av) return false;
        Val fs[2] = { fv, av };
        rd_tbl_set(2, idx, mk_con(S_EX_APP, 2, fs));
        return true;
    }
    if (fp_lit(&fp, "\"bvar\":", 7)) {
        uint64_t k = 0, idx = 0;
        if (!fp_u64(&fp, &k) || !fp_lit(&fp, ",\"ie\":", 6) || !fp_u64(&fp, &idx) || fp.p != fp.end) return false;
        if (k > (uint64_t)SMALL_INT_MAX || idx >= RD_MAX_DENSE || rd_tbl_get(2, idx) != 0) return false;
        Val kv = VAL_SMALL((int64_t)k);
        rd_tbl_set(2, idx, mk_con(S_EX_BVAR, 1, &kv));
        return true;
    }
    if (fp_lit(&fp, "\"const\":{\"name\":", 16)) {
        uint64_t nm = 0, idx = 0;
        if (!fp_u64(&fp, &nm) || !fp_lit(&fp, ",\"us\":[", 7)) return false;
        Val nmv = rd_tbl_get(0, nm);
        if (!nmv) return false;
        Val ubuf[32]; size_t nu = 0;
        if (fp.p < fp.end && *fp.p != ']') {
            for (;;) {
                uint64_t lu = 0;
                if (nu >= 32 || !fp_u64(&fp, &lu)) return false;
                Val lv = rd_tbl_get(1, lu);
                if (!lv) return false;
                ubuf[nu++] = lv;
                if (fp.p < fp.end && *fp.p == ',') { fp.p++; continue; }
                break;
            }
        }
        if (!fp_lit(&fp, "]},\"ie\":", 8) || !fp_u64(&fp, &idx) || fp.p != fp.end) return false;
        if (idx >= RD_MAX_DENSE || rd_tbl_get(2, idx) != 0) return false;
        Val ulist = g_val_nil;
        for (size_t i = nu; i-- > 0;) {
            Val p2[2] = { ubuf[i], ulist };
            ulist = mk_con(S_CONS, 2, p2);
        }
        Val fs[2] = { nmv, ulist };
        rd_tbl_set(2, idx, mk_con(S_EX_CONST, 2, fs));
        return true;
    }
    if (fp_lit(&fp, "\"forallE\":{\"binderInfo\":", 24)) {
        uint64_t bd = 0, nm = 0, ty = 0, idx = 0;
        if (!fp_binfo(&fp) || !fp_lit(&fp, ",\"body\":", 8) || !fp_u64(&fp, &bd) ||
            !fp_lit(&fp, ",\"name\":", 8) || !fp_u64(&fp, &nm) ||
            !fp_lit(&fp, ",\"type\":", 8) || !fp_u64(&fp, &ty) ||
            !fp_lit(&fp, "},\"ie\":", 7) || !fp_u64(&fp, &idx) || fp.p != fp.end) return false;
        if (idx >= RD_MAX_DENSE || rd_tbl_get(2, idx) != 0 || !rd_tbl_get(0, nm)) return false;
        Val tv = rd_tbl_get(2, ty), bv = rd_tbl_get(2, bd);
        if (!tv || !bv) return false;
        Val fs[2] = { tv, bv };
        rd_tbl_set(2, idx, mk_con(S_EX_PI, 2, fs));
        return true;
    }
    if (fp_lit(&fp, "\"ie\":", 5)) {
        uint64_t idx = 0;
        if (!fp_u64(&fp, &idx) || idx >= RD_MAX_DENSE || rd_tbl_get(2, idx) != 0) return false;
        Val res = 0;
        if (fp_lit(&fp, ",\"lam\":{\"binderInfo\":", 21)) {
            uint64_t bd = 0, nm = 0, ty = 0;
            if (!fp_binfo(&fp) || !fp_lit(&fp, ",\"body\":", 8) || !fp_u64(&fp, &bd) ||
                !fp_lit(&fp, ",\"name\":", 8) || !fp_u64(&fp, &nm) ||
                !fp_lit(&fp, ",\"type\":", 8) || !fp_u64(&fp, &ty) || !fp_lit(&fp, "}", 1)) return false;
            if (!rd_tbl_get(0, nm)) return false;
            Val tv = rd_tbl_get(2, ty), bv = rd_tbl_get(2, bd);
            if (!tv || !bv) return false;
            Val fs[2] = { tv, bv };
            res = mk_con(S_EX_LAM, 2, fs);
        } else if (fp_lit(&fp, ",\"letE\":{\"body\":", 16)) {
            uint64_t bd = 0, nm = 0, ty = 0, vl = 0;
            if (!fp_u64(&fp, &bd) || !fp_lit(&fp, ",\"name\":", 8) || !fp_u64(&fp, &nm) ||
                !fp_lit(&fp, ",\"nondep\":", 10)) return false;
            if (!fp_lit(&fp, "true", 4) && !fp_lit(&fp, "false", 5)) return false;
            if (!fp_lit(&fp, ",\"type\":", 8) || !fp_u64(&fp, &ty) ||
                !fp_lit(&fp, ",\"value\":", 9) || !fp_u64(&fp, &vl) || !fp_lit(&fp, "}", 1)) return false;
            if (!rd_tbl_get(0, nm)) return false;
            Val tv = rd_tbl_get(2, ty), vv = rd_tbl_get(2, vl), bv = rd_tbl_get(2, bd);
            if (!tv || !vv || !bv) return false;
            Val fs[3] = { tv, vv, bv };
            res = mk_con(S_EX_LET, 3, fs);
        } else if (fp_lit(&fp, ",\"sort\":", 8)) {
            uint64_t l = 0;
            if (!fp_u64(&fp, &l)) return false;
            Val lv = rd_tbl_get(1, l);
            if (!lv) return false;
            res = mk_con(S_EX_SORT, 1, &lv);
        } else if (fp_lit(&fp, ",\"proj\":{\"idx\":", 15)) {
            uint64_t pi = 0, st = 0, nm = 0;
            if (!fp_u64(&fp, &pi) || !fp_lit(&fp, ",\"struct\":", 10) || !fp_u64(&fp, &st) ||
                !fp_lit(&fp, ",\"typeName\":", 12) || !fp_u64(&fp, &nm) || !fp_lit(&fp, "}", 1)) return false;
            if (pi > (uint64_t)SMALL_INT_MAX) return false;
            Val nmv = rd_tbl_get(0, nm), stv = rd_tbl_get(2, st);
            if (!nmv || !stv) return false;
            Val fs[3] = { nmv, VAL_SMALL((int64_t)pi), stv };
            res = mk_con(S_EX_PROJ, 3, fs);
        } else if (fp_lit(&fp, ",\"natVal\":\"", 11)) {
            uint64_t nv = 0;
            if (!fp_u64(&fp, &nv) || nv > (uint64_t)SMALL_INT_MAX || !fp_lit(&fp, "\"", 1)) return false;
            Val v = VAL_SMALL((int64_t)nv);
            res = mk_con(S_EX_NATLIT, 1, &v);
        } else {
            return false;
        }
        if (fp.p != fp.end) return false;
        rd_tbl_set(2, idx, res);
        return true;
    }
    if (fp_lit(&fp, "\"in\":", 5)) {
        uint64_t idx = 0;
        if (!fp_u64(&fp, &idx) || idx >= RD_MAX_DENSE || rd_tbl_get(0, idx) != 0) return false;
        Val res = 0;
        if (fp_lit(&fp, ",\"str\":{\"pre\":", 14)) {
            uint64_t pre = 0; Val cs = 0;
            if (!fp_u64(&fp, &pre) || !fp_lit(&fp, ",\"str\":", 7) || !fp_ascii_str_list(&fp, &cs) || !fp_lit(&fp, "}", 1)) return false;
            Val pv = rd_tbl_get(0, pre);
            if (!pv) return false;
            Val fs[2] = { pv, cs };
            res = mk_con(S_NM_STR, 2, fs);
        } else if (fp_lit(&fp, ",\"num\":{\"i\":", 12)) {
            uint64_t num = 0, pre = 0;
            if (!fp_u64(&fp, &num) || !fp_lit(&fp, ",\"pre\":", 7) || !fp_u64(&fp, &pre) || !fp_lit(&fp, "}", 1)) return false;
            if (num > (uint64_t)SMALL_INT_MAX) return false;
            Val pv = rd_tbl_get(0, pre);
            if (!pv) return false;
            Val fs[2] = { pv, VAL_SMALL((int64_t)num) };
            res = mk_con(S_NM_NUM, 2, fs);
        } else {
            return false;
        }
        if (fp.p != fp.end) return false;
        rd_tbl_set(0, idx, res);
        return true;
    }
    if (fp_lit(&fp, "\"il\":", 5)) {
        uint64_t idx = 0;
        if (!fp_u64(&fp, &idx) || idx >= RD_MAX_DENSE || rd_tbl_get(1, idx) != 0) return false;
        Val res = 0;
        if (fp_lit(&fp, ",\"succ\":", 8)) {
            uint64_t l = 0;
            if (!fp_u64(&fp, &l)) return false;
            Val lv = rd_tbl_get(1, l);
            if (!lv) return false;
            res = mk_con(S_LVL_SUCC, 1, &lv);
        } else if (fp_lit(&fp, ",\"max\":[", 8)) {
            uint64_t a = 0, b = 0;
            if (!fp_u64(&fp, &a) || !fp_lit(&fp, ",", 1) || !fp_u64(&fp, &b) || !fp_lit(&fp, "]", 1)) return false;
            Val av = rd_tbl_get(1, a), bv = rd_tbl_get(1, b);
            if (!av || !bv) return false;
            Val fs[2] = { av, bv };
            res = mk_con(S_LVL_MAX, 2, fs);
        } else if (fp_lit(&fp, ",\"imax\":[", 9)) {
            uint64_t a = 0, b = 0;
            if (!fp_u64(&fp, &a) || !fp_lit(&fp, ",", 1) || !fp_u64(&fp, &b) || !fp_lit(&fp, "]", 1)) return false;
            Val av = rd_tbl_get(1, a), bv = rd_tbl_get(1, b);
            if (!av || !bv) return false;
            Val fs[2] = { av, bv };
            res = mk_con(S_LVL_IMAX, 2, fs);
        } else if (fp_lit(&fp, ",\"param\":", 9)) {
            uint64_t nm = 0;
            if (!fp_u64(&fp, &nm)) return false;
            Val nmv = rd_tbl_get(0, nm);
            if (!nmv) return false;
            res = mk_con(S_LVL_PARAM, 1, &nmv);
        } else {
            return false;
        }
        if (fp.p != fp.end) return false;
        rd_tbl_set(1, idx, res);
        return true;
    }
    if (fp_lit(&fp, "\"imax\":[", 8)) {
        uint64_t a = 0, b = 0, idx = 0;
        if (!fp_u64(&fp, &a) || !fp_lit(&fp, ",", 1) || !fp_u64(&fp, &b) ||
            !fp_lit(&fp, "],\"il\":", 7) || !fp_u64(&fp, &idx) || fp.p != fp.end) return false;
        if (idx >= RD_MAX_DENSE || rd_tbl_get(1, idx) != 0) return false;
        Val av = rd_tbl_get(1, a), bv = rd_tbl_get(1, b);
        if (!av || !bv) return false;
        Val fs[2] = { av, bv };
        rd_tbl_set(1, idx, mk_con(S_LVL_IMAX, 2, fs));
        return true;
    }
    return false;
}

static Val rd_fast_init(uint32_t S_RDSTATE, Val hdr_st) {
    rd_fast_free();
    g_rd_active = true;
    rd_tbl_set(0, 0, g_val_anon);
    rd_tbl_set(1, 0, g_val_zero);
    Val a0 = VAL_SMALL(0), a1 = VAL_SMALL(1), a2 = VAL_SMALL(2);
    Val t0 = mk_con(S_RD_FAST_TBL, 1, &a0);
    Val t1 = mk_con(S_RD_FAST_TBL, 1, &a1);
    Val t2 = mk_con(S_RD_FAST_TBL, 1, &a2);
    if (val_is_con(hdr_st) && VAL_TO_OBJ(hdr_st)->len == 5) {
        Val fmt = ((ConObj *)VAL_TO_OBJ(hdr_st))->fields[0];
        Val fs5[5] = { fmt, t0, t1, t2, g_val_nil };
        return mk_con(S_RDSTATE, 5, fs5);
    }
    Val fs4[4] = { t0, t1, t2, g_val_nil };
    return mk_con(S_RDSTATE, 4, fs4);
}

static Result rd_fast_process_chunk(const uint8_t *cbuf, size_t clen, int64_t line_no, Val st, int64_t fuel) {
    size_t pos = 0;
    int64_t cur = line_no;
    while (pos < clen) {
        size_t s = pos;
        while (pos < clen && cbuf[pos] != 10) pos++;
        size_t e = pos;
        if (pos < clen && cbuf[pos] == 10) pos++;
        if (rd_fast_try_index_line(cbuf + s, e - s)) {
            cur++;
            continue;
        }
        Val jl = json_line(cbuf, s, e);
        Val one_line[2] = { jl, g_val_nil };
        Val lines = mk_con(S_CONS, 2, one_line);
        Val rl_args[3] = { lines, VAL_SMALL(cur), st };
        Result rl = kc_run("read-lines", rl_args, 3, fuel);
        if (rl.is_abort) return rl;
        st = rl.v1;
        cur++;
    }
    return (Result){ false, st, 0 };
}
#endif

static int run_check_export(const char *path, int64_t fuel, bool progress, bool emit_tsv,
                            bool restrict_axioms, bool standard_axioms, char **allowed_axioms, size_t n_allowed,
                            int jobs, const char *show_name, bool hashes, bool strict_names,
                            const char *advice_path) {
    double t_start = now_sec();
    FILE *f = fopen(path, "rb");
    if (!f) fail("cannot open %s", path);

    uint32_t S_ITEMS = intern("Items"), S_CHECK = intern("Check"), S_PENDING = intern("Pending");
    uint32_t S_RDSTATE = intern("RdState");
    uint32_t S_OK = intern("Ok"), S_REJECT = intern("Reject"), S_MALFORMED = intern("Malformed");
    uint32_t S_UNSUP = intern("Unsupported"), S_SOME = intern("Some"), S_CONSTANT = intern("Constant");
    uint32_t S_DECL = intern("Declaration"), S_THMK = intern("ThmK"), S_DEFK = intern("DefK"), S_OPAQUEK = intern("OpaqueK");
    uint32_t S_AXIOMK = intern("AxiomK");
    uint32_t S_APP_EX = intern("App"), S_LAM_EX = intern("Lam"), S_PI_EX = intern("Pi"), S_LET_EX = intern("Let"), S_PROJ_EX = intern("Proj");
    uint32_t S_CONST_EX = intern("Const"), S_EXT = intern("Ext");
    if (jobs < 1) {
        long nc = sysconf(_SC_NPROCESSORS_ONLN);
        jobs = (nc > 1) ? (int)nc : 1;
    }
    if (jobs > MAX_JOBS) jobs = MAX_JOBS;

    uint8_t *cbuf = NULL;
    size_t ccap = 0, clen = 0, cnlines = 0;

    init_no_hc_syms();
    /* Line 1 -> read-header */
    read_chunk_lines(f, &cbuf, &ccap, 1, &clen, &cnlines);
    if (clen == 0) {
        free(cbuf); fclose(f);
        if (emit_tsv) { printf("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n"); return 1; }
        printf("RESULT REJECTED [malformed] (empty file)\n");
        return 1;
    }
    size_t l1_end = (cbuf[clen - 1] == 10) ? (clen - 1) : clen;
    Val line1 = json_line(cbuf, 0, l1_end);

    Result rh = kc_run("read-header", &line1, 1, fuel);
    if (rh.is_abort) {
        free(cbuf); fclose(f);
        uint32_t tag = val_is_con(rh.v1) ? VAL_TO_OBJ(rh.v1)->tag : 0;
        if (tag == S_UNSUP) {
            if (emit_tsv) { printf("VERDICT\t?\tUNKNOWN\tUNSUPPORTED\t\nCOUNT\t1\n"); return 2; }
            printf("RESULT UNKNOWN [unsupported] (header version)\n");
            return 2;
        }
        if (tag == S_REJECT || tag == S_MALFORMED) {
            if (emit_tsv) { printf("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n"); return 1; }
            printf("RESULT REJECTED [malformed] (header)\n");
            return 1;
        }
        if (emit_tsv) { printf("VERDICT\t?\tUNKNOWN\tRESOURCE\t\nCOUNT\t1\n"); return 2; }
        printf("RESULT UNKNOWN [resource/internal] (read-header)\n");
        return 2;
    }
    Val st = rh.v1;
#ifdef KC_NATIVE_GENERATED
    st = rd_fast_init(S_RDSTATE, st);
#endif

    /* Streaming chunked read-lines (20,000 lines per chunk, ADR-038).
     * When jobs == 1, read upfront before checking; when jobs > 1, pipeline
     * chunk reading concurrently with worker checking (buffering TSV until EOF). */
    int64_t line_no = 2;
    double t_io = 0, t_json = 0, t_rl = 0, t_rgc = 0;
    bool read_done = false;
    Val items = g_val_nil;
    Val unread_chunks = g_val_nil;
    Val *chunks = NULL; size_t n_chunks = 0, cap_chunks = 0, cur_chunk = 0;
    TsvBuf tsv_buf = { NULL, 0, 0 };
    bool read_failed = false;
    Result read_abort = { false, 0, 0 };
    int64_t read_abort_line = 0;
    double t_read = 0;

    if (jobs == 1) {
        Val *read_roots[1] = { &st };
        g_ext_roots = read_roots; g_next_roots = 1;
        for (;;) {
            double t0 = now_sec();
            read_chunk_lines(f, &cbuf, &ccap, READ_CHUNK, &clen, &cnlines);
            double t1 = now_sec();
            t_io += t1 - t0;
            if (clen == 0) break;
#ifdef KC_NATIVE_GENERATED
            Result rl = rd_fast_process_chunk(cbuf, clen, line_no, st, fuel);
            double t2 = now_sec();
            double t3 = t2;
            t_rl += t3 - t1;
#else
            Val lines = kc_json_lines(cbuf, clen);
            double t2 = now_sec();
            t_json += t2 - t1;
            Val rl_args[3] = { lines, VAL_SMALL(line_no), st };
            Result rl = kc_run("read-lines", rl_args, 3, fuel);
            double t3 = now_sec();
            t_rl += t3 - t2;
#endif
            if (rl.is_abort) {
                free(cbuf); fclose(f);
                free_read_lasting();
#ifdef KC_NATIVE_GENERATED
                rd_fast_free();
#endif
                g_ext_roots = NULL; g_next_roots = 0;
                uint32_t tag = val_is_con(rl.v1) ? VAL_TO_OBJ(rl.v1)->tag : 0;
                if (tag == S_REJECT || tag == S_MALFORMED) {
                    if (emit_tsv) { printf("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n"); return 1; }
                    printf("RESULT REJECTED [malformed] (line %" PRId64 ")\n", line_no);
                    return 1;
                }
                if (emit_tsv) { printf("VERDICT\t?\tUNKNOWN\tRESOURCE\t\nCOUNT\t1\n"); return 2; }
                printf("RESULT UNKNOWN [resource/internal] (read-lines)\n");
                return 2;
            }
            st = rl.v1;
            line_no += (int64_t)cnlines;
#ifdef KC_NATIVE_GENERATED
            if (g_vbytes > g_gc_threshold) {
                double t4 = now_sec();
                gc_collect(&st, 1);
                t_rgc += now_sec() - t4;
            }
#else
            if (g_vbytes > READ_DRAFT_THRESHOLD) {
                double t4 = now_sec();
                gc_promote_read_state(&st);
                t_rgc += now_sec() - t4;
            }
#endif
        }
        free(cbuf); cbuf = NULL; fclose(f); f = NULL;
        Result ri = kc_run("read-items", &st, 1, fuel);
        g_ext_roots = NULL; g_next_roots = 0;
        if (ri.is_abort || !val_is_con(ri.v1) || VAL_TO_OBJ(ri.v1)->tag != S_ITEMS) {
            free_read_lasting();
            if (emit_tsv) { printf("VERDICT\t?\tUNKNOWN\tINTERNAL\t\nCOUNT\t1\n"); return 3; }
            printf("RESULT UNKNOWN [internal] (read-items)\n");
            return 3;
        }
        items = ((ConObj *)VAL_TO_OBJ(ri.v1))->fields[0];
        st = g_val_nil;
#ifdef KC_NATIVE_GENERATED
        rd_fast_free();
#endif
        read_done = true;
        t_read = now_sec() - t_start;
        if (progress) {
            fprintf(stderr, "[kc-c] read done in %.2fs (io %.2fs, json %.2fs, read-lines %.2fs, gc %.2fs, live %.1f MB)\n",
                    t_read, t_io, t_json, t_rl, t_rgc, (double)(g_vbytes + g_read_lasting_bytes) / (1024.0 * 1024.0));
            fflush(stderr);
        }
    }

    Result re = kc_run("empty-env", NULL, 0, fuel);
    if (re.is_abort) {
        free(cbuf); if (f) fclose(f);
        free_read_lasting();
        printf("RESULT UNKNOWN [internal] (empty-env)\n");
        return 3;
    }
    Val env = re.v1;
    if (read_done) {
        uint8_t rmask = (1U << 0) | (1U << 3);
        if (!g_shelve_theorems) {
            gc_collect_promote_ex(&env, &items, NULL, 0, rmask);
        } else {
            gc_collect_promote_ex(&env, NULL, &items, 1, rmask);
        }
        free_read_lasting();
    }

    double t_check_start = now_sec();
    uint64_t n_acc = 0, n_rej = 0, n_unk = 0, n_total = 0;
    char **seen_axioms = NULL; size_t n_axioms = 0, cap_axioms = 0;
    FailSet failed = { NULL, 0, 0 };
    FailSet bad_std_axioms = { NULL, 0, 0 };
    uint32_t *adv_weights = NULL;
    uint32_t adv_n = 0;
    if (advice_path) {
        FILE *af = fopen(advice_path, "rb");
        if (af) {
            uint32_t hdr[2] = {0, 0};
            if (fread(hdr, sizeof(uint32_t), 2, af) == 2 && hdr[0] == 0x4C344C41U && hdr[1] <= 10000000U) {
                adv_weights = (uint32_t *)xmalloc((size_t)(hdr[1] ? hdr[1] : 1) * sizeof(uint32_t));
                if (fread(adv_weights, sizeof(uint32_t), hdr[1], af) == hdr[1]) {
                    adv_n = hdr[1];
                } else {
                    free(adv_weights); adv_weights = NULL;
                }
            }
            fclose(af);
        }
    }
    char **allowed_keys = n_allowed ? (char **)xmalloc(n_allowed * sizeof(char *)) : NULL;
    for (size_t i = 0; i < n_allowed; i++) {
        allowed_keys[i] = kc_name_key(kc_parse_name_str(allowed_axioms[i]));
    }
    Val vname = g_val_nil, inames = g_val_nil, items_cur = g_val_nil, cur_cval = g_val_nil;
    ParJob *active = (ParJob *)xcalloc(MAX_ACTIVE, sizeof(ParJob));
    ParJob stage;
    memset(&stage, 0, sizeof(stage));
    stage.env_before = g_val_nil; stage.items_at = g_val_nil;
    bool skip_par_once = false;

    /* Pre-populate all 0-arg constructors so g_syms is strictly read-only in workers. */
    uint32_t S_CHECK_DECL = intern("check-declaration");
    if (jobs > 1) {
        for (uint32_t s = 0; s < g_nsyms; s++) {
            ProgEntry *pe = prog_get(s);
            if (pe->kind == ENT_CTOR && pe->arity == 0) (void)mk_perm_con(s);
        }
    }

    ParPool pool;
    memset(&pool, 0, sizeof(pool));
    pool.active = active;
    pool.fuel = fuel;
    pool.progress = progress;
    pool.sym_check_decl = S_CHECK_DECL;
    pool.sym_ok = S_OK;
    pthread_t *wthreads = NULL;
    int n_wthreads = 0;
    if (jobs > 1) {
        pthread_mutex_init(&pool.mu, NULL);
        pthread_cond_init(&pool.work_cv, NULL);
        pthread_cond_init(&pool.done_cv, NULL);
        wthreads = (pthread_t *)xmalloc((size_t)jobs * sizeof(pthread_t));
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        (void)pthread_attr_setstacksize(&attr, 32ULL << 20);
        for (int w = 0; w < jobs; w++) {
            if (pthread_create(&wthreads[w], &attr, par_worker_main, &pool) == 0)
                n_wthreads++;
        }
        pthread_attr_destroy(&attr);
        if (n_wthreads == 0) jobs = 1;
    }

    const size_t base_roots = 10 + 3 * BATCH_SIZE;
    Val **chk_roots = (Val **)xmalloc(base_roots * sizeof(Val *));
    chk_roots[0] = &env; chk_roots[1] = &items; chk_roots[2] = &vname; chk_roots[3] = &inames;
    chk_roots[4] = &items_cur; chk_roots[5] = &cur_cval;
    chk_roots[6] = &stage.env_before; chk_roots[7] = &stage.items_at;
    chk_roots[8] = &st; chk_roots[9] = &unread_chunks;
    for (int j = 0; j < BATCH_SIZE; j++) {
        stage.entries[j].env_before = g_val_nil;
        stage.entries[j].decl = g_val_nil;
        stage.entries[j].cval = g_val_nil;
        chk_roots[10 + 3 * j + 0] = &stage.entries[j].env_before;
        chk_roots[10 + 3 * j + 1] = &stage.entries[j].decl;
        chk_roots[10 + 3 * j + 2] = &stage.entries[j].cval;
    }
    g_ext_roots = chk_roots; g_next_roots = base_roots;

    #define N_ACTIVE() ((int)(pool.q_tail - pool.q_head))

    #define FREE_STAGE() do { \
        for (int _j = 0; _j < stage.count; _j++) { \
            free(stage.entries[_j].tsv_line); \
            stage.entries[_j].tsv_line = NULL; \
            stage.entries[_j].env_before = g_val_nil; \
            stage.entries[_j].decl = g_val_nil; \
            stage.entries[_j].cval = g_val_nil; \
        } \
        stage.count = 0; \
        stage.env_before = g_val_nil; \
        stage.items_at = g_val_nil; \
    } while (0)

    #define REAP_STEP(blocking, rolled_back_out) do { \
        (rolled_back_out) = false; \
        if (jobs > 1 && pool.q_head < pool.q_tail) { \
            pthread_mutex_lock(&pool.mu); \
            if ((blocking) && active[pool.q_head % MAX_ACTIVE].state == 0) { \
                double _wt0 = progress ? now_sec() : 0.0; \
                while (active[pool.q_head % MAX_ACTIVE].state == 0) { \
                    if (progress) { \
                        struct timespec _ts; \
                        clock_gettime(CLOCK_REALTIME, &_ts); \
                        _ts.tv_sec += 10; \
                        pthread_cond_timedwait(&pool.done_cv, &pool.mu, &_ts); \
                        if (active[pool.q_head % MAX_ACTIVE].state == 0 && (now_sec() - _wt0) >= 5.0) { \
                            ParJob *_whd = &active[pool.q_head % MAX_ACTIVE]; \
                            char *_w0 = _whd->count > 0 ? kc_name_to_str(((ConObj *)VAL_TO_OBJ(_whd->entries[0].decl))->fields[1]) : NULL; \
                            char *_w1 = _whd->count > 1 ? kc_name_to_str(((ConObj *)VAL_TO_OBJ(_whd->entries[_whd->count - 1].decl))->fields[1]) : NULL; \
                            fprintf(stderr, "[kc-c] waiting %.0fs on job idx=%" PRIu64 " (count=%d): %s%s%s\n", \
                                    now_sec() - _wt0, _whd->idx, _whd->count, \
                                    _w0 ? _w0 : "?", _w1 ? " .. " : "", _w1 ? _w1 : ""); \
                            fflush(stderr); \
                            free(_w0); free(_w1); \
                        } \
                    } else { \
                        pthread_cond_wait(&pool.done_cv, &pool.mu); \
                    } \
                } \
            } \
            while (pool.q_head < pool.q_tail && active[pool.q_head % MAX_ACTIVE].state == 1) { \
                ParJob *_hd = &active[pool.q_head % MAX_ACTIVE]; \
                for (int _j = 0; _j < _hd->count; _j++) { \
                    Val _ax = ((ConObj *)VAL_TO_OBJ(_hd->entries[_j].cval))->fields[7]; \
                    while (val_is_con(_ax) && VAL_TO_OBJ(_ax)->tag == S_CONS) { \
                        ConObj *_ac = (ConObj *)VAL_TO_OBJ(_ax); \
                        char *_aname = kc_name_to_str(_ac->fields[0]); \
                        axiom_set_add(&seen_axioms, &n_axioms, &cap_axioms, _aname); \
                        free(_aname); \
                        _ax = _ac->fields[1]; \
                    } \
                    if (_hd->entries[_j].policy_fail) n_rej++; else n_acc++; \
                    if (emit_tsv && _hd->entries[_j].tsv_line) { \
                        tsv_emit(&tsv_buf, _hd->entries[_j].tsv_line, read_done); \
                    } else { \
                        free(_hd->entries[_j].tsv_line); \
                    } \
                    _hd->entries[_j].tsv_line = NULL; \
                } \
                pool.q_head++; \
            } \
            if (pool.q_head < pool.q_tail && active[pool.q_head % MAX_ACTIVE].state == 2) { \
                pool.cancel_gen++; \
                pool.next_dispatch = pool.q_tail; \
                while (pool.in_flight > 0) { \
                    pthread_cond_wait(&pool.done_cv, &pool.mu); \
                } \
                ParJob *_hd = &active[pool.q_head % MAX_ACTIVE]; \
                Val _rb_env = _hd->env_before; \
                Val _rb_items = _hd->items_at; \
                uint64_t _rb_idx = _hd->idx; \
                size_t _rb_cidx = _hd->chunk_idx; \
                for (uint64_t _s = pool.q_head; _s < pool.q_tail; _s++) { \
                    ParJob *_pj = &active[_s % MAX_ACTIVE]; \
                    for (int _j = 0; _j < _pj->count; _j++) { \
                        free(_pj->entries[_j].tsv_line); \
                        _pj->entries[_j].tsv_line = NULL; \
                    } \
                } \
                pool.q_head = pool.q_tail = pool.next_dispatch = 0; \
                pthread_mutex_unlock(&pool.mu); \
                FREE_STAGE(); \
                if (_rb_cidx + 1 < n_chunks) { \
                    Val _tail = unread_chunks; \
                    for (size_t _ci = n_chunks; _ci-- > _rb_cidx + 1;) { \
                        Val _p[2] = { chunks[_ci], _tail }; \
                        _tail = mk_con(S_CONS, 2, _p); \
                    } \
                    unread_chunks = _tail; \
                    n_chunks = _rb_cidx + 1; \
                } \
                cur_chunk = _rb_cidx; \
                env = _rb_env; items = _rb_items; n_total = _rb_idx; \
                g_no_midrun_gc = false; \
                skip_par_once = true; \
                (rolled_back_out) = true; \
            } else { \
                bool _any = (pool.q_head < pool.q_tail); \
                pthread_mutex_unlock(&pool.mu); \
                g_no_midrun_gc = _any; \
            } \
        } \
    } while (0)

    #define FLUSH_STAGE(rolled_back_out) do { \
        (rolled_back_out) = false; \
        if (stage.count > 0) { \
            REAP_STEP(false, rolled_back_out); \
            while (!(rolled_back_out) && N_ACTIVE() >= MAX_ACTIVE) { \
                REAP_STEP(true, rolled_back_out); \
            } \
            if (!(rolled_back_out)) { \
                pthread_mutex_lock(&pool.mu); \
                ParJob *_dst = &active[pool.q_tail % MAX_ACTIVE]; \
                *_dst = stage; \
                _dst->state = 0; \
                _dst->gen = pool.cancel_gen; \
                pool.q_tail++; \
                g_no_midrun_gc = true; \
                pthread_cond_signal(&pool.work_cv); \
                pthread_mutex_unlock(&pool.mu); \
                for (int _j = 0; _j < stage.count; _j++) { \
                    stage.entries[_j].tsv_line = NULL; \
                    stage.entries[_j].env_before = g_val_nil; \
                    stage.entries[_j].decl = g_val_nil; \
                    stage.entries[_j].cval = g_val_nil; \
                } \
                stage.count = 0; \
                stage.env_before = g_val_nil; \
                stage.items_at = g_val_nil; \
            } \
        } \
    } while (0)

    for (;;) {
        items_cur = g_val_nil;
        if (!(val_is_con(items) && VAL_TO_OBJ(items)->tag == S_CONS)) {
            if (stage.count > 0) {
                bool rb = false;
                FLUSH_STAGE(rb);
                if (rb) continue;
            }
            if (val_is_con(unread_chunks) && VAL_TO_OBJ(unread_chunks)->tag == S_CONS) {
                ConObj *uc = (ConObj *)VAL_TO_OBJ(unread_chunks);
                items = uc->fields[0];
                unread_chunks = uc->fields[1];
                if (n_chunks == cap_chunks) {
                    cap_chunks = cap_chunks ? cap_chunks * 2 : 32;
                    chunks = (Val *)xrealloc(chunks, cap_chunks * sizeof(Val));
                }
                cur_chunk = n_chunks;
                chunks[n_chunks++] = items;
                continue;
            }
            if (!read_done) {
                if (g_vbytes > g_gc_threshold * 2) {
                    bool rb = false;
                    while (N_ACTIVE() > 0) {
                        REAP_STEP(true, rb);
                        if (rb) break;
                    }
                    if (rb) continue;
                    double t4 = now_sec();
                    Val r3[3] = { items, st, unread_chunks };
                    gc_collect_promote(&env, r3, 3);
                    items = r3[0]; st = r3[1]; unread_chunks = r3[2];
                    n_chunks = 0; cur_chunk = 0;
                    t_rgc += now_sec() - t4;
                }
                size_t want_lines = (n_chunks == 0) ? 4000 : READ_CHUNK;
                double t0 = now_sec();
                read_chunk_lines(f, &cbuf, &ccap, want_lines, &clen, &cnlines);
                double t1 = now_sec();
                t_io += t1 - t0;
                if (clen == 0) {
                    read_done = true;
                    free(cbuf); cbuf = NULL;
                    fclose(f); f = NULL;
                    st = g_val_nil;
#ifdef KC_NATIVE_GENERATED
                    rd_fast_free();
#endif
                    t_read = t_io + t_json + t_rl + t_rgc;
                    tsv_flush(&tsv_buf);
                    if (progress) {
                        fprintf(stderr, "[kc-c] read done in %.2fs (io %.2fs, json %.2fs, read-lines %.2fs, gc %.2fs, live %.1f MB)\n",
                                t_read, t_io, t_json, t_rl, t_rgc, (double)g_vbytes / (1024.0 * 1024.0));
                        fflush(stderr);
                    }
                    continue;
                }
#ifdef KC_NATIVE_GENERATED
                Result rl = rd_fast_process_chunk(cbuf, clen, line_no, st, fuel);
                double t2 = now_sec();
                double t3 = t2;
                t_rl += t3 - t1;
#else
                Val lines = kc_json_lines(cbuf, clen);
                double t2 = now_sec();
                t_json += t2 - t1;
                Val rl_args[3] = { lines, VAL_SMALL(line_no), st };
                Result rl = kc_run("read-lines", rl_args, 3, fuel);
                double t3 = now_sec();
                t_rl += t3 - t2;
#endif
                if (rl.is_abort) {
                    read_failed = true;
                    read_abort = rl;
                    read_abort_line = line_no;
                    break;
                }
                st = rl.v1;
                line_no += (int64_t)cnlines;
                ConObj *sc = (ConObj *)VAL_TO_OBJ(st);
                Val rev_items = sc->fields[4];
                if (val_is_con(rev_items) && VAL_TO_OBJ(rev_items)->tag == S_CONS) {
                    Val nf[5] = { sc->fields[0], sc->fields[1], sc->fields[2], sc->fields[3], g_val_nil };
                    st = mk_con(S_RDSTATE, 5, nf);
                    items = kc_reverse_list(rev_items);
                    if (N_ACTIVE() == 0) { n_chunks = 0; }
                    if (n_chunks == cap_chunks) {
                        cap_chunks = cap_chunks ? cap_chunks * 2 : 32;
                        chunks = (Val *)xrealloc(chunks, cap_chunks * sizeof(Val));
                    }
                    cur_chunk = n_chunks;
                    chunks[n_chunks++] = items;
                }
                continue;
            }
            if (N_ACTIVE() == 0) break;
            bool rb = false;
            REAP_STEP(true, rb);
            if (rb) continue;
            continue;
        }
        items_cur = items;
        ConObj *cell = (ConObj *)VAL_TO_OBJ(items);
        Val item = cell->fields[0];
        items = cell->fields[1];
        uint64_t cur_idx = n_total;
        n_total++;

        /* Fast speculative parallel path for Declaration(ThmK|DefK|OpaqueK), with
         * adaptive batching (heavy proofs get their own worker; tiny decls batch up
         * to BATCH_SIZE) and out-of-order reaping. */
        if (jobs > 1 && !skip_par_once && val_is_con(item) && VAL_TO_OBJ(item)->tag == S_CHECK) {
            ConObj *it = (ConObj *)VAL_TO_OBJ(item);
            vname = it->fields[0];
            inames = it->fields[1];
            Val decl = it->fields[2];
            if (val_is_con(decl) && VAL_TO_OBJ(decl)->tag == S_DECL && VAL_TO_OBJ(decl)->len == 6) {
                ConObj *dc = (ConObj *)VAL_TO_OBJ(decl);
                Val dkind = dc->fields[0];
                Val dname = dc->fields[1];
                if (val_is_con(dkind) &&
                    (VAL_TO_OBJ(dkind)->tag == S_THMK || VAL_TO_OBJ(dkind)->tag == S_DEFK ||
                     VAL_TO_OBJ(dkind)->tag == S_OPAQUEK) &&
                    !failset_any_in_list(&failed, inames) &&
                    decl_failed_dep(&failed, decl, S_CONST_EX) == 0) {
                    bool heavy = (cur_idx < (uint64_t)adv_n)
                        ? (adv_weights[cur_idx] >= 4096U)
                        : expr_is_heavy(dc->fields[4], 4096, S_APP_EX, S_LAM_EX, S_PI_EX, S_LET_EX, S_PROJ_EX, S_SOME);
                    if (heavy && stage.count > 0) {
                        bool rb = false;
                        FLUSH_STAGE(rb);
                        if (rb) continue;
                    }
                    decl = ((ConObj *)VAL_TO_OBJ(((ConObj *)VAL_TO_OBJ(items_cur))->fields[0]))->fields[2];
                    dname = ((ConObj *)VAL_TO_OBJ(decl))->fields[1];
                    Val cf_args[2] = { env, dname };
                    Result rcf = kc_run("check-fresh", cf_args, 2, fuel);
                    decl = ((ConObj *)VAL_TO_OBJ(((ConObj *)VAL_TO_OBJ(items_cur))->fields[0]))->fields[2];
                    Val mc_args[2] = { env, decl };
                    Result rmc = rcf.is_abort ? rcf : kc_run("make-constant", mc_args, 2, fuel);
                    cur_cval = rmc.v1;
                    decl = ((ConObj *)VAL_TO_OBJ(((ConObj *)VAL_TO_OBJ(items_cur))->fields[0]))->fields[2];
                    dname = ((ConObj *)VAL_TO_OBJ(decl))->fields[1];
                    Val ei_args[3] = { env, dname, cur_cval };
                    Result rei = (rmc.is_abort || !val_is_con(cur_cval) || VAL_TO_OBJ(cur_cval)->tag != S_CONSTANT || VAL_TO_OBJ(cur_cval)->len < 8)
                        ? (Result){ true, 0, 0 } : kc_run("env-insert", ei_args, 3, fuel);
                    if (!rei.is_abort) {
                        decl = ((ConObj *)VAL_TO_OBJ(((ConObj *)VAL_TO_OBJ(items_cur))->fields[0]))->fields[2];
                        bool policy_fail = false;
                        char **decl_ax = NULL; size_t n_dax = 0, cap_dax = 0;
                        Val ax = ((ConObj *)VAL_TO_OBJ(cur_cval))->fields[7];
                        while (val_is_con(ax) && VAL_TO_OBJ(ax)->tag == S_CONS) {
                            ConObj *ac = (ConObj *)VAL_TO_OBJ(ax);
                            if (emit_tsv) {
                                char *akey = kc_name_key(ac->fields[0]);
                                axiom_set_add(&decl_ax, &n_dax, &cap_dax, akey);
                                free(akey);
                            }
                            if (!axiom_is_allowed(ac->fields[0], restrict_axioms, allowed_keys, n_allowed, &bad_std_axioms, S_EXT)) policy_fail = true;
                            ax = ac->fields[1];
                        }
                        char *tsv_line = emit_tsv
                            ? format_tsv_line(vname, policy_fail ? "REJECTED" : "ACCEPTED",
                                              policy_fail ? "AXIOM-POLICY" : "OK", decl_ax, n_dax)
                            : NULL;
                        for (size_t i = 0; i < n_dax; i++) free(decl_ax[i]);
                        free(decl_ax);

                        if (stage.count == 0) {
                            stage.idx = cur_idx;
                            stage.chunk_idx = cur_chunk;
                            stage.env_before = env;
                            stage.items_at = items_cur;
                        }
                        int j = stage.count++;
                        stage.entries[j].env_before = env;
                        stage.entries[j].decl = decl;
                        stage.entries[j].cval = cur_cval;
                        stage.entries[j].tsv_line = tsv_line;
                        stage.entries[j].policy_fail = policy_fail;
                        env = rei.v1;
                        vname = g_val_nil; inames = g_val_nil; cur_cval = g_val_nil;

                        if (heavy || stage.count >= BATCH_SIZE) {
                            bool rb = false;
                            FLUSH_STAGE(rb);
                            if (rb) continue;
                        }
                        if (g_vbytes > g_gc_threshold * 2) {
                            bool rb = false;
                            FLUSH_STAGE(rb);
                            if (rb) continue;
                            while (N_ACTIVE() > 0) {
                                REAP_STEP(true, rb);
                                if (rb) break;
                            }
                            if (rb) continue;
                            Val r3[3] = { items, st, unread_chunks };
                            gc_collect_promote(&env, r3, 3);
                            items = r3[0]; st = r3[1]; unread_chunks = r3[2];
                            if (n_chunks > 0) { n_chunks = 1; cur_chunk = 0; chunks[0] = items; }
                        }
                        if (progress && (n_total % 5000 == 0)) {
                            fprintf(stderr, "[kc-c] %" PRIu64 " decls queued (%" PRIu64 " acc, %d active, %.1fs)\n",
                                    n_total, n_acc, N_ACTIVE(), now_sec() - t_check_start);
                            fflush(stderr);
                        }
                        continue;
                    }
                    cur_cval = g_val_nil;
                }
            }
        }

        /* Non-speculatable item or fallback: flush stage and drain all in-flight workers
         * so verdicts remain strictly ordered and env is 100% verified. */
        if (stage.count > 0 || N_ACTIVE() > 0) {
            bool rb = false;
            FLUSH_STAGE(rb);
            if (rb) continue;
            while (N_ACTIVE() > 0) {
                REAP_STEP(true, rb);
                if (rb) break;
            }
            if (rb) continue;
            item = ((ConObj *)VAL_TO_OBJ(items_cur))->fields[0];
        }
        skip_par_once = false;

        if (!val_is_con(item)) {
            n_unk++;
            if (emit_tsv) tsv_emit(&tsv_buf, xstrdup("VERDICT\t?\tUNKNOWN\tINTERNAL\t\n"), read_done);
            continue;
        }
        ConObj *it = (ConObj *)VAL_TO_OBJ(item);
        if (it->hdr.tag == S_PENDING) {
            Val pnames = it->fields[0];
            bool is_unsafe = (it->hdr.len >= 2 && val_is_con(it->fields[1]) &&
                              VAL_TO_OBJ(it->fields[1])->tag == S_TRUE);
            failset_mark_list(&failed, pnames, is_unsafe ? 2 : 1);
            n_unk++;
            if (emit_tsv) {
                char *k = (val_is_con(pnames) && VAL_TO_OBJ(pnames)->tag == S_CONS)
                    ? kc_name_key(((ConObj *)VAL_TO_OBJ(pnames))->fields[0])
                    : xstrdup("?");
                size_t kl = strlen(k);
                char *line = (char *)xmalloc(kl + 64);
                snprintf(line, kl + 64, "VERDICT\t%s\tUNKNOWN\tUNSUPPORTED\t\n", k);
                free(k);
                tsv_emit(&tsv_buf, line, read_done);
            }
        } else if (it->hdr.tag == S_CHECK) {
            vname = it->fields[0];
            inames = it->fields[1];
            Val decl = it->fields[2];
            const char *st_str = "UNKNOWN", *cat_str = "INTERNAL";
            char **decl_ax = NULL; size_t n_dax = 0, cap_dax = 0;
            uint8_t dep_fail = 0;
            if (failset_any_in_list(&failed, inames)) {
                /* V-5: reusing a name from an earlier failed/pending item. */
                failset_mark_list(&failed, inames, 1);
                n_rej++; st_str = "REJECTED"; cat_str = "KERNEL-RULE";
            } else if ((dep_fail = decl_failed_dep(&failed, decl, S_CONST_EX)) == 2) {
                /* V-6: safe declaration uses an unsafe/partial constant. */
                failset_mark_list(&failed, inames, 1);
                n_rej++; st_str = "REJECTED"; cat_str = "KERNEL-RULE";
            } else if (dep_fail == 1) {
                /* V-4: depends on a declaration that was not accepted. */
                failset_mark_list(&failed, inames, 1);
                n_unk++; st_str = "UNKNOWN"; cat_str = "DEPENDENCY";
            } else {
                Val chk_args[2] = { env, decl };
                Result rc = kc_run("check-declaration", chk_args, 2, fuel);
                if (!rc.is_abort && val_is_con(rc.v1) && VAL_TO_OBJ(rc.v1)->tag == S_OK) {
                    env = ((ConObj *)VAL_TO_OBJ(rc.v1))->fields[0];
                    Val lu_args[2] = { env, vname };
                    Result lu = kc_run("env-lookup", lu_args, 2, fuel);
                    if (lu.is_abort || !val_is_con(lu.v1) || VAL_TO_OBJ(lu.v1)->tag != S_SOME) {
                        /* Fail closed if assumption extraction fails. */
                        failset_mark_list(&failed, inames, 1);
                        n_unk++; st_str = "UNKNOWN"; cat_str = "INTERNAL";
                    } else {
                        Val cval = ((ConObj *)VAL_TO_OBJ(lu.v1))->fields[0];
                        if (!val_is_con(cval) || VAL_TO_OBJ(cval)->tag != S_CONSTANT || VAL_TO_OBJ(cval)->len < 8) {
                            failset_mark_list(&failed, inames, 1);
                            n_unk++; st_str = "UNKNOWN"; cat_str = "INTERNAL";
                        } else {
                            bool policy_fail = false;
                            if (standard_axioms && val_is_con(((ConObj *)VAL_TO_OBJ(cval))->fields[1]) &&
                                VAL_TO_OBJ(((ConObj *)VAL_TO_OBJ(cval))->fields[1])->tag == S_AXIOMK) {
                                if (!kc_std_axiom_valid(env, cval, fuel)) {
                                    char *bkey = kc_name_key(((ConObj *)VAL_TO_OBJ(cval))->fields[0]);
                                    failset_put(&bad_std_axioms, bkey, 1);
                                    free(bkey);
                                    policy_fail = true;
                                }
                            }
                            Val ax = ((ConObj *)VAL_TO_OBJ(cval))->fields[7];
                            while (val_is_con(ax) && VAL_TO_OBJ(ax)->tag == S_CONS) {
                                ConObj *ac = (ConObj *)VAL_TO_OBJ(ax);
                                char *aname = kc_name_to_str(ac->fields[0]);
                                axiom_set_add(&seen_axioms, &n_axioms, &cap_axioms, aname);
                                free(aname);
                                if (emit_tsv) {
                                    char *akey = kc_name_key(ac->fields[0]);
                                    axiom_set_add(&decl_ax, &n_dax, &cap_dax, akey);
                                    free(akey);
                                }
                                if (!axiom_is_allowed(ac->fields[0], restrict_axioms, allowed_keys, n_allowed, &bad_std_axioms, S_EXT)) policy_fail = true;
                                ax = ac->fields[1];
                            }
                            if (policy_fail) {
                                n_rej++; st_str = "REJECTED"; cat_str = "AXIOM-POLICY";
                            } else {
                                n_acc++; st_str = "ACCEPTED"; cat_str = "OK";
                            }
                        }
                    }
                } else if (rc.is_abort && val_is_con(rc.v1)) {
                    failset_mark_list(&failed, inames, 1);
                    uint32_t tag = VAL_TO_OBJ(rc.v1)->tag;
                    if (tag == S_REJECT) { n_rej++; st_str = "REJECTED"; cat_str = "KERNEL-RULE"; }
                    else if (tag == S_MALFORMED) { n_rej++; st_str = "REJECTED"; cat_str = "MALFORMED"; }
                    else if (tag == S_UNSUP) { n_unk++; st_str = "UNKNOWN"; cat_str = "UNSUPPORTED"; }
                    else if (tag == S_OOF) { n_unk++; st_str = "UNKNOWN"; cat_str = "RESOURCE"; }
                    else { n_unk++; st_str = "UNKNOWN"; cat_str = "INTERNAL"; }
                } else {
                    failset_mark_list(&failed, inames, 1);
                    n_unk++;
                }
            }
            if (emit_tsv) {
                tsv_emit(&tsv_buf, format_tsv_line(vname, st_str, cat_str, decl_ax, n_dax), read_done);
            }
            for (size_t i = 0; i < n_dax; i++) free(decl_ax[i]);
            free(decl_ax);
            vname = g_val_nil; inames = g_val_nil; items_cur = g_val_nil;
        } else {
            n_unk++;
            if (emit_tsv) tsv_emit(&tsv_buf, xstrdup("VERDICT\t?\tUNKNOWN\tINTERNAL\t\n"), read_done);
        }
        if (N_ACTIVE() == 0 && g_vbytes > g_gc_threshold) {
            Val r3[3] = { items, st, unread_chunks };
            gc_collect_promote(&env, r3, 3);
            items = r3[0]; st = r3[1]; unread_chunks = r3[2];
            if (n_chunks > 0) { n_chunks = 1; cur_chunk = 0; chunks[0] = items; }
        }
        if (progress && (n_total % 5000 == 0)) {
            fprintf(stderr, "[kc-c] %" PRIu64 " decls: %" PRIu64 " acc, %" PRIu64 " rej, %" PRIu64 " unk (%.1fs)\n",
                    n_total, n_acc, n_rej, n_unk, now_sec() - t_check_start);
            fflush(stderr);
        }
    }
    #undef N_ACTIVE
    #undef REAP_STEP
    #undef FLUSH_STAGE
    #undef FREE_STAGE
    if (n_wthreads > 0) {
        pthread_mutex_lock(&pool.mu);
        pool.cancel_gen++;
        pool.shutdown = true;
        pthread_cond_broadcast(&pool.work_cv);
        pthread_mutex_unlock(&pool.mu);
        for (int w = 0; w < n_wthreads; w++) pthread_join(wthreads[w], NULL);
        for (uint64_t s = pool.q_head; s < pool.q_tail; s++) {
            ParJob *pj = &active[s % MAX_ACTIVE];
            for (int j = 0; j < pj->count; j++) {
                free(pj->entries[j].tsv_line);
                pj->entries[j].tsv_line = NULL;
            }
        }
        free(wthreads);
        pthread_mutex_destroy(&pool.mu);
        pthread_cond_destroy(&pool.work_cv);
        pthread_cond_destroy(&pool.done_cv);
    }
    g_no_midrun_gc = false;
    g_ext_roots = NULL; g_next_roots = 0;
    free(chk_roots);
    free(active);
    free(chunks);
    free(cbuf);
    if (f) fclose(f);
    failset_free(&failed);
    failset_free(&bad_std_axioms);
    free(adv_weights);
    for (size_t i = 0; i < n_allowed; i++) free(allowed_keys[i]);
    free(allowed_keys);

    if (read_failed) {
        tsv_discard(&tsv_buf);
        for (size_t i = 0; i < n_axioms; i++) free(seen_axioms[i]);
        free(seen_axioms);
        uint32_t tag = val_is_con(read_abort.v1) ? VAL_TO_OBJ(read_abort.v1)->tag : 0;
        if (tag == S_REJECT || tag == S_MALFORMED) {
            if (emit_tsv) { printf("VERDICT\t?\tREJECTED\tMALFORMED\t\nCOUNT\t1\n"); return 1; }
            printf("RESULT REJECTED [malformed] (line %" PRId64 ")\n", read_abort_line);
            return 1;
        }
        if (emit_tsv) { printf("VERDICT\t?\tUNKNOWN\tRESOURCE\t\nCOUNT\t1\n"); return 2; }
        printf("RESULT UNKNOWN [resource/internal] (read-lines)\n");
        return 2;
    }
    tsv_flush(&tsv_buf);

    if (emit_tsv) {
        printf("COUNT\t%" PRIu64 "\n", n_total);
        for (size_t i = 0; i < n_axioms; i++) free(seen_axioms[i]);
        free(seen_axioms);
        return (n_total == 0) ? 2 : ((n_rej > 0) ? 1 : ((n_unk > 0) ? 2 : 0));
    }
    if (n_axioms > 0) {
        qsort(seen_axioms, n_axioms, sizeof(char *), cmp_cstr);
        fputs("AXIOMS: ", stdout);
        for (size_t i = 0; i < n_axioms; i++) {
            if (i > 0) fputs(", ", stdout);
            fputs(seen_axioms[i], stdout);
            free(seen_axioms[i]);
        }
        fputc('\n', stdout);
    } else {
        fputs("AXIOMS: none\n", stdout);
    }
    free(seen_axioms);
    double t_check = now_sec() - t_check_start;
    double t_all = now_sec() - t_start;
    const char *verdict = (n_total == 0) ? "UNKNOWN" : ((n_rej > 0) ? "REJECTED" : ((n_unk > 0) ? "UNKNOWN" : "ACCEPTED"));
    printf("RESULT %s (%" PRIu64 " accepted, %" PRIu64 " rejected, %" PRIu64 " unknown) in %.2fs (read %.2fs, check %.2fs)\n",
           verdict, n_acc, n_rej, n_unk, t_all, t_read, t_check);
    int rc = (n_total == 0) ? 2 : ((n_rej > 0) ? 1 : ((n_unk > 0) ? 2 : 0));
    if (show_name && rc == 0) {
        rc = kc_show_declaration(env, show_name, fuel, hashes, strict_names);
    }
    arena_free(g_lasting); g_lasting = NULL; g_lasting_bytes = 0;
    free_read_lasting();
    free(g_hc_lasting); g_hc_lasting = NULL;
#ifdef KC_NATIVE_GENERATED
    rd_fast_free();
#endif
    shelf_free_all();
    return rc;
}

/* =====================================================================
 * (h) Command line
 *   kc-interp PROGRAM.kc... --call FN [--args TEXT | --args-file PATH]
 *             [--json-file PATH] [--fuel N] [--time]
 *   kc-interp KERNEL_FILES... --check-export FILE.ndjson [--fuel N] [--progress]
 *             [--no-axioms | --allow-axioms A,B | --allow-standard-axioms]
 *             [--show NAME [--hashes] [--strict-names]] [--jobs N]
 * ===================================================================== */
int main(int argc, char **argv) {
    char **files = (char **)xmalloc((size_t)(argc + 1) * sizeof(char *));
    int nfiles = 0;
    const char *call_fn = NULL, *args_text = "", *args_file = NULL, *json_file = NULL, *check_export = NULL;
    const char *show_name = NULL, *advice_path = NULL;
    char **allowed_axioms = NULL; size_t n_allowed = 0, cap_allowed = 0;
    int64_t fuel = DEFAULT_FUEL;
    int jobs = 1;
    bool show_time = false, progress = false, emit_tsv = false, restrict_axioms = false, standard_axioms = false;
    bool hashes = false, strict_names = false;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--call") == 0 && i + 1 < argc) call_fn = argv[++i];
        else if (strcmp(argv[i], "--args") == 0 && i + 1 < argc) args_text = argv[++i];
        else if (strcmp(argv[i], "--args-file") == 0 && i + 1 < argc) args_file = argv[++i];
        else if (strcmp(argv[i], "--json-file") == 0 && i + 1 < argc) json_file = argv[++i];
        else if (strcmp(argv[i], "--check-export") == 0 && i + 1 < argc) check_export = argv[++i];
        else if (strcmp(argv[i], "--certify-export") == 0 && i + 1 < argc) { check_export = argv[++i]; emit_tsv = true; }
        else if (strcmp(argv[i], "--show") == 0 && i + 1 < argc) show_name = argv[++i];
        else if (strcmp(argv[i], "--advice") == 0 && i + 1 < argc) advice_path = argv[++i];
        else if (strcmp(argv[i], "--hashes") == 0) hashes = true;
        else if (strcmp(argv[i], "--strict-names") == 0) strict_names = true;
        else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) fuel = strtoll(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--jobs") == 0 && i + 1 < argc) jobs = atoi(argv[++i]);
        else if (strcmp(argv[i], "--time") == 0) show_time = true;
        else if (strcmp(argv[i], "--progress") == 0) progress = true;
        else if (strcmp(argv[i], "--shelve-theorems") == 0) g_shelve_theorems = true;
        else if (strcmp(argv[i], "--verify-shelf") == 0) { g_shelve_theorems = true; g_verify_shelf = true; }
        else if (strcmp(argv[i], "--plain") == 0) g_plain_mode = true;
        else if (strcmp(argv[i], "--no-axioms") == 0) { restrict_axioms = true; }
        else if (strcmp(argv[i], "--allow-standard-axioms") == 0) {
            restrict_axioms = true;
            standard_axioms = true;
            axiom_set_add(&allowed_axioms, &n_allowed, &cap_allowed, "propext");
            axiom_set_add(&allowed_axioms, &n_allowed, &cap_allowed, "Quot.sound");
            axiom_set_add(&allowed_axioms, &n_allowed, &cap_allowed, "Classical.choice");
        } else if (strcmp(argv[i], "--allow-axioms") == 0 && i + 1 < argc) {
            restrict_axioms = true;
            const char *p = argv[++i];
            while (*p) {
                const char *comma = strchr(p, ',');
                size_t slen = comma ? (size_t)(comma - p) : strlen(p);
                if (slen > 0) {
                    char *tok = (char *)xmalloc(slen + 1);
                    memcpy(tok, p, slen); tok[slen] = '\0';
                    axiom_set_add(&allowed_axioms, &n_allowed, &cap_allowed, tok);
                    free(tok);
                }
                if (!comma) break;
                p = comma + 1;
            }
        }
        else files[nfiles++] = argv[i];
    }
    if (getenv("KC_PLAIN") && strcmp(getenv("KC_PLAIN"), "0") != 0 && getenv("KC_PLAIN")[0] != '\0')
        g_plain_mode = true;
    if (!call_fn && !check_export) {
        fprintf(stderr, "usage: kc-interp PROGRAM.kc... (--call FN ... | --check-export FILE.ndjson [--no-axioms | --allow-axioms A,B | --allow-standard-axioms] [--show NAME [--hashes] [--strict-names]] [--jobs N] | --certify-export FILE.ndjson [--jobs N])\n");
        return 1;
    }

    if (setjmp(g_err_jmp) != 0) {
        printf("(static-error)\n");
        return 0;
    }
#ifdef KC_NATIVE_GENERATED
    {
        struct rlimit rl;
        size_t stack_sz = 8ULL << 20;
        if (getrlimit(RLIMIT_STACK, &rl) == 0) {
            rlim_t want = 64ULL << 20;
            if (rl.rlim_cur < want) {
                rl.rlim_cur = (rl.rlim_max != RLIM_INFINITY && want > rl.rlim_max) ? rl.rlim_max : want;
                (void)setrlimit(RLIMIT_STACK, &rl);
                (void)getrlimit(RLIMIT_STACK, &rl);
            }
            if (rl.rlim_cur == RLIM_INFINITY || rl.rlim_cur > want) stack_sz = (size_t)want;
            else stack_sz = (size_t)rl.rlim_cur;
        }
        init_native_stack_limit(stack_sz);
    }
    (void)files; (void)nfiles;
    kc_native_init();
#else
    kc_load_program(files, nfiles);
#endif

    if (check_export) {
        return run_check_export(check_export, fuel, progress, emit_tsv,
                                restrict_axioms, standard_axioms, allowed_axioms, n_allowed,
                                jobs, show_name, hashes, strict_names, advice_path);
    }

    Val *args = NULL;
    size_t nargs = 0;
    if (args_file) {
        size_t alen = 0;
        uint8_t *ab = read_octets(args_file, &alen);
        args = kc_parse_values(ab, alen, &nargs);
        free(ab);
    } else {
        args = kc_parse_values((const uint8_t *)args_text, strlen(args_text), &nargs);
    }
    if (json_file) {
        size_t jlen = 0;
        uint8_t *jb = read_octets(json_file, &jlen);
        args = (Val *)xrealloc(args, (nargs + 1) * sizeof(Val));
        args[nargs++] = kc_json_lines(jb, jlen);
        free(jb);
    }
    /* Entry check only (C-10) */
    (void)kc_run(call_fn, args, nargs, 0);

    struct timespec t0, t1;
    if (show_time) clock_gettime(CLOCK_MONOTONIC, &t0);
    Result r = kc_run(call_fn, args, nargs, fuel);
    if (show_time) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
        fprintf(stderr, "eval-seconds %.6f\n", dt);
    }
    kc_print_result(r, stdout);
    return 0;
}
