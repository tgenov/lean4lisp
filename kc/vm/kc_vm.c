/* kc/vm/kc_vm.c -- Flat 18-Opcode KC-Bytecode Compiler & Stack VM (OP-5).
 *
 * Architectural spike for A-HOST minimization:
 *   - Compiles all 10 KC core forms + 9 primitives into a single flat
 *     uint32_t bytecode array (g_bc[]) before execution begins.
 *   - Discards the entire S-expression / core AST prior to runtime: vm_exec()
 *     executes pure integer opcodes over explicit flat arrays (g_bc[],
 *     vstack[], fstack[], env_stack[], and flat index arenas) with zero
 *     recursive C calls and zero runtime AST traversal.
 *   - Implements doc/design/calculus.md §§1-4, §10 (C-1..C-14), §11 canonical
 *     printer, and ADR-016 strategies S-1 (hash-consing) & S-2 (define-memo).
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define DEFAULT_FUEL 10000000000LL
#define INFO_LIMIT   2000000U
#define MEMO_LIMIT   2000000U
#define INIT_BUCKETS 4096U

/* =========================================================================
 * 1. Flat 18-Opcode KC-Bytecode ISA
 * ========================================================================= */

typedef enum {
    BC_PUSH_CONST  = 0,  /* [op, const_id]                    */
    BC_LOAD_VAR    = 1,  /* [op, debruijn_idx]                */
    BC_MAKE_CLOS   = 2,  /* [op, arity, code_pc]              */
    BC_LET_BIND    = 3,  /* [op]                              */
    BC_ENV_RESTORE = 4,  /* [op]                              */
    BC_MAKE_CON    = 5,  /* [op, tag_sym, arity]              */
    BC_CALL_GLOBAL = 6,  /* [op, gid, arity]                  */
    BC_CALL_CLOS   = 7,  /* [op, arity]                       */
    BC_ABORT       = 8,  /* [op]                              */
    BC_MATCH_CON   = 9,  /* [op, tag_sym, arity, miss_pc]     */
    BC_MATCH_WILD  = 10, /* [op]                              */
    BC_MATCH_FAIL  = 11, /* [op]                              */
    BC_JMP         = 12, /* [op, target_pc]                   */
    BC_RET         = 13, /* [op]                              */
    BC_PRIM_ARITH  = 14, /* [op, 0:+ | 1:- | 2:*]             */
    BC_PRIM_DIVMOD = 15, /* [op, 0:div | 1:mod]               */
    BC_PRIM_CMP    = 16, /* [op, 0:< | 1:= | 2:int?]          */
    BC_PRIM_EQUAL  = 17  /* [op]                              */
} BcOp;

/* =========================================================================
 * 2. Arbitrary-Precision Signed Integers (base 2^32 little-endian limbs)
 * ========================================================================= */

typedef struct {
    bool     neg;
    uint32_t len;
    uint32_t *limbs;
} BigInt;

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "kc-vm: out of memory\n"); exit(2); }
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (!p) { fprintf(stderr, "kc-vm: out of memory\n"); exit(2); }
    return p;
}

static void *xrealloc(void *old, size_t n) {
    void *p = realloc(old, n ? n : 1);
    if (!p) { fprintf(stderr, "kc-vm: out of memory\n"); exit(2); }
    return p;
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->limbs[a->len - 1] == 0) a->len--;
    if (a->len == 0) a->neg = false;
}

static BigInt bi_zero(void) {
    BigInt r = { false, 0, NULL };
    return r;
}

static BigInt bi_from_i64(int64_t v) {
    if (v == 0) return bi_zero();
    BigInt r;
    r.neg = (v < 0);
    uint64_t mag = (v == INT64_MIN) ? ((uint64_t)INT64_MAX + 1ULL)
                                    : (r.neg ? (uint64_t)(-v) : (uint64_t)v);
    r.limbs = (uint32_t *)xmalloc(2 * sizeof(uint32_t));
    r.limbs[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
    r.limbs[1] = (uint32_t)(mag >> 32);
    r.len = (r.limbs[1] != 0) ? 2 : 1;
    return r;
}

static BigInt bi_clone(const BigInt *a) {
    if (a->len == 0) return bi_zero();
    BigInt r = { a->neg, a->len, (uint32_t *)xmalloc(a->len * sizeof(uint32_t)) };
    memcpy(r.limbs, a->limbs, a->len * sizeof(uint32_t));
    return r;
}

static void bi_free(BigInt *a) {
    free(a->limbs);
    a->limbs = NULL;
    a->len = 0;
    a->neg = false;
}

static int bi_cmp_mag(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (uint32_t i = a->len; i > 0; i--) {
        uint32_t x = a->limbs[i - 1], y = b->limbs[i - 1];
        if (x != y) return (x < y) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    int m = bi_cmp_mag(a, b);
    return a->neg ? -m : m;
}

static bool bi_eq(const BigInt *a, const BigInt *b) {
    return a->neg == b->neg && a->len == b->len &&
           (a->len == 0 || memcmp(a->limbs, b->limbs, a->len * sizeof(uint32_t)) == 0);
}

static uint64_t bi_hash(const BigInt *a) {
    uint64_t h = a->neg ? 0x9e3779b97f4a7c15ULL : 0x517cc1b727220a95ULL;
    for (uint32_t i = 0; i < a->len; i++) {
        h ^= (uint64_t)a->limbs[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

static BigInt bi_add_mag(const BigInt *a, const BigInt *b, bool neg) {
    uint32_t n = (a->len > b->len ? a->len : b->len) + 1;
    BigInt r = { neg, n, (uint32_t *)xcalloc(n, sizeof(uint32_t)) };
    uint64_t carry = 0;
    for (uint32_t i = 0; i < n - 1; i++) {
        uint64_t av = (i < a->len) ? a->limbs[i] : 0;
        uint64_t bv = (i < b->len) ? b->limbs[i] : 0;
        uint64_t s = av + bv + carry;
        r.limbs[i] = (uint32_t)s;
        carry = s >> 32;
    }
    r.limbs[n - 1] = (uint32_t)carry;
    bi_norm(&r);
    return r;
}

/* Requires |a| >= |b| */
static BigInt bi_sub_mag(const BigInt *a, const BigInt *b, bool neg) {
    BigInt r = { neg, a->len, (uint32_t *)xcalloc(a->len, sizeof(uint32_t)) };
    int64_t borrow = 0;
    for (uint32_t i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->limbs[i];
        int64_t bv = (i < b->len) ? (int64_t)b->limbs[i] : 0;
        int64_t d = av - bv - borrow;
        if (d < 0) { d += (1LL << 32); borrow = 1; } else { borrow = 0; }
        r.limbs[i] = (uint32_t)d;
    }
    bi_norm(&r);
    return r;
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (a->len == 0) return bi_clone(b);
    if (b->len == 0) return bi_clone(a);
    if (a->neg == b->neg) return bi_add_mag(a, b, a->neg);
    int c = bi_cmp_mag(a, b);
    if (c == 0) return bi_zero();
    if (c > 0) return bi_sub_mag(a, b, a->neg);
    return bi_sub_mag(b, a, b->neg);
}

static BigInt bi_sub(const BigInt *a, const BigInt *b) {
    BigInt nb = *b;
    nb.neg = (b->len != 0) ? !b->neg : false;
    return bi_add(a, &nb);
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    if (a->len == 0 || b->len == 0) return bi_zero();
    uint32_t n = a->len + b->len;
    BigInt r = { a->neg != b->neg, n, (uint32_t *)xcalloc(n, sizeof(uint32_t)) };
    for (uint32_t i = 0; i < a->len; i++) {
        uint64_t carry = 0, ai = a->limbs[i];
        for (uint32_t j = 0; j < b->len; j++) {
            uint64_t p = ai * (uint64_t)b->limbs[j] + (uint64_t)r.limbs[i + j] + carry;
            r.limbs[i + j] = (uint32_t)p;
            carry = p >> 32;
        }
        r.limbs[i + b->len] = (uint32_t)carry;
    }
    bi_norm(&r);
    return r;
}

static void bi_divmod_mag(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (bi_cmp_mag(a, b) < 0) {
        *q_out = bi_zero();
        *r_out = bi_clone(a);
        r_out->neg = false;
        return;
    }
    if (b->len == 1) {
        uint64_t d = b->limbs[0], rem = 0;
        BigInt q = { false, a->len, (uint32_t *)xcalloc(a->len, sizeof(uint32_t)) };
        for (uint32_t i = a->len; i > 0; i--) {
            uint64_t cur = (rem << 32) | a->limbs[i - 1];
            q.limbs[i - 1] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        bi_norm(&q);
        *q_out = q;
        *r_out = bi_from_i64((int64_t)rem);
        return;
    }
    /* Knuth Algorithm D (base 2^32) */
    uint32_t n = b->len, m = a->len - n;
    uint32_t hi = b->limbs[n - 1], s = 0;
    while ((hi & 0x80000000U) == 0) { hi <<= 1; s++; }
    uint32_t *v = (uint32_t *)xcalloc(n, sizeof(uint32_t));
    uint32_t *u = (uint32_t *)xcalloc(a->len + 1, sizeof(uint32_t));
    if (s > 0) {
        for (uint32_t i = n - 1; i > 0; i--)
            v[i] = (b->limbs[i] << s) | (b->limbs[i - 1] >> (32 - s));
        v[0] = b->limbs[0] << s;
        u[a->len] = a->limbs[a->len - 1] >> (32 - s);
        for (uint32_t i = a->len - 1; i > 0; i--)
            u[i] = (a->limbs[i] << s) | (a->limbs[i - 1] >> (32 - s));
        u[0] = a->limbs[0] << s;
    } else {
        memcpy(v, b->limbs, n * sizeof(uint32_t));
        memcpy(u, a->limbs, a->len * sizeof(uint32_t));
    }
    BigInt q = { false, m + 1, (uint32_t *)xcalloc(m + 1, sizeof(uint32_t)) };
    uint64_t vn1 = v[n - 1], vn2 = v[n - 2];
    for (uint32_t jp1 = m + 1; jp1 > 0; jp1--) {
        uint32_t j = jp1 - 1;
        uint64_t top = ((uint64_t)u[j + n] << 32) | u[j + n - 1];
        uint64_t qhat = top / vn1, rhat = top % vn1;
        while (qhat >= (1ULL << 32) || qhat * vn2 > ((rhat << 32) | u[j + n - 2])) {
            qhat--;
            rhat += vn1;
            if (rhat >= (1ULL << 32)) break;
        }
        int64_t borrow = 0;
        for (uint32_t i = 0; i < n; i++) {
            uint64_t p = qhat * (uint64_t)v[i];
            int64_t sub = (int64_t)u[j + i] - (int64_t)(uint32_t)p - borrow;
            u[j + i] = (uint32_t)sub;
            borrow = (int64_t)(p >> 32) - (sub >> 32);
        }
        int64_t top_sub = (int64_t)u[j + n] - borrow;
        u[j + n] = (uint32_t)top_sub;
        if (top_sub < 0) {
            qhat--;
            uint64_t carry = 0;
            for (uint32_t i = 0; i < n; i++) {
                uint64_t sum = (uint64_t)u[j + i] + (uint64_t)v[i] + carry;
                u[j + i] = (uint32_t)sum;
                carry = sum >> 32;
            }
            u[j + n] = (uint32_t)((uint64_t)u[j + n] + carry);
        }
        q.limbs[j] = (uint32_t)qhat;
    }
    BigInt r = { false, n, (uint32_t *)xcalloc(n, sizeof(uint32_t)) };
    if (s > 0) {
        for (uint32_t i = 0; i < n - 1; i++)
            r.limbs[i] = (u[i] >> s) | (u[i + 1] << (32 - s));
        r.limbs[n - 1] = u[n - 1] >> s;
    } else {
        memcpy(r.limbs, u, n * sizeof(uint32_t));
    }
    free(u);
    free(v);
    bi_norm(&q);
    bi_norm(&r);
    *q_out = q;
    *r_out = r;
}

/* Floor division & remainder (calculus.md §3: div/mod match Python // and %). */
static void bi_floor_divmod(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    BigInt qm, rm;
    bi_divmod_mag(a, b, &qm, &rm);
    bool diff_sign = (a->len != 0) && (a->neg != b->neg);
    if (!diff_sign) {
        qm.neg = false;
        rm.neg = (rm.len != 0) ? b->neg : false;
        *q_out = qm;
        *r_out = rm;
    } else if (rm.len == 0) {
        qm.neg = (qm.len != 0);
        *q_out = qm;
        *r_out = rm;
    } else {
        BigInt one = bi_from_i64(1);
        BigInt q1 = bi_add_mag(&qm, &one, true);
        bi_free(&one);
        bi_free(&qm);
        BigInt bm = *b;
        bm.neg = false;
        BigInt r1 = bi_sub_mag(&bm, &rm, b->neg);
        bi_free(&rm);
        *q_out = q1;
        *r_out = r1;
    }
}

static bool bi_parse_dec(const char *s, size_t n, BigInt *out) {
    if (n == 0) return false;
    size_t i = 0;
    bool neg = false;
    if (s[0] == '-') { neg = true; i = 1; }
    if (i >= n) return false;
    uint32_t cap = (uint32_t)(n / 9 + 2);
    uint32_t *limbs = (uint32_t *)xcalloc(cap, sizeof(uint32_t));
    uint32_t len = 0;
    for (; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') { free(limbs); return false; }
        uint64_t carry = (uint64_t)(c - '0');
        for (uint32_t j = 0; j < len; j++) {
            uint64_t v = (uint64_t)limbs[j] * 10ULL + carry;
            limbs[j] = (uint32_t)v;
            carry = v >> 32;
        }
        if (carry != 0) limbs[len++] = (uint32_t)carry;
    }
    out->neg = neg;
    out->len = len;
    out->limbs = limbs;
    bi_norm(out);
    return true;
}

static char *bi_to_dec(const BigInt *a) {
    if (a->len == 0) {
        char *z = (char *)xmalloc(2);
        z[0] = '0'; z[1] = '\0';
        return z;
    }
    uint32_t *tmp = (uint32_t *)xmalloc(a->len * sizeof(uint32_t));
    memcpy(tmp, a->limbs, a->len * sizeof(uint32_t));
    uint32_t tlen = a->len;
    uint32_t cap = tlen * 2 + 2, nchunks = 0;
    uint32_t *chunks = (uint32_t *)xmalloc(cap * sizeof(uint32_t));
    while (tlen > 0) {
        uint64_t rem = 0;
        for (uint32_t i = tlen; i > 0; i--) {
            uint64_t cur = (rem << 32) | tmp[i - 1];
            tmp[i - 1] = (uint32_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        while (tlen > 0 && tmp[tlen - 1] == 0) tlen--;
        if (nchunks == cap) { cap *= 2; chunks = (uint32_t *)xrealloc(chunks, cap * sizeof(uint32_t)); }
        chunks[nchunks++] = (uint32_t)rem;
    }
    free(tmp);
    char *buf = (char *)xmalloc((size_t)nchunks * 10 + 4);
    size_t pos = 0;
    if (a->neg) buf[pos++] = '-';
    pos += (size_t)snprintf(buf + pos, 16, "%u", chunks[nchunks - 1]);
    for (uint32_t i = nchunks - 1; i > 0; i--) {
        pos += (size_t)snprintf(buf + pos, 16, "%09u", chunks[i - 1]);
    }
    free(chunks);
    return buf;
}

/* =========================================================================
 * 3. Symbol Table & Flat Index Value Store (S-1 Hash-Consing + S-2 Memo)
 * ========================================================================= */

static char   **g_syms = NULL;
static uint32_t g_nsyms = 0, g_cap_syms = 0;

static uint32_t intern_sym(const char *s, size_t len) {
    for (uint32_t i = 0; i < g_nsyms; i++) {
        if (strlen(g_syms[i]) == len && memcmp(g_syms[i], s, len) == 0) return i;
    }
    if (g_nsyms == g_cap_syms) {
        g_cap_syms = g_cap_syms ? g_cap_syms * 2 : 256;
        g_syms = (char **)xrealloc(g_syms, g_cap_syms * sizeof(char *));
    }
    char *copy = (char *)xmalloc(len + 1);
    memcpy(copy, s, len);
    copy[len] = '\0';
    g_syms[g_nsyms] = copy;
    return g_nsyms++;
}

static uint32_t intern_cstr(const char *s) { return intern_sym(s, strlen(s)); }

static uint32_t SYM_FALSE, SYM_TRUE, SYM_NIL, SYM_CONS;
static uint32_t SYM_TYPE_ERR, SYM_MATCH_FAIL, SYM_OUT_OF_FUEL;
static uint32_t SYM_JNULL, SYM_JTRUE, SYM_JFALSE, SYM_JBAD;
static uint32_t SYM_JINT, SYM_JSTR, SYM_JARR, SYM_JOBJ, SYM_JFIELD;

/* Tagged 64-bit Val handle:
 *   bits 0..1 = tag: 0 = small int (signed 62-bit), 1 = BigInt idx, 2 = Con idx, 3 = Clos idx */
typedef uint64_t Val;

#define VTAG(v)        ((uint32_t)((v) & 3ULL))
#define VTAG_SINT      0U
#define VTAG_BINT      1U
#define VTAG_CON       2U
#define VTAG_CLOS      3U
#define VIDX(v)        ((uint32_t)((v) >> 2))
#define MK_V(tag, idx) ((((uint64_t)(idx)) << 2) | (uint64_t)(tag))

#define SINT_MIN (-(1LL << 60))
#define SINT_MAX ((1LL << 60) - 1)

static inline Val mk_sint(int64_t x) {
    return ((uint64_t)x << 2) | VTAG_SINT;
}
static inline int64_t sint_val(Val v) {
    return ((int64_t)v) >> 2;
}
static inline bool val_is_int(Val v) {
    uint32_t t = VTAG(v);
    return t == VTAG_SINT || t == VTAG_BINT;
}

static BigInt  *g_bigints = NULL;
static uint32_t g_nbigints = 0, g_cap_bigints = 0;

static Val mk_bigint(BigInt bi) {
    bi_norm(&bi);
    if (bi.len == 0) { bi_free(&bi); return mk_sint(0); }
    if (bi.len <= 2) {
        uint64_t mag = (uint64_t)bi.limbs[0] | ((bi.len == 2 ? (uint64_t)bi.limbs[1] : 0ULL) << 32);
        if (!bi.neg && mag <= (uint64_t)SINT_MAX) {
            bi_free(&bi);
            return mk_sint((int64_t)mag);
        }
        if (bi.neg && mag <= (uint64_t)(-SINT_MIN)) {
            bi_free(&bi);
            return mk_sint(-(int64_t)mag);
        }
    }
    if (g_nbigints == g_cap_bigints) {
        g_cap_bigints = g_cap_bigints ? g_cap_bigints * 2 : 1024;
        g_bigints = (BigInt *)xrealloc(g_bigints, g_cap_bigints * sizeof(BigInt));
    }
    g_bigints[g_nbigints] = bi;
    return MK_V(VTAG_BINT, g_nbigints++);
}

static BigInt val_as_bi_view(Val v, uint32_t scratch[2]) {
    if (VTAG(v) == VTAG_BINT) return g_bigints[VIDX(v)];
    int64_t x = sint_val(v);
    if (x == 0) return bi_zero();
    BigInt r;
    r.neg = (x < 0);
    uint64_t mag = r.neg ? (uint64_t)(-x) : (uint64_t)x;
    scratch[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
    scratch[1] = (uint32_t)(mag >> 32);
    r.limbs = scratch;
    r.len = scratch[1] ? 2 : 1;
    return r;
}

typedef struct {
    uint32_t tag;
    uint32_t arity;
    uint32_t field_off;
    bool     has_closure;
    uint64_t hash;
} ConNode;

typedef struct {
    uint32_t arity;
    uint32_t code_pc;
    uint32_t env;
} ClosNode;

typedef struct {
    Val      val;
    uint32_t next;
} EnvCell;

#define ENV_NIL UINT32_MAX

static ConNode  *g_cons = NULL;
static uint32_t  g_ncons = 0, g_cap_cons = 0;
static Val      *g_con_fields = NULL;
static uint32_t  g_nfields = 0, g_cap_fields = 0;

static ClosNode *g_clos = NULL;
static uint32_t  g_nclos = 0, g_cap_clos = 0;

static EnvCell  *g_envs = NULL;
static uint32_t  g_nenvs = 0, g_cap_envs = 0;

static uint32_t *g_hc_tab = NULL; /* UINT32_MAX = empty, else Con idx */
static uint32_t  g_hc_cap = INIT_BUCKETS;
static uint32_t  g_hc_count = 0;

static Val VAL_FALSE, VAL_TRUE, VAL_NIL;
static Val VAL_TYPE_ERR, VAL_MATCH_FAIL, VAL_OUT_OF_FUEL;

static inline uint64_t mix64(uint64_t h, uint64_t x) {
    h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    h ^= h >> 30;
    h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27;
    return h ? h : 1ULL;
}

static inline bool val_has_closure(Val v) {
    uint32_t t = VTAG(v);
    if (t == VTAG_CLOS) return true;
    if (t == VTAG_CON) return g_cons[VIDX(v)].has_closure;
    return false;
}

static inline uint64_t val_hash(Val v) {
    uint32_t t = VTAG(v);
    if (t == VTAG_CON) return g_cons[VIDX(v)].hash;
    if (t == VTAG_CLOS) return 7ULL;
    uint32_t sc[2];
    BigInt b = val_as_bi_view(v, sc);
    return bi_hash(&b);
}

static inline bool int_vals_eq(Val a, Val b) {
    if (a == b) return true;
    uint32_t sa[2], sb[2];
    BigInt ba = val_as_bi_view(a, sa), bb = val_as_bi_view(b, sb);
    return bi_eq(&ba, &bb);
}

/* S-1 Hash-Consing Constructor Allocation (C-13) */
static Val mk_con(uint32_t tag, uint32_t arity, const Val *fields) {
    bool hc = false;
    uint64_t h = mix64(0x243f6a8885a308d3ULL, (uint64_t)tag);
    h = mix64(h, (uint64_t)arity);
    for (uint32_t i = 0; i < arity; i++) {
        if (val_has_closure(fields[i])) hc = true;
        h = mix64(h, val_hash(fields[i]));
    }
    if (!hc) {
        if (g_hc_count >= INFO_LIMIT) {
            memset(g_hc_tab, 0xFF, g_hc_cap * sizeof(uint32_t));
            g_hc_count = 0;
        } else if ((uint64_t)(g_hc_count + 1) * 10ULL >= (uint64_t)g_hc_cap * 7ULL) {
            uint32_t new_cap = g_hc_cap * 2;
            uint32_t *nt = (uint32_t *)xmalloc(new_cap * sizeof(uint32_t));
            memset(nt, 0xFF, new_cap * sizeof(uint32_t));
            uint32_t nmask = new_cap - 1;
            for (uint32_t i = 0; i < g_hc_cap; i++) {
                uint32_t cid = g_hc_tab[i];
                if (cid != UINT32_MAX) {
                    uint32_t sl = (uint32_t)g_cons[cid].hash & nmask;
                    while (nt[sl] != UINT32_MAX) sl = (sl + 1) & nmask;
                    nt[sl] = cid;
                }
            }
            free(g_hc_tab);
            g_hc_tab = nt;
            g_hc_cap = new_cap;
        }
        uint32_t mask = g_hc_cap - 1;
        uint32_t slot = (uint32_t)h & mask;
        while (g_hc_tab[slot] != UINT32_MAX) {
            uint32_t cid = g_hc_tab[slot];
            const ConNode *cn = &g_cons[cid];
            if (cn->hash == h && cn->tag == tag && cn->arity == arity) {
                const Val *cf = &g_con_fields[cn->field_off];
                bool same = true;
                for (uint32_t i = 0; i < arity; i++) {
                    if (cf[i] != fields[i]) {
                        if (!(val_is_int(cf[i]) && val_is_int(fields[i]) && int_vals_eq(cf[i], fields[i]))) {
                            same = false;
                            break;
                        }
                    }
                }
                if (same) return MK_V(VTAG_CON, cid);
            }
            slot = (slot + 1) & mask;
        }
        uint32_t off = g_nfields;
        if (g_nfields + arity > g_cap_fields) {
            while (g_nfields + arity > g_cap_fields)
                g_cap_fields = g_cap_fields ? g_cap_fields * 2 : 4096;
            g_con_fields = (Val *)xrealloc(g_con_fields, g_cap_fields * sizeof(Val));
        }
        if (arity > 0) memcpy(&g_con_fields[off], fields, arity * sizeof(Val));
        g_nfields += arity;
        if (g_ncons == g_cap_cons) {
            g_cap_cons = g_cap_cons ? g_cap_cons * 2 : 4096;
            g_cons = (ConNode *)xrealloc(g_cons, g_cap_cons * sizeof(ConNode));
        }
        uint32_t cid = g_ncons++;
        g_cons[cid] = (ConNode){ tag, arity, off, false, h };
        g_hc_tab[slot] = cid;
        g_hc_count++;
        return MK_V(VTAG_CON, cid);
    } else {
        uint32_t off = g_nfields;
        if (g_nfields + arity > g_cap_fields) {
            while (g_nfields + arity > g_cap_fields)
                g_cap_fields = g_cap_fields ? g_cap_fields * 2 : 4096;
            g_con_fields = (Val *)xrealloc(g_con_fields, g_cap_fields * sizeof(Val));
        }
        if (arity > 0) memcpy(&g_con_fields[off], fields, arity * sizeof(Val));
        g_nfields += arity;
        if (g_ncons == g_cap_cons) {
            g_cap_cons = g_cap_cons ? g_cap_cons * 2 : 4096;
            g_cons = (ConNode *)xrealloc(g_cons, g_cap_cons * sizeof(ConNode));
        }
        uint32_t cid = g_ncons++;
        g_cons[cid] = (ConNode){ tag, arity, off, true, 7ULL };
        return MK_V(VTAG_CON, cid);
    }
}

static inline Val mk_bool(bool b) { return b ? VAL_TRUE : VAL_FALSE; }

static Val mk_list(const Val *items, size_t n) {
    Val acc = VAL_NIL;
    for (size_t i = n; i > 0; i--) {
        Val f[2] = { items[i - 1], acc };
        acc = mk_con(SYM_CONS, 2, f);
    }
    return acc;
}

static Val mk_clos(uint32_t arity, uint32_t code_pc, uint32_t env) {
    if (g_nclos == g_cap_clos) {
        g_cap_clos = g_cap_clos ? g_cap_clos * 2 : 1024;
        g_clos = (ClosNode *)xrealloc(g_clos, g_cap_clos * sizeof(ClosNode));
    }
    uint32_t id = g_nclos++;
    g_clos[id] = (ClosNode){ arity, code_pc, env };
    return MK_V(VTAG_CLOS, id);
}

static inline uint32_t env_push(Val v, uint32_t next) {
    if (g_nenvs == g_cap_envs) {
        g_cap_envs = g_cap_envs ? g_cap_envs * 2 : 4096;
        g_envs = (EnvCell *)xrealloc(g_envs, g_cap_envs * sizeof(EnvCell));
    }
    uint32_t id = g_nenvs++;
    g_envs[id] = (EnvCell){ v, next };
    return id;
}

static inline uint32_t env_bind(const Val *args, uint32_t arity, uint32_t base) {
    uint32_t e = base;
    for (uint32_t i = arity; i > 0; i--) {
        e = env_push(args[i - 1], e);
    }
    return e;
}

static inline Val env_lookup(uint32_t env, uint32_t idx) {
    while (idx > 0) { env = g_envs[env].next; idx--; }
    return g_envs[env].val;
}

/* Explicit-worklist structural equality on closure-free values (C-8, C-12). */
static bool kc_val_equal(Val a, Val b) {
    if (a == b) return true;
    size_t cap = 64, sp = 0;
    Val *wl = (Val *)xmalloc(cap * 2 * sizeof(Val));
    wl[0] = a; wl[1] = b; sp = 1;
    bool ok = true;
    while (sp > 0) {
        sp--;
        Val x = wl[sp * 2], y = wl[sp * 2 + 1];
        if (x == y) continue;
        if (val_is_int(x)) {
            if (!(val_is_int(y) && int_vals_eq(x, y))) { ok = false; break; }
            continue;
        }
        if (VTAG(x) != VTAG_CON || VTAG(y) != VTAG_CON) { ok = false; break; }
        const ConNode *cx = &g_cons[VIDX(x)], *cy = &g_cons[VIDX(y)];
        if (cx->tag != cy->tag || cx->arity != cy->arity || cx->hash != cy->hash) {
            ok = false; break;
        }
        if (sp + cx->arity > cap) {
            while (sp + cx->arity > cap) cap *= 2;
            wl = (Val *)xrealloc(wl, cap * 2 * sizeof(Val));
        }
        const Val *fx = &g_con_fields[cx->field_off];
        const Val *fy = &g_con_fields[cy->field_off];
        for (uint32_t i = 0; i < cx->arity; i++) {
            wl[sp * 2] = fx[i];
            wl[sp * 2 + 1] = fy[i];
            sp++;
        }
    }
    free(wl);
    return ok;
}

/* S-2 Memo Table */
typedef struct {
    uint32_t gid;
    uint32_t arity;
    uint32_t arg_off;
    uint64_t hash;
    Val      result;
} MemoEntry;

static MemoEntry *g_memo_entries = NULL;
static uint32_t   g_nmemo = 0, g_cap_memo = 0;
static Val       *g_memo_args = NULL;
static uint32_t   g_nmemo_args = 0, g_cap_memo_args = 0;
static uint32_t  *g_memo_tab = NULL;
static uint32_t   g_memo_cap = INIT_BUCKETS;

static void memo_clear(void) {
    memset(g_memo_tab, 0xFF, g_memo_cap * sizeof(uint32_t));
    g_nmemo = 0;
    g_nmemo_args = 0;
}

static bool memo_lookup(uint32_t gid, const Val *args, uint32_t arity,
                        uint64_t *hash_out, bool *can_memo_out, Val *hit_out) {
    for (uint32_t i = 0; i < arity; i++) {
        if (val_has_closure(args[i])) {
            *can_memo_out = false;
            return false;
        }
    }
    *can_memo_out = true;
    uint64_t h = mix64(0x6a09e667f3bcc908ULL, (uint64_t)gid);
    for (uint32_t i = 0; i < arity; i++) h = mix64(h, val_hash(args[i]));
    *hash_out = h;
    uint32_t mask = g_memo_cap - 1;
    uint32_t slot = (uint32_t)h & mask;
    while (g_memo_tab[slot] != UINT32_MAX) {
        const MemoEntry *me = &g_memo_entries[g_memo_tab[slot]];
        if (me->hash == h && me->gid == gid && me->arity == arity) {
            const Val *ma = &g_memo_args[me->arg_off];
            bool eq = true;
            for (uint32_t i = 0; i < arity; i++) {
                if (!kc_val_equal(ma[i], args[i])) { eq = false; break; }
            }
            if (eq) { *hit_out = me->result; return true; }
        }
        slot = (slot + 1) & mask;
    }
    return false;
}

static void memo_store(uint32_t gid, const Val *args, uint32_t arity, uint64_t h, Val res) {
    if (g_nmemo >= MEMO_LIMIT) {
        memo_clear();
    } else if ((uint64_t)(g_nmemo + 1) * 10ULL >= (uint64_t)g_memo_cap * 7ULL) {
        uint32_t new_cap = g_memo_cap * 2;
        uint32_t *nt = (uint32_t *)xmalloc(new_cap * sizeof(uint32_t));
        memset(nt, 0xFF, new_cap * sizeof(uint32_t));
        uint32_t nmask = new_cap - 1;
        for (uint32_t i = 0; i < g_nmemo; i++) {
            uint32_t sl = (uint32_t)g_memo_entries[i].hash & nmask;
            while (nt[sl] != UINT32_MAX) sl = (sl + 1) & nmask;
            nt[sl] = i;
        }
        free(g_memo_tab);
        g_memo_tab = nt;
        g_memo_cap = new_cap;
    }
    uint32_t mask = g_memo_cap - 1;
    uint32_t slot = (uint32_t)h & mask;
    while (g_memo_tab[slot] != UINT32_MAX) slot = (slot + 1) & mask;
    uint32_t off = g_nmemo_args;
    if (g_nmemo_args + arity > g_cap_memo_args) {
        while (g_nmemo_args + arity > g_cap_memo_args)
            g_cap_memo_args = g_cap_memo_args ? g_cap_memo_args * 2 : 4096;
        g_memo_args = (Val *)xrealloc(g_memo_args, g_cap_memo_args * sizeof(Val));
    }
    if (arity > 0) memcpy(&g_memo_args[off], args, arity * sizeof(Val));
    g_nmemo_args += arity;
    if (g_nmemo == g_cap_memo) {
        g_cap_memo = g_cap_memo ? g_cap_memo * 2 : 4096;
        g_memo_entries = (MemoEntry *)xrealloc(g_memo_entries, g_cap_memo * sizeof(MemoEntry));
    }
    uint32_t mid = g_nmemo++;
    g_memo_entries[mid] = (MemoEntry){ gid, arity, off, h, res };
    g_memo_tab[slot] = mid;
}

/* =========================================================================
 * 4. Flat Bytecode Buffer & VM Execution Loop (Zero AST at Runtime!)
 * ========================================================================= */

typedef struct {
    uint32_t name_sym;
    uint32_t arity;
    uint32_t entry_pc;
    bool     memo;
} GlobalFn;

static uint32_t *g_bc = NULL;
static uint32_t  g_nbc = 0, g_cap_bc = 0;

static Val      *g_consts = NULL;
static uint32_t  g_nconsts = 0, g_cap_consts = 0;

static GlobalFn *g_globals = NULL;
static uint32_t  g_nglobals = 0, g_cap_globals = 0;

typedef struct {
    uint32_t ret_pc;
    uint32_t saved_env;
    uint32_t saved_env_sp;
    bool     has_memo;
    uint32_t memo_gid;
    uint32_t memo_arity;
    uint32_t memo_arg_off;
    uint64_t memo_hash;
} CallFrame;

typedef struct {
    bool is_abort;
    Val  v1; /* value, or abort tag     */
    Val  v2; /* unused, or abort payload */
} VmResult;

/* Pure 18-opcode stack VM loop. No AST structures exist or are referenced here. */
static VmResult vm_exec(uint32_t entry_gid, const Val *entry_args, uint32_t entry_arity, int64_t fuel) {
    memo_clear();
    if (fuel <= 0) return (VmResult){ true, VAL_OUT_OF_FUEL, mk_sint(0) };
    fuel--;

    const GlobalFn *eg = &g_globals[entry_gid];
    size_t vcap = 1024, vsp = 0;
    Val *vstack = (Val *)xmalloc(vcap * sizeof(Val));

    size_t ecap = 1024, esp = 0;
    uint32_t *env_stack = (uint32_t *)xmalloc(ecap * sizeof(uint32_t));

    size_t fcap = 512, fsp = 0;
    CallFrame *fstack = (CallFrame *)xmalloc(fcap * sizeof(CallFrame));

    size_t mcap = 1024, msp = 0;
    Val *mstack = (Val *)xmalloc(mcap * sizeof(Val));

    uint64_t entry_mhash = 0;
    bool entry_can_memo = false;
    Val entry_hit = 0;
    if (eg->memo && memo_lookup(entry_gid, entry_args, entry_arity, &entry_mhash, &entry_can_memo, &entry_hit)) {
        free(vstack); free(env_stack); free(fstack); free(mstack);
        return (VmResult){ false, entry_hit, 0 };
    }
    if (eg->memo && entry_can_memo) {
        if (entry_arity > 0) memcpy(mstack, entry_args, entry_arity * sizeof(Val));
        msp = entry_arity;
        fstack[fsp++] = (CallFrame){ UINT32_MAX, ENV_NIL, 0, true, entry_gid, entry_arity, 0, entry_mhash };
    } else {
        fstack[fsp++] = (CallFrame){ UINT32_MAX, ENV_NIL, 0, false, 0, 0, 0, 0 };
    }

    uint32_t env = env_bind(entry_args, entry_arity, ENV_NIL);
    uint32_t pc = eg->entry_pc;
    VmResult out = { false, 0, 0 };

#define VPUSH(x) do { \
    if (vsp == vcap) { vcap *= 2; vstack = (Val *)xrealloc(vstack, vcap * sizeof(Val)); } \
    vstack[vsp++] = (x); \
} while (0)

#define EPUSH(e) do { \
    if (esp == ecap) { ecap *= 2; env_stack = (uint32_t *)xrealloc(env_stack, ecap * sizeof(uint32_t)); } \
    env_stack[esp++] = (e); \
} while (0)

#define ABORT_WITH(t, p) do { out.is_abort = true; out.v1 = (t); out.v2 = (p); goto done; } while (0)

    for (;;) {
        uint32_t op = g_bc[pc++];
        switch ((BcOp)op) {
        case BC_PUSH_CONST: {
            uint32_t cid = g_bc[pc++];
            VPUSH(g_consts[cid]);
            break;
        }
        case BC_LOAD_VAR: {
            uint32_t idx = g_bc[pc++];
            VPUSH(env_lookup(env, idx));
            break;
        }
        case BC_MAKE_CLOS: {
            uint32_t arity = g_bc[pc++];
            uint32_t code_pc = g_bc[pc++];
            VPUSH(mk_clos(arity, code_pc, env));
            break;
        }
        case BC_LET_BIND: {
            Val v = vstack[--vsp];
            EPUSH(env);
            env = env_push(v, env);
            break;
        }
        case BC_ENV_RESTORE: {
            env = env_stack[--esp];
            break;
        }
        case BC_MAKE_CON: {
            uint32_t tag = g_bc[pc++];
            uint32_t arity = g_bc[pc++];
            Val c = mk_con(tag, arity, &vstack[vsp - arity]);
            vsp -= arity;
            VPUSH(c);
            break;
        }
        case BC_CALL_GLOBAL: {
            uint32_t gid = g_bc[pc++];
            uint32_t arity = g_bc[pc++];
            if (fuel <= 0) ABORT_WITH(VAL_OUT_OF_FUEL, mk_sint(0));
            fuel--;
            const GlobalFn *gf = &g_globals[gid];
            const Val *args = &vstack[vsp - arity];
            uint64_t mh = 0;
            bool can_memo = false;
            Val hit = 0;
            if (gf->memo && memo_lookup(gid, args, arity, &mh, &can_memo, &hit)) {
                vsp -= arity;
                VPUSH(hit);
                break;
            }
            /* Tail-call optimization when next op is BC_RET and neither caller nor callee needs S-2 store */
            if (g_bc[pc] == BC_RET && !(gf->memo && can_memo) && !fstack[fsp - 1].has_memo) {
                uint32_t new_env = env_bind(args, arity, ENV_NIL);
                vsp -= arity;
                esp = fstack[fsp - 1].saved_env_sp;
                env = new_env;
                pc = gf->entry_pc;
                break;
            }
            if (fsp == fcap) { fcap *= 2; fstack = (CallFrame *)xrealloc(fstack, fcap * sizeof(CallFrame)); }
            if (gf->memo && can_memo) {
                if (msp + arity > mcap) {
                    while (msp + arity > mcap) mcap *= 2;
                    mstack = (Val *)xrealloc(mstack, mcap * sizeof(Val));
                }
                uint32_t moff = (uint32_t)msp;
                if (arity > 0) memcpy(&mstack[moff], args, arity * sizeof(Val));
                msp += arity;
                fstack[fsp++] = (CallFrame){ pc, env, (uint32_t)esp, true, gid, arity, moff, mh };
            } else {
                fstack[fsp++] = (CallFrame){ pc, env, (uint32_t)esp, false, 0, 0, 0, 0 };
            }
            uint32_t new_env = env_bind(args, arity, ENV_NIL);
            vsp -= arity;
            env = new_env;
            pc = gf->entry_pc;
            break;
        }
        case BC_CALL_CLOS: {
            uint32_t arity = g_bc[pc++];
            Val fn = vstack[vsp - arity - 1];
            if (VTAG(fn) != VTAG_CLOS || g_clos[VIDX(fn)].arity != arity) {
                ABORT_WITH(VAL_TYPE_ERR, fn);
            }
            if (fuel <= 0) ABORT_WITH(VAL_OUT_OF_FUEL, mk_sint(0));
            fuel--;
            ClosNode cn = g_clos[VIDX(fn)];
            const Val *args = &vstack[vsp - arity];
            uint32_t new_env = env_bind(args, arity, cn.env);
            vsp -= (arity + 1);
            if (g_bc[pc] == BC_RET && !fstack[fsp - 1].has_memo) {
                esp = fstack[fsp - 1].saved_env_sp;
                env = new_env;
                pc = cn.code_pc;
                break;
            }
            if (fsp == fcap) { fcap *= 2; fstack = (CallFrame *)xrealloc(fstack, fcap * sizeof(CallFrame)); }
            fstack[fsp++] = (CallFrame){ pc, env, (uint32_t)esp, false, 0, 0, 0, 0 };
            env = new_env;
            pc = cn.code_pc;
            break;
        }
        case BC_ABORT: {
            Val payload = vstack[--vsp];
            Val tag = vstack[--vsp];
            ABORT_WITH(tag, payload);
        }
        case BC_MATCH_CON: {
            uint32_t tag = g_bc[pc++];
            uint32_t arity = g_bc[pc++];
            uint32_t miss_pc = g_bc[pc++];
            Val scr = vstack[vsp - 1];
            if (VTAG(scr) == VTAG_CON) {
                const ConNode *cn = &g_cons[VIDX(scr)];
                if (cn->tag == tag && cn->arity == arity) {
                    vsp--;
                    EPUSH(env);
                    /* Copy fields before env_bind in case g_envs reallocs (g_con_fields is separate) */
                    env = env_bind(&g_con_fields[cn->field_off], arity, env);
                    break;
                }
            }
            pc = miss_pc;
            break;
        }
        case BC_MATCH_WILD: {
            vsp--;
            EPUSH(env);
            break;
        }
        case BC_MATCH_FAIL: {
            Val scr = vstack[--vsp];
            ABORT_WITH(VAL_MATCH_FAIL, scr);
        }
        case BC_JMP: {
            pc = g_bc[pc];
            break;
        }
        case BC_RET: {
            Val res = vstack[--vsp];
            CallFrame fr = fstack[--fsp];
            if (fr.has_memo) {
                memo_store(fr.memo_gid, &mstack[fr.memo_arg_off], fr.memo_arity, fr.memo_hash, res);
                msp = fr.memo_arg_off;
            }
            if (fsp == 0) {
                out.is_abort = false;
                out.v1 = res;
                goto done;
            }
            env = fr.saved_env;
            esp = fr.saved_env_sp;
            pc = fr.ret_pc;
            VPUSH(res);
            break;
        }
        case BC_PRIM_ARITH: {
            uint32_t sub = g_bc[pc++];
            Val b = vstack[--vsp], a = vstack[--vsp];
            if (!val_is_int(a) || !val_is_int(b)) {
                Val args[2] = { a, b };
                ABORT_WITH(VAL_TYPE_ERR, mk_list(args, 2));
            }
            if (VTAG(a) == VTAG_SINT && VTAG(b) == VTAG_SINT) {
                int64_t xa = sint_val(a), xb = sint_val(b);
                __int128 r128 = (sub == 0) ? ((__int128)xa + (__int128)xb)
                              : (sub == 1) ? ((__int128)xa - (__int128)xb)
                                           : ((__int128)xa * (__int128)xb);
                if (r128 >= SINT_MIN && r128 <= SINT_MAX) {
                    VPUSH(mk_sint((int64_t)r128));
                    break;
                }
            }
            uint32_t sa[2], sb[2];
            BigInt ba = val_as_bi_view(a, sa), bb = val_as_bi_view(b, sb);
            BigInt br = (sub == 0) ? bi_add(&ba, &bb)
                      : (sub == 1) ? bi_sub(&ba, &bb)
                                   : bi_mul(&ba, &bb);
            VPUSH(mk_bigint(br));
            break;
        }
        case BC_PRIM_DIVMOD: {
            uint32_t sub = g_bc[pc++];
            Val b = vstack[--vsp], a = vstack[--vsp];
            if (!val_is_int(a) || !val_is_int(b) || b == mk_sint(0)) {
                Val args[2] = { a, b };
                ABORT_WITH(VAL_TYPE_ERR, mk_list(args, 2));
            }
            uint32_t sa[2], sb[2];
            BigInt ba = val_as_bi_view(a, sa), bb = val_as_bi_view(b, sb);
            if (bb.len == 0) {
                Val args[2] = { a, b };
                ABORT_WITH(VAL_TYPE_ERR, mk_list(args, 2));
            }
            BigInt q, r;
            bi_floor_divmod(&ba, &bb, &q, &r);
            if (sub == 0) { bi_free(&r); VPUSH(mk_bigint(q)); }
            else          { bi_free(&q); VPUSH(mk_bigint(r)); }
            break;
        }
        case BC_PRIM_CMP: {
            uint32_t sub = g_bc[pc++];
            if (sub == 2) { /* int? */
                Val a = vstack[--vsp];
                VPUSH(mk_bool(val_is_int(a)));
                break;
            }
            Val b = vstack[--vsp], a = vstack[--vsp];
            if (!val_is_int(a) || !val_is_int(b)) {
                Val args[2] = { a, b };
                ABORT_WITH(VAL_TYPE_ERR, mk_list(args, 2));
            }
            if (VTAG(a) == VTAG_SINT && VTAG(b) == VTAG_SINT) {
                int64_t xa = sint_val(a), xb = sint_val(b);
                VPUSH(mk_bool(sub == 0 ? (xa < xb) : (xa == xb)));
                break;
            }
            uint32_t sa[2], sb[2];
            BigInt ba = val_as_bi_view(a, sa), bb = val_as_bi_view(b, sb);
            VPUSH(mk_bool(sub == 0 ? (bi_cmp(&ba, &bb) < 0) : bi_eq(&ba, &bb)));
            break;
        }
        case BC_PRIM_EQUAL: {
            Val b = vstack[--vsp], a = vstack[--vsp];
            if (val_has_closure(a) || val_has_closure(b)) {
                Val args[2] = { a, b };
                ABORT_WITH(VAL_TYPE_ERR, mk_list(args, 2));
            }
            VPUSH(mk_bool(kc_val_equal(a, b)));
            break;
        }
        }
    }

done:
    free(vstack);
    free(env_stack);
    free(fstack);
    free(mstack);
    return out;
}

/* =========================================================================
 * 5. Reader (C-1), Desugaring (§2), Static Checker & Bytecode Compiler
 * ========================================================================= */

typedef enum { SX_SYM, SX_INT, SX_STR, SX_LIST } SxKind;

typedef struct Sx {
    SxKind     kind;
    uint32_t   sym;       /* SX_SYM */
    BigInt     bi;        /* SX_INT */
    uint32_t  *cps;       /* SX_STR: UTF-8 decoded code points */
    size_t     ncps;
    struct Sx *items;     /* SX_LIST */
    size_t     nitems;
} Sx;

static bool g_static_err = false;
static char g_err_msg[256];

static void static_fail(const char *msg) {
    if (!g_static_err) {
        g_static_err = true;
        snprintf(g_err_msg, sizeof(g_err_msg), "KC static error: %s", msg);
    }
}

static bool is_sym_char(unsigned char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') ||
           c == '_' || c == '!' || c == '?' || c == '*' || c == '<' || c == '>' ||
           c == '=' || c == '+' || c == '-';
}

/* Decode one strict UTF-8 codepoint starting at s[0..n). Returns bytes consumed, 0 on error. */
static size_t utf8_next(const unsigned char *s, size_t n, uint32_t *cp_out) {
    if (n == 0) return 0;
    unsigned char b0 = s[0];
    if (b0 < 0x80) { *cp_out = b0; return 1; }
    if (b0 >= 0xC2 && b0 <= 0xDF) {
        if (n < 2 || (s[1] & 0xC0) != 0x80) return 0;
        *cp_out = ((uint32_t)(b0 & 0x1F) << 6) | (uint32_t)(s[1] & 0x3F);
        return 2;
    }
    if (b0 >= 0xE0 && b0 <= 0xEF) {
        if (n < 3 || (s[1] & 0xC0) != 0x80 || (s[2] & 0xC0) != 0x80) return 0;
        if (b0 == 0xE0 && s[1] < 0xA0) return 0;
        if (b0 == 0xED && s[1] >= 0xA0) return 0; /* UTF-16 surrogates invalid in UTF-8 */
        *cp_out = ((uint32_t)(b0 & 0x0F) << 12) | ((uint32_t)(s[1] & 0x3F) << 6) | (uint32_t)(s[2] & 0x3F);
        return 3;
    }
    if (b0 >= 0xF0 && b0 <= 0xF4) {
        if (n < 4 || (s[1] & 0xC0) != 0x80 || (s[2] & 0xC0) != 0x80 || (s[3] & 0xC0) != 0x80) return 0;
        if (b0 == 0xF0 && s[1] < 0x90) return 0;
        if (b0 == 0xF4 && s[1] >= 0x90) return 0;
        *cp_out = ((uint32_t)(b0 & 0x07) << 18) | ((uint32_t)(s[1] & 0x3F) << 12) |
                  ((uint32_t)(s[2] & 0x3F) << 6) | (uint32_t)(s[3] & 0x3F);
        return 4;
    }
    return 0;
}

typedef struct {
    Sx    *items;
    size_t len;
    size_t cap;
} SxVec;

static void sxvec_push(SxVec *v, Sx item) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 16;
        v->items = (Sx *)xrealloc(v->items, v->cap * sizeof(Sx));
    }
    v->items[v->len++] = item;
}

static Sx sx_sym(uint32_t sym) {
    Sx r; memset(&r, 0, sizeof(r));
    r.kind = SX_SYM; r.sym = sym;
    return r;
}

static Sx sx_list2(Sx a, Sx b) {
    Sx r; memset(&r, 0, sizeof(r));
    r.kind = SX_LIST; r.nitems = 2;
    r.items = (Sx *)xmalloc(2 * sizeof(Sx));
    r.items[0] = a; r.items[1] = b;
    return r;
}

static Sx sx_list3(Sx a, Sx b, Sx c) {
    Sx r; memset(&r, 0, sizeof(r));
    r.kind = SX_LIST; r.nitems = 3;
    r.items = (Sx *)xmalloc(3 * sizeof(Sx));
    r.items[0] = a; r.items[1] = b; r.items[2] = c;
    return r;
}

static Sx sx_list4(Sx a, Sx b, Sx c, Sx d) {
    Sx r; memset(&r, 0, sizeof(r));
    r.kind = SX_LIST; r.nitems = 4;
    r.items = (Sx *)xmalloc(4 * sizeof(Sx));
    r.items[0] = a; r.items[1] = b; r.items[2] = c; r.items[3] = d;
    return r;
}

static Sx sx_list1(Sx a) {
    Sx r; memset(&r, 0, sizeof(r));
    r.kind = SX_LIST; r.nitems = 1;
    r.items = (Sx *)xmalloc(sizeof(Sx));
    r.items[0] = a;
    return r;
}

static bool read_source(const char *buf, size_t n, SxVec *out) {
    /* Strict UTF-8 validation of the entire source buffer first (matches Python open(encoding="utf-8")) */
    for (size_t k = 0; k < n; ) {
        uint32_t cp = 0;
        size_t adv = utf8_next((const unsigned char *)buf + k, n - k, &cp);
        if (adv == 0) { static_fail("invalid UTF-8 in source"); return false; }
        k += adv;
    }
    size_t scap = 64, ssp = 1;
    SxVec *stack = (SxVec *)xcalloc(scap, sizeof(SxVec));
    size_t i = 0;
    while (i < n) {
        unsigned char c = (unsigned char)buf[i];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f') { i++; continue; }
        if (c == ';') {
            /* C-1: Only '\n' terminates a comment (lone '\r' does NOT!) */
            while (i < n && buf[i] != '\n') i++;
            continue;
        }
        if (c == '(') {
            if (ssp == scap) {
                scap *= 2;
                stack = (SxVec *)xrealloc(stack, scap * sizeof(SxVec));
            }
            stack[ssp++] = (SxVec){ NULL, 0, 0 };
            i++;
            continue;
        }
        if (c == ')') {
            if (ssp <= 1) { static_fail("unbalanced )"); free(stack); return false; }
            SxVec top = stack[--ssp];
            Sx lst; memset(&lst, 0, sizeof(lst));
            lst.kind = SX_LIST; lst.items = top.items; lst.nitems = top.len;
            sxvec_push(&stack[ssp - 1], lst);
            i++;
            continue;
        }
        if (c == '"') {
            i++;
            size_t ccap = 32, clen = 0;
            uint32_t *cps = (uint32_t *)xmalloc(ccap * sizeof(uint32_t));
            bool closed = false;
            while (i < n) {
                if (buf[i] == '"') { i++; closed = true; break; }
                uint32_t cp = 0;
                if (buf[i] == '\\') {
                    i++;
                    if (i >= n || (buf[i] != '"' && buf[i] != '\\')) {
                        free(cps); static_fail("bad string escape"); free(stack); return false;
                    }
                    cp = (unsigned char)buf[i++];
                } else {
                    size_t adv = utf8_next((const unsigned char *)buf + i, n - i, &cp);
                    if (adv == 0) { free(cps); static_fail("bad UTF-8 in string"); free(stack); return false; }
                    i += adv;
                }
                if (clen == ccap) { ccap *= 2; cps = (uint32_t *)xrealloc(cps, ccap * sizeof(uint32_t)); }
                cps[clen++] = cp;
            }
            if (!closed) { free(cps); static_fail("unclosed string"); free(stack); return false; }
            Sx st; memset(&st, 0, sizeof(st));
            st.kind = SX_STR; st.cps = cps; st.ncps = clen;
            sxvec_push(&stack[ssp - 1], st);
            continue;
        }
        if (is_sym_char(c)) {
            size_t start = i;
            while (i < n && is_sym_char((unsigned char)buf[i])) i++;
            size_t tlen = i - start;
            const char *tok = buf + start;
            bool all_dig = true;
            size_t d0 = (tok[0] == '-' && tlen > 1) ? 1 : 0;
            if (tok[0] == '-' && tlen == 1) all_dig = false;
            for (size_t k = d0; k < tlen; k++) {
                if (tok[k] < '0' || tok[k] > '9') { all_dig = false; break; }
            }
            if (all_dig) {
                Sx in; memset(&in, 0, sizeof(in));
                in.kind = SX_INT;
                if (!bi_parse_dec(tok, tlen, &in.bi)) { static_fail("bad int"); free(stack); return false; }
                sxvec_push(&stack[ssp - 1], in);
            } else {
                bool starts_int_like = (tok[0] >= '0' && tok[0] <= '9') ||
                    ((tok[0] == '+' || tok[0] == '-') && tlen > 1 && tok[1] >= '0' && tok[1] <= '9');
                if (starts_int_like) { static_fail("bad token"); free(stack); return false; }
                sxvec_push(&stack[ssp - 1], sx_sym(intern_sym(tok, tlen)));
            }
            continue;
        }
        static_fail("bad character");
        free(stack);
        return false;
    }
    if (ssp != 1) { static_fail("unbalanced ("); free(stack); return false; }
    *out = stack[0];
    free(stack);
    return true;
}

static uint32_t KW_DATA, KW_DEFINE, KW_DEFMEMO, KW_LAMBDA, KW_CALL, KW_LET, KW_MATCH, KW_ABORT;
static uint32_t KW_IF, KW_LETSTAR, KW_AND, KW_OR, KW_COND, KW_ELSE, KW_LIST, KW_WILD;

static bool sx_head_is(const Sx *e, uint32_t kw) {
    return e->kind == SX_LIST && e->nitems > 0 && e->items[0].kind == SX_SYM && e->items[0].sym == kw;
}

/* Desugar (§2): preserves SX_STR flat so 30,000-char strings do not create 30k-deep ASTs! */
static Sx desugar(Sx e) {
    if (g_static_err || e.kind != SX_LIST || e.nitems == 0) return e;
    size_t n = e.nitems - 1;
    Sx *args = e.items + 1;
    if (sx_head_is(&e, KW_IF)) {
        if (n != 3) { static_fail("if needs 3 arguments"); return e; }
        Sx m; memset(&m, 0, sizeof(m));
        m.kind = SX_LIST; m.nitems = 4;
        m.items = (Sx *)xmalloc(4 * sizeof(Sx));
        m.items[0] = sx_sym(KW_MATCH);
        m.items[1] = desugar(args[0]);
        m.items[2] = sx_list2(sx_list1(sx_sym(SYM_TRUE)), desugar(args[1]));
        m.items[3] = sx_list2(sx_list1(sx_sym(SYM_FALSE)), desugar(args[2]));
        return m;
    }
    if (sx_head_is(&e, KW_AND)) {
        if (n != 2) { static_fail("and needs 2 arguments"); return e; }
        return desugar(sx_list4(sx_sym(KW_IF), args[0], args[1], sx_list1(sx_sym(SYM_FALSE))));
    }
    if (sx_head_is(&e, KW_OR)) {
        if (n != 2) { static_fail("or needs 2 arguments"); return e; }
        return desugar(sx_list4(sx_sym(KW_IF), args[0], sx_list1(sx_sym(SYM_TRUE)), args[1]));
    }
    if (sx_head_is(&e, KW_LETSTAR)) {
        if (n != 2) { static_fail("let* needs 2 arguments"); return e; }
        Sx bs = args[0];
        if (bs.kind != SX_LIST) { static_fail("bad let* bindings"); return e; }
        Sx cur = desugar(args[1]);
        for (size_t i = bs.nitems; i > 0; i--) {
            Sx b = bs.items[i - 1];
            if (b.kind != SX_LIST || b.nitems != 2) { static_fail("bad let* binding"); return e; }
            cur = sx_list4(sx_sym(KW_LET), b.items[0], desugar(b.items[1]), cur);
        }
        return cur;
    }
    if (sx_head_is(&e, KW_COND)) {
        if (n < 1) { static_fail("bad cond"); return e; }
        Sx last = args[n - 1];
        if (last.kind != SX_LIST || last.nitems != 2) { static_fail("bad cond clause"); return e; }
        if (!sx_head_is(&last, KW_ELSE)) {
            /* Verify earlier clauses for accurate error reporting too */
            for (size_t i = 0; i < n; i++) {
                if (args[i].kind != SX_LIST || args[i].nitems != 2) { static_fail("bad cond clause"); return e; }
                if (sx_head_is(&args[i], KW_ELSE)) { static_fail("else must be last"); return e; }
            }
            static_fail("cond must end with else");
            return e;
        }
        for (size_t i = 0; i + 1 < n; i++) {
            if (args[i].kind != SX_LIST || args[i].nitems != 2) { static_fail("bad cond clause"); return e; }
            if (sx_head_is(&args[i], KW_ELSE)) { static_fail("else must be last"); return e; }
        }
        Sx cur = desugar(last.items[1]);
        for (size_t i = n - 1; i > 0; i--) {
            Sx c = args[i - 1];
            Sx m; memset(&m, 0, sizeof(m));
            m.kind = SX_LIST; m.nitems = 4;
            m.items = (Sx *)xmalloc(4 * sizeof(Sx));
            m.items[0] = sx_sym(KW_MATCH);
            m.items[1] = desugar(c.items[0]);
            m.items[2] = sx_list2(sx_list1(sx_sym(SYM_TRUE)), desugar(c.items[1]));
            m.items[3] = sx_list2(sx_list1(sx_sym(SYM_FALSE)), cur);
            cur = m;
        }
        return cur;
    }
    if (sx_head_is(&e, KW_LIST)) {
        Sx cur = sx_list1(sx_sym(SYM_NIL));
        for (size_t i = n; i > 0; i--) {
            cur = sx_list3(sx_sym(SYM_CONS), desugar(args[i - 1]), cur);
        }
        return cur;
    }
    if (sx_head_is(&e, KW_LAMBDA) && n == 2) {
        return sx_list3(e.items[0], args[0], desugar(args[1]));
    }
    if (sx_head_is(&e, KW_LET) && n == 3) {
        return sx_list4(e.items[0], args[0], desugar(args[1]), desugar(args[2]));
    }
    if (sx_head_is(&e, KW_MATCH) && n >= 1) {
        Sx r; memset(&r, 0, sizeof(r));
        r.kind = SX_LIST; r.nitems = e.nitems;
        r.items = (Sx *)xmalloc(e.nitems * sizeof(Sx));
        r.items[0] = e.items[0];
        r.items[1] = desugar(args[0]);
        for (size_t i = 1; i < n; i++) {
            Sx c = args[i];
            if (c.kind == SX_LIST && c.nitems == 2)
                r.items[i + 1] = sx_list2(c.items[0], desugar(c.items[1]));
            else
                r.items[i + 1] = c;
        }
        return r;
    }
    Sx r; memset(&r, 0, sizeof(r));
    r.kind = SX_LIST; r.nitems = e.nitems;
    r.items = (Sx *)xmalloc(e.nitems * sizeof(Sx));
    r.items[0] = e.items[0];
    for (size_t i = 0; i < n; i++) r.items[i + 1] = desugar(args[i]);
    return r;
}

typedef enum {
    DECL_NONE = 0,
    DECL_KEYWORD,
    DECL_PRIM,
    DECL_TYPE,
    DECL_CTOR,
    DECL_GLOBAL
} DeclKind;

typedef struct {
    DeclKind kind;
    uint32_t arity;
    uint32_t aux_id;  /* gid for GLOBAL, prim code for PRIM */
    Sx       raw_params;
    Sx       raw_body;
} SymDecl;

static SymDecl *g_decls = NULL;
static uint32_t g_cap_decls = 0;

static void ensure_decls(void) {
    if (g_nsyms > g_cap_decls) {
        uint32_t new_cap = g_cap_decls ? g_cap_decls : 512;
        while (new_cap < g_nsyms) new_cap *= 2;
        g_decls = (SymDecl *)xrealloc(g_decls, new_cap * sizeof(SymDecl));
        memset(&g_decls[g_cap_decls], 0, (new_cap - g_cap_decls) * sizeof(SymDecl));
        g_cap_decls = new_cap;
    }
}

static uint32_t bc_emit(uint32_t w) {
    if (g_nbc == g_cap_bc) {
        g_cap_bc = g_cap_bc ? g_cap_bc * 2 : 4096;
        g_bc = (uint32_t *)xrealloc(g_bc, g_cap_bc * sizeof(uint32_t));
    }
    uint32_t pos = g_nbc++;
    g_bc[pos] = w;
    return pos;
}

static uint32_t add_const(Val v) {
    if (g_nconsts == g_cap_consts) {
        g_cap_consts = g_cap_consts ? g_cap_consts * 2 : 512;
        g_consts = (Val *)xrealloc(g_consts, g_cap_consts * sizeof(Val));
    }
    uint32_t cid = g_nconsts++;
    g_consts[cid] = v;
    return cid;
}

static bool check_params(const Sx *xs, uint32_t **out_syms, uint32_t *out_len) {
    if (xs->kind != SX_LIST) { static_fail("bad parameter list"); return false; }
    uint32_t k = (uint32_t)xs->nitems;
    uint32_t *ps = (uint32_t *)xmalloc((k ? k : 1) * sizeof(uint32_t));
    ensure_decls();
    for (uint32_t i = 0; i < k; i++) {
        if (xs->items[i].kind != SX_SYM) { free(ps); static_fail("param not symbol"); return false; }
        uint32_t s = xs->items[i].sym;
        if (g_decls[s].kind != DECL_NONE) { free(ps); static_fail("reserved name as variable"); return false; }
        for (uint32_t j = 0; j < i; j++) {
            if (ps[j] == s) { free(ps); static_fail("duplicate parameter"); return false; }
        }
        ps[i] = s;
    }
    *out_syms = ps;
    *out_len = k;
    return true;
}

typedef struct {
    uint32_t patch_code_pc_slot;
    uint32_t *scope;
    uint32_t scope_len;
    Sx       body;
} DeferredLam;

static DeferredLam *g_def_lams = NULL;
static size_t g_ndef_lams = 0, g_cap_def_lams = 0;

static void compile_expr(const Sx *e, const uint32_t *scope, uint32_t scope_len) {
    if (g_static_err) return;
    ensure_decls();
    if (e->kind == SX_INT) {
        Val iv = mk_bigint(bi_clone(&e->bi));
        bc_emit(BC_PUSH_CONST);
        bc_emit(add_const(iv));
        return;
    }
    if (e->kind == SX_STR) {
        /* Iteratively build (Cons cp ... (Nil)) in S-1 arena and emit 1 constant load! */
        Val acc = VAL_NIL;
        for (size_t i = e->ncps; i > 0; i--) {
            Val f[2] = { mk_sint((int64_t)e->cps[i - 1]), acc };
            acc = mk_con(SYM_CONS, 2, f);
        }
        bc_emit(BC_PUSH_CONST);
        bc_emit(add_const(acc));
        return;
    }
    if (e->kind == SX_SYM) {
        for (uint32_t i = 0; i < scope_len; i++) {
            if (scope[i] == e->sym) {
                bc_emit(BC_LOAD_VAR);
                bc_emit(i);
                return;
            }
        }
        static_fail("unbound variable");
        return;
    }
    if (e->kind != SX_LIST || e->nitems == 0 || e->items[0].kind != SX_SYM) {
        static_fail("not an expression");
        return;
    }
    uint32_t h = e->items[0].sym;
    uint32_t n = (uint32_t)(e->nitems - 1);
    const Sx *args = e->items + 1;
    SymDecl d = g_decls[h];

    if (d.kind == DECL_CTOR) {
        if (n != d.arity) { static_fail("wrong constructor arity"); return; }
        for (uint32_t i = 0; i < n; i++) compile_expr(&args[i], scope, scope_len);
        bc_emit(BC_MAKE_CON);
        bc_emit(h);
        bc_emit(n);
        return;
    }
    if (d.kind == DECL_GLOBAL) {
        if (n != d.arity) { static_fail("wrong global arity"); return; }
        for (uint32_t i = 0; i < n; i++) compile_expr(&args[i], scope, scope_len);
        bc_emit(BC_CALL_GLOBAL);
        bc_emit(d.aux_id);
        bc_emit(n);
        return;
    }
    if (d.kind == DECL_PRIM) {
        if (n != d.arity) { static_fail("wrong prim arity"); return; }
        for (uint32_t i = 0; i < n; i++) compile_expr(&args[i], scope, scope_len);
        switch (d.aux_id) {
        case 0: case 1: case 2:
            bc_emit(BC_PRIM_ARITH); bc_emit(d.aux_id); break;
        case 3: case 4:
            bc_emit(BC_PRIM_DIVMOD); bc_emit(d.aux_id - 3); break;
        case 5: case 6: case 7:
            bc_emit(BC_PRIM_CMP); bc_emit(d.aux_id - 5); break;
        case 8:
            bc_emit(BC_PRIM_EQUAL); break;
        }
        return;
    }
    if (d.kind != DECL_KEYWORD) {
        static_fail("not a constructor or function");
        return;
    }
    if (h == KW_LAMBDA) {
        if (n != 2) { static_fail("lambda needs 2 arguments"); return; }
        uint32_t *ps = NULL, plen = 0;
        if (!check_params(&args[0], &ps, &plen)) return;
        uint32_t new_len = plen + scope_len;
        uint32_t *new_scope = (uint32_t *)xmalloc((new_len ? new_len : 1) * sizeof(uint32_t));
        if (plen) memcpy(new_scope, ps, plen * sizeof(uint32_t));
        if (scope_len) memcpy(new_scope + plen, scope, scope_len * sizeof(uint32_t));
        free(ps);

        bc_emit(BC_MAKE_CLOS);
        bc_emit(plen);
        uint32_t patch_slot = bc_emit(0);

        if (g_ndef_lams == g_cap_def_lams) {
            g_cap_def_lams = g_cap_def_lams ? g_cap_def_lams * 2 : 64;
            g_def_lams = (DeferredLam *)xrealloc(g_def_lams, g_cap_def_lams * sizeof(DeferredLam));
        }
        g_def_lams[g_ndef_lams++] = (DeferredLam){ patch_slot, new_scope, new_len, args[1] };
        return;
    }
    if (h == KW_CALL) {
        if (n < 1) { static_fail("call needs a function"); return; }
        for (uint32_t i = 0; i < n; i++) compile_expr(&args[i], scope, scope_len);
        bc_emit(BC_CALL_CLOS);
        bc_emit(n - 1);
        return;
    }
    if (h == KW_LET) {
        if (n != 3) { static_fail("let needs 3 arguments"); return; }
        Sx one = sx_list1(args[0]);
        uint32_t *ps = NULL, plen = 0;
        bool ok = check_params(&one, &ps, &plen);
        free(one.items);
        if (!ok) return;
        uint32_t x = ps[0];
        free(ps);

        compile_expr(&args[1], scope, scope_len);
        bc_emit(BC_LET_BIND);

        uint32_t *new_scope = (uint32_t *)xmalloc((scope_len + 1) * sizeof(uint32_t));
        new_scope[0] = x;
        if (scope_len) memcpy(new_scope + 1, scope, scope_len * sizeof(uint32_t));
        compile_expr(&args[2], new_scope, scope_len + 1);
        free(new_scope);

        bc_emit(BC_ENV_RESTORE);
        return;
    }
    if (h == KW_ABORT) {
        if (n != 2) { static_fail("abort needs 2 arguments"); return; }
        compile_expr(&args[0], scope, scope_len);
        compile_expr(&args[1], scope, scope_len);
        bc_emit(BC_ABORT);
        return;
    }
    if (h == KW_MATCH) {
        if (n < 1) { static_fail("match needs an expression"); return; }
        compile_expr(&args[0], scope, scope_len);
        uint32_t ncls = n - 1;
        uint32_t *end_jumps = (uint32_t *)xmalloc((ncls ? ncls : 1) * sizeof(uint32_t));
        uint32_t n_end_jumps = 0;

        for (uint32_t i = 0; i < ncls; i++) {
            const Sx *cl = &args[1 + i];
            if (cl->kind != SX_LIST || cl->nitems != 2) {
                free(end_jumps); static_fail("bad match clause"); return;
            }
            const Sx *pat = &cl->items[0];
            const Sx *body = &cl->items[1];
            if (pat->kind == SX_SYM && pat->sym == KW_WILD) {
                bc_emit(BC_MATCH_WILD);
                compile_expr(body, scope, scope_len);
                bc_emit(BC_ENV_RESTORE);
                bc_emit(BC_JMP);
                end_jumps[n_end_jumps++] = bc_emit(0);
            } else if (pat->kind == SX_LIST && pat->nitems >= 1 && pat->items[0].kind == SX_SYM) {
                uint32_t ctag = pat->items[0].sym;
                ensure_decls();
                if (g_decls[ctag].kind != DECL_CTOR) {
                    free(end_jumps); static_fail("pattern head not constructor"); return;
                }
                Sx pvars = { SX_LIST, 0, {0,0,NULL}, NULL, 0, pat->items + 1, pat->nitems - 1 };
                uint32_t *ps = NULL, plen = 0;
                if (!check_params(&pvars, &ps, &plen)) { free(end_jumps); return; }
                if (plen != g_decls[ctag].arity) {
                    free(ps); free(end_jumps); static_fail("bad pattern arity"); return;
                }
                bc_emit(BC_MATCH_CON);
                bc_emit(ctag);
                bc_emit(plen);
                uint32_t miss_slot = bc_emit(0);

                uint32_t new_len = plen + scope_len;
                uint32_t *new_scope = (uint32_t *)xmalloc((new_len ? new_len : 1) * sizeof(uint32_t));
                if (plen) memcpy(new_scope, ps, plen * sizeof(uint32_t));
                if (scope_len) memcpy(new_scope + plen, scope, scope_len * sizeof(uint32_t));
                free(ps);

                compile_expr(body, new_scope, new_len);
                free(new_scope);

                bc_emit(BC_ENV_RESTORE);
                bc_emit(BC_JMP);
                end_jumps[n_end_jumps++] = bc_emit(0);
                g_bc[miss_slot] = g_nbc;
            } else {
                free(end_jumps);
                static_fail("bad pattern");
                return;
            }
        }
        bc_emit(BC_MATCH_FAIL);
        uint32_t end_pc = g_nbc;
        for (uint32_t j = 0; j < n_end_jumps; j++) g_bc[end_jumps[j]] = end_pc;
        free(end_jumps);
        return;
    }
    static_fail("keyword not allowed in expression");
}

static void flush_deferred_lambdas(void) {
    size_t idx = 0;
    while (idx < g_ndef_lams && !g_static_err) {
        DeferredLam dl = g_def_lams[idx++];
        g_bc[dl.patch_code_pc_slot] = g_nbc;
        compile_expr(&dl.body, dl.scope, dl.scope_len);
        bc_emit(BC_RET);
        free(dl.scope);
    }
    g_ndef_lams = 0;
}

static void declare_top(const Sx *d) {
    if (g_static_err) return;
    ensure_decls();
    if (sx_head_is(d, KW_DATA) && d->nitems >= 3) {
        if (d->items[1].kind != SX_SYM) { static_fail("bad data name"); return; }
        uint32_t tsym = d->items[1].sym;
        ensure_decls();
        if (g_decls[tsym].kind != DECL_NONE) { static_fail("duplicate name"); return; }
        g_decls[tsym].kind = DECL_TYPE;
        for (size_t i = 2; i < d->nitems; i++) {
            const Sx *c = &d->items[i];
            if (c->kind != SX_LIST || c->nitems == 0) { static_fail("bad ctor"); return; }
            for (size_t j = 0; j < c->nitems; j++) {
                if (c->items[j].kind != SX_SYM) { static_fail("ctor item not sym"); return; }
            }
            for (size_t j = 1; j < c->nitems; j++) {
                for (size_t k = j + 1; k < c->nitems; k++) {
                    if (c->items[j].sym == c->items[k].sym) { static_fail("duplicate field"); return; }
                }
            }
            uint32_t csym = c->items[0].sym;
            ensure_decls();
            if (g_decls[csym].kind != DECL_NONE) { static_fail("duplicate ctor"); return; }
            g_decls[csym].kind = DECL_CTOR;
            g_decls[csym].arity = (uint32_t)(c->nitems - 1);
        }
        return;
    }
    if ((sx_head_is(d, KW_DEFINE) || sx_head_is(d, KW_DEFMEMO)) &&
        d->nitems == 3 && d->items[1].kind == SX_LIST && d->items[1].nitems >= 1 &&
        d->items[1].items[0].kind == SX_SYM) {
        uint32_t gsym = d->items[1].items[0].sym;
        ensure_decls();
        if (g_decls[gsym].kind != DECL_NONE) { static_fail("duplicate global"); return; }
        if (g_nglobals == g_cap_globals) {
            g_cap_globals = g_cap_globals ? g_cap_globals * 2 : 128;
            g_globals = (GlobalFn *)xrealloc(g_globals, g_cap_globals * sizeof(GlobalFn));
        }
        uint32_t gid = g_nglobals++;
        uint32_t arity = (uint32_t)(d->items[1].nitems - 1);
        g_globals[gid] = (GlobalFn){ gsym, arity, 0, sx_head_is(d, KW_DEFMEMO) };
        g_decls[gsym].kind = DECL_GLOBAL;
        g_decls[gsym].arity = arity;
        g_decls[gsym].aux_id = gid;
        g_decls[gsym].raw_params = (Sx){ SX_LIST, 0, {0,0,NULL}, NULL, 0,
                                         d->items[1].items + 1, d->items[1].nitems - 1 };
        g_decls[gsym].raw_body = d->items[2];
        return;
    }
    static_fail("bad top-level declaration");
}

static bool eval_const_arg(const Sx *e, Val *out) {
    /* Static check with empty scope first (matches parse_values in interp.py) */
    ensure_decls();
    if (e->kind == SX_INT) {
        *out = mk_bigint(bi_clone(&e->bi));
        return true;
    }
    if (e->kind == SX_STR) {
        Val acc = VAL_NIL;
        for (size_t i = e->ncps; i > 0; i--) {
            Val f[2] = { mk_sint((int64_t)e->cps[i - 1]), acc };
            acc = mk_con(SYM_CONS, 2, f);
        }
        *out = acc;
        return true;
    }
    if (e->kind == SX_LIST && e->nitems >= 1 && e->items[0].kind == SX_SYM) {
        uint32_t h = e->items[0].sym;
        if (g_decls[h].kind == DECL_CTOR && (e->nitems - 1) == g_decls[h].arity) {
            uint32_t ar = g_decls[h].arity;
            Val *fs = (Val *)xmalloc((ar ? ar : 1) * sizeof(Val));
            for (uint32_t i = 0; i < ar; i++) {
                if (!eval_const_arg(&e->items[1 + i], &fs[i])) { free(fs); return false; }
            }
            *out = mk_con(h, ar, fs);
            free(fs);
            return true;
        }
    }
    static_fail("argument must be a closed constant value");
    return false;
}

/* =========================================================================
 * 6. JSON Step (C-14, assumption A-JSON) & Canonical Printer (§11, C-12)
 * ========================================================================= */

typedef struct {
    const unsigned char *s;
    size_t n;
    size_t i;
    bool   bad;
} JCur;

static void jskip_ws(JCur *c) {
    while (c->i < c->n) {
        unsigned char b = c->s[c->i];
        if (b == ' ' || b == '\t' || b == '\n' || b == '\r') c->i++;
        else break;
    }
}

static uint32_t hex_digit(unsigned char b, bool *ok) {
    if (b >= '0' && b <= '9') return (uint32_t)(b - '0');
    if (b >= 'a' && b <= 'f') return (uint32_t)(b - 'a' + 10);
    if (b >= 'A' && b <= 'F') return (uint32_t)(b - 'A' + 10);
    *ok = false;
    return 0;
}

static Val jparse_string_cps(JCur *c) {
    c->i++; /* skip '"' */
    size_t cap = 32, len = 0;
    uint32_t *cps = (uint32_t *)xmalloc(cap * sizeof(uint32_t));
    while (c->i < c->n) {
        unsigned char b = c->s[c->i];
        if (b == '"') {
            c->i++;
            jskip_ws(c);
            Val acc = VAL_NIL;
            for (size_t k = len; k > 0; k--) {
                Val f[2] = { mk_sint((int64_t)cps[k - 1]), acc };
                acc = mk_con(SYM_CONS, 2, f);
            }
            free(cps);
            return acc;
        }
        if (b < 0x20) { free(cps); c->bad = true; return VAL_NIL; }
        uint32_t cp = 0;
        if (b == '\\') {
            c->i++;
            if (c->i >= c->n) { free(cps); c->bad = true; return VAL_NIL; }
            unsigned char e = c->s[c->i++];
            switch (e) {
            case '"': cp = '"'; break;
            case '\\': cp = '\\'; break;
            case '/': cp = '/'; break;
            case 'b': cp = '\b'; break;
            case 'f': cp = '\f'; break;
            case 'n': cp = '\n'; break;
            case 'r': cp = '\r'; break;
            case 't': cp = '\t'; break;
            case 'u': {
                if (c->i + 4 > c->n) { free(cps); c->bad = true; return VAL_NIL; }
                bool ok = true;
                uint32_t u1 = (hex_digit(c->s[c->i], &ok) << 12) |
                              (hex_digit(c->s[c->i + 1], &ok) << 8) |
                              (hex_digit(c->s[c->i + 2], &ok) << 4) |
                              hex_digit(c->s[c->i + 3], &ok);
                if (!ok) { free(cps); c->bad = true; return VAL_NIL; }
                c->i += 4;
                if (u1 >= 0xD800 && u1 <= 0xDBFF) {
                    if (c->i + 6 > c->n || c->s[c->i] != '\\' || c->s[c->i + 1] != 'u') {
                        free(cps); c->bad = true; return VAL_NIL;
                    }
                    uint32_t u2 = (hex_digit(c->s[c->i + 2], &ok) << 12) |
                                  (hex_digit(c->s[c->i + 3], &ok) << 8) |
                                  (hex_digit(c->s[c->i + 4], &ok) << 4) |
                                  hex_digit(c->s[c->i + 5], &ok);
                    if (!ok || u2 < 0xDC00 || u2 > 0xDFFF) {
                        free(cps); c->bad = true; return VAL_NIL;
                    }
                    c->i += 6;
                    cp = 0x10000U + (((u1 - 0xD800U) << 10) | (u2 - 0xDC00U));
                } else if (u1 >= 0xDC00 && u1 <= 0xDFFF) {
                    free(cps); c->bad = true; return VAL_NIL;
                } else {
                    cp = u1;
                }
                break;
            }
            default:
                free(cps); c->bad = true; return VAL_NIL;
            }
        } else {
            size_t adv = utf8_next(c->s + c->i, c->n - c->i, &cp);
            if (adv == 0) { free(cps); c->bad = true; return VAL_NIL; }
            c->i += adv;
        }
        if (len == cap) { cap *= 2; cps = (uint32_t *)xrealloc(cps, cap * sizeof(uint32_t)); }
        cps[len++] = cp;
    }
    free(cps);
    c->bad = true;
    return VAL_NIL;
}

static Val jparse_val(JCur *c, int depth) {
    if (c->bad || depth > 512 || c->i >= c->n) { c->bad = true; return VAL_NIL; }
    unsigned char b = c->s[c->i];
    if (b == 'n' && c->i + 4 <= c->n && memcmp(c->s + c->i, "null", 4) == 0) {
        c->i += 4; jskip_ws(c); return mk_con(SYM_JNULL, 0, NULL);
    }
    if (b == 't' && c->i + 4 <= c->n && memcmp(c->s + c->i, "true", 4) == 0) {
        c->i += 4; jskip_ws(c); return mk_con(SYM_JTRUE, 0, NULL);
    }
    if (b == 'f' && c->i + 5 <= c->n && memcmp(c->s + c->i, "false", 5) == 0) {
        c->i += 5; jskip_ws(c); return mk_con(SYM_JFALSE, 0, NULL);
    }
    if (b == '"') {
        Val s = jparse_string_cps(c);
        if (c->bad) return VAL_NIL;
        return mk_con(SYM_JSTR, 1, &s);
    }
    if (b == '-' || (b >= '0' && b <= '9')) {
        size_t start = c->i;
        if (c->s[c->i] == '-') c->i++;
        if (c->i >= c->n || c->s[c->i] < '0' || c->s[c->i] > '9') { c->bad = true; return VAL_NIL; }
        if (c->s[c->i] == '0') {
            c->i++;
            if (c->i < c->n && c->s[c->i] >= '0' && c->s[c->i] <= '9') { c->bad = true; return VAL_NIL; }
        } else {
            while (c->i < c->n && c->s[c->i] >= '0' && c->s[c->i] <= '9') c->i++;
        }
        BigInt bi;
        if (!bi_parse_dec((const char *)c->s + start, c->i - start, &bi)) { c->bad = true; return VAL_NIL; }
        jskip_ws(c);
        Val iv = mk_bigint(bi);
        return mk_con(SYM_JINT, 1, &iv);
    }
    if (b == '[') {
        c->i++; jskip_ws(c);
        if (c->i < c->n && c->s[c->i] == ']') {
            c->i++; jskip_ws(c);
            return mk_con(SYM_JARR, 1, &VAL_NIL);
        }
        size_t cap = 16, len = 0;
        Val *items = (Val *)xmalloc(cap * sizeof(Val));
        for (;;) {
            Val v = jparse_val(c, depth + 1);
            if (c->bad) { free(items); return VAL_NIL; }
            if (len == cap) { cap *= 2; items = (Val *)xrealloc(items, cap * sizeof(Val)); }
            items[len++] = v;
            if (c->i < c->n && c->s[c->i] == ',') { c->i++; jskip_ws(c); continue; }
            if (c->i < c->n && c->s[c->i] == ']') { c->i++; jskip_ws(c); break; }
            free(items); c->bad = true; return VAL_NIL;
        }
        Val lst = mk_list(items, len);
        free(items);
        return mk_con(SYM_JARR, 1, &lst);
    }
    if (b == '{') {
        c->i++; jskip_ws(c);
        if (c->i < c->n && c->s[c->i] == '}') {
            c->i++; jskip_ws(c);
            return mk_con(SYM_JOBJ, 1, &VAL_NIL);
        }
        size_t cap = 16, len = 0;
        Val *items = (Val *)xmalloc(cap * sizeof(Val));
        for (;;) {
            if (c->i >= c->n || c->s[c->i] != '"') { free(items); c->bad = true; return VAL_NIL; }
            Val k = jparse_string_cps(c);
            if (c->bad || c->i >= c->n || c->s[c->i] != ':') { free(items); c->bad = true; return VAL_NIL; }
            c->i++; jskip_ws(c);
            Val v = jparse_val(c, depth + 1);
            if (c->bad) { free(items); return VAL_NIL; }
            Val f[2] = { k, v };
            if (len == cap) { cap *= 2; items = (Val *)xrealloc(items, cap * sizeof(Val)); }
            items[len++] = mk_con(SYM_JFIELD, 2, f);
            if (c->i < c->n && c->s[c->i] == ',') { c->i++; jskip_ws(c); continue; }
            if (c->i < c->n && c->s[c->i] == '}') { c->i++; jskip_ws(c); break; }
            free(items); c->bad = true; return VAL_NIL;
        }
        Val lst = mk_list(items, len);
        free(items);
        return mk_con(SYM_JOBJ, 1, &lst);
    }
    c->bad = true;
    return VAL_NIL;
}

static Val parse_json_line(const unsigned char *s, size_t n) {
    /* Strict UTF-8 check over the whole line first */
    for (size_t k = 0; k < n; ) {
        uint32_t cp = 0;
        size_t adv = utf8_next(s + k, n - k, &cp);
        if (adv == 0) return mk_con(SYM_JBAD, 0, NULL);
        k += adv;
    }
    JCur c = { s, n, 0, false };
    jskip_ws(&c);
    Val v = jparse_val(&c, 0);
    if (c.bad || c.i != c.n) return mk_con(SYM_JBAD, 0, NULL);
    return v;
}

static Val parse_json_file_bytes(const unsigned char *data, size_t n) {
    if (n == 0) return VAL_NIL;
    size_t eff_n = (data[n - 1] == '\n') ? (n - 1) : n;
    if (n == 1 && data[0] == '\n') {
        Val one = parse_json_line(data, 0);
        return mk_list(&one, 1);
    }
    size_t cap = 64, nlines = 0;
    Val *lines = (Val *)xmalloc(cap * sizeof(Val));
    size_t start = 0;
    for (size_t i = 0; i <= eff_n; i++) {
        if (i == eff_n || data[i] == '\n') {
            if (nlines == cap) { cap *= 2; lines = (Val *)xrealloc(lines, cap * sizeof(Val)); }
            lines[nlines++] = parse_json_line(data + start, i - start);
            start = i + 1;
        }
    }
    Val res = mk_list(lines, nlines);
    free(lines);
    return res;
}

/* Explicit-worklist canonical printer (§11, C-12). */
typedef struct {
    bool     is_str;
    const char *str;
    Val      val;
} PrintTask;

static void print_val(Val root) {
    size_t cap = 128, sp = 0;
    PrintTask *st = (PrintTask *)xmalloc(cap * sizeof(PrintTask));
    st[sp++] = (PrintTask){ false, NULL, root };
    while (sp > 0) {
        PrintTask t = st[--sp];
        if (t.is_str) {
            fputs(t.str, stdout);
            continue;
        }
        uint32_t tag = VTAG(t.val);
        if (tag == VTAG_SINT) {
            printf("%" PRId64, sint_val(t.val));
        } else if (tag == VTAG_BINT) {
            char *s = bi_to_dec(&g_bigints[VIDX(t.val)]);
            fputs(s, stdout);
            free(s);
        } else if (tag == VTAG_CLOS) {
            printf("#<closure %u>", g_clos[VIDX(t.val)].arity);
        } else {
            const ConNode *cn = &g_cons[VIDX(t.val)];
            printf("(%s", g_syms[cn->tag]);
            if (sp + (size_t)cn->arity * 2 + 1 > cap) {
                while (sp + (size_t)cn->arity * 2 + 1 > cap) cap *= 2;
                st = (PrintTask *)xrealloc(st, cap * sizeof(PrintTask));
            }
            st[sp++] = (PrintTask){ true, ")", 0 };
            const Val *fs = &g_con_fields[cn->field_off];
            for (uint32_t i = cn->arity; i > 0; i--) {
                st[sp++] = (PrintTask){ false, NULL, fs[i - 1] };
                st[sp++] = (PrintTask){ true, " ", 0 };
            }
        }
    }
    free(st);
}

static bool read_entire_file(const char *path, char **buf_out, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    if (!f) return false;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return false; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return false; }
    rewind(f);
    char *buf = (char *)xmalloc((size_t)sz + 1);
    size_t rd = sz > 0 ? fread(buf, 1, (size_t)sz, f) : 0;
    fclose(f);
    if (rd != (size_t)sz) { free(buf); return false; }
    buf[rd] = '\0';
    *buf_out = buf;
    *len_out = rd;
    return true;
}

static void init_runtime_tables(void) {
    g_hc_tab = (uint32_t *)xmalloc(g_hc_cap * sizeof(uint32_t));
    memset(g_hc_tab, 0xFF, g_hc_cap * sizeof(uint32_t));
    g_memo_tab = (uint32_t *)xmalloc(g_memo_cap * sizeof(uint32_t));
    memset(g_memo_tab, 0xFF, g_memo_cap * sizeof(uint32_t));

    KW_DATA    = intern_cstr("data");
    KW_DEFINE  = intern_cstr("define");
    KW_DEFMEMO = intern_cstr("define-memo");
    KW_LAMBDA  = intern_cstr("lambda");
    KW_CALL    = intern_cstr("call");
    KW_LET     = intern_cstr("let");
    KW_MATCH   = intern_cstr("match");
    KW_ABORT   = intern_cstr("abort");
    KW_IF      = intern_cstr("if");
    KW_LETSTAR = intern_cstr("let*");
    KW_AND     = intern_cstr("and");
    KW_OR      = intern_cstr("or");
    KW_COND    = intern_cstr("cond");
    KW_ELSE    = intern_cstr("else");
    KW_LIST    = intern_cstr("list");
    KW_WILD    = intern_cstr("_");

    uint32_t kws[] = {
        KW_DATA, KW_DEFINE, KW_DEFMEMO, KW_LAMBDA, KW_CALL, KW_LET, KW_MATCH, KW_ABORT,
        KW_IF, KW_LETSTAR, KW_AND, KW_OR, KW_COND, KW_ELSE, KW_LIST, KW_WILD
    };
    const char *prims[] = { "+", "-", "*", "div", "mod", "<", "=", "int?", "equal" };
    uint32_t parities[] = {  2,   2,   2,   2,     2,    2,   2,   1,      2      };

    SYM_FALSE       = intern_cstr("False");
    SYM_TRUE        = intern_cstr("True");
    SYM_NIL         = intern_cstr("Nil");
    SYM_CONS        = intern_cstr("Cons");
    SYM_TYPE_ERR    = intern_cstr("TypeError");
    SYM_MATCH_FAIL  = intern_cstr("MatchFailure");
    SYM_OUT_OF_FUEL = intern_cstr("OutOfFuel");

    SYM_JNULL  = intern_cstr("JNull");
    SYM_JTRUE  = intern_cstr("JTrue");
    SYM_JFALSE = intern_cstr("JFalse");
    SYM_JBAD   = intern_cstr("JBad");
    SYM_JINT   = intern_cstr("JInt");
    SYM_JSTR   = intern_cstr("JStr");
    SYM_JARR   = intern_cstr("JArr");
    SYM_JOBJ   = intern_cstr("JObj");
    SYM_JFIELD = intern_cstr("JField");

    ensure_decls();
    for (size_t i = 0; i < sizeof(kws) / sizeof(kws[0]); i++) {
        g_decls[kws[i]].kind = DECL_KEYWORD;
    }
    for (uint32_t i = 0; i < 9; i++) {
        uint32_t ps = intern_cstr(prims[i]);
        ensure_decls();
        g_decls[ps].kind = DECL_PRIM;
        g_decls[ps].arity = parities[i];
        g_decls[ps].aux_id = i;
    }

    VAL_FALSE       = mk_con(SYM_FALSE, 0, NULL);
    VAL_TRUE        = mk_con(SYM_TRUE, 0, NULL);
    VAL_NIL         = mk_con(SYM_NIL, 0, NULL);
    VAL_TYPE_ERR    = mk_con(SYM_TYPE_ERR, 0, NULL);
    VAL_MATCH_FAIL  = mk_con(SYM_MATCH_FAIL, 0, NULL);
    VAL_OUT_OF_FUEL = mk_con(SYM_OUT_OF_FUEL, 0, NULL);
}

int main(int argc, char **argv) {
    const char *call_fn = NULL;
    const char *args_text = "";
    const char *args_file = NULL;
    const char *json_file = NULL;
    int64_t fuel = DEFAULT_FUEL;
    bool show_time = false;

    const char **files = (const char **)xmalloc((size_t)argc * sizeof(char *));
    int nfiles = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--call") == 0 && i + 1 < argc) { call_fn = argv[++i]; }
        else if (strcmp(argv[i], "--args") == 0 && i + 1 < argc) { args_text = argv[++i]; }
        else if (strcmp(argv[i], "--args-file") == 0 && i + 1 < argc) { args_file = argv[++i]; }
        else if (strcmp(argv[i], "--json-file") == 0 && i + 1 < argc) { json_file = argv[++i]; }
        else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) { fuel = strtoll(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--time") == 0) { show_time = true; }
        else { files[nfiles++] = argv[i]; }
    }
    if (!call_fn) {
        fprintf(stderr, "usage: kc-vm PROGRAM.kc... --call FN [--args TEXT] [--fuel N] [--json-file PATH]\n");
        free(files);
        return 1;
    }

    init_runtime_tables();

    const char *builtin =
        "(data Bool (False) (True)) "
        "(data List (Nil) (Cons head tail)) "
        "(data Fault (TypeError) (MatchFailure) (OutOfFuel))";
    SxVec all_decls = { NULL, 0, 0 };
    SxVec bdecls = { NULL, 0, 0 };
    read_source(builtin, strlen(builtin), &bdecls);
    for (size_t i = 0; i < bdecls.len; i++) sxvec_push(&all_decls, bdecls.items[i]);

    for (int f = 0; f < nfiles && !g_static_err; f++) {
        char *buf = NULL;
        size_t len = 0;
        if (!read_entire_file(files[f], &buf, &len)) {
            static_fail("cannot read source file");
            break;
        }
        SxVec fdecls = { NULL, 0, 0 };
        if (read_source(buf, len, &fdecls)) {
            for (size_t i = 0; i < fdecls.len; i++) sxvec_push(&all_decls, fdecls.items[i]);
        }
        free(fdecls.items);
        free(buf);
    }

    /* Pass 1: Declare all data types, constructors, and globals */
    for (size_t i = 0; i < all_decls.len && !g_static_err; i++) {
        declare_top(&all_decls.items[i]);
    }

    /* Pass 2: Desugar, static-check, and compile every global into flat g_bc[] */
    for (uint32_t gid = 0; gid < g_nglobals && !g_static_err; gid++) {
        uint32_t gsym = g_globals[gid].name_sym;
        uint32_t *ps = NULL, plen = 0;
        if (!check_params(&g_decls[gsym].raw_params, &ps, &plen)) break;
        Sx dbody = desugar(g_decls[gsym].raw_body);
        if (g_static_err) { free(ps); break; }
        g_globals[gid].entry_pc = g_nbc;
        compile_expr(&dbody, ps, plen);
        bc_emit(BC_RET);
        free(ps);
        flush_deferred_lambdas();
    }

    /* Parse --args / --args-file and optional --json-file */
    char *af_buf = NULL;
    size_t af_len = 0;
    if (!g_static_err && args_file) {
        if (!read_entire_file(args_file, &af_buf, &af_len)) static_fail("cannot read args-file");
        else args_text = af_buf;
    }
    SxVec arg_forms = { NULL, 0, 0 };
    if (!g_static_err) {
        read_source(args_text, args_file ? af_len : strlen(args_text), &arg_forms);
    }
    Val *call_args = (Val *)xmalloc((arg_forms.len + 2) * sizeof(Val));
    uint32_t ncall_args = 0;
    for (size_t i = 0; i < arg_forms.len && !g_static_err; i++) {
        Sx da = desugar(arg_forms.items[i]);
        if (g_static_err) break;
        /* Also run compile_expr into scratch state? No: eval_const_arg checks C-11 closed constant values,
         * but note interp.py runs check_expr(prog, desugar(f), []) first so e.g. (+ 1 2) fails C-11 while
         * (Unknown 1) fails check_expr; both produce (static-error)! */
        if (!eval_const_arg(&da, &call_args[ncall_args])) break;
        ncall_args++;
    }
    if (!g_static_err && json_file) {
        char *jbuf = NULL;
        size_t jlen = 0;
        if (!read_entire_file(json_file, &jbuf, &jlen)) {
            static_fail("cannot read json-file");
        } else {
            call_args[ncall_args++] = parse_json_file_bytes((const unsigned char *)jbuf, jlen);
            free(jbuf);
        }
    }

    uint32_t entry_sym = intern_cstr(call_fn);
    ensure_decls();
    if (!g_static_err) {
        if (g_decls[entry_sym].kind != DECL_GLOBAL || g_decls[entry_sym].arity != ncall_args) {
            static_fail("bad entry call");
        }
    }

    if (g_static_err) {
        fprintf(stderr, "%s\n", g_err_msg);
        puts("(static-error)");
        free(call_args);
        free(af_buf);
        free(files);
        return 0;
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    VmResult res = vm_exec(g_decls[entry_sym].aux_id, call_args, ncall_args, fuel);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (show_time) {
        double dt = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
        fprintf(stderr, "eval-seconds %.6f\n", dt);
    }

    if (res.is_abort) {
        fputs("(abort ", stdout);
        print_val(res.v1);
        fputc(' ', stdout);
        print_val(res.v2);
        puts(")");
    } else {
        fputs("(value ", stdout);
        print_val(res.v1);
        puts(")");
    }

    free(call_args);
    free(af_buf);
    free(files);
    return 0;
}
