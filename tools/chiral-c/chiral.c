#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _DEFAULT_SOURCE
#endif

#include "chiral.h"
#include "ntt_tables.h"
#include "sha3.h"
#include <stdlib.h>
#include <string.h>
#if !defined(__APPLE__) && !defined(__FreeBSD__) && !defined(__OpenBSD__) && !defined(__NetBSD__)
#include <unistd.h>
#endif

/* Note on C99 target assumptions:
 *   Montgomery/Barrett helpers assume two's-complement signed integers with arithmetic
 *   right shift (standard across arm64, x86-64, riscv64, and mandatory since C23). */

static void chiral_secure_zero(void *ptr, size_t len) {
    volatile uint8_t *p = (volatile uint8_t *)ptr;
    while (len--) {
        *p++ = 0U;
    }
}

/* ISO C99 value barriers to discourage compilers from turning secret bitmasks into branches. */
static inline uint32_t ct_barrier_u32(uint32_t x) {
    volatile uint32_t v = x;
    return v;
}

static inline uint8_t ct_barrier_u8(uint8_t x) {
    volatile uint8_t v = x;
    return v;
}

static int chiral_os_random(uint8_t *buf, size_t len) {
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    arc4random_buf(buf, len);
    return 0;
#else
    return (getentropy(buf, len) == 0) ? 0 : -1;
#endif
}

/* Precomputed Barrett and division constants for q = 5419 and q = 6337:
 *   q = 5419: floor(2^48 / 5419) = 51942235968, offset = 7382 * 5419 = 40003058
 *   q = 6337: floor(2^48 / 6337) = 44417701863, offset = 6313 * 6337 = 40005481
 */
static const chiral_params PARAMS_TABLE[CHIRAL_PARAM_COUNT] = {
    {
        CHIRAL_753, "Chiral-753", 3, 5419, 0, 0, 11, 5,
        51942235968ULL, 51942235969ULL, 40003058LL,
        32 + 3 * CHIRAL_POLY13_BYTES,                    /* pk = 1256 B */
        3 * CHIRAL_N + (32 + 3 * CHIRAL_POLY13_BYTES) + 64, /* sk = 2073 B */
        1036 + 157, 1036, 157                            /* ct = 1193 B */
    },
    {
        CHIRAL_1004, "Chiral-1004", 4, 6337, 0, 0, 11, 5,
        44417701863ULL, 44417701864ULL, 40005481LL,
        32 + 4 * CHIRAL_POLY13_BYTES,                    /* pk = 1664 B */
        4 * CHIRAL_N + (32 + 4 * CHIRAL_POLY13_BYTES) + 64, /* sk = 2732 B */
        1381 + 157, 1381, 157                            /* ct = 1538 B */
    },
    {
        CHIRAL_1255, "Chiral-1255", 5, 6337, 0, 0, 11, 5,
        44417701863ULL, 44417701864ULL, 40005481LL,
        32 + 5 * CHIRAL_POLY13_BYTES,                    /* pk = 2072 B */
        5 * CHIRAL_N + (32 + 5 * CHIRAL_POLY13_BYTES) + 64, /* sk = 3391 B */
        1726 + 157, 1726, 157                            /* ct = 1883 B */
    },
    {
        CHIRAL_ZF_753, "Chiral-ZF-753", 3, 6337, 87, 1, 13, 13,
        44417701863ULL, 44417701864ULL, 40005481LL,
        32 + 3 * CHIRAL_POLY13_BYTES,                    /* pk = 1256 B */
        3 * CHIRAL_N + (32 + 3 * CHIRAL_POLY13_BYTES) + 64, /* sk = 2073 B */
        4 * CHIRAL_POLY13_BYTES, 3 * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES /* ct = 1632 B */
    },
    {
        CHIRAL_ZF_1004, "Chiral-ZF-1004", 4, 6337, 65, 1, 13, 13,
        44417701863ULL, 44417701864ULL, 40005481LL,
        32 + 4 * CHIRAL_POLY13_BYTES,                    /* pk = 1664 B */
        4 * CHIRAL_N + (32 + 4 * CHIRAL_POLY13_BYTES) + 64, /* sk = 2732 B */
        5 * CHIRAL_POLY13_BYTES, 4 * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES /* ct = 2040 B */
    },
    {
        CHIRAL_ZF_1255, "Chiral-ZF-1255", 5, 6337, 52, 1, 13, 13,
        44417701863ULL, 44417701864ULL, 40005481LL,
        32 + 5 * CHIRAL_POLY13_BYTES,                    /* pk = 2072 B */
        5 * CHIRAL_N + (32 + 5 * CHIRAL_POLY13_BYTES) + 64, /* sk = 3391 B */
        6 * CHIRAL_POLY13_BYTES, 5 * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES /* ct = 2448 B */
    }
};

const chiral_params *chiral_get_params(chiral_param_id id) {
    if ((unsigned int)id >= (unsigned int)CHIRAL_PARAM_COUNT) return NULL;
    return &PARAMS_TABLE[id];
}

/* =========================================================================
 * Constant-Time Modular Arithmetic (ZERO division instructions)
 * ========================================================================= */

static inline int32_t mont_reduce(int64_t a) {
    uint32_t tu = (uint32_t)a * NTT_QINV;
    int32_t t;
    memcpy(&t, &tu, sizeof(t));
    return (int32_t)((a - (int64_t)t * (int64_t)NTT_Q) >> 32);
}

static inline int32_t barrett_Q(int32_t a) {
    int64_t t = ((int64_t)a * NTT_BARRETT_M) >> 50;
    return (int32_t)((int64_t)a - t * (int64_t)NTT_Q);
}

static inline int32_t center_Q(int32_t r) {
    int32_t mask_hi = -(int32_t)((uint32_t)(NTT_Q_HALF - r) >> 31);
    r -= NTT_Q & mask_hi;
    int32_t mask_lo = -(int32_t)((uint32_t)(r + NTT_Q_HALF) >> 31);
    r += NTT_Q & mask_lo;
    return r;
}

uint16_t chiral_barrett_mod_q(const chiral_params *p, int32_t x) {
    uint64_t u = (uint64_t)((int64_t)x + p->barrett_off);
    uint64_t t = (u * p->barrett_m48) >> 48;
    uint32_t r = (uint32_t)(u - t * (uint64_t)p->q);
    /* r is strictly in [0, 2*q - 1]; one constant-time conditional subtract: */
    uint32_t diff = r - (uint32_t)p->q;
    uint32_t borrow = diff >> 31; /* 1 if r < q else 0 */
    uint32_t mask = 0U - borrow;  /* 0xFFFFFFFF if r < q else 0 */
    return (uint16_t)((r & mask) | (diff & ~mask));
}

int16_t chiral_center_q(const chiral_params *p, uint16_t x) {
    int32_t half = (int32_t)(p->q >> 1);
    int32_t r = (int32_t)x;
    int32_t mask = -(int32_t)((uint32_t)(half - r) >> 31);
    return (int16_t)(r - ((int32_t)p->q & mask));
}

uint16_t chiral_compress(const chiral_params *p, uint16_t x, unsigned int d) {
    uint64_t num = ((uint64_t)x << d) + (uint64_t)(p->q >> 1);
    uint64_t quo = (num * p->div_m48) >> 48;
    return (uint16_t)(quo & ((1ULL << d) - 1ULL));
}

uint16_t chiral_decompress(const chiral_params *p, uint16_t y, unsigned int d) {
    return (uint16_t)(((uint32_t)p->q * (uint32_t)y + (1U << (d - 1U))) >> d);
}

/* =========================================================================
 * Single 512-Point Negacyclic NTT + Exact 2-Term Trinomial Fold
 * ========================================================================= */

static void ntt512_fwd(int32_t a[NTT_N]) {
    size_t k = 1;
    for (size_t len = 256; len >= 1; len >>= 1) {
        for (size_t start = 0; start < NTT_N; start += 2 * len) {
            int32_t zeta = NTT_ZETAS[k++];
            for (size_t j = start; j < start + len; j++) {
                int32_t t = mont_reduce((int64_t)zeta * (int64_t)a[j + len]);
                a[j + len] = a[j] - t;
                a[j] = a[j] + t;
            }
        }
    }
    for (size_t i = 0; i < NTT_N; i++) {
        a[i] = barrett_Q(a[i]);
    }
}

static void ntt512_inv_centered(int32_t a[NTT_N]) {
    size_t k = 1;
    for (size_t len = 1; len <= 256; len <<= 1) {
        for (size_t start = 0; start < NTT_N; start += 2 * len) {
            int32_t zeta = NTT_INV_ZETAS[k++];
            for (size_t j = start; j < start + len; j++) {
                int32_t t = a[j];
                a[j] = t + a[j + len];
                a[j + len] = mont_reduce((int64_t)zeta * (int64_t)(t - a[j + len]));
            }
        }
        if (len == 16) {
            for (size_t i = 0; i < NTT_N; i++) {
                a[i] = barrett_Q(a[i]);
            }
        }
    }
    for (size_t i = 0; i < NTT_N; i++) {
        a[i] = center_Q(mont_reduce((int64_t)NTT_FINV * (int64_t)a[i]));
    }
}

/* Exact 2-term balanced-trinomial fold matching Lean's `balFold 251 96`:
 *   k in [0, 95]:    h[k] + h[251 + k] + h[406 + k]
 *   k in [96, 191]:  h[k] + h[251 + k] + h[155 + k] + h[310 + k]
 *   k in [192, 250]: h[k] + h[251 + k] + h[155 + k]
 * Adds optional small error e[k] (NULL for none) and reduces mod q in constant time. */
static void fold_and_mod_q(const chiral_params *p,
                           uint16_t out[CHIRAL_N],
                           const int32_t h[NTT_N],
                           const int8_t *add_err) {
    for (size_t k = 0; k < 96; k++) {
        int32_t s = h[k] + h[251 + k] + h[406 + k];
        if (add_err) s += (int32_t)add_err[k];
        out[k] = chiral_barrett_mod_q(p, s);
    }
    for (size_t k = 96; k < 192; k++) {
        int32_t s = h[k] + h[251 + k] + h[155 + k] + h[310 + k];
        if (add_err) s += (int32_t)add_err[k];
        out[k] = chiral_barrett_mod_q(p, s);
    }
    for (size_t k = 192; k < 251; k++) {
        int32_t s = h[k] + h[251 + k] + h[155 + k];
        if (add_err) s += (int32_t)add_err[k];
        out[k] = chiral_barrett_mod_q(p, s);
    }
}

static void poly_to_ntt_i16(int32_t dst[NTT_N], const int16_t src[CHIRAL_N]) {
    for (size_t i = 0; i < CHIRAL_N; i++) dst[i] = (int32_t)src[i];
    memset(dst + CHIRAL_N, 0, (NTT_N - CHIRAL_N) * sizeof(int32_t));
    ntt512_fwd(dst);
}

static void poly_to_ntt_i8(int32_t dst[NTT_N], const int8_t src[CHIRAL_N]) {
    for (size_t i = 0; i < CHIRAL_N; i++) dst[i] = (int32_t)src[i];
    memset(dst + CHIRAL_N, 0, (NTT_N - CHIRAL_N) * sizeof(int32_t));
    ntt512_fwd(dst);
}

static void ntt_mac_acc(int64_t acc[NTT_N], const int32_t a[NTT_N], const int32_t b[NTT_N]) {
    for (size_t i = 0; i < NTT_N; i++) {
        acc[i] += (int64_t)a[i] * (int64_t)b[i];
    }
}

static void ntt_acc_finish(int32_t out[NTT_N], const int64_t acc[NTT_N]) {
    for (size_t i = 0; i < NTT_N; i++) {
        out[i] = mont_reduce(acc[i]);
    }
    ntt512_inv_centered(out);
}

void chiral_ring_mul(const chiral_params *p,
                     uint16_t out[CHIRAL_N],
                     const int16_t a[CHIRAL_N],
                     const int8_t b[CHIRAL_N]) {
    int32_t ah[NTT_N], bh[NTT_N];
    int64_t acc[NTT_N];
    poly_to_ntt_i16(ah, a);
    poly_to_ntt_i8(bh, b);
    for (size_t i = 0; i < NTT_N; i++) {
        acc[i] = (int64_t)ah[i] * (int64_t)bh[i];
    }
    ntt_acc_finish(ah, acc);
    fold_and_mod_q(p, out, ah, NULL);
}

/* =========================================================================
 * Constant-Time Bit Packing & Unpacking (ZERO divisions)
 * ========================================================================= */

static void pack_bits(uint8_t *out, size_t out_len,
                      const uint16_t *in, size_t count, unsigned int bits) {
    uint32_t acc = 0;
    unsigned int acc_bits = 0;
    size_t pos = 0;
    uint32_t mask = (1U << bits) - 1U;
    for (size_t i = 0; i < count; i++) {
        acc |= ((uint32_t)in[i] & mask) << acc_bits;
        acc_bits += bits;
        while (acc_bits >= 8) {
            out[pos++] = (uint8_t)(acc & 0xFFU);
            acc >>= 8;
            acc_bits -= 8;
        }
    }
    if (acc_bits > 0) {
        out[pos++] = (uint8_t)(acc & 0xFFU);
    }
    while (pos < out_len) {
        out[pos++] = 0;
    }
}

static void unpack_bits(uint16_t *out, size_t count,
                        const uint8_t *in, size_t in_len, unsigned int bits) {
    uint32_t acc = 0;
    unsigned int acc_bits = 0;
    size_t pos = 0;
    uint32_t mask = (1U << bits) - 1U;
    for (size_t i = 0; i < count; i++) {
        while (acc_bits < bits) {
            uint8_t b = (pos < in_len) ? in[pos++] : 0;
            acc |= (uint32_t)b << acc_bits;
            acc_bits += 8;
        }
        out[i] = (uint16_t)(acc & mask);
        acc >>= bits;
        acc_bits -= bits;
    }
}

/* =========================================================================
 * Constant-Time Samplers (Public Matrix A, CBD eta=2, Ternary, Fixed-Weight)
 * ========================================================================= */

/* Sample uniform polynomial A[row][col] in [-(q-1)/2, (q-1)/2] from PUBLIC seed rho.
 * Rejection on public data leaks zero secret information (FIPS 203 SampleNTT). */
static void sample_matrix_poly_ntt(const chiral_params *p,
                                   int32_t a_hat[NTT_N],
                                   const uint8_t rho[32],
                                   uint8_t row, uint8_t col) {
    uint8_t ext[35];
    memcpy(ext, rho, 32);
    ext[32] = (uint8_t)p->id;
    ext[33] = row;
    ext[34] = col;

    keccak_state st;
    shake128_init(&st);
    keccak_absorb(&st, ext, sizeof(ext));
    keccak_finalize(&st, 0x1F);

    uint8_t buf[SHAKE128_RATE];
    size_t ctr = 0;
    while (ctr < CHIRAL_N) {
        keccak_squeeze(&st, buf, SHAKE128_RATE);
        for (size_t i = 0; i + 1 < SHAKE128_RATE && ctr < CHIRAL_N; i += 2) {
            uint16_t val = (uint16_t)(((uint16_t)buf[i] | ((uint16_t)buf[i + 1] << 8)) & 0x1FFFU);
            if (val < p->q) {
                a_hat[ctr++] = (int32_t)chiral_center_q(p, val);
            }
        }
    }
    memset(a_hat + CHIRAL_N, 0, (NTT_N - CHIRAL_N) * sizeof(int32_t));
    ntt512_fwd(a_hat);
}

/* Constant-time CBD eta=2 sampler: outputs coefficients in {-2, -1, 0, 1, 2}. */
static void sample_cbd2(int8_t out[CHIRAL_N], const uint8_t seed[32], uint8_t nonce) {
    uint8_t ext[33];
    memcpy(ext, seed, 32);
    ext[32] = nonce;
    uint8_t buf[126];
    shake256(buf, sizeof(buf), ext, sizeof(ext));
    for (size_t i = 0; i < 125; i++) {
        uint8_t b = buf[i];
        int8_t a0 = (int8_t)((b & 1U) + ((b >> 1) & 1U));
        int8_t b0 = (int8_t)(((b >> 2) & 1U) + ((b >> 3) & 1U));
        int8_t a1 = (int8_t)(((b >> 4) & 1U) + ((b >> 5) & 1U));
        int8_t b1 = (int8_t)(((b >> 6) & 1U) + ((b >> 7) & 1U));
        out[2 * i]     = (int8_t)(a0 - b0);
        out[2 * i + 1] = (int8_t)(a1 - b1);
    }
    uint8_t last = buf[125];
    out[250] = (int8_t)(((last & 1U) + ((last >> 1) & 1U)) -
                        (((last >> 2) & 1U) + ((last >> 3) & 1U)));
}

/* Constant-time uniform ternary sampler in {-1, 0, 1} (statistical distance < 2^-32/coeff). */
static void sample_ternary_err(int8_t out[CHIRAL_N], const uint8_t seed[32], uint8_t nonce) {
    uint8_t ext[33];
    memcpy(ext, seed, 32);
    ext[32] = nonce;
    uint8_t buf[CHIRAL_N * 4];
    shake256(buf, sizeof(buf), ext, sizeof(ext));
    for (size_t i = 0; i < CHIRAL_N; i++) {
        uint32_t u = ((uint32_t)buf[4 * i])
                   | ((uint32_t)buf[4 * i + 1] << 8)
                   | ((uint32_t)buf[4 * i + 2] << 16)
                   | ((uint32_t)buf[4 * i + 3] << 24);
        uint32_t t = (uint32_t)(((uint64_t)u * 3ULL) >> 32); /* in {0, 1, 2} */
        out[i] = (int8_t)((int32_t)t - 1);
    }
}

/* Constant-time data-oblivious Batcher odd-even mergesort (DJB uint32_sort). */
static inline void ct_minmax_u32(uint32_t *a_ptr, uint32_t *b_ptr) {
    uint32_t a = *a_ptr;
    uint32_t b = *b_ptr;
    uint32_t lt = (uint32_t)(((uint64_t)b - (uint64_t)a) >> 63); /* 1 iff b < a */
    uint32_t mask = ct_barrier_u32(0U - lt);
    uint32_t diff = (a ^ b) & mask;
    *a_ptr = a ^ diff;
    *b_ptr = b ^ diff;
}

static void ct_uint32_sort(uint32_t *x, size_t n) {
    size_t top, p, q, r, i;
    if (n < 2) return;
    top = 1;
    while (top < n - top) top += top;
    for (p = top; p > 0; p >>= 1) {
        for (i = 0; i < n - p; i++) {
            if (!(i & p)) {
                ct_minmax_u32(&x[i], &x[i + p]);
            }
        }
        i = 0;
        for (q = top; q > p; q >>= 1) {
            for (; i < n - q; i++) {
                if (!(i & p)) {
                    uint32_t a = x[i + p];
                    for (r = q; r > p; r >>= 1) {
                        uint32_t b = x[i + r];
                        ct_minmax_u32(&a, &b);
                        x[i + r] = b;
                    }
                    x[i + p] = a;
                }
            }
        }
    }
}

/* Constant-time fixed-weight ternary sampler: exact weight w in {-1, 0, 1}^251.
 * Note: As in Streamlined NTRU Prime, embedding the 2-bit symbol code beneath a 30-bit random
 * sort key preserves exact weight w deterministically with a tie-collision probability
 * <= C(251, 2) / 2^30 ~ 2^{-15.1} per polynomial (negligible Renyi-divergence security loss). */
static void sample_fixed_weight_ternary(int8_t out[CHIRAL_N], uint16_t w,
                                        const uint8_t seed[32], uint8_t nonce) {
    uint8_t ext[33];
    memcpy(ext, seed, 32);
    ext[32] = nonce;
    uint8_t buf[CHIRAL_N * 4];
    shake256(buf, sizeof(buf), ext, sizeof(ext));

    uint32_t keys[CHIRAL_N];
    for (size_t i = 0; i < CHIRAL_N; i++) {
        uint32_t u = ((uint32_t)buf[4 * i])
                   | ((uint32_t)buf[4 * i + 1] << 8)
                   | ((uint32_t)buf[4 * i + 2] << 16)
                   | ((uint32_t)buf[4 * i + 3] << 24);
        /* Public loop index i < w determines count of non-zero entries: */
        uint32_t code = (i < (size_t)w) ? (1U + (u & 1U)) : 0U; /* 1 => +1, 2 => -1, 0 => 0 */
        keys[i] = (u & ~3U) | code;
    }
    ct_uint32_sort(keys, CHIRAL_N);
    for (size_t i = 0; i < CHIRAL_N; i++) {
        uint32_t code = keys[i] & 3U;
        int32_t pos = (int32_t)(code & 1U);
        int32_t neg = (int32_t)((code >> 1) & 1U);
        out[i] = (int8_t)(pos - neg);
    }
    chiral_secure_zero(ext, sizeof(ext));
    chiral_secure_zero(buf, sizeof(buf));
    chiral_secure_zero(keys, sizeof(keys));
}

/* =========================================================================
 * CPA-PKE Core (Zero-Inversion Module-LWE over Z_q[t]/(t^251 - t^96 - 1))
 * ========================================================================= */

static void pke_keygen(const chiral_params *p,
                       uint8_t *pk,
                       int8_t *sk_s,
                       const uint8_t seed[32]) {
    uint8_t in[33], buf[64];
    memcpy(in, seed, 32);
    in[32] = (uint8_t)p->id;
    sha3_512(buf, in, sizeof(in));
    const uint8_t *rho = buf;
    const uint8_t *sigma = buf + 32;

    memcpy(pk, rho, 32);

    int32_t s_hat[CHIRAL_K_MAX][NTT_N];
    uint8_t nonce = 0;
    for (size_t j = 0; j < p->k; j++) {
        int8_t *sj = sk_s + j * CHIRAL_N;
        if (p->is_zf) {
            sample_fixed_weight_ternary(sj, p->w, sigma, nonce++);
        } else {
            sample_cbd2(sj, sigma, nonce++);
        }
        poly_to_ntt_i8(s_hat[j], sj);
    }

    int32_t a_hat[NTT_N];
    int32_t out_ntt[NTT_N];
    int64_t acc[NTT_N];
    int8_t e_poly[CHIRAL_N];
    uint16_t t_poly[CHIRAL_N];

    for (size_t i = 0; i < p->k; i++) {
        memset(acc, 0, sizeof(acc));
        for (size_t j = 0; j < p->k; j++) {
            sample_matrix_poly_ntt(p, a_hat, rho, (uint8_t)i, (uint8_t)j);
            ntt_mac_acc(acc, a_hat, s_hat[j]);
        }
        ntt_acc_finish(out_ntt, acc);
        if (p->is_zf) {
            sample_ternary_err(e_poly, sigma, nonce++);
        } else {
            sample_cbd2(e_poly, sigma, nonce++);
        }
        fold_and_mod_q(p, t_poly, out_ntt, e_poly);
        pack_bits(pk + 32 + i * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES,
                  t_poly, CHIRAL_N, 13);
    }
    chiral_secure_zero(in, sizeof(in));
    chiral_secure_zero(buf, sizeof(buf));
    chiral_secure_zero(s_hat, sizeof(s_hat));
    chiral_secure_zero(out_ntt, sizeof(out_ntt));
    chiral_secure_zero(acc, sizeof(acc));
    chiral_secure_zero(e_poly, sizeof(e_poly));
}

int chiral_pk_validate(const chiral_params *p, const uint8_t *pk) {
    uint16_t t_raw[CHIRAL_N];
    uint32_t bad = 0;
    for (size_t i = 0; i < p->k; i++) {
        const uint8_t *poly_bytes = pk + 32 + i * CHIRAL_POLY13_BYTES;
        /* Unused MSB padding bit in 408-byte packing (251 * 13 = 3263 bits, 408 * 8 = 3264 bits): */
        bad |= (uint32_t)(poly_bytes[CHIRAL_POLY13_BYTES - 1] & 0x80U);
        unpack_bits(t_raw, CHIRAL_N, poly_bytes, CHIRAL_POLY13_BYTES, 13);
        for (size_t c = 0; c < CHIRAL_N; c++) {
            /* Reject if t_raw[c] >= p->q */
            bad |= (uint32_t)(t_raw[c] >= p->q);
        }
    }
    return bad ? -1 : 0;
}

void chiral_pke_encrypt(const chiral_params *p,
                        uint8_t *ct,
                        const uint8_t *pk,
                        const uint8_t msg[32],
                        const uint8_t r_seed[32]) {
    const uint8_t *rho = pk;
    int32_t r_hat[CHIRAL_K_MAX][NTT_N];
    int8_t r_poly[CHIRAL_N];
    uint8_t nonce = 0;

    for (size_t i = 0; i < p->k; i++) {
        if (p->is_zf) {
            sample_fixed_weight_ternary(r_poly, p->w, r_seed, nonce++);
        } else {
            sample_cbd2(r_poly, r_seed, nonce++);
        }
        poly_to_ntt_i8(r_hat[i], r_poly);
    }

    int32_t a_hat[NTT_N];
    int32_t out_ntt[NTT_N];
    int64_t acc[NTT_N];
    int8_t e_poly[CHIRAL_N];
    uint16_t u_all[CHIRAL_K_MAX * CHIRAL_N];

    /* Compute u = A^T * r + e1 */
    for (size_t j = 0; j < p->k; j++) {
        memset(acc, 0, sizeof(acc));
        for (size_t i = 0; i < p->k; i++) {
            sample_matrix_poly_ntt(p, a_hat, rho, (uint8_t)i, (uint8_t)j);
            ntt_mac_acc(acc, a_hat, r_hat[i]);
        }
        ntt_acc_finish(out_ntt, acc);
        if (p->is_zf) {
            sample_ternary_err(e_poly, r_seed, nonce++);
        } else {
            sample_cbd2(e_poly, r_seed, nonce++);
        }
        uint16_t *uj = u_all + j * CHIRAL_N;
        fold_and_mod_q(p, uj, out_ntt, e_poly);
        if (!p->is_zf) {
            for (size_t c = 0; c < CHIRAL_N; c++) {
                uj[c] = chiral_compress(p, uj[c], p->du);
            }
        }
    }

    /* Pack u into ct */
    if (p->is_zf) {
        for (size_t j = 0; j < p->k; j++) {
            pack_bits(ct + j * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES,
                      u_all + j * CHIRAL_N, CHIRAL_N, 13);
        }
    } else {
        pack_bits(ct, p->ct_u_bytes, u_all, (size_t)p->k * CHIRAL_N, p->du);
    }

    /* Compute v = t^T * r + e2 + ((q + 1)/2) * msg */
    memset(acc, 0, sizeof(acc));
    uint16_t t_raw[CHIRAL_N];
    int16_t t_cent[CHIRAL_N];
    for (size_t i = 0; i < p->k; i++) {
        unpack_bits(t_raw, CHIRAL_N, pk + 32 + i * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES, 13);
        for (size_t c = 0; c < CHIRAL_N; c++) {
            uint16_t tm = chiral_barrett_mod_q(p, (int32_t)t_raw[c]);
            t_cent[c] = chiral_center_q(p, tm);
        }
        poly_to_ntt_i16(a_hat, t_cent);
        ntt_mac_acc(acc, a_hat, r_hat[i]);
    }
    ntt_acc_finish(out_ntt, acc);
    if (p->is_zf) {
        sample_ternary_err(e_poly, r_seed, nonce++);
    } else {
        sample_cbd2(e_poly, r_seed, nonce++);
    }

    uint16_t v_poly[CHIRAL_N];
    fold_and_mod_q(p, v_poly, out_ntt, e_poly);

    int32_t half_up = (int32_t)((p->q + 1U) >> 1);
    for (size_t c = 0; c < CHIRAL_N; c++) {
        int32_t bit = (int32_t)((msg[c >> 3] >> (c & 7U)) & 1U);
        int32_t val = (int32_t)v_poly[c] + (half_up & (-bit));
        v_poly[c] = chiral_barrett_mod_q(p, val);
        if (!p->is_zf) {
            v_poly[c] = chiral_compress(p, v_poly[c], p->dv);
        }
    }

    pack_bits(ct + p->ct_u_bytes, p->ct_v_bytes, v_poly, CHIRAL_N, p->dv);
    chiral_secure_zero(r_hat, sizeof(r_hat));
    chiral_secure_zero(r_poly, sizeof(r_poly));
    chiral_secure_zero(out_ntt, sizeof(out_ntt));
    chiral_secure_zero(acc, sizeof(acc));
    chiral_secure_zero(e_poly, sizeof(e_poly));
}

void chiral_pke_decrypt(const chiral_params *p,
                        uint8_t msg_out[32],
                        const uint8_t *ct,
                        const int8_t *sk_s) {
    uint16_t u_raw[CHIRAL_K_MAX * CHIRAL_N];
    if (p->is_zf) {
        for (size_t j = 0; j < p->k; j++) {
            unpack_bits(u_raw + j * CHIRAL_N, CHIRAL_N,
                        ct + j * CHIRAL_POLY13_BYTES, CHIRAL_POLY13_BYTES, 13);
        }
    } else {
        unpack_bits(u_raw, (size_t)p->k * CHIRAL_N, ct, p->ct_u_bytes, p->du);
    }

    int32_t u_hat[NTT_N], s_hat[NTT_N];
    int64_t acc[NTT_N];
    int16_t u_cent[CHIRAL_N];
    memset(acc, 0, sizeof(acc));

    for (size_t j = 0; j < p->k; j++) {
        const uint16_t *uj = u_raw + j * CHIRAL_N;
        for (size_t c = 0; c < CHIRAL_N; c++) {
            uint16_t uq = p->is_zf
                ? chiral_barrett_mod_q(p, (int32_t)uj[c])
                : chiral_decompress(p, uj[c], p->du);
            u_cent[c] = chiral_center_q(p, uq);
        }
        poly_to_ntt_i16(u_hat, u_cent);
        poly_to_ntt_i8(s_hat, sk_s + j * CHIRAL_N);
        ntt_mac_acc(acc, u_hat, s_hat);
    }
    ntt_acc_finish(u_hat, acc);

    uint16_t su_poly[CHIRAL_N];
    fold_and_mod_q(p, su_poly, u_hat, NULL);

    uint16_t v_raw[CHIRAL_N];
    unpack_bits(v_raw, CHIRAL_N, ct + p->ct_u_bytes, p->ct_v_bytes, p->dv);

    memset(msg_out, 0, 32);
    for (size_t c = 0; c < CHIRAL_N; c++) {
        uint16_t vq = p->is_zf
            ? chiral_barrett_mod_q(p, (int32_t)v_raw[c])
            : chiral_decompress(p, v_raw[c], p->dv);
        uint16_t d = chiral_barrett_mod_q(p, (int32_t)vq - (int32_t)su_poly[c]);
        uint16_t bit = chiral_compress(p, d, 1);
        msg_out[c >> 3] |= (uint8_t)(bit << (c & 7U));
    }
    chiral_secure_zero(s_hat, sizeof(s_hat));
    chiral_secure_zero(u_hat, sizeof(u_hat));
    chiral_secure_zero(acc, sizeof(acc));
    chiral_secure_zero(su_poly, sizeof(su_poly));
}

/* =========================================================================
 * IND-CCA2 FO-KEM (Kyber-R3 / HHK FO^{not-perp} with suite-ID separation
 * and constant-time implicit rejection)
 * ========================================================================= */

void chiral_keygen_derand(const chiral_params *p,
                          uint8_t *pk,
                          uint8_t *sk,
                          const uint8_t coins[64]) {
    size_t s_bytes = (size_t)p->k * CHIRAL_N;
    pke_keygen(p, pk, (int8_t *)sk, coins);
    memcpy(sk + s_bytes, pk, p->pk_bytes);
    sha3_256(sk + s_bytes + p->pk_bytes, pk, p->pk_bytes);
    memcpy(sk + s_bytes + p->pk_bytes + 32, coins + 32, 32);
}

int chiral_encaps_derand(const chiral_params *p,
                         uint8_t *ct,
                         uint8_t ss[CHIRAL_SS_BYTES],
                         const uint8_t *pk,
                         const uint8_t msg_coins[32]) {
    if (chiral_pk_validate(p, pk) != 0) {
        memset(ct, 0, p->ct_bytes);
        memset(ss, 0, CHIRAL_SS_BYTES);
        return -1;
    }

    uint8_t m[32];
    memcpy(m, msg_coins, 32);
    m[31] &= 0x07U; /* Exact 251-bit message space */

    uint8_t buf[65], kr[64];
    buf[0] = (uint8_t)p->id;
    memcpy(buf + 1, m, 32);
    sha3_256(buf + 33, pk, p->pk_bytes);
    sha3_512(kr, buf, 65);

    chiral_pke_encrypt(p, ct, pk, m, kr + 32);

    uint8_t kdf_in[65];
    kdf_in[0] = (uint8_t)p->id;
    memcpy(kdf_in + 1, kr, 32);
    sha3_256(kdf_in + 33, ct, p->ct_bytes);
    shake256(ss, CHIRAL_SS_BYTES, kdf_in, 65);

    chiral_secure_zero(m, sizeof(m));
    chiral_secure_zero(buf, sizeof(buf));
    chiral_secure_zero(kr, sizeof(kr));
    chiral_secure_zero(kdf_in, sizeof(kdf_in));
    return 0;
}

void chiral_decaps(const chiral_params *p,
                   uint8_t ss[CHIRAL_SS_BYTES],
                   const uint8_t *ct,
                   const uint8_t *sk) {
    size_t s_bytes = (size_t)p->k * CHIRAL_N;
    const int8_t  *sk_s = (const int8_t *)sk;
    const uint8_t *pk   = sk + s_bytes;
    const uint8_t *h_pk = pk + p->pk_bytes;
    const uint8_t *z    = h_pk + 32;

    uint8_t m_prime[32];
    chiral_pke_decrypt(p, m_prime, ct, sk_s);

    uint8_t buf[65], kr[64];
    buf[0] = (uint8_t)p->id;
    memcpy(buf + 1, m_prime, 32);
    memcpy(buf + 33, h_pk, 32);
    sha3_512(kr, buf, 65);

    uint8_t ct_prime[6 * CHIRAL_POLY13_BYTES]; /* >= max ct_bytes (2448) */
    chiral_pke_encrypt(p, ct_prime, pk, m_prime, kr + 32);

    /* Constant-time ciphertext equality check */
    uint32_t diff = 0;
    for (size_t i = 0; i < p->ct_bytes; i++) {
        diff |= (uint32_t)(ct[i] ^ ct_prime[i]);
    }
    uint32_t fail_bit = (diff | (0U - diff)) >> 31; /* 1 if ct != ct_prime else 0 */
    uint8_t fail_mask = ct_barrier_u8((uint8_t)(0U - fail_bit)); /* 0xFF on mismatch, 0x00 on match */

    /* Compute both real shared secret and implicit-rejection secret unconditionally */
    uint8_t kdf_ok[65], ss_ok[32], ss_rej[32];
    kdf_ok[0] = (uint8_t)p->id;
    memcpy(kdf_ok + 1, kr, 32);
    sha3_256(kdf_ok + 33, ct, p->ct_bytes);
    shake256(ss_ok, 32, kdf_ok, 65);

    uint8_t id_byte = (uint8_t)p->id;
    keccak_state rej_st;
    shake256_init(&rej_st);
    keccak_absorb(&rej_st, &id_byte, 1);
    keccak_absorb(&rej_st, z, 32);
    keccak_absorb(&rej_st, ct, p->ct_bytes);
    keccak_finalize(&rej_st, 0x1F);
    keccak_squeeze(&rej_st, ss_rej, 32);

    for (size_t i = 0; i < CHIRAL_SS_BYTES; i++) {
        ss[i] = (uint8_t)((ss_ok[i] & (uint8_t)(~fail_mask)) | (ss_rej[i] & fail_mask));
    }

    chiral_secure_zero(m_prime, sizeof(m_prime));
    chiral_secure_zero(buf, sizeof(buf));
    chiral_secure_zero(kr, sizeof(kr));
    chiral_secure_zero(ct_prime, sizeof(ct_prime));
    chiral_secure_zero(kdf_ok, sizeof(kdf_ok));
    chiral_secure_zero(ss_ok, sizeof(ss_ok));
    chiral_secure_zero(ss_rej, sizeof(ss_rej));
    chiral_secure_zero(&rej_st, sizeof(rej_st));
}

int chiral_keygen(const chiral_params *p, uint8_t *pk, uint8_t *sk) {
    uint8_t coins[64];
    if (chiral_os_random(coins, sizeof(coins)) != 0) {
        return -1;
    }
    chiral_keygen_derand(p, pk, sk, coins);
    chiral_secure_zero(coins, sizeof(coins));
    return 0;
}

int chiral_encaps(const chiral_params *p,
                  uint8_t *ct,
                  uint8_t ss[CHIRAL_SS_BYTES],
                  const uint8_t *pk) {
    uint8_t msg_coins[32];
    if (chiral_os_random(msg_coins, sizeof(msg_coins)) != 0) {
        memset(ct, 0, p->ct_bytes);
        memset(ss, 0, CHIRAL_SS_BYTES);
        return -1;
    }
    int rc = chiral_encaps_derand(p, ct, ss, pk, msg_coins);
    chiral_secure_zero(msg_coins, sizeof(msg_coins));
    return rc;
}
