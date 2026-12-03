#ifndef CHIRAL_H
#define CHIRAL_H

#include <stddef.h>
#include <stdint.h>

#define CHIRAL_N 251
#define CHIRAL_A 96
#define CHIRAL_K_MAX 5
#define CHIRAL_POLY13_BYTES 408
#define CHIRAL_SS_BYTES 32
#define CHIRAL_SEED_BYTES 32

typedef enum {
    CHIRAL_753  = 0,
    CHIRAL_1004 = 1,
    CHIRAL_1255 = 2,
    CHIRAL_ZF_753    = 3,
    CHIRAL_ZF_1004   = 4,
    CHIRAL_ZF_1255   = 5,
    CHIRAL_PARAM_COUNT = 6
} chiral_param_id;

typedef struct {
    chiral_param_id id;
    const char *name;
    uint16_t k;
    uint16_t q;
    uint16_t w;           /* Fixed ternary weight for Chiral-ZF (0 for Chiral) */
    uint8_t  is_zf;       /* 0 = Chiral (CBD eta=2, compressed), 1 = Chiral-ZF (zero-failure) */
    uint8_t  du;          /* 11 for Chiral, 13 for Chiral-ZF */
    uint8_t  dv;          /* 5 for Chiral, 13 for Chiral-ZF */
    uint64_t barrett_m48; /* floor(2^48 / q) */
    uint64_t div_m48;     /* floor(2^48 / q) + 1 (exact constant-time compress) */
    int64_t  barrett_off; /* Multiple of q > 40,000,000 for unsigned Barrett */
    size_t   pk_bytes;
    size_t   sk_bytes;
    size_t   ct_bytes;
    size_t   ct_u_bytes;
    size_t   ct_v_bytes;
} chiral_params;

const chiral_params *chiral_get_params(chiral_param_id id);

/* Exact small-operand ring multiplication in Z_q[t]/(t^251 - t^96 - 1) via single 512-pt NTT
 * modulo Q = 16760833 + 2-term trinomial fold.
 * Preconditions (required to avoid wraparound mod Q/2 = 8,380,416):
 *   - a[i] centered in [-(q-1)/2, (q-1)/2] (max 3168 for q = 6337),
 *   - b[i] small in [-10, 10] (so 251 * 3168 * 10 = 7,951,680 < 8,380,416).
 * Output out is canonical in [0, q-1]. */
void chiral_ring_mul(const chiral_params *p,
                     uint16_t out[CHIRAL_N],
                     const int16_t a[CHIRAL_N],
                     const int8_t b[CHIRAL_N]);

/* Deterministic CPA-PKE (exposed for adversarial worst-case & cross-verification testing). */
void chiral_pke_encrypt(const chiral_params *p,
                        uint8_t *ct,
                        const uint8_t *pk,
                        const uint8_t msg[32],
                        const uint8_t r_seed[32]);

void chiral_pke_decrypt(const chiral_params *p,
                        uint8_t msg_out[32],
                        const uint8_t *ct,
                        const int8_t *sk_s);

/* Public-key canonicalization check (analogous to FIPS 203 Section 7.2):
 * Returns 0 iff every unpacked 13-bit coefficient is < p->q and every unused MSB padding
 * bit in the k packed 408-byte polynomials is 0; returns -1 otherwise. */
int chiral_pk_validate(const chiral_params *p, const uint8_t *pk);

/* IND-CCA2 Fujisaki-Okamoto KEM (Kyber-R3 / HHK FO^{not-perp} with suite-ID domain separation
 * and constant-time implicit rejection).
 * chiral_encaps_derand returns 0 on success, -1 if pk fails chiral_pk_validate (zeroing ct, ss). */
void chiral_keygen_derand(const chiral_params *p,
                          uint8_t *pk,
                          uint8_t *sk,
                          const uint8_t coins[64]);

int chiral_encaps_derand(const chiral_params *p,
                         uint8_t *ct,
                         uint8_t ss[CHIRAL_SS_BYTES],
                         const uint8_t *pk,
                         const uint8_t msg_coins[32]);

void chiral_decaps(const chiral_params *p,
                   uint8_t ss[CHIRAL_SS_BYTES],
                   const uint8_t *ct,
                   const uint8_t *sk);

/* Randomized KEM entry points backed by OS CSPRNG (arc4random_buf / getentropy).
 * Return 0 on success, -1 on RNG or public-key validation failure. */
int chiral_keygen(const chiral_params *p, uint8_t *pk, uint8_t *sk);
int chiral_encaps(const chiral_params *p,
                  uint8_t *ct,
                  uint8_t ss[CHIRAL_SS_BYTES],
                  const uint8_t *pk);

/* Constant-time helpers exposed for exhaustive unit testing.
 * Documented valid domains:
 *   - chiral_barrett_mod_q: x in [-40,000,000, +300,000,000] (KEM folded sums stay in [-3.18e7, +3.18e7]).
 *   - chiral_center_q:      x in [0, q-1].
 *   - chiral_compress:      x in [0, q-1], d in {1, 5, 11, 13}.
 *   - chiral_decompress:    y in [0, 2^d - 1], d in [1, 13]. */
uint16_t chiral_barrett_mod_q(const chiral_params *p, int32_t x);
int16_t  chiral_center_q(const chiral_params *p, uint16_t x);
uint16_t chiral_compress(const chiral_params *p, uint16_t x, unsigned int d);
uint16_t chiral_decompress(const chiral_params *p, uint16_t y, unsigned int d);

#endif /* CHIRAL_H */
