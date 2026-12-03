#include "sha3.h"
#include <string.h>

static const uint64_t KECCAKF_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
    0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
    0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
    0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
    0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
    0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
    0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static const unsigned int KECCAKF_ROTC[24] = {
    1,  3,  6, 10, 15, 21, 28, 36, 45, 55,  2, 14,
   27, 41, 56,  8, 25, 43, 62, 18, 39, 61, 20, 44
};

static const unsigned int KECCAKF_PILN[24] = {
   10,  7, 11, 17, 18,  3,  5, 16,  8, 21, 24,  4,
   15, 23, 19, 13, 12,  2, 20, 14, 22,  9,  6,  1
};

static inline uint64_t rotl64(uint64_t x, unsigned int y) {
    return (x << y) | (x >> (64U - y));
}

static void keccak_f1600(uint64_t st[25]) {
    uint64_t bc[5];
    for (int round = 0; round < 24; round++) {
        /* Theta */
        for (int i = 0; i < 5; i++) {
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        }
        for (int i = 0; i < 5; i++) {
            uint64_t t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) {
                st[j + i] ^= t;
            }
        }
        /* Rho & Pi */
        uint64_t t = st[1];
        for (int i = 0; i < 24; i++) {
            unsigned int j = KECCAKF_PILN[i];
            bc[0] = st[j];
            st[j] = rotl64(t, KECCAKF_ROTC[i]);
            t = bc[0];
        }
        /* Chi */
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; i++) {
                bc[i] = st[j + i];
            }
            for (int i = 0; i < 5; i++) {
                st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
            }
        }
        /* Iota */
        st[0] ^= KECCAKF_RC[round];
    }
}

static inline uint64_t load64_le(const uint8_t x[8]) {
    return ((uint64_t)x[0])
         | ((uint64_t)x[1] << 8)
         | ((uint64_t)x[2] << 16)
         | ((uint64_t)x[3] << 24)
         | ((uint64_t)x[4] << 32)
         | ((uint64_t)x[5] << 40)
         | ((uint64_t)x[6] << 48)
         | ((uint64_t)x[7] << 56);
}

static inline void store64_le(uint8_t x[8], uint64_t u) {
    x[0] = (uint8_t)(u);
    x[1] = (uint8_t)(u >> 8);
    x[2] = (uint8_t)(u >> 16);
    x[3] = (uint8_t)(u >> 24);
    x[4] = (uint8_t)(u >> 32);
    x[5] = (uint8_t)(u >> 40);
    x[6] = (uint8_t)(u >> 48);
    x[7] = (uint8_t)(u >> 56);
}

static void keccak_init_rate(keccak_state *st, size_t rate) {
    memset(st->s, 0, sizeof(st->s));
    st->pos = 0;
    st->rate = rate;
}

void shake128_init(keccak_state *st) { keccak_init_rate(st, SHAKE128_RATE); }
void shake256_init(keccak_state *st) { keccak_init_rate(st, SHAKE256_RATE); }

void keccak_absorb(keccak_state *st, const uint8_t *in, size_t inlen) {
    size_t r = st->rate;
    while (inlen > 0) {
        if (st->pos == 0 && inlen >= r) {
            for (size_t i = 0; i < r / 8; i++) {
                st->s[i] ^= load64_le(in + 8 * i);
            }
            keccak_f1600(st->s);
            in += r;
            inlen -= r;
        } else {
            size_t take = r - st->pos;
            if (take > inlen) take = inlen;
            for (size_t i = 0; i < take; i++) {
                size_t p = st->pos + i;
                st->s[p >> 3] ^= (uint64_t)in[i] << (8U * (p & 7U));
            }
            st->pos += take;
            in += take;
            inlen -= take;
            if (st->pos == r) {
                keccak_f1600(st->s);
                st->pos = 0;
            }
        }
    }
}

void keccak_finalize(keccak_state *st, uint8_t domain_sep) {
    size_t r = st->rate;
    st->s[st->pos >> 3] ^= (uint64_t)domain_sep << (8U * (st->pos & 7U));
    st->s[(r - 1) >> 3] ^= (uint64_t)0x80ULL << (8U * ((r - 1) & 7U));
    keccak_f1600(st->s);
    st->pos = 0;
}

void keccak_squeeze(keccak_state *st, uint8_t *out, size_t outlen) {
    size_t r = st->rate;
    while (outlen > 0) {
        if (st->pos == 0 && outlen >= r) {
            for (size_t i = 0; i < r / 8; i++) {
                store64_le(out + 8 * i, st->s[i]);
            }
            keccak_f1600(st->s);
            out += r;
            outlen -= r;
        } else {
            size_t avail = r - st->pos;
            size_t take = (outlen < avail) ? outlen : avail;
            for (size_t i = 0; i < take; i++) {
                size_t p = st->pos + i;
                out[i] = (uint8_t)(st->s[p >> 3] >> (8U * (p & 7U)));
            }
            st->pos += take;
            out += take;
            outlen -= take;
            if (st->pos == r) {
                keccak_f1600(st->s);
                st->pos = 0;
            }
        }
    }
}

void shake128(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
    keccak_state st;
    shake128_init(&st);
    keccak_absorb(&st, in, inlen);
    keccak_finalize(&st, 0x1F);
    keccak_squeeze(&st, out, outlen);
}

void shake256(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
    keccak_state st;
    shake256_init(&st);
    keccak_absorb(&st, in, inlen);
    keccak_finalize(&st, 0x1F);
    keccak_squeeze(&st, out, outlen);
}

void sha3_256(uint8_t out[32], const uint8_t *in, size_t inlen) {
    keccak_state st;
    keccak_init_rate(&st, SHA3_256_RATE);
    keccak_absorb(&st, in, inlen);
    keccak_finalize(&st, 0x06);
    keccak_squeeze(&st, out, 32);
}

void sha3_512(uint8_t out[64], const uint8_t *in, size_t inlen) {
    keccak_state st;
    keccak_init_rate(&st, SHA3_512_RATE);
    keccak_absorb(&st, in, inlen);
    keccak_finalize(&st, 0x06);
    keccak_squeeze(&st, out, 64);
}
