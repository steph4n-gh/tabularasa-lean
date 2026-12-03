#ifndef CHIRAL_SHA3_H
#define CHIRAL_SHA3_H

#include <stddef.h>
#include <stdint.h>

#define SHAKE128_RATE 168
#define SHAKE256_RATE 136
#define SHA3_256_RATE 136
#define SHA3_512_RATE 72

typedef struct {
    uint64_t s[25];
    size_t pos;
    size_t rate;
} keccak_state;

void shake128_init(keccak_state *st);
void shake256_init(keccak_state *st);
void keccak_absorb(keccak_state *st, const uint8_t *in, size_t inlen);
void keccak_finalize(keccak_state *st, uint8_t domain_sep);
void keccak_squeeze(keccak_state *st, uint8_t *out, size_t outlen);

void shake128(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen);
void shake256(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen);
void sha3_256(uint8_t out[32], const uint8_t *in, size_t inlen);
void sha3_512(uint8_t out[64], const uint8_t *in, size_t inlen);

#endif /* CHIRAL_SHA3_H */
