CC ?= cc
CFLAGS ?= -O3 -std=c99 -Wall -Wextra -Werror -Wpedantic -Wshadow
SCALAR_CFLAGS = -O3 -fno-vectorize -fno-slp-vectorize -std=c99 -Wall -Wextra -Werror -Wpedantic -Wshadow

OBJS = sha3.o chiral.o
TARGET = bench_and_test

.PHONY: all test verify-py audit-asm bench bench-vs-openssl bench-vs-openssl-scalar clean

all: $(TARGET)

sha3.o: sha3.c sha3.h
	$(CC) $(CFLAGS) -c sha3.c -o sha3.o

chiral.o: chiral.c chiral.h ntt_tables.h sha3.h
	$(CC) $(CFLAGS) -c chiral.c -o chiral.o

$(TARGET): bench_and_test.c $(OBJS) chiral.h sha3.h
	$(CC) $(CFLAGS) bench_and_test.c $(OBJS) -o $(TARGET)

test: $(TARGET)
	./$(TARGET)

verify-py: $(TARGET)
	python3 verify_ref.py ./$(TARGET)

audit-asm: chiral.o sha3.o
	@echo "=== Assembly Constant-Time Division Audit (chiral.o + sha3.o) ==="
	@set -eu; \
	dis=$$(objdump -d chiral.o sha3.o); \
	if printf '%s\n' "$$dis" | grep -Eq '\b(sdiv|udiv|idiv[lqwb]?|div[lqwb]?)\b'; then \
		echo "FAIL: Hardware division instruction found in cryptographic object code!"; \
		printf '%s\n' "$$dis" | grep -En '\b(sdiv|udiv|idiv[lqwb]?|div[lqwb]?)\b' | head -n 20; \
		exit 1; \
	else \
		echo "PASS: ZERO hardware division instructions (sdiv/udiv/idiv/div) in chiral.o and sha3.o!"; \
	fi

bench: $(TARGET)
	./$(TARGET) --bench

OPENSSL_PREFIX ?= /opt/homebrew/opt/openssl@4

bench_vs_openssl: bench_vs_openssl.c $(OBJS) chiral.h sha3.h
	$(CC) $(CFLAGS) -I$(OPENSSL_PREFIX)/include bench_vs_openssl.c $(OBJS) \
		-L$(OPENSSL_PREFIX)/lib -Wl,-rpath,$(OPENSSL_PREFIX)/lib -lcrypto -o bench_vs_openssl

bench-vs-openssl: bench_vs_openssl
	./bench_vs_openssl

sha3_scalar.o: sha3.c sha3.h
	$(CC) $(SCALAR_CFLAGS) -c sha3.c -o sha3_scalar.o

chiral_scalar.o: chiral.c chiral.h ntt_tables.h sha3.h
	$(CC) $(SCALAR_CFLAGS) -c chiral.c -o chiral_scalar.o

bench_vs_openssl_scalar: bench_vs_openssl.c chiral_scalar.o sha3_scalar.o chiral.h sha3.h
	$(CC) $(SCALAR_CFLAGS) -I$(OPENSSL_PREFIX)/include bench_vs_openssl.c chiral_scalar.o sha3_scalar.o \
		-L$(OPENSSL_PREFIX)/lib -Wl,-rpath,$(OPENSSL_PREFIX)/lib -lcrypto -o bench_vs_openssl_scalar

bench-vs-openssl-scalar: bench_vs_openssl_scalar
	./bench_vs_openssl_scalar

clean:
	rm -f $(OBJS) sha3_scalar.o chiral_scalar.o $(TARGET) bench_vs_openssl bench_vs_openssl_scalar
