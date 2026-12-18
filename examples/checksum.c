// SPDX-License-Identifier: Apache-2.0
// CRC-32/ISO-HDLC test vector. Volatile keeps the input loads in the
// compiled program, even when the compiler can see the initializer.
static const volatile unsigned char input[] = "123456789";

__attribute__((export_name("checksum")))
unsigned checksum(void) {
    unsigned crc = ~0u;
    for (unsigned i = 0; i < sizeof(input) - 1; ++i) {
        crc ^= input[i];
        for (unsigned bit = 0; bit < 8; ++bit) {
            unsigned mask = 0u - (crc & 1u);
            crc = (crc >> 1) ^ (0xedb88320u & mask);
        }
    }
    return ~crc;
}
