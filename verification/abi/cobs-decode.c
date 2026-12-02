#include <limits.h>
#include <stddef.h>
#include "cobs.h"

_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "eight-bit byte");
_Static_assert(__builtin_types_compatible_p(uint8_t, unsigned char), "byte alias");
_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8 && sizeof(long) == 8, "LP64");
_Static_assert(sizeof(ptrdiff_t) == 8 && PTRDIFF_MAX == 9223372036854775807LL, "signed differences");
_Static_assert(sizeof(cobs_decode_status) == 4 && COBS_DECODE_OK == 0 &&
    COBS_DECODE_NULL_POINTER == 1 && COBS_DECODE_OUT_BUFFER_OVERFLOW == 2 &&
    COBS_DECODE_ZERO_BYTE_IN_INPUT == 4 && COBS_DECODE_INPUT_TOO_SHORT == 8, "status ABI");
_Static_assert(offsetof(cobs_decode_result, out_len) == 0 &&
    offsetof(cobs_decode_result, status) == 8 && sizeof(cobs_decode_result) == 16, "result ABI");
