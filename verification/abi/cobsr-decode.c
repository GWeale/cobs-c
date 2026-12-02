#include <limits.h>
#include <stddef.h>
#include "cobsr.h"

_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "eight-bit byte");
_Static_assert(__builtin_types_compatible_p(uint8_t, unsigned char), "byte alias");
_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8 && sizeof(long) == 8, "LP64");
_Static_assert(PTRDIFF_MAX == 9223372036854775807LL, "signed differences");
_Static_assert(sizeof(cobsr_decode_status) == 4 && COBSR_DECODE_OK == 0 &&
    COBSR_DECODE_NULL_POINTER == 1 && COBSR_DECODE_OUT_BUFFER_OVERFLOW == 2 &&
    COBSR_DECODE_ZERO_BYTE_IN_INPUT == 4, "status ABI");
_Static_assert(offsetof(cobsr_decode_result, out_len) == 0 &&
    offsetof(cobsr_decode_result, status) == 8 && sizeof(cobsr_decode_result) == 16, "result ABI");
