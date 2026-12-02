#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include "cobs.h"
#include "cobsr.h"

_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "eight-bit bytes");
_Static_assert(__builtin_types_compatible_p(uint8_t, unsigned char), "byte alias");
_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8 && sizeof(long) == 8, "LP64");
_Static_assert(PTRDIFF_MAX == 9223372036854775807LL, "signed pointer difference");
#define CHECK_ENCODER(name, NAME) \
    _Static_assert(sizeof(name##_encode_status) == 4 && NAME##_ENCODE_OK == 0 && \
        NAME##_ENCODE_NULL_POINTER == 1 && NAME##_ENCODE_OUT_BUFFER_OVERFLOW == 2, "flags"); \
    _Static_assert(offsetof(name##_encode_result, out_len) == 0 && \
        offsetof(name##_encode_result, status) == 8 && sizeof(name##_encode_result) == 16, "result")
CHECK_ENCODER(cobs, COBS);
CHECK_ENCODER(cobsr, COBSR);
