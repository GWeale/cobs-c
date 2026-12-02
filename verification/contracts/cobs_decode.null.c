#include <stdlib.h>
//@ #include "bitops.gh"
//@ #include "listex.gh"
typedef unsigned char uint8_t;
typedef enum
{
    COBS_DECODE_OK                  = 0x00,
    COBS_DECODE_NULL_POINTER        = 0x01,
    COBS_DECODE_OUT_BUFFER_OVERFLOW = 0x02,
    COBS_DECODE_ZERO_BYTE_IN_INPUT  = 0x04,
    COBS_DECODE_INPUT_TOO_SHORT     = 0x08
} cobs_decode_status;

typedef struct
{
    size_t              out_len;
    cobs_decode_status  status;
} cobs_decode_result;
#define COBS_DECODE_DST_BUF_LEN_MAX(SRC_LEN)            (((SRC_LEN) == 0u) ? 0u : ((SRC_LEN) - 1u))
cobs_decode_result cobs_decode(void * dst_buf_ptr, size_t dst_buf_len,
                               const void * src_ptr, size_t src_len)
/*@ requires dst_buf_ptr==0 || src_ptr==0; @*/
/*@ ensures result.status==1 && result.out_len==0; @*/
//@ terminates;
{
    cobs_decode_result  result              = { 0u, COBS_DECODE_OK };
    const uint8_t *     src_read_ptr        = src_ptr;
    const uint8_t *     src_end_ptr;
    uint8_t *           dst_buf_start_ptr   = dst_buf_ptr;
    uint8_t *           dst_buf_end_ptr;
    uint8_t *           dst_write_ptr       = dst_buf_start_ptr;
    size_t              remaining_bytes;
    uint8_t             src_byte;
    uint8_t             i;
    uint8_t             len_code;


    /* First, do a NULL pointer check and return immediately if it fails. */
    if ((dst_buf_ptr == NULL) || (src_ptr == NULL))
    {
        result.status = COBS_DECODE_NULL_POINTER;
        return result;
    }

    src_end_ptr = src_read_ptr + src_len;
    dst_buf_end_ptr = dst_buf_start_ptr + dst_buf_len;

    if (src_len != 0u)
    {
        for (;;)
        {
            { const uint8_t *previous = src_read_ptr; src_read_ptr++; len_code = *previous; }
            if (len_code == 0u)
            {
                result.status |= COBS_DECODE_ZERO_BYTE_IN_INPUT;
                break;
            }
            len_code--;

            /* Check length code against remaining input bytes */
            remaining_bytes = (size_t)((char *)src_end_ptr - (char *)src_read_ptr);
            if (len_code > remaining_bytes)
            {
                result.status |= COBS_DECODE_INPUT_TOO_SHORT;
                len_code = (uint8_t)remaining_bytes;
            }

            /* Check length code against remaining output buffer space */
            remaining_bytes = (size_t)((char *)dst_buf_end_ptr - (char *)dst_write_ptr);
            if (len_code > remaining_bytes)
            {
                result.status |= COBS_DECODE_OUT_BUFFER_OVERFLOW;
                len_code = (uint8_t)remaining_bytes;
            }

            for (i = len_code; i != 0u; i--)
            {
                { const uint8_t *previous = src_read_ptr; src_read_ptr++; src_byte = *previous; }
                if (src_byte == 0u)
                {
                    result.status |= COBS_DECODE_ZERO_BYTE_IN_INPUT;
                }
                { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = src_byte; }
            }

            if (src_read_ptr >= src_end_ptr)
            {
                break;
            }

            /* Add a zero to the end */
            if (len_code != 0xFEu)
            {
                if (dst_write_ptr >= dst_buf_end_ptr)
                {
                    result.status |= COBS_DECODE_OUT_BUFFER_OVERFLOW;
                    break;
                }
                { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = (uint8_t)0; }
            }
        }
    }

    result.out_len = (size_t)((char *)dst_write_ptr - (char *)dst_buf_start_ptr);

    return result;
}
