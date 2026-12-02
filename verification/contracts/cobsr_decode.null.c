#include <stdlib.h>
//@ #include "bitops.gh"
//@ #include "listex.gh"
typedef unsigned char uint8_t;
typedef enum
{
    COBSR_DECODE_OK                     = 0x00,
    COBSR_DECODE_NULL_POINTER           = 0x01,
    COBSR_DECODE_OUT_BUFFER_OVERFLOW    = 0x02,
    COBSR_DECODE_ZERO_BYTE_IN_INPUT     = 0x04,
} cobsr_decode_status;

typedef struct
{
    size_t              out_len;
    cobsr_decode_status status;
} cobsr_decode_result;
cobsr_decode_result cobsr_decode(void * dst_buf_ptr, size_t dst_buf_len,
                                 const void * src_ptr, size_t src_len)
/*@ requires dst_buf_ptr==0 || src_ptr==0; @*/
/*@ ensures result.status==1 && result.out_len==0; @*/
//@ terminates;
{
    cobsr_decode_result result              = { 0u, COBSR_DECODE_OK };
    const uint8_t *     src_read_ptr        = src_ptr;
    const uint8_t *     src_end_ptr;
    uint8_t *           dst_buf_start_ptr   = dst_buf_ptr;
    uint8_t *           dst_buf_end_ptr;
    uint8_t *           dst_write_ptr       = dst_buf_start_ptr;
    size_t              remaining_input_bytes;
    size_t              remaining_output_bytes;
    uint8_t             num_output_bytes;
    uint8_t             src_byte;
    uint8_t             i;
    uint8_t             len_code;


    /* First, do a NULL pointer check and return immediately if it fails. */
    if ((dst_buf_ptr == NULL) || (src_ptr == NULL))
    {
        result.status = COBSR_DECODE_NULL_POINTER;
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
                result.status |= COBSR_DECODE_ZERO_BYTE_IN_INPUT;
                break;
            }

            /* Calculate remaining input bytes */
            remaining_input_bytes = (size_t)((char *)src_end_ptr - (char *)src_read_ptr);

            if ((len_code - 1u) < remaining_input_bytes)
            {
                num_output_bytes = (uint8_t)(len_code - 1u);

                /* Check length code against remaining output buffer space */
                remaining_output_bytes = (size_t)((char *)dst_buf_end_ptr - (char *)dst_write_ptr);
                if (num_output_bytes > remaining_output_bytes)
                {
                    result.status |= COBSR_DECODE_OUT_BUFFER_OVERFLOW;
                    num_output_bytes = (uint8_t)remaining_output_bytes;
                }

                for (i = num_output_bytes; i != 0u; i--)
                {
                    { const uint8_t *previous = src_read_ptr; src_read_ptr++; src_byte = *previous; }
                    if (src_byte == 0u)
                    {
                        result.status |= COBSR_DECODE_ZERO_BYTE_IN_INPUT;
                    }
                    { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = src_byte; }
                }

                /* Add a zero to the end */
                if (len_code != 0xFFu)
                {
                    if (dst_write_ptr >= dst_buf_end_ptr)
                    {
                        result.status |= COBSR_DECODE_OUT_BUFFER_OVERFLOW;
                        break;
                    }
                    { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = (uint8_t)0; }
                }
            }
            else
            {
                /* We've reached the last length code, so write the remaining
                 * bytes and then exit the loop. */

                num_output_bytes = (uint8_t)remaining_input_bytes;

                /* Check length code against remaining output buffer space */
                remaining_output_bytes = (size_t)((char *)dst_buf_end_ptr - (char *)dst_write_ptr);
                if (num_output_bytes > remaining_output_bytes)
                {
                    result.status |= COBSR_DECODE_OUT_BUFFER_OVERFLOW;
                    num_output_bytes = (uint8_t)remaining_output_bytes;
                }

                for (i = num_output_bytes; i != 0u; i--)
                {
                    { const uint8_t *previous = src_read_ptr; src_read_ptr++; src_byte = *previous; }
                    if (src_byte == 0u)
                    {
                        result.status |= COBSR_DECODE_ZERO_BYTE_IN_INPUT;
                    }
                    { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = src_byte; }
                }

                /* Write final data byte, if applicable for COBS/R encoding. */
                if ((len_code - 1u) > remaining_input_bytes)
                {
                    if (dst_write_ptr >= dst_buf_end_ptr)
                    {
                        result.status |= COBSR_DECODE_OUT_BUFFER_OVERFLOW;
                    }
                    else
                    {
                        { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = len_code; }
                    }
                }

                /* Exit the loop */
                break;
            }
        }

        result.out_len = (size_t)((char *)dst_write_ptr - (char *)dst_buf_start_ptr);
    }

    return result;
}
