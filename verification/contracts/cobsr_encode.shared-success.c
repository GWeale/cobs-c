#include <stdlib.h>
//@ #include "bitops.gh"
//@ #include "listex.gh"
typedef unsigned char uint8_t;
typedef enum
{
    COBSR_ENCODE_OK                     = 0x00,
    COBSR_ENCODE_NULL_POINTER           = 0x01,
    COBSR_ENCODE_OUT_BUFFER_OVERFLOW    = 0x02
} cobsr_encode_status;

typedef struct
{
    size_t              out_len;
    cobsr_encode_status status;
} cobsr_encode_result;
/*@
fixpoint bool reduced_mode() { return true; }
fixpoint list<unsigned char> block(list<unsigned char> run) {
    return cons((unsigned char)(1 + length(run)), run);
}

inductive encoding = encoded(list<unsigned char> bytes, bool reduced);

fixpoint int capacity(int size) {
    return size == 0 ? 1 : size + (size + 253)/254;
}

fixpoint encoding packet(list<unsigned char> remaining, list<unsigned char> blocks, list<unsigned char> run, unsigned char last) {
    switch (remaining) {
    case nil:
        return encoded(append(blocks, !reduced_mode() || last < length(run) + 1 ? block(run) : cons(last, take(length(run) - 1, run))), reduced_mode() && last >= length(run) + 1);
    case cons(x, rest):
        return x == 0 ? packet(rest, append(blocks, block(run)), nil, 0) :
            length(run) == 253 && rest != nil ? packet(rest, append(blocks, block(append(run, cons(x,nil)))), nil, x) :
            packet(rest, blocks, append(run, cons(x,nil)), x);
    }
}

fixpoint encoding with_prefix(list<unsigned char> prefix, encoding suffix) {
    return encoded(append(prefix,suffix.bytes), suffix.reduced);
}

fixpoint encoding terminal(list<unsigned char> run) {
    return !reduced_mode() || run == nil || nth(length(run)-1,run) < length(run)+1 ?
        encoded(block(run),false) :
        encoded(cons(nth(length(run)-1,run),take(length(run)-1,run)),true);
}

fixpoint encoding scan(list<unsigned char> input, list<unsigned char> run) {
    switch (input) {
    case nil: return terminal(run);
    case cons(byte,tail0):
        return byte == 0 ? with_prefix(block(run), scan(tail0,nil)) :
            length(append(run,cons(byte,nil))) == 254 && tail0 != nil ?
                with_prefix(block(append(run,cons(byte,nil))),scan(tail0,nil)) :
                scan(tail0,append(run,cons(byte,nil)));
    }
}

lemma void packet_matches_scan(list<unsigned char> input, list<unsigned char> blocks, list<unsigned char> run, unsigned char last)
    requires input != nil || (run == nil ? last == 0 : last == nth(length(run)-1,run));
    ensures packet(input,blocks,run,last) == with_prefix(blocks,scan(input,run));
{
    switch(input) {
    case nil:
    case cons(byte,rest):
        if (byte == 0) {
            packet_matches_scan(rest,append(blocks,block(run)),nil,0);
            append_assoc(blocks,block(run),scan(rest,nil).bytes);
        } else {
            list<unsigned char> next = append(run,cons(byte,nil));
            if(length(next)==254 && rest!=nil) {
                packet_matches_scan(rest,append(blocks,block(next)),nil,byte);
                append_assoc(blocks,block(next),scan(rest,nil).bytes);
            } else {
                nth_append_r(run,cons(byte,nil),0);
                packet_matches_scan(rest,blocks,next,byte);
            }
        }
    }
}

predicate storage(unsigned char *dst, int cap, list<option<unsigned char> > original, list<unsigned char> blocks, list<unsigned char> run) =
    uchars(dst,length(blocks),blocks) &*& uchar_(dst+length(blocks),_) &*&
    uchars(dst+length(blocks)+1,length(run),run) &*&
    uchars_(dst+length(blocks)+1+length(run),cap-length(blocks)-1-length(run),drop(length(blocks)+1+length(run),original));

lemma void singleton(unsigned char *p)
    requires u_character(p,?x) &*& pointer_within_limits(p+1) == true;
    ensures uchars(p,1,cons(x,nil));
{
    u_character_limits(p);
    close uchars(p+1,0,nil);
    close uchars(p,1,cons(x,nil));
}

lemma void fill_block(unsigned char *dst, list<unsigned char> blocks, list<unsigned char> run)
    requires uchars(dst,length(blocks),blocks) &*& u_character(dst+length(blocks),?c) &*& uchars(dst+length(blocks)+1,length(run),run);
    ensures uchars(dst,length(blocks)+1+length(run),append(blocks,cons(c,run)));
{
    u_character_limits(dst+length(blocks));
    close uchars(dst+length(blocks),1+length(run),cons(c,run));
    uchars_join(dst);
}
lemma void empty_if_zero<t>(list<t> xs)
    requires length(xs)==0;
    ensures xs==nil;
{ switch(xs){case nil: case cons(h,t):} }

lemma void split_bytes(unsigned char *src,list<unsigned char> done,list<unsigned char> rest)
    requires [?f]uchars(src,?n,append(done,rest));
    ensures [f]uchars(src,length(done),done) &*& [f]uchars(src+length(done),length(rest),rest);
{
    take_append(length(done),done,rest);
    drop_append(length(done),done,rest);
    uchars_split(src,length(done));
}

lemma void join_optional(unsigned char *p, int left, int right)
    requires uchars_(p,left,?xs) &*& uchars_(p+left,right,?ys);
    ensures uchars_(p,left+right,append(xs,ys));
{
    open uchars_(p,left,xs);
    if (left != 0) {
        join_optional(p+1,left-1,right);
        close uchars_(p,left+right,_);
    }
}
lemma void drops<t>(int a, int b, list<t> xs)
    requires 0 <= a &*& 0 <= b &*& a+b <= length(xs);
    ensures drop(b,drop(a,xs)) == drop(a+b,xs);
{
    switch(xs) {
    case nil:
    case cons(h,t): if (a > 0) drops(a-1,b,t);
    }
}
@*/
/*@
fixpoint int scratch(list<unsigned char> rest, int k) {
    switch(rest) {
    case nil: return 1+k;
    case cons(x,tail0):
        return x==0 ? 1+k+scratch(tail0,0) :
            k==253 && tail0!=nil ? 2+k+scratch(tail0,0) : scratch(tail0,k+1);
    }
}

lemma void scratch_bounds(list<unsigned char> rest, int k)
    requires 0 <= k &*& k <= 254 &*& (k==254 ? rest==nil : true);
    ensures 1+k+length(rest) <= scratch(rest,k) &*&
        254*(scratch(rest,k)-1-k-length(rest)) <= (length(rest)==0 ? 0 : length(rest)-1+k);
{
    switch(rest) {
    case nil:
    case cons(x,tail0):
        switch(tail0){case nil: case cons(h,t):}
        if(x==0 || (k==253 && tail0!=nil)) { scratch_bounds(tail0,0); }
        else { scratch_bounds(tail0,k+1); }
    }
}

lemma void worst_case_sufficient(list<unsigned char> input)
    requires true;
    ensures scratch(input,0) <= (input==nil ? 1 : length(input)+(length(input)+253)/254);
{
    scratch_bounds(input,0);
    div_rem_nonneg(length(input)+253,254);
    switch(input){case nil: case cons(h,t):}
}
@*/
/*@
lemma void scan_size(list<unsigned char> rest, list<unsigned char> run)
    requires true;
    ensures length(scan(rest,run).bytes)+(scan(rest,run).reduced ? 1 : 0) == scratch(rest,length(run));
{
    switch(rest){
    case nil:
        switch(run){case nil: case cons(h,t):}
    case cons(x,tail0):
        if(x==0 || (length(run)==253 && tail0!=nil)) { scan_size(tail0,nil); }
        else { scan_size(tail0,append(run,cons(x,nil))); }
    }
}
@*/

cobsr_encode_result cobsr_encode(void * dst_buf_ptr, size_t dst_buf_len,
                                 const void * src_ptr, size_t src_len)
/*@ requires dst_buf_ptr != 0 &*& src_ptr != 0 &*&
    uchars_((unsigned char *)dst_buf_ptr,?span,?old) &*&
    exists<int>(?gap) &*& exists<list<unsigned char> >(?xs) &*&
    src_ptr == (unsigned char *)dst_buf_ptr+gap &*&
    ((pointer)src_ptr).provenance == ((pointer)dst_buf_ptr).provenance &*&
    0 <= gap &*& gap >= (src_len+253)/254 &*& gap+src_len <= span &*&
    src_len == length(xs) &*& drop(gap,old) == append(map(some,xs),drop(gap+src_len,old)) &*&
    dst_buf_len <= span &*& dst_buf_len >= scratch(xs,0) &*& (capacity(src_len) <= 9223372036854775807 || length(scan(xs,nil).bytes) <= 9223372036854775807);
@*/
/*@ ensures result.status == COBSR_ENCODE_OK &*& result.out_len == length(scan(xs,nil).bytes) &*&
    result.out_len + (scan(xs,nil).reduced ? 1 : 0) == scratch(xs,0) &*& result.out_len + (scan(xs,nil).reduced ? 1 : 0) <= capacity(src_len) &*&
    uchars(dst_buf_ptr,result.out_len,scan(xs,nil).bytes) &*&
    uchars_((unsigned char *)dst_buf_ptr+result.out_len,span-result.out_len,?suffix) &*&
    suffix == (scan(xs,nil).reduced ? cons(some(nth(src_len-1,xs)),drop(result.out_len+1,old)) : drop(result.out_len,old));
@*/
//@ terminates;
{
    cobsr_encode_result result              = { 0u, COBSR_ENCODE_OK };
    const uint8_t *     src_read_ptr        = src_ptr;
    const uint8_t *     src_end_ptr;
    uint8_t *           dst_buf_start_ptr   = dst_buf_ptr;
    uint8_t *           dst_buf_end_ptr;
    uint8_t *           dst_code_write_ptr  = dst_buf_start_ptr;
    uint8_t *           dst_write_ptr;
    uint8_t             src_byte            = 0u;
    uint8_t             search_len          = 1u;


    /* First, do a NULL pointer check and return immediately if it fails. */
    if ((dst_buf_ptr == NULL) || (src_ptr == NULL))
    {
        result.status = COBSR_ENCODE_NULL_POINTER;
        return result;
    }

//@ open exists<int>(gap);
//@ open exists<list<unsigned char> >(xs);
//@ uchars__inv();
//@ div_rem_nonneg(src_len+253,254);
//@ packet_matches_scan(xs,nil,nil,0);
//@ scan_size(xs,nil);
//@ worst_case_sufficient(xs);
//@ scratch_bounds(xs,0);
    if (dst_buf_len == 0u)
    {
        result.status = COBSR_ENCODE_OUT_BUFFER_OVERFLOW;
        return result;
    }

    src_end_ptr = src_read_ptr + src_len;
    dst_buf_end_ptr = dst_buf_start_ptr + dst_buf_len;
//@ assert (uintptr_t)dst_code_write_ptr < (uintptr_t)dst_buf_end_ptr;
    dst_write_ptr = dst_code_write_ptr + 1u;

//@ if(src_len == 0) empty_if_zero(xs);
//@ list<unsigned char> blocks = nil;
//@ list<unsigned char> run = nil;
//@ list<unsigned char> done = nil;
//@ list<unsigned char> rest = xs;
//@ open uchars_(dst_buf_ptr,span,old);
//@ close uchars(dst_buf_ptr,0,nil);
//@ close uchars((unsigned char *)dst_buf_ptr+1,0,nil);
//@ close storage(dst_buf_ptr,span,old,blocks,run);
//@ list<unsigned char> priorRun = nil;
    if (src_len != 0u)
    {
        /* Iterate over the source bytes */
        for (;;)
/*@ invariant
        storage(dst_buf_ptr,span,old,blocks,run) &*& drop(gap+length(done),old) == append(map(some,rest),drop(gap+src_len,old)) &*&
        xs == append(done,rest) &*& length(rest)>0 &*&
        result.status == COBSR_ENCODE_OK &*&
        src_read_ptr == (uint8_t *)src_ptr+length(done) &*&
        dst_code_write_ptr == (uint8_t *)dst_buf_ptr+length(blocks) &*&
        dst_write_ptr == dst_code_write_ptr+1+length(run) &*&
        ((pointer)src_read_ptr).provenance == ((pointer)src_ptr).provenance &*&
        ((pointer)dst_code_write_ptr).provenance == ((pointer)dst_buf_ptr).provenance &*&
        ((pointer)dst_write_ptr).provenance == ((pointer)dst_buf_ptr).provenance &*&
        search_len == 1+length(run) &*& length(run)<254 &*&
        254*(length(blocks)+length(run)-length(done))+length(run) <= length(done) &*&
        scratch(xs,0) == length(blocks)+scratch(rest,length(run)) &*&
        packet(xs,nil,nil,0) == packet(rest,blocks,run,src_byte);
    @*/
    //@ decreases length(rest);
        {
            /* Check for running out of output buffer space */
//@ open storage(dst_buf_ptr,span,old,blocks,run);
//@ length_append(done,rest);
//@ uchars__inv();
//@ scratch_bounds(rest,length(run));
            if (dst_write_ptr >= dst_buf_end_ptr)
            {
                result.status |= COBSR_ENCODE_OUT_BUFFER_OVERFLOW;
                break;
            }

//@ assert (uintptr_t)src_ptr <= (uintptr_t)src_read_ptr && (uintptr_t)src_read_ptr < (uintptr_t)src_end_ptr;
//@ switch(rest) { case nil: case cons(h,t): }
//@ list<unsigned char> before = done;
//@ int used = length(blocks)+1+length(run);
//@ int read = gap+length(done);
//@ assert used <= read;
//@ drops(used,read-used,old);
//@ uchars__split(dst_write_ptr,read-used);
//@ open uchars_((unsigned char *)src_read_ptr,span-read,_);
//@ close u_character((unsigned char *)src_read_ptr,head(rest));
            const uint8_t *read_at = src_read_ptr; src_read_ptr++; src_byte = *read_at;
//@ open u_character((unsigned char *)src_read_ptr-1,src_byte);
//@ close uchars_((unsigned char *)src_read_ptr-1,span-read,drop(read,old));
//@ join_optional(dst_write_ptr,read-used,span-read);
//@ drop_n_plus_one(read,old);
//@ done = append(done,cons((unsigned char)src_byte,nil));
//@ rest = tail(rest);
//@ append_assoc(before,cons((unsigned char)src_byte,nil),rest);
//@ drop_n_plus_one(used,old);
//@ open uchars_((unsigned char *)dst_write_ptr,span-used,drop(used,old));
            if (src_byte == 0u)
            {
                /* We found a zero byte */
//@ assert (uintptr_t)dst_code_write_ptr < (uintptr_t)src_read_ptr;
//@ assert (uintptr_t)dst_code_write_ptr < (uintptr_t)dst_buf_end_ptr;
                *dst_code_write_ptr = search_len;
//@ fill_block(dst_buf_ptr,blocks,run);
//@ blocks = append(blocks,block(run));
//@ run = nil;
//@ assert (uintptr_t)dst_write_ptr < (uintptr_t)dst_buf_end_ptr;
                dst_code_write_ptr = dst_write_ptr; dst_write_ptr++;
                search_len = 1u;
//@ close uchars((unsigned char *)dst_write_ptr,0,nil);
//@ close storage(dst_buf_ptr,span,old,blocks,run);
                if (src_read_ptr >= src_end_ptr)
                {
//@ empty_if_zero(rest);
                    break;
                }
            }
            else
            {
                /* Copy the non-zero byte to the destination buffer */
//@ assert (uintptr_t)dst_write_ptr < (uintptr_t)src_read_ptr;
//@ assert (uintptr_t)dst_write_ptr < (uintptr_t)dst_buf_end_ptr;
                uint8_t *write_at = dst_write_ptr; dst_write_ptr++; *write_at = src_byte;
//@ singleton((unsigned char *)dst_write_ptr-1);
//@ uchars_join((unsigned char *)dst_code_write_ptr+1);
//@ priorRun = run;
//@ run = append(run,cons((unsigned char)src_byte,nil));
                search_len++;
                if (src_read_ptr >= src_end_ptr)
                {
//@ empty_if_zero(rest);
//@ close storage(dst_buf_ptr,span,old,blocks,run);
//@ nth_append_r(before,cons((unsigned char)src_byte,nil),0);
//@ assert nth(src_len-1,xs) == src_byte;
                    break;
                }
                if (search_len == 0xFF)
                {
                    /* We have a long string of non-zero bytes, so we need
                     * to write out a length code of 0xFF. */
//@ assert (uintptr_t)dst_code_write_ptr < (uintptr_t)src_read_ptr;
//@ assert (uintptr_t)dst_code_write_ptr < (uintptr_t)dst_buf_end_ptr;
                    *dst_code_write_ptr = search_len;
//@ fill_block(dst_buf_ptr,blocks,run);
//@ blocks = append(blocks,block(run));
//@ run = nil;
                    if (dst_write_ptr >= dst_buf_end_ptr)
                    {
                        result.status = COBSR_ENCODE_OUT_BUFFER_OVERFLOW;
                        result.out_len = dst_buf_len;
                        return result;
                    }
//@ assert (uintptr_t)dst_write_ptr < (uintptr_t)dst_buf_end_ptr;
//@ drop_n_plus_one(used+1,old);
//@ open uchars_((unsigned char *)dst_write_ptr,span-used-1,drop(used+1,old));
                    dst_code_write_ptr = dst_write_ptr; dst_write_ptr++;
                    search_len = 1u;
//@ close uchars((unsigned char *)dst_write_ptr,0,nil);
                }
//@ close storage(dst_buf_ptr,span,old,blocks,run);
            }
        }
    }

    /* We've reached the end of the source data (or possibly run out of output buffer)
     * Finalise the remaining output. In particular, write the code (length) byte.
     *
     * For COBS/R, the final code (length) byte is special: if the final data byte is
     * greater than or equal to what would normally be the final code (length) byte,
     * then replace the final code byte with the final data byte, and remove the final
     * data byte from the end of the sequence. This saves one byte in the output.
     *
     * Update the pointer to calculate the final output length.
     */
//@ empty_if_zero(rest);
//@ assert src_read_ptr == src_end_ptr;
//@ open storage(dst_buf_ptr,span,old,blocks,run);
    if (dst_code_write_ptr >= dst_buf_end_ptr)
    {
        /* We've run out of output buffer to write the code byte. */
        result.status |= COBSR_ENCODE_OUT_BUFFER_OVERFLOW;
        dst_write_ptr = dst_buf_end_ptr;
    }
    else
    {
        if (src_byte < search_len)
        {
            /* Encoding same as plain COBS */
            *dst_code_write_ptr = search_len;
//@ fill_block(dst_buf_ptr,blocks,run);
        }
        else
        {
            /* Special COBS/R encoding: length code is final byte,
             * and final byte is removed from data sequence. */
            *dst_code_write_ptr = src_byte;
//@ split_bytes((unsigned char *)dst_code_write_ptr+1,priorRun,cons((unsigned char)src_byte,nil));
//@ open uchars((unsigned char *)dst_write_ptr-1,1,cons((unsigned char)src_byte,nil));
//@ open uchars((unsigned char *)dst_write_ptr,0,nil);
//@ open u_character((unsigned char *)dst_write_ptr-1,src_byte);
//@ close uchars_((unsigned char *)dst_write_ptr-1,span-length(blocks)-length(run),cons(some(src_byte),drop(length(blocks)+1+length(run),old)));
//@ fill_block(dst_buf_ptr,blocks,priorRun);
//@ take_append(length(priorRun),priorRun,cons((unsigned char)src_byte,nil));
//@ assert (uintptr_t)dst_buf_start_ptr < (uintptr_t)dst_write_ptr && (uintptr_t)dst_write_ptr <= (uintptr_t)dst_buf_end_ptr;
            dst_write_ptr--;
        }
    }

    /* Calculate the output length, from the value of dst_code_write_ptr */
//@ assert ((pointer)dst_write_ptr).provenance == ((pointer)dst_buf_start_ptr).provenance;
//@ assert (uintptr_t)dst_write_ptr - (uintptr_t)dst_buf_start_ptr == length(packet(xs,nil,nil,0).bytes);
//@ assert 0 <= (uintptr_t)dst_write_ptr - (uintptr_t)dst_buf_start_ptr && (uintptr_t)dst_write_ptr - (uintptr_t)dst_buf_start_ptr <= 9223372036854775807;
    result.out_len = (size_t)((char *)dst_write_ptr - (char *)dst_buf_start_ptr);

    return result;
}
