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
/*@
inductive decoded = decoded(list<unsigned char> bytes, int flags);
inductive block = block(list<unsigned char> rest, decoded value, bool more);
fixpoint int smaller(int a, int b) { return a<b?a:b; }
fixpoint bool status_ok(int s){return s==0 || s==2 || s==4 || s==6 || s==8 || s==10 || s==12 || s==14;}
fixpoint int overflow(int s){return s==0 || s==4 || s==8 || s==12 ? s+2 : s;}
fixpoint int zero_flag(int s){return s==0 || s==2 || s==8 || s==10 ? s+4 : s;}
fixpoint int short_flag(int s){return s<8 ? s+8 : s;}
fixpoint decoded emit(decoded acc, unsigned char x) {
    return decoded(append(acc.bytes, cons(x,nil)),acc.flags);
}
fixpoint decoded mark_overflow(decoded a){return decoded(a.bytes,overflow(a.flags));}
fixpoint decoded copied(list<unsigned char> data,int s,decoded acc){
    return decoded(append(acc.bytes,data),mem((unsigned char)0,data)?zero_flag(s):s);
}
fixpoint block finish_block(int n,list<unsigned char> rest,int left,decoded a){
    return rest==nil ? block(nil,a,false) :
        n==254 ? block(rest,a,true) :
        left==0 ? block(nil,mark_overflow(a),false) : block(rest,emit(a,0),true);
}
fixpoint block copy_block(list<unsigned char> t,int n,int room,int s,decoded acc){
    return finish_block(n,drop(n,t),room-n,copied(take(n,t),s,acc));
}
fixpoint block clip_output(list<unsigned char> t,int wanted,int room,int s,decoded acc){
    return copy_block(t,smaller(wanted,room),room,wanted>room?overflow(s):s,acc);
}
fixpoint block decode_block(unsigned char h,list<unsigned char> t,int room,decoded acc){
    return clip_output(t,smaller(h-1,length(t)),room,h-1>length(t)?short_flag(acc.flags):acc.flags,acc);
}
fixpoint decoded run(list<unsigned char> fuel,list<unsigned char> wire,int cap,decoded acc) {
    switch(fuel) {
    case nil: return acc;
    case cons(dummy,f):
        return wire==nil ? acc : head(wire)==0 ? decoded(acc.bytes,zero_flag(acc.flags)) :
            (decode_block(head(wire),tail(wire),cap-length(acc.bytes),acc).more ?
                run(f,decode_block(head(wire),tail(wire),cap-length(acc.bytes),acc).rest,cap,
                    decode_block(head(wire),tail(wire),cap-length(acc.bytes),acc).value) :
                decode_block(head(wire),tail(wire),cap-length(acc.bytes),acc).value);
    }
}
fixpoint decoded decode(list<unsigned char> xs,int cap) { return run(xs,xs,cap,decoded(nil,0)); }
lemma void flags(int s)
    requires status_ok(s)==true;
    ensures (s | 2)==overflow(s) && (s | 4)==zero_flag(s) && (s | 8)==short_flag(s) &&
        status_ok(overflow(s)) && status_ok(zero_flag(s)) && status_ok(short_flag(s)) &&
        zero_flag(zero_flag(s))==zero_flag(s);
{
    Z z0=Zsign(false); Z z1=Zdigit(z0,true); Z z2=Zdigit(z1,false);
    Z z4=Zdigit(z2,false); Z z6=Zdigit(Zdigit(z1,true),false);
    Z z8=Zdigit(z4,false); Z z10=Zdigit(Zdigit(z2,true),false);
    Z z12=Zdigit(z6,false); Z z14=Zdigit(Zdigit(Zdigit(z1,true),true),false);
    Z z=s==0?z0:s==2?z2:s==4?z4:s==6?z6:s==8?z8:s==10?z10:s==12?z12:z14;
    if(s==0){}else if(s==2){}else if(s==4){}else if(s==6){}else if(s==8){}else if(s==10){}else if(s==12){}
    bitor_def(s,z,2,z2); bitor_def(s,z,4,z4); bitor_def(s,z,8,z8);
}
lemma void singleton(unsigned char *p)
    requires u_character(p,?x) &*& pointer_within_limits(p+1)==true;
    ensures uchars(p,1,cons(x,nil));
{u_character_limits(p); close uchars(p+1,0,nil); close uchars(p,1,cons(x,nil));}

predicate storage(unsigned char *base,int cap,list<option<unsigned char> > old,list<unsigned char> written) =
    uchars(base,length(written),written) &*& uchars_(base+length(written),cap-length(written),drop(length(written),old));

lemma void list_shape<t>(list<t> xs)
    requires true;
    ensures length(xs)==0 ? xs==nil : xs==cons(head(xs),tail(xs));
{switch(xs){case nil: case cons(h,t):}}

lemma void read_cell(unsigned char *src,int pos)
    requires [?f]uchars(src,?n,?xs) &*& 0<=pos &*& pos<n;
    ensures [f]uchars(src,pos,take(pos,xs)) &*& [f]u_character(src+pos,nth(pos,xs)) &*&
        [f]uchars(src+pos+1,n-pos-1,drop(pos+1,xs));
{
    drop_n_plus_one(pos,xs);
    uchars_split(src,pos);
    open [f]uchars(src+pos,n-pos,drop(pos,xs));
}
lemma void restore_cell(unsigned char *src,int pos,int n,list<unsigned char> xs)
    requires [?f]uchars(src,pos,take(pos,xs)) &*& [f]u_character(src+pos,nth(pos,xs)) &*&
        [f]uchars(src+pos+1,n-pos-1,drop(pos+1,xs)) &*& n==length(xs) &*& 0<=pos &*& pos<n;
    ensures [f]uchars(src,n,xs);
{
    drop_n_plus_one(pos,xs);
    u_character_limits(src+pos);
    close [f]uchars(src+pos,n-pos,drop(pos,xs));
    uchars_join(src);
}
fixpoint bool positive_byte(unsigned char x){return 0<x && x<=255;}
lemma void nonzero(list<unsigned char> xs)
    requires forall(xs,positive_byte)==true;
    ensures !mem((unsigned char)0,xs);
{switch(xs){case nil: case cons(h,t):nonzero(t);}}
fixpoint list<unsigned char> separator(unsigned char h) {return h==255?nil:cons((unsigned char)0,nil);}
fixpoint bool formed(list<unsigned char> fuel,list<unsigned char> wire){
    switch(fuel){
    case nil: return wire==nil;
    case cons(x,f): return wire==nil || (head(wire)>0 && head(wire)-1<=length(tail(wire)) &&
        formed(f,drop(head(wire)-1,tail(wire))));
    }
}
fixpoint bool valid(list<unsigned char> wire){return forall(wire,positive_byte) && formed(wire,wire);}
fixpoint list<unsigned char> ideal(list<unsigned char> fuel,list<unsigned char> wire) {
    switch(fuel) {
    case nil: return nil;
    case cons(dummy,f):
        return wire==nil?nil:head(wire)==0?nil:
            head(wire)-1 < length(tail(wire)) ?
                append(append(take(head(wire)-1,tail(wire)),separator(head(wire))),ideal(f,drop(head(wire)-1,tail(wire)))) :
            tail(wire);
    }
}
fixpoint list<unsigned char> D(list<unsigned char> wire) {return ideal(wire,wire);}
lemma void fuel_independent(list<unsigned char> f,list<unsigned char> g,list<unsigned char> wire)
    requires length(f)>=length(wire) &*& length(g)>=length(wire) &*& forall(wire,positive_byte)==true;
    ensures ideal(f,wire)==ideal(g,wire);
{
    switch(f) {
    case nil: list_shape(wire); list_shape(g);
    case cons(x,f0):
        list_shape(g);
        switch(wire){
        case nil:
        case cons(h,t):
            if(h-1<length(t)){
                append_drop_take(t,h-1);
                forall_drop(t,positive_byte,h-1);
                fuel_independent(f0,tail(g),drop(h-1,t));
            }
        }
    }
}
lemma void formed_fuel(list<unsigned char> f,list<unsigned char> g,list<unsigned char> wire)
    requires length(f)>=length(wire) &*& length(g)>=length(wire) &*& forall(wire,positive_byte)==true;
    ensures formed(f,wire)==formed(g,wire);
{
    switch(f){
    case nil: list_shape(wire); list_shape(g);
    case cons(x,f0):
        list_shape(g);
        switch(wire){
        case nil:
        case cons(h,t):
            if(h-1<=length(t)){
                forall_drop(t,positive_byte,h-1);
                formed_fuel(f0,tail(g),drop(h-1,t));
            }
        }
    }
}
lemma void valid_block(unsigned char h,list<unsigned char> t)
    requires true;
    ensures valid(cons(h,t))==(positive_byte(h) && forall(t,positive_byte) &&
        h-1<=length(t) && valid(drop(h-1,t)));
{
    if(positive_byte(h) && forall(t,positive_byte) && h-1<=length(t)){
        forall_drop(t,positive_byte,h-1);
        formed_fuel(t,drop(h-1,t),drop(h-1,t));
    }
}
lemma void D_block(unsigned char h,list<unsigned char> t)
    requires h>0 &*& forall(t,positive_byte)==true;
    ensures D(cons(h,t))==(h-1<length(t)?
        append(append(take(h-1,t),separator(h)),D(drop(h-1,t))) :
        t);
{
    if(h-1<length(t)){
        append_drop_take(t,h-1);
        forall_drop(t,positive_byte,h-1);
        fuel_independent(t,drop(h-1,t),drop(h-1,t));
    }
}
lemma void ideal_size(list<unsigned char> fuel,list<unsigned char> wire)
    requires length(fuel)>=length(wire) &*& forall(wire,positive_byte)==true;
    ensures length(ideal(fuel,wire))<=(wire==nil?0:length(wire)-1);
{
    switch(fuel){
    case nil: list_shape(wire);
    case cons(x,f):
        switch(wire){
        case nil:
        case cons(h,t):
            if(h-1<length(t)){
                forall_drop(t,positive_byte,h-1);
                list_shape(drop(h-1,t));
                ideal_size(f,drop(h-1,t));
                if(h==255){}
            }
        }
    }
}
lemma void sufficient(list<unsigned char> fuel,list<unsigned char> wire,int cap,list<unsigned char> prefix)
    requires length(fuel)>=length(wire) &*& formed(fuel,wire)==true &*& !mem((unsigned char)0,wire) &*& forall(wire,positive_byte)==true &*&
        cap-length(prefix)>=length(ideal(fuel,wire));
    ensures run(fuel,wire,cap,decoded(prefix,0))==decoded(append(prefix,ideal(fuel,wire)),0);
{
    switch(fuel){
    case nil:
    case cons(x,f):
        switch(wire){
        case nil:
        case cons(h,t):
            int k=h-1;
            if(k<length(t)){
                list<unsigned char> p=take(k,t);
                list<unsigned char> rem=drop(k,t);
                append_drop_take(t,k);
                forall_drop(t,positive_byte,k);
                list_shape(rem); if(h==255){}else{}
                list<unsigned char> part=append(p,separator(h));
                append_assoc(prefix,p,separator(h));
                sufficient(f,rem,cap,append(prefix,part));
                append_assoc(prefix,part,ideal(f,rem));
            }else{
                take_length(t);
                drop_length(t);
            }
        }
    }
}
@*/
/*@
fixpoint list<option<unsigned char> > snapshot(list<option<unsigned char> > lead,list<unsigned char> wire,list<option<unsigned char> > end){
    return append(lead,append(map(some,wire),end));
}

lemma void join_optional(unsigned char *p,int n)
    requires uchars_(p,n,?left) &*& uchars_(p+n,?m,?right);
    ensures uchars_(p,n+m,append(left,right));
{
    open uchars_(p,n,left);
    if(n!=0){
        join_optional(p+1,n-1);
        close uchars_(p,n+m,append(left,right));
    }
}

lemma void nth_some(list<unsigned char> wire,int pos)
    requires 0<=pos &*& pos<length(wire);
    ensures nth(pos,map(some,wire))==some(nth(pos,wire));
{
    switch(wire){case nil: case cons(h,t): if(pos!=0){nth_some(t,pos-1);}}
}

lemma void original_byte(list<option<unsigned char> > lead,list<unsigned char> wire,list<option<unsigned char> > end,int pos)
    requires 0<=pos &*& pos<length(wire);
    ensures nth(length(lead)+pos,snapshot(lead,wire,end))==some(nth(pos,wire));
{
    nth_some(wire,pos);
    nth_append(map(some,wire),end,pos);
    nth_append_r(lead,append(map(some,wire),end),pos);
}

lemma void borrow_byte(unsigned char *p,int i)
    requires uchars_(p,?n,?old) &*& 0<=i &*& i<n &*& nth(i,old)==some(?value);
    ensures uchars_(p,i,take(i,old)) &*& u_character(p+i,value) &*&
        uchars_(p+i+1,n-i-1,drop(i+1,old));
{
    uchars__split(p,i);
    drop_n_plus_one(i,old);
    open uchars_(p+i,n-i,drop(i,old));
    close u_character(p+i,value);
}

lemma void return_byte(unsigned char *p,int i,int n,list<option<unsigned char> > old)
    requires 0<=i &*& i<n &*& nth(i,old)==some(?value) &*& n==length(old) &*&
        uchars_(p,i,take(i,old)) &*& u_character(p+i,value) &*&
        uchars_(p+i+1,n-i-1,drop(i+1,old));
    ensures uchars_(p,n,old);
{
    u_character_limits(p+i);
    open u_character(p+i,value);
    drop_n_plus_one(i,old);
    close uchars_(p+i,n-i,drop(i,old));
    join_optional(p,i);
}
@*/
cobs_decode_result cobs_decode(void * dst_buf_ptr, size_t dst_buf_len,
                               const void * src_ptr, size_t src_len)
/*@ requires dst_buf_ptr != 0 &*& src_ptr != 0 &*&
    uchars_(dst_buf_ptr,?gap,?lead) &*& src_ptr==(unsigned char *)dst_buf_ptr+gap &*&
    ((pointer)src_ptr).provenance==((pointer)dst_buf_ptr).provenance &*&
    uchars(src_ptr,src_len,?xs) &*& uchars_((unsigned char *)src_ptr+src_len,?extra,?end) &*&
    dst_buf_len<=gap+src_len+extra &*&
    (xs==nil || head(xs)==0 || (src_len-1<=9223372036854775807 && dst_buf_len<=9223372036854775807));
@*/
/*@ ensures result.out_len<=dst_buf_len &*&
    result.out_len==length(decode(xs,dst_buf_len).bytes) &*& result.status==decode(xs,dst_buf_len).flags &*&
    result.out_len<=COBS_DECODE_DST_BUF_LEN_MAX(src_len) &*&
    (valid(xs) ? length(D(xs))<=COBS_DECODE_DST_BUF_LEN_MAX(src_len) &&
        (length(D(xs))<=dst_buf_len ? result.status==0 && decode(xs,dst_buf_len).bytes==D(xs) : true) : true) &*&
    uchars(dst_buf_ptr,result.out_len,decode(xs,dst_buf_len).bytes) &*&
    uchars_((unsigned char *)dst_buf_ptr+result.out_len,gap+src_len+extra-result.out_len,drop(result.out_len,snapshot(lead,xs,end)));
@*/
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

//@ uchars_inv();
//@ uchars__inv();
//@ if(valid(xs)){nonzero(xs); ideal_size(xs,xs); if(length(D(xs))<=dst_buf_len){sufficient(xs,xs,dst_buf_len,nil);}}
//@ list<unsigned char> written=nil;
//@ int pos=0;
//@ list<unsigned char> fuel=xs;
//@ uchars_to_uchars_(src_ptr);
//@ join_optional(src_ptr,src_len);
//@ join_optional(dst_buf_ptr,gap);
//@ int span=gap+src_len+extra;
//@ list<option<unsigned char> > old=snapshot(lead,xs,end);
//@ close uchars(dst_buf_ptr,0,nil);
//@ close storage(dst_buf_ptr,span,old,written);
//@ list_shape(xs);
    src_end_ptr = src_read_ptr + src_len;
    dst_buf_end_ptr = dst_buf_start_ptr + dst_buf_len;

    if (src_len != 0u)
    {
        for (;;)
/*@ invariant storage(dst_buf_ptr,span,old,written) &*&
    (head(xs)!=0 || (pos==0 && written==nil)) &*&
    length(written)<=pos &*& 0<=pos &*& pos<src_len &*& length(fuel)>=src_len-pos &*& length(written)<=dst_buf_len &*&
    src_read_ptr==(uint8_t *)src_ptr+pos &*& dst_write_ptr==(uint8_t *)dst_buf_ptr+length(written) &*&
    ((pointer)src_read_ptr).provenance==((pointer)src_ptr).provenance &*&
    ((pointer)dst_write_ptr).provenance==((pointer)dst_buf_ptr).provenance &*&
    status_ok(result.status)==true &*&
    decode(xs,dst_buf_len)==run(fuel,drop(pos,xs),dst_buf_len,decoded(written,result.status));
@*/
//@ decreases src_len-pos;
        {
//@ list_shape(fuel);
//@ flags(result.status);
//@ decoded before=decoded(written,result.status);
//@ drop_n_plus_one(pos,xs);
//@ open storage(dst_buf_ptr,span,old,written);
//@ original_byte(lead,xs,end,pos);
//@ nth_drop(gap+pos-length(written),length(written),old);
//@ borrow_byte(dst_write_ptr,gap+pos-length(written));
//@ u_character_limits((unsigned char *)src_ptr+pos);
            { const uint8_t *previous = src_read_ptr; src_read_ptr++; len_code = *previous; }
//@ return_byte(dst_write_ptr,gap+pos-length(written),span-length(written),drop(length(written),old));
//@ close storage(dst_buf_ptr,span,old,written);
//@ pos=pos+1;
//@ fuel=tail(fuel);
//@ int start=pos;
//@ list<unsigned char> payload=drop(pos,xs);
//@ int room=dst_buf_len-length(written);
            if (len_code == 0u)
            {
                result.status |= COBS_DECODE_ZERO_BYTE_IN_INPUT;
                break;
            }
            len_code--;

            /* Check length code against remaining input bytes */
//@ assert 0<=src_len-pos && src_len-pos<=9223372036854775807;
            remaining_bytes = (size_t)((char *)src_end_ptr - (char *)src_read_ptr);
            if (len_code > remaining_bytes)
            {
                result.status |= COBS_DECODE_INPUT_TOO_SHORT;
                len_code = (uint8_t)remaining_bytes;
            }

            /* Check length code against remaining output buffer space */
//@ assert 0<=room && room<=9223372036854775807;
//@ flags(result.status);
            remaining_bytes = (size_t)((char *)dst_buf_end_ptr - (char *)dst_write_ptr);
            if (len_code > remaining_bytes)
            {
                result.status |= COBS_DECODE_OUT_BUFFER_OVERFLOW;
                len_code = (uint8_t)remaining_bytes;
            }

//@ int count=len_code;
//@ int startStatus=result.status;
//@ flags(startStatus);
//@ int j=0;
            for (i = len_code; i != 0u; i--)
/*@ invariant storage(dst_buf_ptr,span,old,written) &*&
            0<=j &*& j<=count &*& i==count-j &*& pos==start+j &*&
            src_read_ptr==(uint8_t *)src_ptr+pos &*& dst_write_ptr==(uint8_t *)dst_buf_ptr+length(written) &*&
            ((pointer)src_read_ptr).provenance==((pointer)src_ptr).provenance &*&
            ((pointer)dst_write_ptr).provenance==((pointer)dst_buf_ptr).provenance &*&
            drop(pos,xs)==drop(j,payload) &*&
            written==append(before.bytes,take(j,payload)) &*&
            result.status==(mem((unsigned char)0,take(j,payload))?zero_flag(startStatus):startStatus);
    @*/
    //@ decreases i;
            {
//@ drop_n_plus_one(j,payload);
//@ take_plus_one(j,payload);
//@ flags(result.status);
//@ flags(startStatus);
//@ drop_n_plus_one(pos,xs);
//@ open storage(dst_buf_ptr,span,old,written);
//@ original_byte(lead,xs,end,pos);
//@ nth_drop(gap+pos-length(written),length(written),old);
//@ borrow_byte(dst_write_ptr,gap+pos-length(written));
//@ u_character_limits((unsigned char *)src_ptr+pos);
                { const uint8_t *previous = src_read_ptr; src_read_ptr++; src_byte = *previous; }
//@ return_byte(dst_write_ptr,gap+pos-length(written),span-length(written),drop(length(written),old));
//@ close storage(dst_buf_ptr,span,old,written);
//@ pos=pos+1;
                if (src_byte == 0u)
                {
                    result.status |= COBS_DECODE_ZERO_BYTE_IN_INPUT;
                }
//@ open storage(dst_buf_ptr,span,old,written);
//@ drop_n_plus_one(length(written),old);
//@ assert length(written)<pos;
//@ open uchars_(dst_write_ptr,span-length(written),_);
                { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = src_byte; }
//@ singleton(dst_write_ptr-1);
//@ uchars_join(dst_buf_ptr);
//@ written=append(written,cons((unsigned char)src_byte,nil));
//@ close storage(dst_buf_ptr,span,old,written);
//@ append_assoc(before.bytes,take(j,payload),cons((unsigned char)src_byte,nil));
//@ j=j+1;
            }

//@ assert decoded(written,result.status)==copied(take(count,payload),startStatus,before);
//@ flags(result.status);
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
//@ open storage(dst_buf_ptr,span,old,written);
//@ drop_n_plus_one(length(written),old);
//@ assert length(written)<pos;
//@ open uchars_(dst_write_ptr,span-length(written),_);
                { uint8_t *previous = dst_write_ptr; dst_write_ptr++; *previous = (uint8_t)0; }
//@ singleton(dst_write_ptr-1);
//@ uchars_join(dst_buf_ptr);
//@ written=append(written,cons((unsigned char)0,nil));
//@ close storage(dst_buf_ptr,span,old,written);
            }
        }
    }

//@ assert 0<=length(written) && length(written)<=9223372036854775807;
//@ open storage(dst_buf_ptr,span,old,written);
    result.out_len = (size_t)((char *)dst_write_ptr - (char *)dst_buf_start_ptr);

    return result;
}
