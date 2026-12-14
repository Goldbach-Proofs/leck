//! Exact arithmetic shared by ordinary conversion and the scalar machine.
//! A build selects its backend before reading a proof. Small products and
//! powers of two do not need to cross the GMP boundary.
use super::BigUint;
#[cfg(feature="system-gmp")]
use dashu_base::{BitTest,PowerOfTwo};

#[cfg(feature="system-gmp")]
const THRESHOLD:usize=4096;

#[cfg(feature="system-gmp")]
fn integer(n:&BigUint)->rug::Integer{
    rug::Integer::from_digits(n.as_words(),rug::integer::Order::Lsf)
}

#[cfg(feature="system-gmp")]
fn natural(n:rug::Integer)->BigUint{
    debug_assert!(n>=0);
    // Use a native slice when GMP and Dashu have identical digit types.
    // On other targets export digits in the width used by Dashu.
    #[cfg(all(target_pointer_width="64",target_os="linux"))]
    {BigUint::from_words(n.as_limbs())}
    #[cfg(not(all(target_pointer_width="64",target_os="linux")))]
    {BigUint::from_words(&n.to_digits::<dashu_int::Word>(rug::integer::Order::Lsf))}
}

pub(super) fn multiply(x:&BigUint,y:&BigUint)->BigUint{
    #[cfg(feature="system-gmp")]
    if x.bit_len().min(y.bit_len())>=THRESHOLD{
        let n=integer(x);
        return natural(if x==y {n.square()}else{n*integer(y)})
    }
    if x==y {x.sqr()}else{x*y}
}

pub(super) fn power(x:&BigUint,k:u32)->BigUint{
    if k==2{return multiply(x,x)}
    #[cfg(feature="system-gmp")]
    if k>2 && x.bit_len().saturating_mul(k as usize)>=THRESHOLD && !x.is_power_of_two(){
        use rug::ops::Pow;
        return natural(integer(x).pow(k))
    }
    x.pow(k as usize)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn same_results_across_digit_boundaries(){
        for bits in [31,63,64,65,127,128,129,4095,4096,4097,30723,90003]{
            let a=(BigUint::ONE<<bits)+13u32;
            let b=(BigUint::ONE<<(bits+35))+9u32;
            assert_eq!(multiply(&a,&b),&a*&b);
            assert_eq!(multiply(&b,&a),&a*&b);
            assert_eq!(multiply(&a,&a),&a*&a);
            for k in [0,1,2,3,5] {
                assert_eq!(power(&a,k),a.pow(k as usize));
            }
        }
    }
}
