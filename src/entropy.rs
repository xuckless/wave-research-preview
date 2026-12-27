//! Random bytes that nobody can know, from the system.

use std::ffi::c_void;

/// Fills all of `to`, at most 256 bytes. Whether it did.
#[cfg(unix)]
pub fn fill(to: &mut [u8]) -> bool {
    unsafe extern "C" {
        fn getentropy(to: *mut c_void, len: usize) -> std::ffi::c_int;
    }
    // SAFETY: there is room for as many bytes as are asked for.
    unsafe { getentropy(to.as_mut_ptr().cast(), to.len()) == 0 }
}

#[cfg(windows)]
pub fn fill(to: &mut [u8]) -> bool {
    #[link(name = "bcrypt")]
    unsafe extern "system" {
        fn BCryptGenRandom(algorithm: *mut c_void, to: *mut u8, len: u32, flags: u32) -> i32;
    }
    const SYSTEM_PREFERRED: u32 = 2;
    // SAFETY: there is room for as many bytes as are asked for.
    unsafe { BCryptGenRandom(std::ptr::null_mut(), to.as_mut_ptr(), to.len() as u32, SYSTEM_PREFERRED) >= 0 }
}
