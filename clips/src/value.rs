use crate::{ClipsError, EnvironmentInner};
use clips_sys::clips;
use std::{
    ffi::{CStr, CString},
    marker::PhantomData,
    rc::Rc,
};

/// A multifield value in the CLIPS knowledge base.
#[derive(Debug)]
pub struct Multifield {
    pub(crate) env: Rc<EnvironmentInner>,
    pub(super) raw: *mut clips::Multifield,
}

impl Multifield {
    pub(super) fn new(env: Rc<EnvironmentInner>, raw: *mut clips::Multifield) -> Self {
        unsafe { clips::RetainMultifield(env.raw, raw) };
        Self { env, raw }
    }

    /// Returns the number of elements in the multifield.
    pub fn len(&self) -> usize {
        unsafe { (*self.raw).length }
    }

    /// Checks if the multifield is empty.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl Drop for Multifield {
    fn drop(&mut self) {
        unsafe { clips::ReleaseMultifield(self.env.raw, self.raw) };
    }
}

/// Builder for constructing multifield values.
#[derive(Debug)]
pub struct MultifieldBuilder<'env> {
    env: Rc<EnvironmentInner>,
    raw: *mut clips::MultifieldBuilder,
    _marker: PhantomData<&'env mut ()>,
}

impl<'env> MultifieldBuilder<'env> {
    pub(crate) fn new(env: Rc<EnvironmentInner>, raw: *mut clips::MultifieldBuilder) -> Self {
        Self { env, raw, _marker: PhantomData }
    }

    /// Appends an integer value to the multifield.
    pub fn put_int(self, value: i64) -> Self {
        unsafe { clips::MBAppendInteger(self.raw, value) };
        self
    }

    /// Appends a float value to the multifield.
    pub fn put_float(self, value: f64) -> Self {
        unsafe { clips::MBAppendFloat(self.raw, value) };
        self
    }

    /// Appends a symbol (unquoted atom) to the multifield.
    pub fn put_symbol(self, value: &str) -> Result<Self, ClipsError> {
        let value_cstr = CString::new(value)?;
        unsafe { clips::MBAppendSymbol(self.raw, value_cstr.as_ptr()) };
        Ok(self)
    }

    /// Appends a quoted string value to the multifield.
    pub fn put_string(self, value: &str) -> Result<Self, ClipsError> {
        let value_cstr = CString::new(value)?;
        unsafe { clips::MBAppendString(self.raw, value_cstr.as_ptr()) };
        Ok(self)
    }

    /// Appends the elements of another multifield to this multifield.
    pub fn put_multifield(self, value: &Multifield) -> Result<Self, ClipsError> {
        if !Rc::ptr_eq(&self.env, &value.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        unsafe { clips::MBAppendMultifield(self.raw, value.raw) };
        Ok(self)
    }

    /// Finalizes the multifield and returns the result.
    pub fn create(self) -> Multifield {
        let raw = unsafe { clips::MBCreate(self.raw) };
        Multifield::new(self.env.clone(), raw)
    }
}

impl Drop for MultifieldBuilder<'_> {
    fn drop(&mut self) {
        unsafe { clips::MBDispose(self.raw) };
    }
}

/// A value that can be exchanged with CLIPS.
#[derive(Debug, Clone, PartialEq)]
pub enum ClipsValue {
    /// An unquoted atom.
    Symbol(String),
    /// A quoted string.
    String(String),
    /// A floating-point number.
    Float(f64),
    /// An integer.
    Integer(i64),
    /// Void (no return value).
    Void(),
    /// An ordered collection of values.
    Multifield(Vec<ClipsValue>),
}

impl From<clips::clipsValue> for ClipsValue {
    fn from(value: clips::clipsValue) -> Self {
        match unsafe { (*value.__bindgen_anon_1.header).type_ as u32 } {
            clips::SYMBOL_TYPE => {
                let s = unsafe { CStr::from_ptr((*value.__bindgen_anon_1.lexemeValue).contents) }.to_string_lossy().into_owned();
                ClipsValue::Symbol(s)
            }
            clips::STRING_TYPE => {
                let s = unsafe { CStr::from_ptr((*value.__bindgen_anon_1.lexemeValue).contents) }.to_string_lossy().into_owned();
                ClipsValue::String(s)
            }
            clips::FLOAT_TYPE => ClipsValue::Float(unsafe { (*value.__bindgen_anon_1.floatValue).contents }),
            clips::INTEGER_TYPE => ClipsValue::Integer(unsafe { (*value.__bindgen_anon_1.integerValue).contents }),
            clips::VOID_TYPE => ClipsValue::Void(),
            clips::MULTIFIELD_TYPE => {
                let mf = unsafe { value.__bindgen_anon_1.multifieldValue };
                let len = if mf.is_null() { 0 } else { unsafe { (*mf).length } };
                ClipsValue::Multifield(multifield_slice_to_vec(mf, 0, len))
            }
            _ => unreachable!(),
        }
    }
}

impl From<clips::UDFValue> for ClipsValue {
    fn from(value: clips::UDFValue) -> Self {
        match unsafe { (*value.__bindgen_anon_1.header).type_ as u32 } {
            clips::SYMBOL_TYPE => {
                let s = unsafe { CStr::from_ptr((*value.__bindgen_anon_1.lexemeValue).contents) }.to_string_lossy().into_owned();
                ClipsValue::Symbol(s)
            }
            clips::STRING_TYPE => {
                let s = unsafe { CStr::from_ptr((*value.__bindgen_anon_1.lexemeValue).contents) }.to_string_lossy().into_owned();
                ClipsValue::String(s)
            }
            clips::FLOAT_TYPE => ClipsValue::Float(unsafe { (*value.__bindgen_anon_1.floatValue).contents }),
            clips::INTEGER_TYPE => ClipsValue::Integer(unsafe { (*value.__bindgen_anon_1.integerValue).contents }),
            clips::VOID_TYPE => ClipsValue::Void(),
            clips::MULTIFIELD_TYPE => {
                let mf = unsafe { value.__bindgen_anon_1.multifieldValue };
                ClipsValue::Multifield(multifield_slice_to_vec(mf, value.begin, value.range))
            }
            _ => unreachable!(),
        }
    }
}

fn multifield_slice_to_vec(multifield: *mut clips::Multifield, begin: usize, range: usize) -> Vec<ClipsValue> {
    if multifield.is_null() || range == 0 {
        return Vec::new();
    }

    let length = unsafe { (*multifield).length };
    let start = begin.min(length);
    let end = start.saturating_add(range).min(length);
    if start >= end {
        return Vec::new();
    }

    unsafe {
        let base = std::ptr::addr_of!((*multifield).contents) as *const clips::CLIPSValue;
        std::slice::from_raw_parts(base.add(start), end - start).iter().copied().map(ClipsValue::from).collect()
    }
}
