use crate::{ClipsError, EnvironmentInner, value::Multifield};
use clips_sys::clips;
use std::{
    ffi::{self, CString},
    marker::PhantomData,
    rc::Rc,
};

/// A fact in the CLIPS knowledge base.
///
/// A fact is an instance of a template with specific slot values.
/// Facts can be asserted, modified, and retracted in the CLIPS environment.
#[derive(Debug)]
pub struct Fact {
    pub(crate) env: Rc<EnvironmentInner>,
    pub(super) raw: *mut clips::Fact,
}

impl Fact {
    fn new(env: Rc<EnvironmentInner>, raw: *mut clips::Fact) -> Self {
        unsafe { clips::RetainFact(raw) };
        Self { env, raw }
    }
}

impl Drop for Fact {
    fn drop(&mut self) {
        unsafe { clips::ReleaseFact(self.raw) };
    }
}

impl std::fmt::Display for Fact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        unsafe {
            let sb = clips::CreateStringBuilder(self.env.raw, 128);
            clips::FactPPForm(self.raw, sb, false);
            let res = write!(f, "{}", ffi::CStr::from_ptr((*sb).contents).to_string_lossy());
            clips::SBDispose(sb);
            res
        }
    }
}

/// Builder for constructing facts.
///
/// A fact is an instance of a template with specific slot values.
/// This builder allows you to specify all slot values before asserting the fact.
/// It uses method chaining and supports error handling for type mismatches.
#[derive(Debug)]
pub struct FactBuilder<'env> {
    env: Rc<EnvironmentInner>,
    raw: *mut clips::FactBuilder,
    _marker: PhantomData<&'env mut ()>,
}

impl<'env> FactBuilder<'env> {
    pub(super) fn new(env: Rc<EnvironmentInner>, raw: *mut clips::FactBuilder) -> Self {
        Self { env, raw, _marker: PhantomData }
    }

    /// Sets an integer slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_int(self, slot_name: &str, value: i64) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let err = unsafe { clips::FBPutSlotInteger(self.raw, slot_name_cstr.as_ptr(), value) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a float slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_float(self, slot_name: &str, value: f64) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let err = unsafe { clips::FBPutSlotFloat(self.raw, slot_name_cstr.as_ptr(), value) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a string (quoted) slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_string(self, slot_name: &str, value: &str) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let value_cstr = CString::new(value)?;
        let err = unsafe { clips::FBPutSlotString(self.raw, slot_name_cstr.as_ptr(), value_cstr.as_ptr()) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a symbol (unquoted string) slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_symbol(self, slot_name: &str, value: &str) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let value_cstr = CString::new(value)?;
        let err = unsafe { clips::FBPutSlotSymbol(self.raw, slot_name_cstr.as_ptr(), value_cstr.as_ptr()) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a multifield slot value.
    ///
    /// A multifield is a collection of values that can be assigned to a slot.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist, the type is mismatched, or if the multifield belongs to a different environment.
    pub fn put_multifield(self, slot_name: &str, value: &Multifield) -> Result<Self, ClipsError> {
        if !Rc::ptr_eq(&self.env, &value.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        let slot_name_cstr = CString::new(slot_name)?;
        let err = unsafe { clips::FBPutSlotMultifield(self.raw, slot_name_cstr.as_ptr(), value.raw) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Asserts the fact built with the fact builder into the CLIPS environment.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::AssertFactError` if the fact cannot be asserted.
    pub fn assert(self) -> Result<Fact, ClipsError> {
        let raw = unsafe { clips::FBAssert(self.raw) };
        if raw.is_null() { Err(ClipsError::AssertFactError) } else { Ok(Fact::new(self.env.clone(), raw)) }
    }
}

impl Drop for FactBuilder<'_> {
    fn drop(&mut self) {
        unsafe { clips::FBDispose(self.raw) };
    }
}

/// Modifier for modifying facts.
///
/// A fact is an instance of a template with specific slot values.
/// This builder allows you to specify all slot values before modifying the fact.
/// It uses method chaining and supports error handling for type mismatches.
#[derive(Debug)]
pub struct FactModifier<'env> {
    env: Rc<EnvironmentInner>,
    raw: *mut clips::FactModifier,
    _marker: PhantomData<&'env mut ()>,
}

impl<'env> FactModifier<'env> {
    pub(super) fn new(env: Rc<EnvironmentInner>, raw: *mut clips::FactModifier) -> Self {
        Self { env, raw, _marker: PhantomData }
    }

    /// Sets an integer slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_int(self, slot_name: &str, value: i64) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let err = unsafe { clips::FMPutSlotInteger(self.raw, slot_name_cstr.as_ptr(), value) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a float slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_float(self, slot_name: &str, value: f64) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let err = unsafe { clips::FMPutSlotFloat(self.raw, slot_name_cstr.as_ptr(), value) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a string (quoted) slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_string(self, slot_name: &str, value: &str) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let value_cstr = CString::new(value)?;
        let err = unsafe { clips::FMPutSlotString(self.raw, slot_name_cstr.as_ptr(), value_cstr.as_ptr()) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a symbol (unquoted string) slot value.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist or the type is mismatched.
    pub fn put_symbol(self, slot_name: &str, value: &str) -> Result<Self, ClipsError> {
        let slot_name_cstr = CString::new(slot_name)?;
        let value_cstr = CString::new(value)?;
        let err = unsafe { clips::FMPutSlotSymbol(self.raw, slot_name_cstr.as_ptr(), value_cstr.as_ptr()) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Sets a multifield slot value.
    ///
    /// A multifield is a collection of values that can be assigned to a slot.
    ///
    /// # Errors
    ///
    /// Returns an error if the slot doesn't exist, the type is mismatched, or if the multifield belongs to a different environment.
    pub fn put_multifield(self, slot_name: &str, value: &Multifield) -> Result<Self, ClipsError> {
        if !Rc::ptr_eq(&self.env, &value.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        let slot_name_cstr = CString::new(slot_name)?;
        let err = unsafe { clips::FMPutSlotMultifield(self.raw, slot_name_cstr.as_ptr(), value.raw) };
        check_put_slot_error(err, slot_name)?;
        Ok(self)
    }

    /// Modifies the fact with the specified slot values in the CLIPS environment.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::ModifyFactError` if the fact cannot be modified.
    pub fn modify(self) -> Result<Fact, ClipsError> {
        let raw = unsafe { clips::FMModify(self.raw) };
        if raw.is_null() { Err(ClipsError::ModifyFactError) } else { Ok(Fact::new(self.env.clone(), raw)) }
    }
}

impl Drop for FactModifier<'_> {
    fn drop(&mut self) {
        unsafe { clips::FMDispose(self.raw) };
    }
}

fn check_put_slot_error(err: clips::PutSlotError, slot_name: &str) -> Result<(), ClipsError> {
    match err {
        clips::PutSlotError_PSE_NO_ERROR => Ok(()),
        clips::PutSlotError_PSE_SLOT_NOT_FOUND_ERROR => Err(ClipsError::PutSlotSlotNotFoundError(slot_name.to_owned())),
        clips::PutSlotError_PSE_TYPE_ERROR => Err(ClipsError::PutSlotTypeError(slot_name.to_owned())),
        clips::PutSlotError_PSE_RANGE_ERROR => Err(ClipsError::PutSlotRangeError(slot_name.to_owned())),
        clips::PutSlotError_PSE_ALLOWED_VALUES_ERROR => Err(ClipsError::PutSlotAllowedValuesError(slot_name.to_owned())),
        clips::PutSlotError_PSE_CARDINALITY_ERROR => Err(ClipsError::PutSlotCardinalityError(slot_name.to_owned())),
        _ => Err(ClipsError::PutSlotInvalidTargetError(slot_name.to_owned())),
    }
}
