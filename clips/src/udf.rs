use clips_sys::clips;

use crate::{ClipsError, ClipsValue, EnvironmentInner, Fact, FactBuilder, FactModifier, MultifieldBuilder};
use std::{
    ffi::CString,
    marker::PhantomData,
    ops::{BitOr, BitOrAssign},
    os::raw::c_void,
    panic::{AssertUnwindSafe, catch_unwind},
    rc::{Rc, Weak},
};

type UdfCallback = dyn Fn(&mut UdfEnv<'_>, &mut UDFContext) -> ClipsValue;

pub(super) struct UdfData {
    env: Weak<EnvironmentInner>,
    callback: Box<UdfCallback>,
}

/// Non-owning view of a CLIPS [`Environment`] passed to user-defined functions.
///
/// Exposes safe [`Fact`] and [`Multifield`] operations while preventing destructive
/// actions (such as `clear`, `reset`, or dropping the environment) during rule execution.
///
/// [`Multifield`]: crate::Multifield
#[derive(Debug)]
pub struct UdfEnv<'a> {
    env: Rc<EnvironmentInner>,
    _marker: PhantomData<&'a mut ()>,
}

impl<'a> UdfEnv<'a> {
    fn new(env: Rc<EnvironmentInner>) -> Self {
        Self { env, _marker: PhantomData }
    }

    /// Creates a [`FactBuilder`] for the specified `deftemplate`.
    ///
    /// # Arguments
    ///
    /// * `template_name` - The name of the `deftemplate` for which to create a fact builder.
    ///
    /// # Errors
    ///
    /// * Returns [`ClipsError::InvalidStringError`] if `template_name` contains an interior NUL byte.
    /// * Returns [`ClipsError::DeftemplateNotFoundError`] if the `deftemplate` does not exist in the environment.
    ///
    /// # Example
    ///
    /// ```
    /// # use clips::{Environment, Type, ClipsValue};
    /// # let mut env = Environment::new().unwrap();
    /// env.load_from_str("(deftemplate person (slot name))").unwrap();
    ///
    /// env.add_udf("add_person", vec![Type::VOID], 0, 0, vec![], |udf_env, _ctx| {
    ///     udf_env
    ///         .fact_builder("person").unwrap()
    ///         .put_symbol("name", "Alice").unwrap()
    ///         .assert().unwrap();
    ///     ClipsValue::Void()
    /// }).unwrap();
    /// ```
    pub fn fact_builder<'b>(&'b mut self, template_name: &str) -> Result<FactBuilder<'b>, ClipsError> {
        let template_name_cstr = CString::new(template_name)?;
        let raw = unsafe { clips::CreateFactBuilder(self.env.raw, template_name_cstr.as_ptr()) };
        if raw.is_null() { Err(ClipsError::DeftemplateNotFoundError(template_name.to_owned())) } else { Ok(FactBuilder::new(self.env.clone(), raw)) }
    }

    /// Creates a [`FactModifier`] to update slot values of an existing [`Fact`].
    ///
    /// # Arguments
    ///
    /// * `fact` - The fact to modify.
    ///
    /// # Errors
    ///
    /// * Returns [`ClipsError::EnvironmentMismatchError`] if `fact` belongs to a different [`Environment`].
    /// * Returns [`ClipsError::FactModifierError`] if the modifier cannot be created (for example, if `fact` has already been retracted).
    ///
    /// # Example
    ///
    /// ```
    /// # use clips::{Environment, Type, ClipsValue};
    /// # let mut env = Environment::new().unwrap();
    /// env.load_from_str("(deftemplate person (slot name) (slot age))").unwrap();
    ///
    /// env.add_udf("birthday", vec![Type::VOID], 0, 0, vec![], |udf_env, _ctx| {
    ///     let fact = udf_env
    ///         .fact_builder("person").unwrap()
    ///         .put_symbol("name", "Alice").unwrap()
    ///         .put_int("age", 30).unwrap()
    ///         .assert().unwrap();
    ///
    ///     udf_env
    ///         .fact_modifier(&fact).unwrap()
    ///         .put_int("age", 31).unwrap()
    ///         .modify().unwrap();
    ///     ClipsValue::Void()
    /// }).unwrap();
    /// ```
    pub fn fact_modifier<'b>(&'b mut self, fact: &Fact) -> Result<FactModifier<'b>, ClipsError> {
        if !Rc::ptr_eq(&self.env, &fact.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        let raw = unsafe { clips::CreateFactModifier(self.env.raw, fact.raw) };
        if raw.is_null() { Err(ClipsError::FactModifierError) } else { Ok(FactModifier::new(self.env.clone(), raw)) }
    }

    /// Creates a [`MultifieldBuilder`] with the specified initial capacity.
    ///
    /// # Arguments
    ///
    /// * `size` - The initial capacity of the multifield.
    ///
    /// # Errors
    ///
    /// * Returns [`ClipsError::MultifieldBuilderError`] if the multifield builder cannot be created.
    ///
    /// # Example
    ///
    /// ```
    /// # use clips::{Environment, Type, ClipsValue};
    /// # let mut env = Environment::new().unwrap();
    /// env.add_udf("build_mf", vec![Type::VOID], 0, 0, vec![], |udf_env, _ctx| {
    ///     let mf = udf_env
    ///         .multifield_builder(2).unwrap()
    ///         .put_int(1)
    ///         .put_symbol("two").unwrap()
    ///         .create();
    ///     assert_eq!(mf.len(), 2);
    ///     ClipsValue::Void()
    /// }).unwrap();
    /// ```
    pub fn multifield_builder<'b>(&'b mut self, size: usize) -> Result<MultifieldBuilder<'b>, ClipsError> {
        let raw = unsafe { clips::CreateMultifieldBuilder(self.env.raw, size) };
        if raw.is_null() { Err(ClipsError::MultifieldBuilderError(format!("Failed to create multifield builder with size {size}"))) } else { Ok(MultifieldBuilder::new(self.env.clone(), raw)) }
    }

    /// Retracts a [`Fact`] from the environment.
    ///
    /// # Arguments
    ///
    /// * `fact` - The fact to retract.
    ///
    /// # Errors
    ///
    /// * Returns [`ClipsError::EnvironmentMismatchError`] if `fact` belongs to a different [`Environment`].
    /// * Returns [`ClipsError::RetractFactError`] if the fact cannot be retracted.
    ///
    /// # Example
    ///
    /// ```
    /// # use clips::{Environment, Type, ClipsValue};
    /// # let mut env = Environment::new().unwrap();
    /// env.load_from_str("(deftemplate item (slot id))").unwrap();
    ///
    /// env.add_udf("create_and_retract", vec![Type::VOID], 0, 0, vec![], |udf_env, _ctx| {
    ///     let fact = udf_env
    ///         .fact_builder("item").unwrap()
    ///         .put_int("id", 1).unwrap()
    ///         .assert().unwrap();
    ///
    ///     udf_env.retract_fact(fact).unwrap();
    ///     ClipsValue::Void()
    /// }).unwrap();
    /// ```
    pub fn retract_fact(&mut self, fact: Fact) -> Result<(), ClipsError> {
        if !Rc::ptr_eq(&self.env, &fact.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        let retract_error = unsafe { clips::Retract(fact.raw) };
        match retract_error {
            clips::RetractError_RE_NO_ERROR => Ok(()),
            _ => Err(ClipsError::RetractFactError),
        }
    }
}

/// A CLIPS value type specification for UDF arguments and return values.
///
/// Multiple types can be combined using bitwise OR (`|`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Type(pub u32);

const CODES: &[(u32, char)] = &[(clips::CLIPSType_BOOLEAN_BIT, 'b'), (clips::CLIPSType_INTEGER_BIT, 'l'), (clips::CLIPSType_FLOAT_BIT, 'd'), (clips::CLIPSType_STRING_BIT, 's'), (clips::CLIPSType_SYMBOL_BIT, 'y'), (clips::CLIPSType_VOID_BIT, 'v'), (clips::CLIPSType_MULTIFIELD_BIT, 'm')];

impl Type {
    /// Boolean type.
    pub const BOOLEAN: Self = Self(clips::CLIPSType_BOOLEAN_BIT);
    /// Symbol (unquoted atom) type.
    pub const SYMBOL: Self = Self(clips::CLIPSType_SYMBOL_BIT);
    /// String (quoted) type.
    pub const STRING: Self = Self(clips::CLIPSType_STRING_BIT);
    /// Float type.
    pub const FLOAT: Self = Self(clips::CLIPSType_FLOAT_BIT);
    /// Integer type.
    pub const INTEGER: Self = Self(clips::CLIPSType_INTEGER_BIT);
    /// Void (no return value) type.
    pub const VOID: Self = Self(clips::CLIPSType_VOID_BIT);
    /// Multifield (collection) type.
    pub const MULTIFIELD: Self = Self(clips::CLIPSType_MULTIFIELD_BIT);

    fn format(mask: &Type) -> String {
        if mask.0 == 0 {
            return "*".to_string();
        }
        CODES.iter().filter(|(bit, _)| (mask.0 & *bit) != 0).map(|(_, code)| *code).collect()
    }
}

impl BitOr for Type {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for Type {
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

pub(super) fn format_type_list(types: &[Type]) -> String {
    if types.is_empty() || types.iter().any(|t| t.0 == 0) { "*".to_string() } else { types.iter().map(Type::format).collect() }
}

/// Context for a user-defined function call.
///
/// Provides sequential access to arguments passed to a UDF from CLIPS.
#[derive(Debug)]
pub struct UDFContext {
    raw: *mut clips::UDFContext,
}

impl UDFContext {
    fn new(raw: *mut clips::UDFContext) -> Self {
        Self { raw }
    }

    /// Retrieves the next argument from the UDF call.
    pub fn get_next_argument(&mut self, expected_type: Type) -> Option<ClipsValue> {
        let mut arg = std::mem::MaybeUninit::<clips::UDFValue>::uninit();
        if unsafe { clips::UDFNextArgument(self.raw, expected_type.0, arg.as_mut_ptr()) } { Some(unsafe { arg.assume_init().into() }) } else { None }
    }

    /// Checks if there are more arguments to retrieve.
    pub fn has_next_argument(&self) -> bool {
        unsafe { !(*self.raw).lastArg.is_null() }
    }
}

pub(super) fn register_udf<F>(env: &Rc<EnvironmentInner>, name: &str, return_types: Vec<Type>, min_args: u16, max_args: u16, arg_types: Vec<Vec<Type>>, function: F) -> Result<(), ClipsError>
where
    F: Fn(&mut UdfEnv<'_>, &mut UDFContext) -> ClipsValue + 'static,
{
    let name_cstr = CString::new(name)?;
    let return_types_cstr = CString::new(format_type_list(&return_types))?;
    let arg_types_cstr = CString::new(if arg_types.is_empty() { "*".to_string() } else { format!(";{}", arg_types.iter().map(|types| format_type_list(types)).collect::<Vec<_>>().join(";")) })?;

    let udf_data = Box::new(UdfData { env: Rc::downgrade(env), callback: Box::new(function) });
    let user_data = Box::into_raw(udf_data);

    let err = unsafe { clips::AddUDF(env.raw, name_cstr.as_ptr(), return_types_cstr.as_ptr(), min_args, max_args, arg_types_cstr.as_ptr(), Some(trampoline), c"trampoline".as_ptr(), user_data as *mut c_void) };

    if err == clips::AddUDFError_AUE_NO_ERROR {
        env.udfs.borrow_mut().push(user_data);
        return Ok(());
    }

    unsafe { drop(Box::from_raw(user_data)) };

    match err {
        clips::AddUDFError_AUE_MIN_EXCEEDS_MAX_ERROR => Err(ClipsError::AddUDFMinExceedsMaxError(name.to_owned())),
        clips::AddUDFError_AUE_FUNCTION_NAME_IN_USE_ERROR => Err(ClipsError::AddUDFFunctionNameInUseError(name.to_owned())),
        clips::AddUDFError_AUE_INVALID_ARGUMENT_TYPE_ERROR => Err(ClipsError::AddUDFInvalidArgumentTypeError(name.to_owned())),
        clips::AddUDFError_AUE_INVALID_RETURN_TYPE_ERROR => Err(ClipsError::AddUDFInvalidReturnTypeError(name.to_owned())),
        _ => unreachable!(),
    }
}

fn append_values_to_mb(mb: *mut clips::MultifieldBuilder, vals: &[ClipsValue]) -> Result<(), std::ffi::NulError> {
    for v in vals {
        match v {
            ClipsValue::Integer(i) => unsafe { clips::MBAppendInteger(mb, *i) },
            ClipsValue::Float(f) => unsafe { clips::MBAppendFloat(mb, *f) },
            ClipsValue::Symbol(s) => {
                let cstr = CString::new(s.as_str())?;
                unsafe { clips::MBAppendSymbol(mb, cstr.as_ptr()) };
            }
            ClipsValue::String(s) => {
                let cstr = CString::new(s.as_str())?;
                unsafe { clips::MBAppendString(mb, cstr.as_ptr()) };
            }
            ClipsValue::Multifield(nested) => append_values_to_mb(mb, nested)?,
            ClipsValue::Void() => {}
        }
    }
    Ok(())
}

fn write_udf_return_value(env: *mut clips::Environment, return_value: *mut clips::UDFValue, ret: ClipsValue) -> Result<(), ()> {
    unsafe {
        match ret {
            ClipsValue::Void() => Ok(()),
            ClipsValue::Symbol(s) => {
                let s_cstr = CString::new(s).map_err(|_| ())?;
                (*return_value).__bindgen_anon_1.lexemeValue = clips::CreateSymbol(env, s_cstr.as_ptr());
                Ok(())
            }
            ClipsValue::String(s) => {
                let s_cstr = CString::new(s).map_err(|_| ())?;
                (*return_value).__bindgen_anon_1.lexemeValue = clips::CreateString(env, s_cstr.as_ptr());
                Ok(())
            }
            ClipsValue::Float(f) => {
                (*return_value).__bindgen_anon_1.floatValue = clips::CreateFloat(env, f);
                Ok(())
            }
            ClipsValue::Integer(i) => {
                (*return_value).__bindgen_anon_1.integerValue = clips::CreateInteger(env, i);
                Ok(())
            }
            ClipsValue::Multifield(vals) => {
                let mb = clips::CreateMultifieldBuilder(env, vals.len());
                if mb.is_null() {
                    return Err(());
                }
                let append_res = append_values_to_mb(mb, &vals);
                let mf = if append_res.is_ok() { clips::MBCreate(mb) } else { std::ptr::null_mut() };
                clips::MBDispose(mb);
                append_res.map_err(|_| ())?;
                if mf.is_null() {
                    return Err(());
                }
                (*return_value).__bindgen_anon_1.multifieldValue = mf;
                (*return_value).begin = 0;
                (*return_value).range = (*mf).length;
                Ok(())
            }
        }
    }
}

unsafe extern "C" fn trampoline(env: *mut clips::Environment, context: *mut clips::UDFContext, return_value: *mut clips::UDFValue) {
    if env.is_null() || context.is_null() || return_value.is_null() {
        return;
    }

    let result = catch_unwind(AssertUnwindSafe(|| {
        let user_data = unsafe { (*context).context as *const UdfData };
        if user_data.is_null() {
            return Err(());
        }
        let udf_data = unsafe { &*user_data };
        let env_rc = udf_data.env.upgrade().ok_or(())?;
        let mut udf_env = UdfEnv::new(env_rc);
        let mut udf_ctx = UDFContext::new(context);

        let ret = (udf_data.callback)(&mut udf_env, &mut udf_ctx);
        write_udf_return_value(env, return_value, ret)
    }));

    if !matches!(result, Ok(Ok(()))) {
        unsafe { clips::SetEvaluationError(env, true) };
    }
}
