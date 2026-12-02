use clips_sys::clips;
pub use fact::{Fact, FactBuilder, FactModifier};
use std::{
    error,
    ffi::{self, CString, c_char},
    fmt,
    path::Path,
    rc::Rc,
};
pub use udf::{Type, UDFContext, UdfEnv};
pub use value::{ClipsValue, Multifield, MultifieldBuilder};

mod fact;
mod udf;
mod value;

#[derive(Debug)]
struct EnvironmentInner {
    raw: *mut clips::Environment,
    udfs: std::cell::RefCell<Vec<*mut udf::UdfData>>,
}

impl Drop for EnvironmentInner {
    fn drop(&mut self) {
        unsafe { clips::DestroyEnvironment(self.raw) };
        for ptr in self.udfs.borrow_mut().drain(..) {
            unsafe { drop(Box::from_raw(ptr)) };
        }
    }
}

pub struct Environment {
    inner: Rc<EnvironmentInner>,
}

impl Environment {
    /// Creates a new CLIPS environment.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::CreateEnvironmentError` if the environment cannot be created.
    pub fn new() -> Result<Self, ClipsError> {
        let raw = unsafe { clips::CreateEnvironment() };
        if raw.is_null() { Err(ClipsError::CreateEnvironmentError) } else { Ok(Self { inner: Rc::new(EnvironmentInner { raw, udfs: std::cell::RefCell::new(Vec::new()) }) }) }
    }

    /// Creates a fact builder for the specified deftemplate.
    ///
    /// # Arguments
    ///
    /// * `template_name` - The name of the deftemplate for which to create a fact builder.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::DeftemplateNotFoundError` if the deftemplate does not exist in the environment.
    pub fn fact_builder<'env>(&'env mut self, template_name: &str) -> Result<FactBuilder<'env>, ClipsError> {
        let template_name_cstr = CString::new(template_name)?;
        let raw = unsafe { clips::CreateFactBuilder(self.inner.raw, template_name_cstr.as_ptr()) };
        if raw.is_null() { Err(ClipsError::DeftemplateNotFoundError(template_name.to_owned())) } else { Ok(FactBuilder::new(self.inner.clone(), raw)) }
    }

    /// Creates a fact modifier for the specified fact.
    ///
    /// # Arguments
    ///
    /// * `fact` - The fact to modify.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::FactModifierError` if the fact cannot be modified.
    pub fn fact_modifier<'env>(&'env mut self, fact: &fact::Fact) -> Result<FactModifier<'env>, ClipsError> {
        if !Rc::ptr_eq(&self.inner, &fact.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        let raw = unsafe { clips::CreateFactModifier(self.inner.raw, fact.raw) };
        if raw.is_null() { Err(ClipsError::FactModifierError) } else { Ok(FactModifier::new(self.inner.clone(), raw)) }
    }

    /// Creates a multifield builder with the specified size.
    ///
    /// # Arguments
    ///
    /// * `size` - The number of elements the multifield will contain.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::MultifieldBuilderError` if the multifield builder cannot be created.
    pub fn multifield_builder<'env>(&'env mut self, size: usize) -> Result<MultifieldBuilder<'env>, ClipsError> {
        let raw = unsafe { clips::CreateMultifieldBuilder(self.inner.raw, size) };
        if raw.is_null() { Err(ClipsError::MultifieldBuilderError(format!("Failed to create multifield builder with size {size}"))) } else { Ok(MultifieldBuilder::new(self.inner.clone(), raw)) }
    }

    /// Retracts a fact from the environment.
    ///
    /// # Arguments
    ///
    /// * `fact` - The fact to retract
    ///
    /// # Returns
    ///
    /// `Ok(())` if retraction succeeds, or an error if it fails.
    pub fn retract_fact(&mut self, fact: Fact) -> Result<(), ClipsError> {
        if !Rc::ptr_eq(&self.inner, &fact.env) {
            return Err(ClipsError::EnvironmentMismatchError);
        }
        let retract_error = unsafe { clips::Retract(fact.raw) };
        match retract_error {
            clips::RetractError_RE_NO_ERROR => Ok(()),
            _ => Err(ClipsError::RetractFactError),
        }
    }

    pub fn add_udf<F>(&mut self, name: &str, return_types: Vec<Type>, min_args: u16, max_args: u16, arg_types: Vec<Vec<Type>>, function: F) -> Result<(), ClipsError>
    where
        F: Fn(&mut UdfEnv<'_>, &mut UDFContext) -> ClipsValue + 'static,
    {
        udf::register_udf(&self.inner, name, return_types, min_args, max_args, arg_types, function)
    }

    /// Clears all constructs (facts, rules, templates) from the environment.
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::ClearError` if the clear operation fails.
    pub fn clear(&mut self) -> Result<(), ClipsError> {
        if unsafe { clips::Clear(self.inner.raw) } { Ok(()) } else { Err(ClipsError::ClearError) }
    }

    /// Loads CLIPS constructs from a string.
    ///
    /// # Arguments
    ///
    /// * `string` - A CLIPS language string containing deftemplate, defrule, or other constructs
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::LoadFromStringError` if parsing fails.
    pub fn load_from_str(&mut self, string: &str) -> Result<(), ClipsError> {
        if unsafe { clips::LoadFromString(self.inner.raw, string.as_ptr() as *const c_char, string.len()) } { Ok(()) } else { Err(ClipsError::LoadFromStringError(string.to_owned())) }
    }

    /// Loads CLIPS constructs from a file.
    ///
    /// # Arguments
    ///
    /// * `path` - Path to the CLIPS file
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::InvalidPathError` if the path is not valid UTF-8,
    /// `ClipsError::InvalidStringError` if it contains an interior NUL byte,
    /// `ClipsError::LoadOpenFileError` if the file cannot be opened,
    /// or `ClipsError::LoadParsingError` if parsing fails.
    pub fn load(&mut self, path: &Path) -> Result<(), ClipsError> {
        let path_str = path.to_str().ok_or(ClipsError::InvalidPathError)?;
        let path_cstr = CString::new(path_str)?;
        let load_error = unsafe { clips::Load(self.inner.raw, path_cstr.as_ptr()) };

        match load_error {
            clips::LoadError_LE_NO_ERROR => Ok(()),
            clips::LoadError_LE_OPEN_FILE_ERROR => Err(ClipsError::LoadOpenFileError(path_str.to_owned())),
            clips::LoadError_LE_PARSING_ERROR => Err(ClipsError::LoadParsingError(path_str.to_owned())),
            _ => unreachable!(),
        }
    }

    /// Builds a single construct from a string.
    ///
    /// Similar to `load_from_str`, but for a single construct.
    ///
    /// # Arguments
    ///
    /// * `construct` - A CLIPS construct string (e.g., "(deftemplate foo (slot x))")
    ///
    /// # Errors
    ///
    /// Returns `ClipsError::InvalidStringError` if the string contains an interior NUL byte,
    /// or `ClipsError::BuildParsingError` if the construct is invalid.
    pub fn build(&mut self, construct: &str) -> Result<(), ClipsError> {
        let construct_cstr = CString::new(construct)?;
        let build_error = unsafe { clips::Build(self.inner.raw, construct_cstr.as_ptr()) };
        match build_error {
            clips::BuildError_BE_NO_ERROR => Ok(()),
            clips::BuildError_BE_COULD_NOT_BUILD_ERROR | clips::BuildError_BE_CONSTRUCT_NOT_FOUND_ERROR | clips::BuildError_BE_PARSING_ERROR => Err(ClipsError::BuildParsingError(construct.to_owned())),
            _ => unreachable!(),
        }
    }

    /// Resets the environment to its initial state.
    ///
    /// This executes deffacts and initial-fact, preparing the engine for rule execution.
    pub fn reset(&mut self) {
        unsafe { clips::Reset(self.inner.raw) };
    }

    /// Runs the inference engine until no more rules fire or the limit is reached.
    ///
    /// # Arguments
    ///
    /// * `limit` - Maximum number of rule firings. Use -1 for no limit.
    ///
    /// # Returns
    ///
    /// The number of rules that fired.
    pub fn run(&mut self, limit: i64) -> i64 {
        unsafe { clips::Run(self.inner.raw, limit) }
    }
}

/// Errors that can occur when using the CLIPS environment.
#[derive(Debug)]
pub enum ClipsError {
    /// Failed to create a new CLIPS environment.
    CreateEnvironmentError,
    /// Failed to clear the environment.
    ClearError,
    /// Failed to load constructs from a string.
    LoadFromStringError(String),
    /// Failed to build a construct (contains the construct string).
    BuildParsingError(String),
    /// Failed to open a file during load (contains the file path).
    LoadOpenFileError(String),
    /// Failed to parse a file or string during load (contains the source).
    LoadParsingError(String),
    /// Deftemplate not found when creating a fact builder (contains the template name).
    DeftemplateNotFoundError(String),
    /// Failed to create a fact modifier (e.g., the fact was already retracted).
    FactModifierError,
    /// A slot was not found in a fact template (contains the slot name).
    PutSlotSlotNotFoundError(String),
    /// Type mismatch when setting a slot value (contains the slot name).
    PutSlotTypeError(String),
    /// Invalid range for a slot value (contains the slot name).
    PutSlotRangeError(String),
    /// Invalid value for a slot (contains the slot name).
    PutSlotAllowedValuesError(String),
    /// Invalid number of values for a multislot (contains the slot name).
    PutSlotCardinalityError(String),
    /// Target fact is no longer valid (contains the slot name).
    PutSlotInvalidTargetError(String),
    /// Failed to create a multifield builder.
    MultifieldBuilderError(String),
    /// Failed to assert a fact built with the fact builder.
    AssertFactError,
    /// Failed to modify a fact using the fact modifier.
    ModifyFactError,
    /// Failed to retract a fact.
    RetractFactError,
    /// Minimum number of arguments exceeds maximum for a UDF (contains the function name).
    AddUDFMinExceedsMaxError(String),
    /// Function name is already in use (contains the function name).
    AddUDFFunctionNameInUseError(String),
    /// Invalid argument type for a UDF (contains the function name).
    AddUDFInvalidArgumentTypeError(String),
    /// Invalid return type for a UDF (contains the function name).
    AddUDFInvalidReturnTypeError(String),
    /// Invalid string error (contains the underlying NulError).
    InvalidStringError(std::ffi::NulError),
    /// A file path was not valid UTF-8.
    InvalidPathError,
    /// A fact or multifield belonged to a different environment.
    EnvironmentMismatchError,
}

impl From<ffi::NulError> for ClipsError {
    fn from(err: ffi::NulError) -> Self {
        ClipsError::InvalidStringError(err)
    }
}

impl error::Error for ClipsError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            ClipsError::InvalidStringError(e) => Some(e),
            _ => None,
        }
    }
}

impl fmt::Display for ClipsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self {
            ClipsError::CreateEnvironmentError => write!(f, "Failed to create environment"),
            ClipsError::ClearError => write!(f, "Failed to clear environment"),
            ClipsError::LoadFromStringError(s) => write!(f, "Failed to load from string: {s}"),
            ClipsError::BuildParsingError(s) => write!(f, "Failed to build construct: {s}"),
            ClipsError::LoadOpenFileError(s) => write!(f, "Failed to open file: {s}"),
            ClipsError::LoadParsingError(s) => write!(f, "Failed to parse file: {s}"),
            ClipsError::DeftemplateNotFoundError(s) => write!(f, "Deftemplate '{s}' not found"),
            ClipsError::FactModifierError => write!(f, "Failed to create fact modifier"),
            ClipsError::PutSlotSlotNotFoundError(s) => write!(f, "Slot '{s}' not found"),
            ClipsError::PutSlotTypeError(s) => write!(f, "Type error for '{s}' slot"),
            ClipsError::PutSlotRangeError(s) => write!(f, "Range error for '{s}' slot"),
            ClipsError::PutSlotAllowedValuesError(s) => write!(f, "Allowed values error for '{s}' slot"),
            ClipsError::PutSlotCardinalityError(s) => write!(f, "Cardinality error for slot: {s}"),
            ClipsError::PutSlotInvalidTargetError(s) => write!(f, "Invalid target fact for slot: {s}"),
            ClipsError::MultifieldBuilderError(s) => write!(f, "Failed to create multifield builder: {s}"),
            ClipsError::AssertFactError => write!(f, "Failed to assert fact"),
            ClipsError::ModifyFactError => write!(f, "Failed to modify fact"),
            ClipsError::RetractFactError => write!(f, "Failed to retract fact"),
            ClipsError::AddUDFMinExceedsMaxError(s) => write!(f, "Minimum number of arguments exceeds maximum for '{s}' UDF"),
            ClipsError::AddUDFFunctionNameInUseError(s) => write!(f, "Function name '{s}' is already in use"),
            ClipsError::AddUDFInvalidArgumentTypeError(s) => write!(f, "Invalid argument type for '{s}' UDF"),
            ClipsError::AddUDFInvalidReturnTypeError(s) => write!(f, "Invalid return type for '{s}' UDF"),
            ClipsError::InvalidStringError(e) => write!(f, "Invalid string: {}", e),
            ClipsError::InvalidPathError => write!(f, "Path is not valid UTF-8"),
            ClipsError::EnvironmentMismatchError => write!(f, "Object belongs to a different CLIPS environment"),
        }
    }
}
