use crate::EnvironmentInner;
use clips_sys::clips;
use std::rc::Rc;

#[derive(Debug)]
pub struct Multifield {
    pub(crate) env: Rc<EnvironmentInner>,
    pub(super) raw: *mut clips::Multifield,
}

impl Multifield {
    fn new(env: Rc<EnvironmentInner>, raw: *mut clips::Multifield) -> Self {
        unsafe { clips::RetainMultifield(env.raw, raw) };
        Self { env, raw }
    }
}

impl Drop for Multifield {
    fn drop(&mut self) {
        unsafe { clips::ReleaseMultifield(self.env.raw, self.raw) };
    }
}
