use crate::EnvironmentInner;
use clips_sys::clips;
use std::{marker::PhantomData, rc::Rc};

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
}

impl Drop for Multifield {
    fn drop(&mut self) {
        unsafe { clips::ReleaseMultifield(self.env.raw, self.raw) };
    }
}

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

    // put_int, put_float, put_symbol, put_string, put_multifield...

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
