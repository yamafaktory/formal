//! A value that many copies of the translator hold together. Formal copies its state before each
//! part that it may have to translate again, so a part that no one changes is not copied.

use std::{
    ops::{
        Deref,
        DerefMut,
    },
    rc::Rc,
};

pub(super) struct Together<T>(Rc<T>);

impl<T> Clone for Together<T> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<T: Default> Default for Together<T> {
    fn default() -> Self {
        Self(Rc::new(T::default()))
    }
}

impl<T> From<T> for Together<T> {
    fn from(held: T) -> Self {
        Self(Rc::new(held))
    }
}

impl<T> Deref for Together<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> DerefMut for Together<T> {
    fn deref_mut(&mut self) -> &mut T {
        Rc::make_mut(&mut self.0)
    }
}

impl<T: Clone> Together<T> {
    pub(super) fn taken(self) -> T {
        Rc::unwrap_or_clone(self.0)
    }
}
