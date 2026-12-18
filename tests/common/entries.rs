//! Controlled production records for a single, explicitly assembled image.
use sailspan::whole_model::{Binding, TrustedRv32Entries};
use std::collections::BTreeMap;

pub struct Extra<'a>(pub &'a [u8], pub Option<&'a str>, pub u64);

impl TrustedRv32Entries for Extra<'_> {
    fn certify(
        &self,
        _: &Binding,
        machine: &[u8],
        layout: Option<&str>,
    ) -> Result<BTreeMap<u64, String>, String> {
        assert_eq!((machine, layout), (self.0, self.1));
        Ok([(self.2, "entry declared by this assembly fixture".into())].into())
    }
}
