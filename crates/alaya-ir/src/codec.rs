// Compact tagged arrays, with one declaration shared by encoder and decoder.
// A missing operand or extra field must never turn into a different rule.
#[macro_export]
macro_rules! tagged {
    ($(#[$meta:meta])* pub enum $name:ident $(<$param:ident>)? {
        $($tag:literal => $variant:ident $(($($field:ident : $ty:ty),+))?),+ $(,)?
    }) => {
        $(#[$meta])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum $name $(<$param>)? { $($variant $(($($ty),+))?),+ }

        impl $(<$param: serde::Serialize>)? serde::Serialize for $name $(<$param>)? {
            fn serialize<S: serde::Serializer>(&self, ser: S) -> std::result::Result<S::Ok, S::Error> {
                match self {
                    $(Self::$variant $(($($field),+))? =>
                        serde::Serialize::serialize(&($tag, $($($field,)+)?), ser),)+
                }
            }
        }

        impl<'de $(, $param: serde::Deserialize<'de>)?> serde::Deserialize<'de> for $name $(<$param>)? {
            fn deserialize<D: serde::Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
                struct Read<T>(std::marker::PhantomData<T>);
                impl<'de $(, $param: serde::Deserialize<'de>)?> serde::de::Visitor<'de> for Read<$name $(<$param>)?> {
                    type Value = $name $(<$param>)?;
                    fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                        write!(f, "tagged {} array", stringify!($name))
                    }
                    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A)
                        -> std::result::Result<Self::Value, A::Error> {
                        use serde::de::Error;
                        let tag: String = seq.next_element()?.ok_or_else(|| A::Error::custom("missing tag"))?;
                        let value = match tag.as_str() {
                            $($tag => $name::$variant $(($(seq.next_element::<$ty>()?
                                .ok_or_else(|| A::Error::custom(concat!("missing ", stringify!($field))))?),+))?,)+
                            _ => return Err(A::Error::custom(format!("unknown {} tag {tag}", stringify!($name)))),
                        };
                        if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                            return Err(A::Error::custom(format!("extra field on {tag}")));
                        }
                        Ok(value)
                    }
                }
                de.deserialize_seq(Read::<Self>(std::marker::PhantomData))
            }
        }
    };
}
