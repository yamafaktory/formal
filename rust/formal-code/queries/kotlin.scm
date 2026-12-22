(function_declaration name: (identifier) @name) @function
(identifier) @use
[(number_literal) (float_literal)] @number
(string_content) @string
(character_literal) @string.quoted
((user_type (identifier) @int.i8) (#eq? @int.i8 "Byte"))
((user_type (identifier) @int.i16) (#eq? @int.i16 "Short"))
((user_type (identifier) @int.i32) (#eq? @int.i32 "Int"))
((user_type (identifier) @int.i64) (#eq? @int.i64 "Long"))
((user_type (identifier) @int.u8) (#eq? @int.u8 "UByte"))
((user_type (identifier) @int.u16) (#any-of? @int.u16 "UShort" "Char"))
((user_type (identifier) @int.u32) (#eq? @int.u32 "UInt"))
((user_type (identifier) @int.u64) (#eq? @int.u64 "ULong"))
((user_type (identifier) @float.f32) (#eq? @float.f32 "Float"))
((user_type (identifier) @float.f64) (#eq? @float.f64 "Double"))
((user_type (identifier) @wide) (#eq? @wide "BigInteger"))
(function_declaration (function_value_parameters) @parameters)
(function_declaration (user_type) @parameters name: (identifier))
