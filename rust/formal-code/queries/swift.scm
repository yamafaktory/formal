(function_declaration name: (simple_identifier) @name) @function
(simple_identifier) @use
[(integer_literal) (hex_literal) (oct_literal) (bin_literal) (real_literal)] @number
(line_str_text) @string
(multi_line_str_text) @string
((type_identifier) @int.i8 (#eq? @int.i8 "Int8"))
((type_identifier) @int.i16 (#eq? @int.i16 "Int16"))
((type_identifier) @int.i32 (#eq? @int.i32 "Int32"))
((type_identifier) @int.i64 (#any-of? @int.i64 "Int64" "Int"))
((type_identifier) @int.u8 (#eq? @int.u8 "UInt8"))
((type_identifier) @int.u16 (#eq? @int.u16 "UInt16"))
((type_identifier) @int.u32 (#eq? @int.u32 "UInt32"))
((type_identifier) @int.u64 (#any-of? @int.u64 "UInt64" "UInt"))
((type_identifier) @int.i128 (#eq? @int.i128 "Int128"))
((type_identifier) @int.u128 (#eq? @int.u128 "UInt128"))
((type_identifier) @float.f32 (#eq? @float.f32 "Float"))
((type_identifier) @float.f64 (#eq? @float.f64 "Double"))
(function_declaration (parameter) @parameters)
((type_identifier) @wide (#eq? @wide "BigInt"))
