(function_declaration name: (identifier) @name) @function
(method_declaration name: (field_identifier) @name) @function
[(identifier) (field_identifier)] @use
[(int_literal) (float_literal)] @number
(interpreted_string_literal_content) @string
(raw_string_literal_content) @string
(rune_literal) @string.quoted
((type_identifier) @int.i8 (#eq? @int.i8 "int8"))
((type_identifier) @int.i16 (#eq? @int.i16 "int16"))
((type_identifier) @int.i32 (#any-of? @int.i32 "int32" "rune"))
((type_identifier) @int.i64 (#any-of? @int.i64 "int64" "int"))
((type_identifier) @int.u8 (#any-of? @int.u8 "uint8" "byte"))
((type_identifier) @int.u16 (#eq? @int.u16 "uint16"))
((type_identifier) @int.u32 (#eq? @int.u32 "uint32"))
((type_identifier) @int.u64 (#any-of? @int.u64 "uint64" "uint" "uintptr"))
((type_identifier) @float.f32 (#eq? @float.f32 "float32"))
((type_identifier) @float.f64 (#eq? @float.f64 "float64"))
((qualified_type) @wide (#eq? @wide "big.Int"))
(function_declaration parameters: (_) @parameters)
(method_declaration parameters: (_) @parameters)
