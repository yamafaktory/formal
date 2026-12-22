(function_declaration name: (identifier) @name) @function
(identifier) @use
[(integer) (float)] @number
(string_content) @string
(character_content) @string
((builtin_type) @int.i8 (#eq? @int.i8 "i8"))
((builtin_type) @int.i16 (#eq? @int.i16 "i16"))
((builtin_type) @int.i32 (#any-of? @int.i32 "i32" "c_int"))
((builtin_type) @int.i64 (#any-of? @int.i64 "i64" "isize" "c_long"))
((builtin_type) @int.u8 (#eq? @int.u8 "u8"))
((builtin_type) @int.u16 (#eq? @int.u16 "u16"))
((builtin_type) @int.u32 (#any-of? @int.u32 "u32" "c_uint"))
((builtin_type) @int.u64 (#any-of? @int.u64 "u64" "usize" "c_ulong"))
((builtin_type) @int.i128 (#eq? @int.i128 "i128"))
((builtin_type) @int.u128 (#eq? @int.u128 "u128"))
((builtin_type) @float.f32 (#eq? @float.f32 "f32"))
((builtin_type) @float.f64 (#eq? @float.f64 "f64"))
(function_declaration (parameters) @parameters)
