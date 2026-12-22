(method_declaration name: (identifier) @name) @function
(local_function_statement name: (identifier) @name) @function
(constructor_declaration name: (identifier) @name) @function
(identifier) @use
[(integer_literal) (real_literal)] @number
(string_literal_content) @string
(character_literal_content) @string
((predefined_type) @int.i8 (#eq? @int.i8 "sbyte"))
((predefined_type) @int.i16 (#eq? @int.i16 "short"))
((predefined_type) @int.i32 (#eq? @int.i32 "int"))
((predefined_type) @int.i64 (#any-of? @int.i64 "long" "nint"))
((predefined_type) @int.u8 (#eq? @int.u8 "byte"))
((predefined_type) @int.u16 (#any-of? @int.u16 "ushort" "char"))
((predefined_type) @int.u32 (#eq? @int.u32 "uint"))
((predefined_type) @int.u64 (#any-of? @int.u64 "ulong" "nuint"))
((identifier) @int.i128 (#eq? @int.i128 "Int128"))
((identifier) @int.u128 (#eq? @int.u128 "UInt128"))
((predefined_type) @float.f32 (#eq? @float.f32 "float"))
((predefined_type) @float.f64 (#eq? @float.f64 "double"))
((identifier) @wide (#eq? @wide "BigInteger"))
(method_declaration parameters: (_) @parameters)
(local_function_statement parameters: (_) @parameters)
(constructor_declaration parameters: (_) @parameters)
