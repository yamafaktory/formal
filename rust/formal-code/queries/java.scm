(method_declaration name: (identifier) @name) @function
(constructor_declaration name: (identifier) @name) @function
(identifier) @use
[(decimal_integer_literal) (hex_integer_literal) (octal_integer_literal) (binary_integer_literal) (decimal_floating_point_literal)] @number
(string_fragment) @string
(character_literal) @string.quoted
((integral_type) @int.i8 (#eq? @int.i8 "byte"))
((integral_type) @int.i16 (#eq? @int.i16 "short"))
((integral_type) @int.i32 (#eq? @int.i32 "int"))
((integral_type) @int.i64 (#eq? @int.i64 "long"))
((integral_type) @int.u16 (#eq? @int.u16 "char"))
((floating_point_type) @float.f32 (#eq? @float.f32 "float"))
((floating_point_type) @float.f64 (#eq? @float.f64 "double"))
((type_identifier) @wide (#eq? @wide "BigInteger"))
(method_declaration parameters: (_) @parameters)
(constructor_declaration parameters: (_) @parameters)
