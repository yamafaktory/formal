(function_definition name: (identifier) @name) @function
(identifier) @use
[(integer_literal) (floating_point_literal)] @number
(string) @string.quoted
(character_literal) @string.quoted
((type_identifier) @int.i8 (#eq? @int.i8 "Byte"))
((type_identifier) @int.i16 (#eq? @int.i16 "Short"))
((type_identifier) @int.i32 (#eq? @int.i32 "Int"))
((type_identifier) @int.i64 (#eq? @int.i64 "Long"))
((type_identifier) @int.u16 (#eq? @int.u16 "Char"))
((type_identifier) @float.f32 (#eq? @float.f32 "Float"))
((type_identifier) @float.f64 (#eq? @float.f64 "Double"))
((type_identifier) @wide (#any-of? @wide "BigInt" "BigInteger"))
(function_definition parameters: (_) @parameters)
