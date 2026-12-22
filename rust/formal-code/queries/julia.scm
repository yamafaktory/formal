(function_definition (signature (call_expression . (identifier) @name))) @function
(function_definition (signature (typed_expression (call_expression . (identifier) @name)))) @function
(assignment . (call_expression . (identifier) @name)) @function
(identifier) @use
[(integer_literal) (float_literal)] @number
(string_literal (content) @string)
(character_literal) @string.quoted
((identifier) @int.i8 (#eq? @int.i8 "Int8"))
((identifier) @int.i16 (#eq? @int.i16 "Int16"))
((identifier) @int.i32 (#eq? @int.i32 "Int32"))
((identifier) @int.i64 (#any-of? @int.i64 "Int64" "Int"))
((identifier) @int.u8 (#eq? @int.u8 "UInt8"))
((identifier) @int.u16 (#eq? @int.u16 "UInt16"))
((identifier) @int.u32 (#eq? @int.u32 "UInt32"))
((identifier) @int.u64 (#any-of? @int.u64 "UInt64" "UInt"))
((identifier) @int.i128 (#eq? @int.i128 "Int128"))
((identifier) @int.u128 (#eq? @int.u128 "UInt128"))
((identifier) @float.f32 (#eq? @float.f32 "Float32"))
((identifier) @float.f64 (#eq? @float.f64 "Float64"))
((identifier) @wide (#eq? @wide "BigInt"))
(function_definition (signature (call_expression (argument_list) @parameters)))
(function_definition (signature (typed_expression (call_expression (argument_list) @parameters))))
(assignment . (call_expression (argument_list) @parameters))
