(function_item name: (identifier) @name) @function
[(identifier) (field_identifier)] @use
[(integer_literal) (float_literal)] @number
(string_content) @string
(char_literal) @string.quoted
((primitive_type) @int.i8 (#eq? @int.i8 "i8"))
((primitive_type) @int.i16 (#eq? @int.i16 "i16"))
((primitive_type) @int.i32 (#eq? @int.i32 "i32"))
((primitive_type) @int.i64 (#any-of? @int.i64 "i64" "isize"))
((primitive_type) @int.u8 (#eq? @int.u8 "u8"))
((primitive_type) @int.u16 (#eq? @int.u16 "u16"))
((primitive_type) @int.u32 (#eq? @int.u32 "u32"))
((primitive_type) @int.u64 (#any-of? @int.u64 "u64" "usize"))
((primitive_type) @int.i128 (#eq? @int.i128 "i128"))
((primitive_type) @int.u128 (#eq? @int.u128 "u128"))
(field_identifier) @member
(scoped_identifier name: (identifier) @member)
(impl_item body: (declaration_list (function_item) @method))
((primitive_type) @float.f32 (#eq? @float.f32 "f32"))
((primitive_type) @float.f64 (#eq? @float.f64 "f64"))
(token_tree ["." "::"] . (identifier) @member)
((type_identifier) @wide (#any-of? @wide "BigInt" "BigUint"))
(function_item parameters: (_) @parameters)
