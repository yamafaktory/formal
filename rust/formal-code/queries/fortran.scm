(function (function_statement name: (name) @name)) @function
(subroutine (subroutine_statement name: (name) @name)) @function
(identifier) @use
(number_literal) @number
(string_literal) @string.quoted
((intrinsic_type) @int.i8 (#match? @int.i8 "^(?i)integer\\s*(\\(\\s*(kind\\s*=\\s*)?(1|int8)\\s*\\)|\\*\\s*1)$"))
((intrinsic_type) @int.i16 (#match? @int.i16 "^(?i)integer\\s*(\\(\\s*(kind\\s*=\\s*)?(2|int16)\\s*\\)|\\*\\s*2)$"))
((intrinsic_type) @int.i32 (#match? @int.i32 "^(?i)integer\\s*(\\(\\s*(kind\\s*=\\s*)?(4|int32)\\s*\\)|\\*\\s*4)?$"))
((intrinsic_type) @int.i64 (#match? @int.i64 "^(?i)integer\\s*(\\(\\s*(kind\\s*=\\s*)?(8|int64)\\s*\\)|\\*\\s*8)$"))
((intrinsic_type) @float.f32 (#match? @float.f32 "^(?i)real\\s*(\\(\\s*(kind\\s*=\\s*)?(4|sp|real32)\\s*\\)|\\*\\s*4)?$"))
((intrinsic_type) @float.f64 (#match? @float.f64 "^(?i)(real\\s*[(*]|double)") (#not-match? @float.f64 "^(?i)real\\s*(\\(\\s*(kind\\s*=\\s*)?(4|sp|real32)\\s*\\)|\\*\\s*4)$"))
