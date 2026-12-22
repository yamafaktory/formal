(function name: (variable) @name) @function
(bind name: (variable) @name) @function
(variable) @use
[(integer) (float)] @number
(string) @string.quoted
(char) @string.quoted
(signature name: (variable) @name) @function
((name) @int.i8 (#eq? @int.i8 "Int8"))
((name) @int.i16 (#eq? @int.i16 "Int16"))
((name) @int.i32 (#eq? @int.i32 "Int32"))
((name) @int.i64 (#any-of? @int.i64 "Int64" "Int"))
((name) @int.u8 (#eq? @int.u8 "Word8"))
((name) @int.u16 (#eq? @int.u16 "Word16"))
((name) @int.u32 (#eq? @int.u32 "Word32"))
((name) @int.u64 (#any-of? @int.u64 "Word64" "Word"))
((name) @float.f32 (#eq? @float.f32 "Float"))
((name) @float.f64 (#eq? @float.f64 "Double"))
((name) @wide (#any-of? @wide "Integer" "Natural"))
(function parameter: (_) @parameters)
[(function name: (_)) (bind)] @body
