(let_binding pattern: (value_name) @name (parameter)) @function
(let_binding pattern: (value_name) @name body: (fun_expression)) @function
(value_name) @use
(number) @number
(string_content) @string
((type_constructor) @int.i63 (#eq? @int.i63 "int"))
((type_constructor) @int.i32 (#eq? @int.i32 "int32"))
((type_constructor) @int.i64 (#any-of? @int.i64 "int64" "nativeint"))
((type_constructor_path) @int.i32 (#eq? @int.i32 "Int32.t"))
((type_constructor_path) @int.i64 (#any-of? @int.i64 "Int64.t" "Nativeint.t"))
((type_constructor_path) @wide (#eq? @wide "Z.t"))
(let_binding (parameter) @parameters)
(let_binding body: (fun_expression (parameter) @parameters))
