(function_definition name: (name) @name) @function
(method_declaration name: (name) @name) @function
(name) @use
[(integer) (float)] @number
(string_content) @string
((primitive_type) @int.i64 (#eq? @int.i64 "int"))
((named_type) @wide (#any-of? @wide "GMP" "\\GMP"))
(function_definition parameters: (_) @parameters)
(method_declaration parameters: (_) @parameters)
