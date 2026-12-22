(function_declaration signature: (function_signature name: (identifier) @name)) @function
(method_declaration signature: (method_signature (function_signature name: (identifier) @name))) @function
(local_function_declaration (function_signature name: (identifier) @name)) @function
(identifier) @use
[(decimal_integer_literal) (hex_integer_literal) (decimal_floating_point_literal)] @number
(template_chars_double_single) @string
(template_chars_single_single) @string
(template_chars_double) @string
(template_chars_single) @string
((type_identifier) @int.i64 (#eq? @int.i64 "int"))
((type_identifier) @wide (#eq? @wide "BigInt"))
(function_signature (formal_parameter_list) @parameters)
