(function_declaration name: (identifier) @name) @function
(generator_function_declaration name: (identifier) @name) @function
(method_definition name: (property_identifier) @name) @function
(variable_declarator name: (identifier) @name value: [(arrow_function) (function_expression)]) @function
[(identifier) (property_identifier)] @use
(number) @number
(string_fragment) @string
(member_expression property: (property_identifier) @member)
(method_definition) @method
((number) @unbounded (#match? @unbounded "n$"))
((identifier) @unbounded (#eq? @unbounded "BigInt"))
