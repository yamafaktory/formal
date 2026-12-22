(function_definition name: (identifier) @name) @function
(identifier) @use
[(integer) (float)] @number
(string_content) @string
(attribute attribute: (identifier) @member)
(class_definition body: (block (function_definition) @method))
(class_definition body: (block (decorated_definition definition: (function_definition) @method)))
(function_definition parameters: (_) @parameters @wide)
