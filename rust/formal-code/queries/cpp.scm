(function_definition declarator: (function_declarator declarator: [(identifier) (field_identifier)] @name)) @function
(function_definition declarator: (function_declarator declarator: (qualified_identifier name: (identifier) @name))) @function
(function_definition declarator: (pointer_declarator declarator: (function_declarator declarator: [(identifier) (field_identifier)] @name))) @function
(function_definition declarator: (reference_declarator (function_declarator declarator: [(identifier) (field_identifier)] @name))) @function
[(identifier) (field_identifier)] @use
(number_literal) @number
(string_content) @string
(char_literal (character) @string)
([(primitive_type) (type_identifier)] @int.i8 (#eq? @int.i8 "int8_t"))
([(primitive_type) (type_identifier)] @int.i16 (#eq? @int.i16 "int16_t"))
([(primitive_type) (type_identifier)] @int.i32 (#any-of? @int.i32 "int" "int32_t"))
([(primitive_type) (type_identifier)] @int.i64 (#any-of? @int.i64 "int64_t" "ssize_t" "intptr_t" "ptrdiff_t"))
([(primitive_type) (type_identifier)] @int.u8 (#eq? @int.u8 "uint8_t"))
([(primitive_type) (type_identifier)] @int.u16 (#eq? @int.u16 "uint16_t"))
([(primitive_type) (type_identifier)] @int.u32 (#eq? @int.u32 "uint32_t"))
([(primitive_type) (type_identifier)] @int.u64 (#any-of? @int.u64 "uint64_t" "size_t" "uintptr_t"))
((sized_type_specifier) @int.i8 (#match? @int.i8 "^(signed|char|const|volatile)(\\s+(signed|char|const|volatile))*$") (#match? @int.i8 "char"))
((sized_type_specifier) @int.i16 (#match? @int.i16 "^(signed|short|int|const|volatile)(\\s+(signed|short|int|const|volatile))*$") (#match? @int.i16 "short"))
((sized_type_specifier) @int.i32 (#match? @int.i32 "^(signed|int|const|volatile)(\\s+(signed|int|const|volatile))*$") (#match? @int.i32 "signed"))
((sized_type_specifier) @int.i64 (#match? @int.i64 "^(signed|long|int|const|volatile)(\\s+(signed|long|int|const|volatile))*$") (#match? @int.i64 "long"))
((sized_type_specifier) @int.u8 (#match? @int.u8 "^(unsigned|char|const|volatile)(\\s+(unsigned|char|const|volatile))*$") (#match? @int.u8 "unsigned") (#match? @int.u8 "char"))
((sized_type_specifier) @int.u16 (#match? @int.u16 "^(unsigned|short|int|const|volatile)(\\s+(unsigned|short|int|const|volatile))*$") (#match? @int.u16 "unsigned") (#match? @int.u16 "short"))
((sized_type_specifier) @int.u32 (#match? @int.u32 "^(unsigned|int|const|volatile)(\\s+(unsigned|int|const|volatile))*$") (#match? @int.u32 "unsigned"))
((sized_type_specifier) @int.u64 (#match? @int.u64 "^(unsigned|long|int|const|volatile)(\\s+(unsigned|long|int|const|volatile))*$") (#match? @int.u64 "unsigned") (#match? @int.u64 "long"))
([(primitive_type) (type_identifier)] @int.i128 (#any-of? @int.i128 "__int128" "__int128_t"))
([(primitive_type) (type_identifier)] @int.u128 (#eq? @int.u128 "__uint128_t"))
((sized_type_specifier) @int.u128 (#match? @int.u128 "unsigned") (#match? @int.u128 "__int128"))
((primitive_type) @float.f32 (#eq? @float.f32 "float"))
((primitive_type) @float.f64 (#eq? @float.f64 "double"))
(function_definition declarator: (function_declarator parameters: (_) @parameters))
(function_definition declarator: (pointer_declarator declarator: (function_declarator parameters: (_) @parameters)))
(function_definition declarator: (reference_declarator (function_declarator parameters: (_) @parameters)))
((type_identifier) @wide (#eq? @wide "mpz_class"))
