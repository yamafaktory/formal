(function_definition declarator: (function_declarator declarator: [(identifier) (field_identifier)] @name)) @function
(function_definition declarator: (function_declarator declarator: (qualified_identifier name: (identifier) @name))) @function
(function_definition declarator: (pointer_declarator declarator: (function_declarator declarator: [(identifier) (field_identifier)] @name))) @function
(function_definition declarator: (reference_declarator (function_declarator declarator: [(identifier) (field_identifier)] @name))) @function
[(identifier) (field_identifier)] @use
(number_literal) @number
(string_content) @string
(char_literal (character) @string)
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.i8 (#any-of? @int.i8 "int8_t" "signed char"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.i16 (#any-of? @int.i16 "int16_t" "short" "short int" "signed short"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.i32 (#any-of? @int.i32 "int" "int32_t" "signed" "signed int"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.i64 (#any-of? @int.i64 "long" "long int" "long long" "long long int" "signed long" "int64_t" "ssize_t" "intptr_t" "ptrdiff_t"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.u8 (#any-of? @int.u8 "uint8_t" "unsigned char"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.u16 (#any-of? @int.u16 "uint16_t" "unsigned short"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.u32 (#any-of? @int.u32 "unsigned" "unsigned int" "uint32_t"))
([(primitive_type) (sized_type_specifier) (type_identifier)] @int.u64 (#any-of? @int.u64 "unsigned long" "unsigned long long" "uint64_t" "size_t" "uintptr_t"))
