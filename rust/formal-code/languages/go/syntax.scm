((source_file) @language
  (#set! overflow "wrap") (#set! integer "isize") (#set! index "stop")
  (#set! "+" "add") (#set! "-" "subtract") (#set! "*" "multiply")
  (#set! "/" "divide.truncate") (#set! "%" "remainder.truncate")
  (#set! "==" "equal") (#set! "!=" "different") (#set! "<" "less") (#set! "<=" "atMost")
  (#set! ">" "greater") (#set! ">=" "atLeast") (#set! "<<" "shift.left") (#set! ">>" "shift.right") (#set! "&" "bits.and") (#set! "|" "bits.or") (#set! "^" "bits.xor") (#set! "&^" "bits.without") (#set! shift "fill") (#set! constants "exact")
  (#set! "&&" "and") (#set! "||" "or") (#set! result "unit") (#set! break "match") (#set! missing "zero") (#set! pointers "option") (#set! lists "slices") (#set! embedded "promoted") (#set! text "bytes") (#set! escapes "octal") (#set! "string" "text")
  (#set! "int" "isize") (#set! "int8" "i8") (#set! "int16" "i16") (#set! "int32" "i32") (#set! "rune" "i32") (#set! "int64" "i64")
  (#set! "uint" "usize") (#set! "uint8" "u8") (#set! "byte" "u8") (#set! "uint16" "u16") (#set! "uint32" "u32") (#set! "uint64" "u64"))

(function_declaration !type_parameters name: (_) @function.name parameters: (_) @function.parameters
  result: (_)? @function.result body: (_) @function.body) @function
(method_declaration receiver: (_) @function.receiver name: (_) @function.name parameters: (_) @function.parameters
  result: (_)? @function.result body: (_) @function.body) @function
(type_spec !type_parameters name: (_) @record.name type: (struct_type (field_declaration_list) @record.body)) @record
((type_spec !type_parameters name: (_) @alias.name type: (_) @alias.type) @alias (#set! named "own"))
(type_alias !type_parameters name: (_) @alias.name type: (_) @alias.type) @alias
(field_declaration name: (_) @field.name ("," name: (_) @field.name)* type: (_) @field.type) @field
(field_declaration . "*"? @embedded.pointer . type: (type_identifier) @embedded.name) @embedded
(field_declaration . "*"? @embedded.pointer . type: (qualified_type name: (_) @embedded.name) @embedded.outside) @embedded
(parameter_declaration name: (identifier) @parameter.name ("," name: (identifier) @parameter.name)* type: (_) @parameter.type) @parameter
(const_spec name: (identifier) @constant.name type: (_)? @constant.type value: (expression_list . (_) @constant.value .)) @constant
((const_spec . name: (identifier) @constant.name .) @constant (#set! repeats "previous"))

((type_identifier) @type (#eq? @type "int") (#set! is "isize"))
((type_identifier) @type (#eq? @type "int8") (#set! is "i8"))
((type_identifier) @type (#eq? @type "int16") (#set! is "i16"))
((type_identifier) @type (#any-of? @type "int32" "rune") (#set! is "i32"))
((type_identifier) @type (#eq? @type "int64") (#set! is "i64"))
((type_identifier) @type (#eq? @type "uint") (#set! is "usize"))
((type_identifier) @type (#any-of? @type "uint8" "byte") (#set! is "u8"))
((type_identifier) @type (#eq? @type "uint16") (#set! is "u16"))
((type_identifier) @type (#eq? @type "uint32") (#set! is "u32"))
((type_identifier) @type (#eq? @type "uint64") (#set! is "u64"))
((type_identifier) @type (#eq? @type "bool"))
((type_identifier) @type (#eq? @type "string") (#set! is "text"))
((type_identifier) @type (#eq? @type "error") (#set! is "fault"))
(type_identifier) @name
(slice_type element: (_) @list_type.item) @list_type
(pointer_type "*" @_seen (_) @option_type.item) @option_type
(nil) @none
(unary_expression operator: "*" @_seen operand: (_) @unwrap.value) @unwrap
(unary_expression operator: "&" @_seen operand: (composite_literal) @some.value) @some

(block (statement_list) @group.value) @group
(block) @block
(statement_list) @block
(expression_list . (_) @group.value .) @group
(short_var_declaration left: (expression_list . (identifier) @let.name .) right: (expression_list . (_) @let.value .)) @let
(var_declaration (var_spec . name: (identifier) @let.name . type: (_)? @let.type value: (expression_list . (_) @let.value .))) @let
(assignment_statement left: (expression_list . (identifier) @assign.name .) operator: "=" right: (expression_list . (_) @assign.value .)) @assign
(assignment_statement left: (expression_list . (identifier) @update.name .) operator: _ @update.operator right: (expression_list . (_) @update.value .)) @update
((inc_statement (identifier) @update.name "++" @_seen) @update (#set! operator "add") (#set! value "1"))
((dec_statement (identifier) @update.name "--" @_seen) @update (#set! operator "subtract") (#set! value "1"))
(if_statement initializer: (_)? @if.first condition: (_) @if.condition consequence: (_) @if.then alternative: (_)? @if.else) @if
(return_statement (expression_list . (_) @return.value .)) @return
(return_statement . "return" .) @return
((for_statement (for_clause
    initializer: (short_var_declaration left: (expression_list . (identifier) @each.name .) right: (expression_list . (_) @each.from .))
    condition: (binary_expression left: (identifier) @_left operator: "<" @_seen right: (_) @each.to)
    update: (inc_statement (identifier) @_right "++" @_seen)) body: (_) @each.body) @each
  (#eq? @each.name @_left) (#eq? @each.name @_right))
((for_statement (range_clause left: (expression_list . (identifier) @_index . (identifier) @each.name .) ":=" @_seen right: (_) @each.value) body: (_) @each.body) @each (#eq? @_index "_"))
(for_statement (range_clause left: (expression_list . (identifier) @each.index . (identifier) @each.name .) ":=" @_seen right: (_) @each.value) body: (_) @each.body) @each
(break_statement . "break" .) @break
(continue_statement . "continue" .) @continue
((expression_statement (call_expression function: (identifier) @stop.builtin arguments: (_) @_seen)) @stop (#eq? @stop.builtin "panic"))
(expression_statement (_) @discard.value) @discard

(parenthesized_expression (_) @group.value) @group
(unary_expression operator: "-" @_seen operand: (_) @negate.value) @negate
(unary_expression operator: "^" @_seen operand: (_) @flip.value) @flip
(iota) @position
(unary_expression operator: "!" @_seen operand: (_) @not.value) @not
(binary_expression left: (_) @binary.left operator: _ @binary.operator right: (_) @binary.right) @binary
(index_expression operand: (_) @item.value index: (_) @item.at) @item
((identifier) @any (#eq? @any "_"))
(identifier) @name
(int_literal) @number
(true) @true
(false) @false
((call_expression function: (identifier) @length.builtin arguments: (argument_list . (_) @length.value .)) @length (#eq? @length.builtin "len"))
((call_expression function: (identifier) @binary.builtin arguments: (argument_list . (_) @binary.left . (_) @binary.right .)) @binary (#eq? @binary.builtin "min") (#set! operator "min") (#set! since "1.21"))
((call_expression function: (identifier) @binary.builtin arguments: (argument_list . (_) @binary.left . (_) @binary.right .)) @binary (#eq? @binary.builtin "max") (#set! operator "max") (#set! since "1.21"))
((call_expression function: (identifier) @cast.type arguments: (argument_list . (_) @cast.value .)) @cast (#any-of? @cast.type "int" "int8" "int16" "int32" "int64" "uint" "uint8" "uint16" "uint32" "uint64" "byte" "rune" "string"))
(type_conversion_expression type: (slice_type) @cast.type operand: (_) @cast.value) @cast
((call_expression function: (identifier) @extend.builtin arguments: (argument_list . (_) @extend.list . "," . (variadic_argument (_) @extend.all "..." @_seen) .)) @extend (#eq? @extend.builtin "append"))
((call_expression function: (identifier) @extend.builtin arguments: (argument_list . (_) @extend.list ("," (_) @extend.item)+)) @extend (#eq? @extend.builtin "append"))
((call_expression function: (identifier) @filled.builtin arguments: (argument_list . (_) @filled.type . "," . (_) @filled.size .)) @filled (#eq? @filled.builtin "make"))
((call_expression function: (identifier) @filled.builtin arguments: (argument_list . (_) @filled.type . "," . (_) @filled.size . "," . (_) @filled.room .)) @filled (#eq? @filled.builtin "make"))
(call_expression function: (identifier) @call.name arguments: (_) @call.arguments) @call
((for_statement (range_clause left: (expression_list . (identifier) @each.name .) ":=" @_seen right: (int_literal) @each.to) body: (_) @each.body) @each (#set! since "1.22"))
((for_statement (range_clause left: (expression_list . (identifier) @each.name .) ":=" @_seen right: (_) @each.value) body: (_) @each.body) @each (#set! over "index") (#set! numbers "too") (#set! since "1.22"))
((for_statement (range_clause left: (expression_list . (identifier) @each.name .) ":=" @_seen right: (_) @each.value) body: (_) @each.body) @each (#set! over "index"))

(expression_switch_statement initializer: (_)? @match.first value: (_)? @match.value [(expression_case) (default_case)]* @match.arm) @match
(expression_case value: (expression_list . (_) @arm.value ("," (_) @arm.value)*) (statement_list)? @arm.then) @arm
((default_case (statement_list)? @arm.then) @arm (#set! is "otherwise"))
(expression_list (_) @tuple.item ("," (_) @tuple.item)+) @tuple
(short_var_declaration left: (expression_list (_) "," (_)) @let.pattern right: (_) @let.value) @let
(assignment_statement left: (expression_list (_) "," (_)) @assign.pattern operator: "=" right: (_) @assign.value) @assign
(return_statement (expression_list (_) "," (_)) @return.value) @return
(parameter_list . (parameter_declaration !name type: (_) @group.value) .) @group
(parameter_list (parameter_declaration !name type: (_) @tuple_type.item) ("," (parameter_declaration !name type: (_) @tuple_type.item))+) @tuple_type

(var_declaration (var_spec . name: (identifier) @let.name . type: (_) @let.type !value)) @let
(selector_expression operand: (_) @get.value field: (_) @get.name) @get
(composite_literal type: (type_identifier) @make.type body: (literal_value . "{" . "}" .) @_seen) @make
(composite_literal type: (type_identifier) @make.type body: (literal_value . "{" . [(keyed_element) (literal_element)]? @make.entry ("," . [(keyed_element) (literal_element)] @make.entry)*)) @make
(keyed_element key: (literal_element (identifier) @entry.name) value: (_) @entry.value) @entry
(literal_element (_) @group.value) @group
(call_expression function: (selector_expression operand: (_) @call.receiver field: (_) @call.name) arguments: (_) @call.arguments) @call
(assignment_statement left: (expression_list . [(selector_expression) (index_expression)] @assign.place .) operator: "=" right: (expression_list . (_) @assign.value .)) @assign
(assignment_statement left: (expression_list . [(selector_expression) (index_expression)] @update.place .) operator: _ @update.operator right: (expression_list . (_) @update.value .)) @update
((inc_statement [(selector_expression) (index_expression)] @update.place "++" @_seen) @update (#set! operator "add") (#set! value "1"))
((dec_statement [(selector_expression) (index_expression)] @update.place "--" @_seen) @update (#set! operator "subtract") (#set! value "1"))

(import_spec !name path: (_) @imports.path) @imports
(interpreted_string_literal (_)* @_seen) @text
(raw_string_literal (_)* @_seen) @text
(rune_literal) @character
(slice_expression operand: (_) @slice.value start: (_)? @slice.from end: (_)? @slice.to !capacity) @slice
(composite_literal type: (slice_type) @list.type body: (literal_value . "{" . "}" .) @_seen) @list
(composite_literal type: (slice_type) @list.type body: (literal_value . "{" . (literal_element)? @list.item ("," . (literal_element) @list.item)*)) @list
(literal_element (_) @group.value) @group
(function_declaration result: (parameter_list . (parameter_declaration name: (_)) @results.item ("," . (parameter_declaration name: (_)) @results.item)*) @results)
(method_declaration result: (parameter_list . (parameter_declaration name: (_)) @results.item ("," . (parameter_declaration name: (_)) @results.item)*) @results)
((var_spec . name: (identifier) @sentinel.name type: (_)? @_seen value: (expression_list . (call_expression function: (selector_expression operand: (identifier) @_from field: (_) @_name)) @_seen .)) @sentinel (#any-of? @_from "errors" "fmt") (#any-of? @_name "New" "Errorf"))
