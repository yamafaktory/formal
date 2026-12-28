((source_file) @language
  (#set! overflow "stop") (#set! integer "i32") (#set! tail "value") (#set! index "stop") (#set! length "usize") (#set! result "unit")
  (#set! "+" "add") (#set! "-" "subtract") (#set! "*" "multiply")
  (#set! "/" "divide.truncate") (#set! "%" "remainder.truncate")
  (#set! "==" "equal") (#set! "!=" "different") (#set! "<" "less") (#set! "<=" "atMost")
  (#set! ">" "greater") (#set! ">=" "atLeast") (#set! "&&" "and") (#set! "||" "or") (#set! "!" "not"))

(function_item (visibility_modifier)? @_seen !type_parameters name: (_) @function.name parameters: (_) @function.parameters
  return_type: (_)? @function.result body: (_) @function.body) @function
((function_item (visibility_modifier)? @_seen (function_modifiers) @_words !type_parameters name: (_) @function.name parameters: (_) @function.parameters
  return_type: (_)? @function.result body: (_) @function.body) @function (#eq? @_words "const"))
(parameter (mutable_specifier)? @_seen pattern: (identifier) @parameter.name type: (_) @parameter.type) @parameter
(const_item (visibility_modifier)? @_seen name: (_) @constant.name type: (_) @constant.type value: (_) @constant.value) @constant

((primitive_type) @type (#any-of? @type "i8" "i16" "i32" "i64" "i128" "isize" "u8" "u16" "u32" "u64" "u128" "usize" "bool"))
((unit_type) @type (#set! is "unit"))
(reference_type !type . "&") @unknown
(reference_type (mutable_specifier)) @unknown
(reference_type type: (_) @group.value) @group
(array_type element: (_) @list_type.item !length) @list_type
((generic_type type: (_) @_name type_arguments: (type_arguments . (_) @list_type.item .)) @list_type (#eq? @_name "Vec"))
((generic_type type: (_) @_name type_arguments: (type_arguments . (_) @option_type.item .)) @option_type (#eq? @_name "Option"))

(expression_statement (_) @discard.value ";") @discard
(expression_statement (_) @group.value) @group
(empty_statement) @skip
(block) @block
(let_declaration (mutable_specifier)? @_seen pattern: (identifier) @let.name type: (_)? @let.type value: (_) @let.value !alternative) @let
(assignment_expression left: (identifier) @assign.name right: (_) @assign.value) @assign
(compound_assignment_expr left: (identifier) @update.name operator: _ @update.operator right: (_) @update.value) @update
(if_expression condition: (_) @if.condition consequence: (_) @if.then alternative: (else_clause (_) @if.else)? ) @if
(return_expression (_)? @return.value) @return
(for_expression pattern: (identifier) @each.name value: (_) @each.value body: (_) @each.body) @each
(for_expression pattern: (reference_pattern (identifier) @each.name) value: (_) @each.value body: (_) @each.body) @each
(range_expression . (_) @range.from ".." . (_) @range.to .) @range
(break_expression . "break" .) @break
(continue_expression . "continue" .) @continue
((macro_invocation macro: (_) @_name (token_tree) @_seen) @stop (#any-of? @_name "panic" "unreachable" "unimplemented" "todo"))

(parenthesized_expression (_) @group.value) @group
(reference_expression (mutable_specifier)) @unknown
(reference_expression value: (_) @group.value) @group
(unary_expression "*" . (_) @group.value) @group
(unary_expression "-" . (_) @negate.value) @negate
(unary_expression "!" . (_) @not.value) @not
(binary_expression left: (_) @binary.left operator: _ @binary.operator right: (_) @binary.right) @binary
(type_cast_expression value: (_) @cast.value type: (_) @cast.type) @cast
(index_expression . (_) @item.value . (_) @item.at .) @item
((identifier) @none (#eq? @none "None"))
(identifier) @name
(integer_literal) @number
(boolean_literal "true") @true
(boolean_literal "false") @false
((call_expression function: (identifier) @_name arguments: (arguments . (_) @some.value .)) @some (#eq? @_name "Some"))
(call_expression function: (identifier) @call.name arguments: (_) @call.arguments) @call
((scoped_identifier path: (_) @bound.type name: (_) @_name) @bound (#eq? @_name "MAX") (#set! is "high"))
((scoped_identifier path: (_) @bound.type name: (_) @_name) @bound (#eq? @_name "MIN") (#set! is "low"))

((call_expression function: (field_expression value: (_) @length.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @length (#eq? @_name "len"))
((call_expression function: (field_expression value: (_) @group.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @group (#any-of? @_name "iter" "copied" "clone"))
((call_expression function: (field_expression value: (_) @unwrap.value field: (_) @_name) arguments: (_) @_seen) @unwrap (#any-of? @_name "unwrap" "expect"))
((call_expression function: (field_expression value: (_) @absolute.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @absolute (#eq? @_name "abs"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "min") (#set! operator "min"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "max") (#set! operator "max"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "wrapping_add") (#set! operator "add") (#set! overflow "wrap"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "wrapping_sub") (#set! operator "subtract") (#set! overflow "wrap"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "wrapping_mul") (#set! operator "multiply") (#set! overflow "wrap"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "saturating_add") (#set! operator "add") (#set! overflow "clamp"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "saturating_sub") (#set! operator "subtract") (#set! overflow "clamp"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "checked_add") (#set! operator "add") (#set! overflow "option"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "checked_sub") (#set! operator "subtract") (#set! overflow "option"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "checked_mul") (#set! operator "multiply") (#set! overflow "option"))
