((module) @language
  (#set! overflow "none") (#set! integer "int") (#set! index "end") (#set! scope "function") (#set! receiver "first") (#set! objects "shared") (#set! lists "shared") (#set! record "marked")
  (#set! "+" "add") (#set! "-" "subtract") (#set! "*" "multiply")
  (#set! "//" "divide.floor") (#set! "%" "remainder.floor")
  (#set! "==" "equal") (#set! "!=" "different") (#set! "<" "less") (#set! "<=" "atMost")
  (#set! ">" "greater") (#set! ">=" "atLeast") (#set! "<<" "shift.left") (#set! ">>" "shift.right") (#set! "&" "bits.and") (#set! "|" "bits.or") (#set! "^" "bits.xor")
  (#set! escapes "octal") (#set! "in" "in") (#set! "not in" "outside") (#set! "is" "is") (#set! "is not" "isNot")
  (#set! "and" "and") (#set! "or" "or"))

(function_definition !type_parameters name: (_) @function.name parameters: (_) @function.parameters
  return_type: (_)? @function.result body: (_) @function.body) @function
(typed_parameter . (identifier) @parameter.name type: (_) @parameter.type) @parameter
((class_definition name: (_) @choice.name superclasses: (argument_list . (identifier) @_base .) @_seen body: (_) @choice.body) @choice (#eq? @_base "Enum"))
(class_definition !superclasses !type_parameters name: (_) @record.name body: (_) @record.body) @record
(class_definition body: (block (expression_statement (assignment left: (identifier) @field.name type: (_) @field.type right: (_)? @field.default) @field)))
(class_definition body: (block (expression_statement (assignment left: (identifier) @variant.name !type right: (_) @variant.value) @variant)))
(module (expression_statement (assignment left: (identifier) @constant.name type: (_)? @constant.type right: (_) @constant.value) @constant))

((type (identifier) @_name) @type (#any-of? @_name "int" "bool"))
((type (none)) @type (#set! is "unit"))
((type (identifier) @_name) @type (#eq? @_name "str") (#set! is "text"))
(type (identifier) @group.value) @group
((type (generic_type (identifier) @_name (type_parameter . (_) @list_type.item .))) @list_type (#any-of? @_name "list" "List" "Sequence"))

(expression_statement (string) @_seen) @skip
(pass_statement) @skip
((expression_statement (call function: (attribute object: (identifier) @update.name attribute: (_) @_name) arguments: (argument_list . (_) @update.value .))) @update (#eq? @_name "append") (#set! operator "append"))
(expression_statement (_) @group.value) @group
(block) @block
(assignment left: (identifier) @assign.name type: (_)? @assign.type right: (_) @assign.value) @assign
(augmented_assignment left: (identifier) @update.name operator: _ @update.operator right: (_) @update.value) @update
(if_statement condition: (_) @if.condition consequence: (_) @if.then alternative: (_)* @if.else) @if
(elif_clause condition: (_) @elif.condition consequence: (_) @elif.then) @elif
(else_clause body: (_) @group.value) @group
(conditional_expression . (_) @if.then . (_) @if.condition . (_) @if.else .) @if
(return_statement (_)? @return.value) @return
((for_statement left: (pattern_list . (identifier) @each.index . (identifier) @each.name .) right: (call function: (identifier) @each.builtin arguments: (argument_list . (_) @each.value .)) body: (_) @each.body !alternative) @each (#eq? @each.builtin "enumerate"))
(for_statement left: (identifier) @each.name right: (_) @each.value body: (_) @each.body !alternative) @each
((call function: (identifier) @range.builtin arguments: (argument_list . (_) @range.to .)) @range (#eq? @range.builtin "range"))
((call function: (identifier) @range.builtin arguments: (argument_list . (_) @range.from . (_) @range.to .)) @range (#eq? @range.builtin "range"))
(break_statement) @break
(continue_statement) @continue
(raise_statement (_)* @_seen) @stop

(parenthesized_expression (_) @group.value) @group
(unary_operator operator: "-" @_seen argument: (_) @negate.value) @negate
(unary_operator operator: "~" @_seen argument: (_) @flip.value) @flip
(not_operator argument: (_) @not.value) @not
(binary_operator left: (_) @binary.left operator: _ @binary.operator right: (_) @binary.right) @binary
(boolean_operator left: (_) @binary.left operator: _ @binary.operator right: (_) @binary.right) @binary
(comparison_operator . (_) @binary.left . operators: _ @binary.operator . (_) @binary.right .) @binary
(subscript value: (_) @_seen subscript: (slice ":" ":") @_seen) @stepped
(subscript value: (_) @slice.value subscript: (slice . (_) @slice.from . ":" . (_) @slice.to .)) @slice
(subscript value: (_) @slice.value subscript: (slice . (_) @slice.from . ":" .)) @slice
(subscript value: (_) @slice.value subscript: (slice . ":" . (_) @slice.to .)) @slice
((subscript value: (_) @slice.value subscript: (slice) @_all) @slice (#eq? @_all ":"))
(subscript value: (_) @item.value subscript: (_) @item.at) @item
(identifier) @name
(integer) @number
(true) @true
(false) @false
((call function: (identifier) @length.builtin arguments: (argument_list . (_) @length.value .)) @length (#eq? @length.builtin "len"))
((call function: (identifier) @absolute.builtin arguments: (argument_list . (_) @absolute.value .)) @absolute (#eq? @absolute.builtin "abs"))
((call function: (identifier) @binary.builtin arguments: (argument_list . (_) @binary.left . (_) @binary.right .)) @binary (#eq? @binary.builtin "min") (#set! operator "min"))
((call function: (identifier) @binary.builtin arguments: (argument_list . (_) @binary.left . (_) @binary.right .)) @binary (#eq? @binary.builtin "max") (#set! operator "max"))
(call function: (identifier) @call.name arguments: (_) @call.arguments) @call

((match_statement subject: (_) @match.value body: (block alternative: (case_clause)+ @match.arm)) @match (#set! since "3.10"))
(case_clause . (case_pattern) @arm.pattern . guard: (if_clause (_) @arm.guard)? consequence: (_) @arm.then) @arm
(case_pattern . "_" .) @any
(case_pattern . "-" @_seen . (_) @negate.value .) @negate
(case_pattern . (_) @group.value .) @group
(class_pattern . (dotted_name (identifier) @class.name) @class)
(dotted_name . (identifier) @bind.name .) @bind
(union_pattern (_) @either.item ("|" @_seen (_) @either.item)+) @either
(tuple_pattern (_) @tuple.item ("," (_) @tuple.item)+) @tuple
(list_pattern (case_pattern) @tuple.item ("," (case_pattern) @tuple.item)+) @tuple
(pattern_list (_) @tuple.item ("," (_) @tuple.item)+) @tuple
(expression_list (_) @tuple.item ("," (_) @tuple.item)+) @tuple
(tuple (_) @tuple.item ("," (_) @tuple.item)+) @tuple
(assignment left: [(pattern_list) (tuple_pattern)] @assign.pattern right: (_) @assign.value) @assign
((type (generic_type (identifier) @_name (type_parameter (_) @tuple_type.item ("," (_) @tuple_type.item)+))) @tuple_type (#any-of? @_name "tuple" "Tuple"))

(attribute object: (_) @get.value attribute: (_) @get.name) @get
(keyword_argument name: (_) @entry.name value: (_) @entry.value) @entry
(call function: (attribute object: (_) @call.receiver attribute: (_) @call.name) arguments: (_) @call.arguments) @call
(assignment left: [(attribute) (subscript)] @assign.place !type right: (_) @assign.value) @assign
(augmented_assignment left: [(attribute) (subscript)] @update.place operator: _ @update.operator right: (_) @update.value) @update
(dotted_name . (identifier) @case.type . (identifier) @case.name .) @case
(class_pattern . (dotted_name) @shape.type . "(" . (case_pattern (keyword_pattern)) @shape.entry ("," . (case_pattern (keyword_pattern)) @shape.entry)*) @shape
(class_pattern . (dotted_name) @shape.type . "(" . (case_pattern)? @shape.item ("," . (case_pattern) @shape.item)*) @shape
(keyword_pattern . (identifier) @entry.name . (_) @entry.value .) @entry

(string (_)* @_seen) @text
(concatenated_string (string) @text.item+) @text
(list . "[" . (_)? @list.item ("," . (_) @list.item)*) @list
