((source_file) @language
  (#set! overflow "stop") (#set! integer "i32") (#set! tail "value") (#set! index "stop") (#set! length "usize") (#set! result "unit") (#set! pattern "constant") (#set! match "covered") (#set! self "Self") (#set! borrow "checked") (#set! size "bytes") (#set! position "usize") (#set! "char" "char") (#set! ordering "PartialOrd") (#set! equality "PartialEq")
  (#set! "+" "add") (#set! "-" "subtract") (#set! "*" "multiply")
  (#set! "/" "divide.truncate") (#set! "%" "remainder.truncate")
  (#set! "==" "equal") (#set! "!=" "different") (#set! "<" "less") (#set! "<=" "atMost")
  (#set! ">" "greater") (#set! ">=" "atLeast") (#set! "<<" "shift.left") (#set! ">>" "shift.right") (#set! "&" "bits.and") (#set! "|" "bits.or") (#set! "^" "bits.xor") (#set! shift "stop") (#set! flip "not")
  (#set! "&&" "and") (#set! "||" "or") (#set! "!" "not"))

(function_item (visibility_modifier)? @_seen name: (_) @function.name type_parameters: (_)? @function.generic parameters: (_) @function.parameters
  return_type: (_)? @function.result (where_clause)? @function.generic body: (_) @function.body) @function
((function_item (visibility_modifier)? @_seen (function_modifiers) @_words name: (_) @function.name type_parameters: (_)? @function.generic parameters: (_) @function.parameters
  return_type: (_)? @function.result (where_clause)? @function.generic body: (_) @function.body) @function (#any-of? @_words "const" "async"))
(await_expression (_) @await.value "await" @_seen) @await
(use_declaration (visibility_modifier)? @_seen argument: (_) @uses.path) @uses
(extern_crate_declaration (visibility_modifier)? @_seen "extern" @_seen (crate) @_seen name: (_) @uses.path !alias) @uses
(extern_crate_declaration (visibility_modifier)? @_seen "extern" @_seen (crate) @_seen name: (_) @uses.path "as" @_seen alias: (_) @uses.name) @uses
(mod_item (visibility_modifier)? @_seen name: (_) @module.name body: (_)? @module.body) @module
(parameter pattern: (identifier) @parameter.name type: (reference_type "&" @_seen (mutable_specifier) @parameter.changes type: (_) @parameter.type)) @parameter
(parameter (mutable_specifier)? @parameter.own pattern: (identifier) @parameter.name type: (_) @parameter.type) @parameter
(parameter pattern: [(tuple_pattern) (tuple_struct_pattern) (struct_pattern) (reference_pattern) (slice_pattern) "_"] @parameter.pattern type: (_) @parameter.type) @parameter
(self_parameter "&" @_seen (mutable_specifier) @receiver.changes (self) @_self) @receiver
(self_parameter "&"? @_seen (self) @_self) @receiver
(self_parameter . (mutable_specifier) @receiver.own . (self) @_self) @receiver
(self) @name
(impl_item !type_parameters trait: (_) @owner.trait "for" @_seen type: [(type_identifier) (scoped_type_identifier) (primitive_type) (array_type) (tuple_type)] @owner.name body: (_) @_body) @owner
((impl_item type_parameters: (_) @owner.generic trait: (_) @owner.trait "for" @_seen type: (type_identifier) @owner.name (where_clause)? @owner.generic body: (_) @_body) @owner (#set! is "blanket"))
(impl_item !type_parameters !trait type: [(type_identifier) (scoped_type_identifier)] @owner.name body: (_) @_body) @owner
(impl_item type_parameters: (_)? @owner.generic !trait type: (generic_type type: [(type_identifier) (scoped_type_identifier)] @owner.name) @owner.whole (where_clause)? @owner.generic body: (_) @_body) @owner
(impl_item type_parameters: (_)? @owner.generic trait: (_) @owner.trait "for" @_seen type: (generic_type type: [(type_identifier) (scoped_type_identifier)] @owner.name) @owner.whole (where_clause)? @owner.generic body: (_) @_body) @owner
((trait_item !type_parameters name: (_) @unlike.name) @unlike (#set! is "trait"))
(struct_item (visibility_modifier)? @_seen !type_parameters name: (_) @record.name body: (field_declaration_list) @record.body) @record
(struct_item (visibility_modifier)? @_seen name: (_) @record.name type_parameters: (_) @record.generic (where_clause)? @record.generic body: (field_declaration_list) @record.body) @record
(struct_item (visibility_modifier)? @_seen !type_parameters name: (_) @record.name) @record
(struct_item (visibility_modifier)? @_seen name: (_) @record.name type_parameters: (_) @record.generic (where_clause)? @record.generic) @record
(struct_item (visibility_modifier)? @_seen !type_parameters name: (_) @record.name body: (ordered_field_declaration_list (visibility_modifier)? @_seen . type: (_) @record.item ("," . (visibility_modifier)? @_seen . type: (_) @record.item)*)) @record
(struct_item (visibility_modifier)? @_seen !type_parameters name: (_) @record.name body: (ordered_field_declaration_list . "(" @_seen . ")" @_seen)) @record
(struct_item (visibility_modifier)? @_seen name: (_) @record.name type_parameters: (_) @record.generic (where_clause)? @record.generic body: (ordered_field_declaration_list (visibility_modifier)? @_seen . type: (_) @record.item ("," . (visibility_modifier)? @_seen . type: (_) @record.item)*)) @record
(field_declaration (visibility_modifier)? @_seen name: (_) @field.name type: (_) @field.type) @field
(enum_item (visibility_modifier)? @_seen !type_parameters name: (_) @choice.name body: (_) @choice.body) @choice
(enum_item (visibility_modifier)? @_seen name: (_) @choice.name type_parameters: (_) @choice.generic (where_clause)? @choice.generic body: (_) @choice.body) @choice
(enum_variant name: (_) @variant.name value: (_)? @variant.number) @variant
(enum_variant name: (_) @variant.name body: (field_declaration_list) @variant.body) @variant
(enum_variant name: (_) @variant.name body: (ordered_field_declaration_list . type: (_) @variant.item ("," . type: (_) @variant.item)*)) @variant
(impl_item body: (declaration_list (type_item !type_parameters name: (_) @linked.name type: (_) @linked.type) @linked))
(type_item (visibility_modifier)? @_seen !type_parameters name: (_) @alias.name type: (_) @alias.type) @alias
((type_identifier) @type (#eq? @type "ParseIntError") (#set! is "unread"))
((type_identifier) @type (#eq? @type "Utf8Error") (#set! is "Utf8Error"))
((type_identifier) @type (#eq? @type "FromUtf8Error") (#set! is "FromUtf8Error"))
((type_identifier) @type (#eq? @type "Formatter") (#set! is "formatter"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?fmt::Formatter$") (#set! is "formatter"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?fmt::Arguments$") (#set! is "arguments"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?fmt::Result$") (#set! is "wrote"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?fmt::Error$") (#set! is "unwritten"))
((generic_type type: (scoped_type_identifier) @_name type_arguments: (type_arguments "<" @_seen . (_) @result_type.item . "," . (_) @result_type.error . ">" @_seen)) @result_type (#match? @_name "^(::)?((std|core|alloc)::)?result::Result$"))
((generic_type type: (scoped_type_identifier) @_name type_arguments: (type_arguments "<" @_seen . (_) @option_type.item . ">" @_seen)) @option_type (#match? @_name "^(::)?((std|core|alloc)::)?option::Option$"))
((generic_type type: (scoped_type_identifier) @_name type_arguments: (type_arguments "<" @_seen . (_) @list_type.item . ">" @_seen)) @list_type (#match? @_name "^(::)?((std|core|alloc)::)?vec::Vec$"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?string::String$") (#set! is "text"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?cmp::Ordering$") (#set! is "order"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?str::Utf8Error$") (#set! is "Utf8Error"))
((scoped_type_identifier path: (_) @_seen name: (_) @_seen) @type (#match? @type "^(::)?((std|core|alloc)::)?string::FromUtf8Error$") (#set! is "FromUtf8Error"))
((type_identifier) @type (#eq? @type "Ordering") (#set! is "order"))
((generic_type type: (_) @group.value type_arguments: (type_arguments "<" @_seen . ">" @_seen)) @group)
((type_identifier) @type (#eq? @type "String") (#set! is "text"))
(type_identifier) @name
(static_item (visibility_modifier)? @_seen name: (_) @constant.name type: (_) @constant.type value: (_) @constant.value) @constant
(static_item (visibility_modifier)? @_seen (mutable_specifier) @_seen name: (_) @global.name type: (_) @global.type value: (_) @global.value) @global
(const_item (visibility_modifier)? @_seen name: (_) @constant.name type: (_) @constant.type value: (_) @constant.value) @constant

((primitive_type) @type (#any-of? @type "i8" "i16" "i32" "i64" "i128" "isize" "u8" "u16" "u32" "u64" "u128" "usize" "bool"))
((unit_type) @type (#set! is "unit"))
((generic_type type: (_) @_name type_arguments: (_) @_seen) @type (#match? @_name "^((::)?((std|core|alloc)::)?marker::)?PhantomData$") (#set! is "unit"))
(reference_type (mutable_specifier)) @unknown
(reference_type "&" @_seen type: (_) @group.value) @group
(array_type element: (_) @list_type.item !length) @list_type
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @list_type.item . ">" @_seen)) @list_type (#match? @_name "^(((::)?((std|core|alloc)::)?vec::)?Vec|((::)?((std|core|alloc)::)?collections::)?VecDeque)$"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @set_type.item . ">" @_seen)) @set_type (#match? @_name "^((::)?((std|core|alloc)::)?collections::)?BTreeSet$") (#set! order "kept"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @set_type.item . ">" @_seen)) @set_type (#match? @_name "^((::)?((std|core|alloc)::)?collections::)?HashSet$"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @map_type.item . "," . (_) @map_type.value . ">" @_seen)) @map_type (#match? @_name "^((::)?((std|core|alloc)::)?collections::)?BTreeMap$") (#set! order "kept"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @map_type.item . "," . (_) @map_type.value . ">" @_seen)) @map_type (#match? @_name "^((::)?((std|core|alloc)::)?collections::)?HashMap$"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @boxed.item . ">" @_seen)) @boxed (#match? @_name "^((::)?(std|core|alloc)::(boxed|rc|sync|borrow)::)?(Box|Rc|Arc|Cow)$"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @result_type.item . "," . (_) @result_type.error . ">" @_seen)) @result_type (#eq? @_name "Result"))
((generic_type type: (_) @_name type_arguments: (type_arguments "<" @_seen . (_) @option_type.item . ">" @_seen)) @option_type (#eq? @_name "Option"))

(expression_statement (_) @discard.value ";") @discard
(expression_statement (_) @group.value) @group
(empty_statement) @skip
(block . (label) @once.label (_)* @_seen) @once
(block) @block
(let_declaration (mutable_specifier)? @let.changes pattern: (identifier) @let.name type: (_)? @let.type value: (_) @let.value !alternative) @let
((let_declaration (mutable_specifier)? @let.changes pattern: (identifier) @let.name type: (_)? @let.type !value) @let (#set! is "later"))
(assignment_expression left: (identifier) @assign.name right: (_) @assign.value) @assign
(assignment_expression left: (unary_expression "*" @_seen . [(identifier) (self)] @assign.name) right: (_) @assign.value) @assign
(assignment_expression left: (unary_expression "*" @_seen . [(call_expression) (try_expression) (field_expression)] @assign.place) right: (_) @assign.value) @assign
(compound_assignment_expr left: (unary_expression "*" @_seen . [(call_expression) (try_expression) (field_expression)] @update.place) operator: _ @update.operator right: (_) @update.value) @update
(compound_assignment_expr left: [(identifier) (self)] @update.name operator: _ @update.operator right: (_) @update.value) @update
(compound_assignment_expr left: (unary_expression "*" @_seen . [(identifier) (self)] @update.name) operator: _ @update.operator right: (_) @update.value) @update
(unit_expression) @skip
((tuple_pattern) @skip (#eq? @skip "()"))
(if_expression condition: (_) @if.condition consequence: (_) @if.then alternative: (else_clause (_) @if.else)? ) @if
(return_expression (_)? @return.value) @return
((for_expression (label)? @each.label pattern: (tuple_pattern . [(identifier) "_"] @each.index . [(identifier) "_"] @each.name .)
  value: (call_expression function: (field_expression value: (_) @each.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) body: (_) @each.body) @each (#eq? @_name "enumerate"))
(for_expression (label)? @each.label pattern: [(identifier) "_"] @each.name value: (_) @each.value body: (_) @each.body) @each
(for_expression (label)? @each.label pattern: (reference_pattern "&" @_seen (identifier) @each.name) value: (_) @each.value body: (_) @each.body) @each
(range_expression . (_) @range.from . ".." @_seen . (_) @range.to .) @range
((range_expression . (_) @range.from . "..=" @_seen . (_) @range.to .) @range (#set! last "in"))
(break_expression . "break" . (label)? @break.label .) @break
(break_expression . "break" . (label)? @break.label . (_) @break.value .) @break
(continue_expression . "continue" . (label)? @continue.label .) @continue
((macro_invocation macro: (_) @_name "!" @_seen (token_tree) @_seen) @stop (#any-of? @_name "panic" "unreachable" "unimplemented" "todo"))

(parenthesized_expression (_) @group.value) @group
(reference_expression "&" @_seen (mutable_specifier) @_mutable value: (_) @lent.value) @lent
(reference_expression "&" @_seen value: (_) @group.value) @group
((unary_expression "*" @_seen . (_) @group.value) @group (#set! is "read"))
(unary_expression "-" @_seen . (_) @negate.value) @negate
(unary_expression "!" @_seen . (_) @not.value) @not
(binary_expression left: (_) @binary.left operator: _ @binary.operator right: (_) @binary.right) @binary
(type_cast_expression value: (_) @cast.value "as" @_seen type: (_) @cast.type) @cast
(index_expression . (_) @slice.value . (range_expression . (_) @slice.from ".." @_seen . (_) @slice.to .) .) @slice
(index_expression . (_) @slice.value . (range_expression . (_) @slice.from . ".." @_seen .) .) @slice
(index_expression . (_) @slice.value . (range_expression . ".." @_seen . (_) @slice.to .) .) @slice
(index_expression . (_) @slice.value . (range_expression . ".." @_seen .) .) @slice
((index_expression . (_) @slice.value . (range_expression . (_) @slice.from "..=" @_seen . (_) @slice.to .) .) @slice (#set! last "in"))
((index_expression . (_) @slice.value . (assignment_expression left: (range_expression . ".." @_seen .) @_seen "=" @_seen right: (_) @slice.to) @_seen .) @slice (#set! last "in"))
((index_expression . (call_expression function: (field_expression value: (_) @item.value field: (field_identifier) @_view) arguments: (arguments . "(" . ")" .) @_seen) . (_) @item.at) @item (#any-of? @_view "as_mut" "as_mut_slice"))
(index_expression . (_) @item.value . (_) @item.at .) @item
((identifier) @none (#eq? @none "None"))
((identifier) @empty (#eq? @empty "PhantomData"))
((scoped_identifier path: (_) @_seen name: (_) @_seen) @empty (#match? @empty "^(::)?((std|core|alloc)::)?marker::PhantomData$"))
((generic_function function: [(identifier) (scoped_identifier)] @_name type_arguments: (_) @_seen) @empty (#match? @_name "^((::)?((std|core|alloc)::)?marker::)?PhantomData$"))
((generic_function function: (identifier) @_name type_arguments: (type_arguments "<" @_seen . (_) @none.item . ">" @_seen)) @none (#eq? @_name "None"))
(identifier) @name
"_" @any
(integer_literal) @number
(boolean_literal "true") @true
(boolean_literal "false") @false
((call_expression function: (identifier) @good.builtin arguments: (arguments . (_) @good.value .)) @good (#eq? @good.builtin "Ok"))
((call_expression function: (generic_function function: (identifier) @good.builtin type_arguments: (type_arguments . (_) @good.type . (_) @good.type .)) @_seen arguments: (arguments . (_) @good.value .)) @good (#eq? @good.builtin "Ok"))
((call_expression function: (identifier) @bad.builtin arguments: (arguments . (_) @bad.value .)) @bad (#eq? @bad.builtin "Err"))
((call_expression function: (generic_function function: (identifier) @bad.builtin type_arguments: (type_arguments . (_) @bad.type . (_) @bad.type .)) @_seen arguments: (arguments . (_) @bad.value .)) @bad (#eq? @bad.builtin "Err"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @some.value .)) @some (#eq? @_name "Some"))
((call_expression function: (generic_function function: (identifier) @_name type_arguments: (type_arguments . (_) @some.type .)) @_seen arguments: (arguments . (_) @some.value .)) @some (#eq? @_name "Some"))
((call_expression function: (field_expression value: (identifier) @update.name field: (_) @_name) arguments: (arguments . (_) @update.value .)) @update (#eq? @_name "push_str") (#set! operator "add"))
((call_expression function: (field_expression value: (identifier) @update.name field: (_) @_name) arguments: (arguments . (_) @update.value .)) @update (#eq? @_name "push") (#set! operator "append"))
((call_expression function: (field_expression value: [(field_expression) (index_expression) (call_expression)] @update.place field: (_) @_name) arguments: (arguments . (_) @update.value .)) @update (#eq? @_name "push_str") (#set! operator "add"))
((call_expression function: (field_expression value: [(field_expression) (index_expression) (call_expression) (try_expression)] @update.place field: (_) @_name) arguments: (arguments . (_) @update.value .)) @update (#eq? @_name "push") (#set! operator "append"))
((call_expression function: (identifier) @_name arguments: (arguments . [(string_literal) (raw_string_literal)] @written.text ("," . (_) @written.item)*)) @written (#any-of? @_name "format_" "format_args_"))
((call_expression function: (identifier) @_name arguments: (arguments . (reference_expression "&" @_seen (mutable_specifier) @_seen value: (_) @writes.place) @_seen . "," . [(string_literal) (raw_string_literal)] @writes.text ("," . (_) @writes.item)*)) @writes (#eq? @_name "write_"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @writes.place . "," . [(string_literal) (raw_string_literal)] @writes.text ("," . (_) @writes.item)*)) @writes (#eq? @_name "write_"))
((call_expression function: (identifier) @_name arguments: (arguments . (reference_expression "&" @_seen (mutable_specifier) @_seen value: (_) @writes.place) @_seen . "," . [(string_literal) (raw_string_literal)] @writes.text ("," . (_) @writes.item)*)) @writes (#eq? @_name "writeln_") (#set! end "line"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @writes.place . "," . [(string_literal) (raw_string_literal)] @writes.text ("," . (_) @writes.item)*)) @writes (#eq? @_name "writeln_") (#set! end "line"))
((call_expression function: (identifier) @_name arguments: (arguments . (reference_expression "&" @_seen (mutable_specifier) @_seen value: (_) @writes.place) @_seen .)) @writes (#eq? @_name "writeln_") (#set! end "line"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @writes.place .)) @writes (#eq? @_name "writeln_") (#set! end "line"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @check.condition ("," . (_) @_seen)*)) @check (#any-of? @_name "assert_" "debug_assert_"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @check.left . "," . (_) @check.right ("," . (_) @_seen)*)) @check (#any-of? @_name "assert_eq_" "debug_assert_eq_"))
((call_expression function: (identifier) @_name arguments: (arguments . (_) @check.left . "," . (_) @check.right ("," . (_) @_seen)*)) @check (#any-of? @_name "assert_ne_" "debug_assert_ne_") (#set! operator "different"))
(call_expression function: (identifier) @call.name arguments: (_) @call.arguments) @call
((call_expression function: (scoped_identifier path: (_) @bound.type name: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @bound (#eq? @_name "max_value") (#any-of? @bound.type "u8" "u16" "u32" "u64" "u128" "usize" "i8" "i16" "i32" "i64" "i128" "isize") (#set! is "high"))
((call_expression function: (scoped_identifier path: (_) @bound.type name: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @bound (#eq? @_name "min_value") (#any-of? @bound.type "u8" "u16" "u32" "u64" "u128" "usize" "i8" "i16" "i32" "i64" "i128" "isize") (#set! is "low"))
((scoped_identifier path: (_) @bound.type name: (_) @_name) @bound (#eq? @_name "MAX") (#set! is "high"))
((scoped_identifier path: (_) @bound.type name: (_) @_name) @bound (#eq? @_name "BITS") (#set! is "bits"))
((scoped_identifier path: (_) @bound.type name: (_) @_name) @bound (#eq? @_name "MIN") (#set! is "low"))

((call_expression function: (field_expression value: (parenthesized_expression (range_expression . (_) @within.from . ".." @_seen . (_) @within.to .)) field: (_) @_name) arguments: (arguments . (_) @within.value .)) @within (#eq? @_name "contains") (#set! end "less"))
((call_expression function: (field_expression value: (parenthesized_expression (range_expression . (_) @within.from . "..=" @_seen . (_) @within.to .)) field: (_) @_name) arguments: (arguments . (_) @within.value .)) @within (#eq? @_name "contains"))
((call_expression function: (generic_function function: [(identifier) (scoped_identifier)] @size_of.name type_arguments: (type_arguments "<" @_seen . (_) @size_of.type . ">" @_seen)) arguments: (arguments . "(" . ")" .) @_seen) @size_of (#any-of? @size_of.name "size_of" "mem::size_of" "std::mem::size_of" "core::mem::size_of"))
((call_expression function: (generic_function function: (field_expression value: (_) @parsed.receiver field: (_) @_name) type_arguments: (type_arguments "<" @_seen . (_) @parsed.type . ">" @_seen)) arguments: (arguments . "(" . ")" .) @_seen) @parsed (#eq? @_name "parse"))
((call_expression function: (scoped_identifier path: (_) @parsed.type name: (_) @_name) arguments: (arguments . (_) @parsed.receiver . (_) @parsed.base .)) @parsed (#eq? @_name "from_str_radix") (#any-of? @parsed.type "u8" "u16" "u32" "u64" "u128" "usize" "i8" "i16" "i32" "i64" "i128" "isize"))
((call_expression function: (field_expression value: (_) @length.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @length (#eq? @_name "len"))
((call_expression function: (field_expression value: (_) @group.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @group (#any-of? @_name "iter" "copied" "clone" "cloned" "into_iter"))
((call_expression function: (field_expression value: (_) @unwrap.value field: (_) @_name) arguments: (_) @_seen) @unwrap (#any-of? @_name "unwrap" "expect"))
((call_expression function: (field_expression value: (_) @absolute.value field: (_) @_name) arguments: (arguments . "(" . ")" .) @_seen) @absolute (#eq? @_name "abs"))
((call_expression function: (field_expression value: (_) @binary.left field: (_) @_name) arguments: (arguments . (_) @binary.right .)) @binary (#eq? @_name "pow") (#set! operator "power"))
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

((match_expression value: (_) @match.value body: (match_block) @match.of) @match (#set! every "arm"))
(match_arm pattern: (match_pattern . [(_) "_"] @arm.pattern condition: (_)? @arm.guard) value: (_) @arm.then) @arm
((tuple_struct_pattern type: (identifier) @good.builtin . "(" . [(_) "_"] @good.value . ")") @good (#eq? @good.builtin "Ok"))
((tuple_struct_pattern type: (identifier) @bad.builtin . "(" . [(_) "_"] @bad.value . ")") @bad (#eq? @bad.builtin "Err"))
((tuple_struct_pattern type: (identifier) @_name . "(" . [(_) "_"] @some.value . ")") @some (#eq? @_name "Some"))
(tuple_pattern [(_) "_"] @tuple.item ("," [(_) "_"] @tuple.item)+) @tuple
(or_pattern [(_) "_"] @either.item "|" @_seen [(_) "_"] @either.item) @either
(captured_pattern . (identifier) @as.name "@" @_seen . (_) @as.value) @as
((mut_pattern (mutable_specifier) @_seen (_) @group.value) @group (#set! is "mutable"))
(negative_literal "-" @_seen (_) @negate.value) @negate
(range_pattern left: (_)? @between.from ["..=" "..."] @_seen right: (_) @between.to) @between
((range_pattern left: (_)? @between.from ".." @_seen right: (_)? @between.to) @between (#set! end "open"))
(let_condition pattern: (_) @test.pattern value: (_) @test.value) @test
((let_chain (_) @chain.item ("&&" @_seen (_) @chain.item)+) @chain (#set! since "2024"))
(let_declaration pattern: [(tuple_pattern) (tuple_struct_pattern) (struct_pattern) (reference_pattern) (slice_pattern) "_"] @let.pattern type: (_)? @let.type value: (_) @let.value alternative: (_)? @let.else) @let
(assignment_expression left: (tuple_expression) @assign.pattern right: (_) @assign.value) @assign
(tuple_expression (_) @tuple.item ("," (_) @tuple.item)+) @tuple
(tuple_type (_) @tuple_type.item ("," (_) @tuple_type.item)+) @tuple_type
(field_expression value: (_) @part.value field: (integer_literal) @part.at) @part
(try_expression (_) @attempt.value "?" @_seen) @attempt

(field_expression value: (_) @get.value field: (field_identifier) @get.name) @get
(struct_expression name: (_) @make.type body: (field_initializer_list . "{" . [(field_initializer) (shorthand_field_initializer)]? @make.entry ("," . [(field_initializer) (shorthand_field_initializer)] @make.entry)* (base_field_initializer ".." @_seen (_) @make.base)?)) @make
(struct_expression name: (_) @make.type body: (field_initializer_list . "{" @_seen . "}" @_seen)) @make
(field_initializer field: (field_identifier) @entry.name value: (_) @entry.value) @entry
(shorthand_field_initializer (identifier) @entry.name) @entry
((scoped_identifier path: (_) @_seen name: (_) @_seen) @unwritten (#any-of? @unwritten "fmt::Error" "std::fmt::Error" "core::fmt::Error"))
(scoped_identifier path: (identifier) @case.type name: (identifier) @case.name) @case
(scoped_type_identifier path: (_) @case.type name: (type_identifier) @case.name) @case
((call_expression function: (scoped_identifier path: (_) @cast.type name: (_) @_name) arguments: (arguments . (_) @cast.value .)) @cast (#set! is "from") (#eq? @_name "from") (#any-of? @cast.type "i8" "i16" "i32" "i64" "i128" "isize" "u8" "u16" "u32" "u64" "u128" "usize"))
(call_expression function: (scoped_identifier path: (bracketed_type (qualified_type type: (_) @call.type alias: (_) @call.trait) @_seen) @_seen name: (identifier) @call.name) arguments: (_) @call.arguments) @call
(call_expression function: (generic_function function: (scoped_identifier path: (bracketed_type (qualified_type type: (_) @call.type alias: (_) @call.trait) @_seen) @_seen name: (identifier) @call.name) type_arguments: (type_arguments) @call.given) arguments: (_) @call.arguments) @call
(call_expression function: (scoped_identifier path: (_) @call.type name: (identifier) @call.name) arguments: (_) @call.arguments) @call
(call_expression function: (field_expression value: (_) @call.receiver field: (field_identifier) @call.name) arguments: (_) @call.arguments) @call
(assignment_expression left: [(field_expression) (index_expression)] @assign.place right: (_) @assign.value) @assign
(compound_assignment_expr left: [(field_expression) (index_expression)] @update.place operator: _ @update.operator right: (_) @update.value) @update
(struct_pattern type: (_) @shape.type . "{" . (field_pattern)? @shape.entry ("," . (field_pattern) @shape.entry)* (remaining_field_pattern)? @shape.rest) @shape
(field_pattern name: (shorthand_field_identifier) @entry.name) @entry
(field_pattern name: (field_identifier) @entry.name pattern: [(_) "_"] @entry.value) @entry
(tuple_struct_pattern type: (_) @shape.type . "(" . [(_) "_"] @shape.item ("," . [(_) "_"] @shape.item)*) @shape
(remaining_field_pattern ".." @_seen) @rest

((primitive_type) @type (#eq? @type "str") (#set! is "text"))
((primitive_type) @type (#eq? @type "char") (#set! is "char"))
(string_literal (_)* @_seen) @text
(raw_string_literal (_)* @_seen) @text
(char_literal) @character
((array_expression !length) @list (#set! every "item"))
(array_expression . "[" . (_) @list.item . ";" @_seen length: (_) @list.times) @list
(closure_expression "move"? @_seen parameters: (_) @closure.parameters return_type: (_)? @closure.result body: (_) @closure.body) @closure
(reference_pattern "&" @_seen (_) @group.value) @group
(while_expression (label)? @forever.label condition: (_) @forever.condition body: (_) @forever.body) @forever
(loop_expression (label)? @forever.label body: (_) @forever.body) @forever
(type_item (visibility_modifier)? @_seen name: (_) @shortened.name type_parameters: (type_parameters (type_parameter . name: (_) .)) @shortened.generic type: (_) @shortened.type) @shortened
(generic_type type: (_) @applied.name "::"? @_seen type_arguments: (_) @applied.arguments) @applied
(array_type element: (_) @array_type.item length: (_) @array_type.length) @array_type
(abstract_type "impl" @_seen trait: (_) @stands.bound) @stands
([(trait_item name: (_) @unlike.name) (struct_item name: (_) @unlike.name) (enum_item name: (_) @unlike.name) (union_item name: (_) @unlike.name) (type_item name: (_) @unlike.name)] @unlike)
(for_expression (label)? @each.label pattern: [(tuple_pattern) (reference_pattern) (tuple_struct_pattern) (struct_pattern) (slice_pattern)] @each.pattern value: (_) @each.value body: (_) @each.body) @each
((call_expression function: (generic_function function: (field_expression value: (_) @call.receiver field: (_) @call.name) type_arguments: (type_arguments "<" @_seen . (_) @call.wanted . ">" @_seen)) arguments: (_) @call.arguments) @call (#any-of? @call.name "collect" "sum" "product"))
(call_expression function: (generic_function function: (identifier) @call.name type_arguments: (type_arguments) @call.given) arguments: (_) @call.arguments) @call
(call_expression function: (generic_function function: (scoped_identifier path: (_) @call.type name: (identifier) @call.name) type_arguments: (type_arguments) @call.given) arguments: (_) @call.arguments) @call
(call_expression function: (generic_function function: (field_expression value: (_) @call.receiver field: (field_identifier) @call.name) type_arguments: (type_arguments) @call.given) arguments: (_) @call.arguments) @call
(range_expression . (_) @range.from . ".." @_seen .) @range
(range_expression . ".." @_seen . (_) @range.to .) @range
(range_expression . ".." @_seen .) @range
((assignment_expression left: (range_expression . ".." @_seen .) @_seen "=" @_seen right: (_) @range.to) @range (#set! last "in"))
(scoped_identifier path: (_) @case.type name: (identifier) @case.name) @case
(const_block body: (_) @group.value) @group
(or_pattern . "|" @_seen . (_) @group.value .) @group
(ref_pattern "ref" @_seen . (identifier) @group.value) @group
(parameter pattern: [(tuple_pattern) (reference_pattern)] @parameter.name type: (_) @parameter.type) @parameter
(slice_pattern . "[" @_seen . [(_) "_"]? @parts.item ("," @_seen . [(_) "_"] @parts.item)* "]" @_seen .) @parts
