//! Common syntax errors and suggestions, grouped by the module that exports them.
//! A default makes the argument optional. See the crate README for examples.

use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

macro_rules! messages {
    (@type) => { &str };
    (@type = $default:literal) => { Option<&str> };
    (@type : $ty:ty) => { $ty };
    (@text $text:literal) => { std::fmt::format(format_args!($text)) };
    (@text ($arg:ident => $present:literal | $absent:literal)) => {
        match $arg {
            Some($arg) => messages!(@text $present),
            None => messages!(@text $absent),
        }
    };
    ($topic:ident: $result:ident; $(
        $(#[$doc:meta])*
        $name:ident($($arg:ident $(: $ty:ty)? $(= $default:literal)?),*) $text:tt
        $($method:ident $advice:tt)*;
    )*) => {
        pub(super) mod $topic {
            use super::*;

            $(
                $(#[$doc])*
                #[cold]
                pub fn $name($($arg: messages!(@type $(: $ty)? $(= $default)?)),*) -> $result {
                    $($(let $arg = $arg.unwrap_or($default);)?)*
                    $result::new(messages!(@text $text))$(.$method(messages!(@text $advice)))*
                }
            )*
        }
    };
}

messages! { blocks: Message;
    binding_outside_block() "this body needs parentheses to contain a binding"
        help "write a body of several lines in parentheses: `-> ( … )`";
    /// `expect a = b`. `written` is the comparison with `==`.
    expect_with_equals(written = "a == b") "this `expect` needs `==`, not `=`"
        help "compare with `==`: `{written}`";
    /// `name : Type = value`.
    binding_with_type(name, value = "…") "this binding cannot have a type"
        help "remove the type: `{name} = {value}`";
    /// `name = value else …`.
    binding_with_else() "this binding cannot have an `else`"
        help "bind the value on this line, and test it on the next";
    /// `pattern = value else early_return`.
    pattern_with_else(pattern, value, early_return = "return …") "this binding cannot have an `else`"
        help "test the value: `{value} is {pattern} else {early_return}`";
    /// `record.path = value`.
    field_bound_again(record, path, value = "…") "this binding cannot change `{record}.{path}`"
        help "bind a changed copy: `{record} = {{{path}: {value}, *{record}}}`";
    definition_in_block() "this block cannot contain a definition"
        help "define the function outside the block";
    type_in_block() "this block cannot contain a type's definition"
        help "define the type outside the block";
    signature_in_block() "this block cannot contain a signature"
        help "remove it: the types of a block's names are inferred";
    /// `import name` or `export {…}` as a block's line.
    module_line_in_block(keyword) "this `{keyword}` cannot be inside a body"
        help "move it to the top of the file";
    expect_in_block(condition = "condition") "this `expect` cannot be inside a body"
        help "move it below the definition"
        help "return early where a condition is false: `{condition} else return …`";
    /// A block in braces. `line` is its code if that is a single value.
    block_in_braces(line: Option<&str>) "this block needs parentheses, not braces"
        help (line => "write `({line})`" | "write its lines in parentheses: `( … )`");
}

messages! { conditions: Message;
    if_after_else() "this `if` cannot follow `else`"
        help "remove the `else`: conditions are tried in order";
    if_with_second_else(written = "if a then b else c") "this `if` has a second `else`"
        help "group the `if` to return early where it is false: `({written}) else return …`";
    if_as_pattern() "this `if` is a value, not a pattern";
    /// `if condition -> result`, as `written` with a `then`.
    condition_with_arrow(written = "if condition then …") "this condition needs `then`, not `->`"
        help "write `{written}`";
    condition_after_result() "this condition is after the function's result"
        help "write the result that needs no condition last, after `else`";
    early_return_with_else() "this early return cannot have an `else`"
        help "remove the `else`: the lines below run where the condition is false";
    /// `if a then return b`, where `written` has no `then`.
    return_after_then(written = "if condition return …") "this `return` cannot follow `then`"
        help "return early without `then`: `{written}`";
    /// `if a then return b else return c`, where `written` returns neither.
    returns_in_both(written = "if a then b else c") "this `return` cannot follow `then`"
        help "remove each `return`: `{written}`";
    /// `condition else value`, which returns early as `written`.
    else_without_return(written = "return …") "this `else` needs a `return`"
        help "return early: `else {written}`";
    /// `f(x) -> condition else return …`.
    early_return_outside_block() "this early return needs to be inside a block"
        help "write a body of several lines in parentheses: `-> ( … )`";
    return_needs_condition() "this `return` needs a condition"
        help "return early on a line of its own: `if condition return …`";
    /// A `return` before what a body returns without it.
    return_of_last_value() "this `return` has no condition"
        help "remove `return`: a body returns its last value";
    /// `pattern -> result`, `pattern => result` or `pattern: result`, as `written` with a `then`.
    arm_without_then(found, written = "pattern then …") "this arm needs `then`, not `{found}`"
        help "write `{written}`";
    arm_needs_pattern() "this condition needs a pattern before it"
        help "write the pattern on the same line: `pattern if condition then …`";
    /// `else result` as an arm, with the result that `_` would have.
    else_as_arm(result = "…") "this `else` needs a condition before it"
        help "match what the other arms leave with `_`: `_ then {result}`";
    arms_need_value() "these arms need a value to match"
        help "write the value and `is` before them: `value is (pattern then result …)`";
    arm_returns_inside_expression() "this arm cannot return early from inside an expression"
        help "bind the result of the `is` on its own line, and use its name here";
    /// A `return` line in a block that is a part of an expression.
    line_returns_inside_expression() "this line cannot return early from inside an expression"
        help "bind the block's value on its own line, and use its name here";
    guard_returns() "this guard cannot return early"
        help "return in the block after its `then`";
    /// `a is P is Q`.
    test_of_test() "this `is` cannot test the result of another `is`"
        help "join two tests with `&`: `a is P & b is Q`";
    /// `if a then name = b`, as `written` with the name first.
    if_binds_name(name, written: Option<&str>) "this `if` cannot bind `{name}` in only one branch"
        help (written => "bind the result of the `if`: `{written}`"
                       | "bind the result of the `if`: `{name} = if … then … else {name}`");
}

messages! { definitions: Message;
    /// A line at the top level that does not start with a name.
    line_needs_name() "this line needs a name to define"
        help "start with a name: `name = …` or `name(x) -> …`";
    /// An indented line at the top level. It was probably meant as part of a body above it.
    indented_line_defines_nothing() "this line defines nothing"
        help "write a body of several lines in parentheses: `-> ( … )`";
    /// `f`, whose `(x) -> …` is on the next line.
    name_above_parenthesis(name) "this line defines nothing"
        help "write the `(` right after the name: `{name}(…)`";
    call_defines_nothing() "this line defines nothing"
        help "call it from a function: `main!(host) -> …`";
    /// `f!() -> …`.
    effect_needs_parameter(name, body = "…") "effect `{name}` needs a parameter"
        help "take the host: `{name}(host) -> {body}`";
    /// `f! -> …`.
    effect_arrow_needs_parameters(head, body = "…") "`{head}` needs parameters before its `->`"
        help "write its parameters: `{head}(host) -> {body}`";
    /// `f(x) = …`.
    function_with_equals(head, body = "…") "function `{head}` needs `->`, not `=`"
        help "write `{head} -> {body}`";
    effect_passed_to_pure(function, effect)
        "`{function}` is pure, so it cannot take the effect `{effect}`"
        help "rename `{function}` to `{function}!`, here and where it is called";
    /// `Name(x) -> …`, where `lowercase` is a name for the function.
    type_name_as_function(name, lowercase) "`{name}` is a type's name, not a function's"
        help "start a function's name with a lowercase letter: `{lowercase}`";
    /// `name : Type = value`.
    signature_with_value(name, value = "…") "signature `{name}` cannot have a value"
        help "write the value on its own line, below the signature: `{name} = {value}`";
    signature_with_methods(name) "signature `{name}` cannot have a method block";
    not_a_type_parameter(written) "`{written}` cannot be a type parameter"
        help "write a lowercase name: `a`";
    /// `Name() : …`.
    type_with_empty_parentheses(name) "type `{name}` needs a parameter in its parentheses"
        help "remove the parentheses: `{name}`";
    /// `Name : a -> b`, where `function` is the function's type.
    type_as_function(name, function = "… -> …") "type `{name}` cannot be a function"
        help "name a function's type with `=`: `{name} = {function}`";
    type_with_bounds(name) "type `{name}` cannot have a `where`"
        help "move its bounds to the signatures that need them";
    /// `Name : [A, *]`.
    type_with_open_tags(name) "type `{name}` cannot end its tags with `*`"
        help "list every tag here, and write `*` in the signatures that take more";
    /// `Name = where bounded.member : …`, where `bounds` is what follows the `=`.
    named_bounds_need_parameter(name, bounded, bounds = "where …")
        "set of bounds `{name}` needs a parameter"
        help "name what they bound: `{name}({bounded}) = {bounds}`";
    bounds_with_comma() "these bounds need `&` between them, not a comma"
        help "write `&` for the comma";
    /// A bound on its own line, which no `&` joins to the one above.
    bound_needs_ampersand() "this bound needs `&` before it"
        help "write `&` at the end of the line above";
    /// `name! = …`, where `pure` is the name without its `!`.
    effect_as_value(effect, pure, value = "…") "value `{effect}` cannot be an effect"
        help "remove the `!`: `{pure} = {value}`"
        help "define an effect with parameters: `{effect}(host) -> …`";
}

messages! { expressions: Message;
    /// `()` as a value.
    empty_parentheses() "`()` is not a value"
        help "write the empty record: `{{}}`";
    lambda_needs_parameter() "this lambda needs a parameter"
        help "write `_` for a parameter it does not use: `|_| …`";
    lambda_outside_call() "this lambda is not an argument of a call"
        help "define a function, and call it here: `name(x) -> …`";
    field_needs_value(path) "field `{path}` needs a value"
        help "write its value after `:`: `{path}: …`";
    /// `(a,)`, as a value or a type, where `alone` is `(a)`.
    tuple_of_one(alone: Option<&str>) "this tuple has only one member"
        help (alone => "remove the comma: `{alone}`" | "remove the comma");
}

messages! { fixes: Fix;
    // Definitions.
    /// `def f(x)`. `head` is the code without the keyword.
    start_with_function(head, body = "…") "start with the function's name: `{head} -> {body}`";
    /// `let x = …`.
    start_with_name(name, value = "…") "start with the name: `{name} = {value}`";
    /// `let (a, b) = …`.
    start_with_pattern(pattern, value = "…") "start with the pattern: `{pattern} = {value}`";
    /// `type T`.
    start_with_type(name, meaning: Option<&str>)
        (meaning => "start with the type's name: `{name} = {meaning}`"
                  | "start with the type's name: `{name} : …`, or `{name} = …` for another name of a type");
    /// `enum T`.
    start_with_tags(name, tags = "A, B") "start with the type's name: `{name} : [{tags}]`";
    /// `struct T`.
    start_with_record(name, fields = "field: Type") "start with the type's name: `{name} : {{{fields}}}`";
    /// `impl T` or `extend T`.
    define_methods(name) "write a type's methods in parentheses after it: `{name} : ….( … )`";
    /// `trait T` or `interface T`.
    name_bounds(name) "name the methods that a type needs: `{name}(a) = where a.method : …`";
    /// `module Main`.
    remove_module_name() "remove the line: a module's name is its file's";
    /// `from module`.
    import_names(module, names = "…") "import names from a module: `import {module} {{{names}}}`";
    /// `pub name`.
    export_names(name) "remove it, and list what the module exports on its own line: `export {{{name}}}`";

    // Bindings.
    /// `let name = value in …` or `… where name = value`.
    bind_in_block(bound: Option<&str>)
        (bound => "bind the name above the result, in a block: `-> ( {bound} … )`"
                | "bind the names above the result, in a block: `-> ( … )`");
    /// `name := …`.
    bind_with_equals(bound, value = "…") "write `=`: `{bound} = {value}`";
    /// `name::…`, where a type follows.
    write_one_colon(name, ty = "…") "write one `:`: `{name} : {ty}`";
    /// `name += …`. `value` is the whole new value, such as `name + 1`.
    bind_again(name, value) "bind the name again: `{name} = {value}`";
    /// `record.field += …`.
    bind_changed_copy(record, path, value)
        "bind a changed copy: `{record} = {{{path}: {value}, *{record}}}`";
    /// A line `name == …`.
    bind_with_one_equals(name) "bind the name with one `=`: `{name} = …`";
    remove_or_bind() "remove the line, or bind the value to a name";

    // Tests and failures.
    /// `test "name" (…)` or `assert …`, with the condition it tests.
    write_expect(condition = "…") "write a test on a line outside any function: `expect {condition}`";
    /// `try { … }`.
    match_result()
        "return an `Error` early with `?` after a call, or match its result: `value is (Ok(x) then … Error(e) then …)`";
    /// `throw "text"`.
    return_error(reason = "…") "make an `Error` the function's result: `Error({reason})`";
    /// `try value`.
    return_early_after(value = "value") "return an `Error` early with `?` after the value: `{value}?`";

    // Conditions, matches and loops.
    /// `switch value`.
    match_with_is(value = "value") "match the value with `is`: `{value} is (pattern then result …)`";
    /// `elif`.
    write_another_if() "write `if`: conditions are tried in order";
    /// `[… for x in xs]`. `written` is the call of a method, such as `xs.map(|x| …)`.
    map_list(written = "xs.map(|x| …)") "call a list's method: `{written}`";
    write_recursion() "write a function that calls itself";

    // Operators.
    write_not(written = "!a") "write `!` before the value: `{written}`";
    /// `a is not b`.
    negate_test(written = "!(a is b)") "negate the whole test: `{written}`";
    write_and(written = "a & b") "write `&`: `{written}`";
    write_or(written = "a | b") "write `|`: `{written}`";
    /// `a xor b`.
    write_xor(written = "a ^ b") "write `^`: `{written}`";
    compare_equal(written = "a == b") "compare with `==`: `{written}`";
    compare_unequal(written = "a != b") "compare with `!=`: `{written}`";
    /// `a <> b`, which joins text in some languages and compares in others.
    compare_or_join(compared = "a != b", joined = "a.concat(b)")
        "compare with `!=`: `{compared}`, or join with `concat`: `{joined}`";
    write_division(written = "a / b") "write `/`: `{written}`";
    write_remainder(written = "a % b") "write `%`: `{written}`";
    /// `//`.
    divide_or_comment(written = "a / b") "divide with `/`: `{written}`, or start a comment with `#`";
    /// `a ** b`.
    call_pow(written = "a.pow(b)") "call `pow`: `{written}`";
    /// `a ++ b`.
    call_concat(written = "a.concat(b)") "join two lists or strings with `concat`: `{written}`";
    /// `a in first..last`.
    test_range(written = "a is 0..9") "test the value with `is`: `{written}`";
    /// `a in list`.
    call_contains(written = "list.contains(a)") "call `contains`: `{written}`";
    /// `a as T`. `written` is the conversion as a call, such as `a.to_int()`.
    convert_with_call(written = "a.to_int()") "convert with a call: `{written}`";
    /// `before::after`.
    write_dot(before, after) "write `.`: `{before}.{after}`";
    /// `x::rest`.
    write_list_with_rest(written = "[x, *rest]") "write a list with its first elements: `{written}`";

    // Calls.
    /// `new Point(…)`.
    remove_new(call: Option<&str>) (call => "remove it: `{call}`" | "remove it");
    /// `a b` between brackets. `written` is the same code with a comma.
    write_comma(written: Option<&str>)
        (written => "write a comma between them: `{written}`" | "write a comma between them");
    /// `` a `function` b ``.
    call_function(call) "call the function: `{call}`";
    /// `` a `method` b ``.
    call_method(call) "call the method: `{call}`";
    /// `a |> f`.
    pass_as_argument(call = "f(a)") "pass the value as an argument: `{call}`";
    /// An effect's name on a line of its own.
    call_effect(effect) "call the effect: `{effect}(…)`";
    /// `xs.map(…)` on a line of its own, with an effect in its function.
    run_on_each() "run an effect on each element with `each!`: `.each!(|x| …)`";

    // Lambdas and strings.
    /// `` `text` ``.
    write_double_quotes(text: Option<&str>)
        (text => "write a string in double quotes: `\"{text}\"`" | "write a string in double quotes");
    /// `lambda x: …`.
    write_lambda(parameters = "x", body = "…")
        "write the parameters between bars: `|{parameters}| {body}`";
}

messages! { foreign: Message;
    // Conditions and arms.
    /// `a if condition else b`. `written` has the condition first.
    condition_after_value(written = "if condition then a else b") "this condition is after its value"
        help "write the condition first: `{written}`";
    /// `if a b else c`. `written` has the missing `then`.
    condition_before_value(written = "if a then b else c") "this condition needs `then` after it"
        help "write `{written}`";
    /// `if pattern = value`. `written` is the test with `is`.
    condition_with_pattern(written = "value is pattern") "this condition needs `is`, not `=`"
        help "test the value with `is`: `{written}`";
    /// `f(x) | condition = result` or `f(x) when condition -> result`.
    guard_with_mark(mark, written = "f(x) if condition then …") "this guard needs `if`, not `{mark}`"
        help "write `{written}`";
    /// `condition ? a : b`.
    ternary(written = "if condition then a else b") "this `?` cannot choose between two values"
        help "write an `if`: `{written}`";
    /// `if a = b`.
    condition_with_equals(written = "a == b") "this condition needs `==`, not `=`"
        help "compare with `==`: `{written}`";
    /// `value is pattern then result`, whose arms have no parentheses.
    arms_without_parentheses(test = "value") "these arms need parentheses"
        help "write them after `is`: `{test} is (pattern then result …)`";

    // Imports and exports.
    /// `import {a, b}`, or `import {a, b} from module`.
    import_without_module(module = "…", names = "…") "this import needs its module before the braces"
        help "write `import {module} {{{names}}}`";
    /// `import "module.fn"`.
    import_of_string(module: Option<&str>) "this import needs a module's name, not a string"
        help (module => "write `import {module} {{…}}`" | "write its name without quotes: `import … {{…}}`");
    /// `import ./module` or `import package/module`. `module` is the path with
    /// dots.
    import_of_path(module: Option<&str>, names = "…") "this import needs a module's name, not a path"
        help (module => "write `import {module} {{{names}}}`"
                      | "write a `.` between its names: `import package.module {{…}}`");
    /// `import Module`, where `lowercase` is the name a module could have.
    import_of_type(name, lowercase) "this import needs a module's name, not `{name}`"
        help "name what to import from a module: `import {lowercase} {{{name}}}`";
    /// `import List`, which every module has.
    import_of_built_in(name) "`{name}` needs no import"
        help "remove the line";
    /// `import module.*`.
    import_of_everything(module) "this import cannot take every name"
        help "list the names to use: `import {module} {{…}}`";
    /// `import std.io as io`. Only a module's names can be used, not the module.
    import_with_as(module) "this import cannot have an `as`"
        help "import the names to use: `import {module} {{…}}`";
    /// `import std.io {a as b}`.
    imported_name_with_as(name, alias) "this name cannot be changed with `as`"
        help "write `:` for the `as`: `{name}: {alias}`";
    /// `import module.{a, b}`.
    import_with_dot(module, names = "…") "this import cannot have a `.` before its braces"
        help "write a space: `import {module} {{{names}}}`";
    /// `import module (a, b)`.
    import_in_parentheses(module, names = "…") "this import needs its names in braces"
        help "write `import {module} {{{names}}}`";
    /// `export a, b`.
    export_without_braces(names = "a, b") "this export needs its names in braces"
        help "write `export {{{names}}}`";
    /// `export f(x) -> …` or `export type T = …`.
    export_of_definition(name) "this export needs its names in braces"
        help "write it on a line of its own: `export {{{name}}}`";

    // Definitions and bindings.
    /// `LIMIT = 5`, where `lowercase` is a name for the value.
    capitalized_value(name, lowercase, value = "…") "`{name}` is a type's name, not a value's"
        help "start a value's name with a lowercase letter: `{lowercase} = {value}`";
    /// `Type name = value`.
    type_before_name(ty, name, value = "…") "`{name}` cannot have a type before it"
        help "remove `{ty}`: `{name} = {value}`";
    /// `a, b = …`, where `grouped` is `(a, b)`.
    names_without_parentheses(grouped, value = "…") "these names need parentheses"
        help "write `{grouped} = {value}`";
    /// `f(name: Type)`, with the signature that has the types.
    parameter_with_type(parameter, signature) "parameter `{parameter}` cannot have a type"
        help "move the types to a line of their own above: `{signature}`";
    /// `f(x) {`.
    function_in_braces(head) "this function needs `->` and parentheses, not braces"
        help "write `{head} -> ( … )`";
    /// `f(x) => …` or `f(x): …`.
    function_with_mark(mark, head, body = "…") "this function needs `->`, not `{mark}`"
        help "write `{head} -> {body}`";
    /// `f(x)` above an indented body.
    function_without_arrow(head) "this function needs `->` after its parameters"
        help "write `{head} -> …`";
    /// `name == …`, where a file defines a value.
    definition_with_two_equals(name, value = "…") "this definition needs `=`, not `==`"
        help "write `{name} = {value}`";

    // Types.
    /// `a -> b -> c` or `a, b -> c`.
    parameter_types_without_parentheses(written = "(a, b) -> c")
        "this function's parameters need parentheses"
        help "group their types: `{written}`";
    /// `List<a>`, `List[a]` or `List a`.
    type_arguments_without_parentheses(name, written: Option<&str>)
        "type `{name}` needs parentheses around its arguments"
        help (written => "write `{written}`" | "write `{name}(…)`");
    /// `list(Nat)`, where `capitalized` is a type's name.
    variable_with_arguments(name, capitalized) "type variable `{name}` cannot have arguments"
        help "start a type's name with a capital letter: `{capitalized}`";
    /// `&Str` or `*Str`.
    type_with_sign(sign) "this type cannot have a `{sign}` before it"
        help "remove it";
    /// `()` as a type.
    empty_parentheses_as_type() "`()` is not a type"
        help "write the empty record: `{{}}`";
    /// `() -> result`.
    function_type_without_parameters(result = "…") "this function's type needs a parameter"
        help "write the type of a value: `{result}`";
    /// `T : … ( … )` or `T : ….{ … }`.
    method_block_with_mark(found) "this method block needs to begin with `.(`, not `{found}`"
        help "write the methods between `.(` and `)`";
    /// `A | B`.
    alternatives_with_bars(written = "[A, B]") "these alternatives need brackets, not `|`"
        help "write `{written}`";
    /// `assert(a == b)` outside any function.
    assertion_outside_function(condition = "…") "this line defines nothing"
        help "write a test with `expect`: `expect {condition}`";

    // Calls and lambdas.
    /// `f (x)`.
    space_before_parenthesis(written: Option<&str>, name) "this `(` cannot have a space before it"
        help (written => "remove the space: `{written}`" | "remove the space: `{name}(…)`");
    /// `f x y` or `Tag {x: a}`, written as a call.
    call_without_parentheses(call) "this call needs parentheses"
        help "write `{call}`";
    /// `println "text"`.
    print_without_parentheses(printed) "this call needs parentheses"
        help "print a line with the host: `host.println!({printed})`";
    /// `Tag(x: a)`, where the tag takes a record.
    named_field_of_tag(name, call = "{…}") "this argument cannot be named `{name}`"
        help "write a record: `{call}`";
    /// `f(name: a)` or `f(name = a)`. `call` is the call without the names.
    named_argument(name, call: Option<&str>) "this argument cannot be named `{name}`"
        help (call => "write only the values, in order: `{call}`" | "write only its value");
    /// `x -> …` or `x => …` as an argument.
    lambda_with_arrow(parameters, body = "…")
        "this lambda needs its parameters between bars, without an arrow"
        help "write `|{parameters}| {body}`";
    /// `{ |x| … }`.
    lambda_in_braces(lambda = "|x| …") "this lambda cannot be in braces"
        help "remove the braces: `{lambda}`";
    /// `|x| name = …`, where the value reads `name`. `fold` is the whole line,
    /// rewritten to call `fold`.
    lambda_changes_name(name, fold: Option<&str>) "this lambda cannot change `{name}`"
        help (fold => "bind it again with `fold`: `{fold}`"
                    | "bind it again with `fold`: `{name} = xs.fold({name}, |{name}, x| …)`");
    /// `=>` in a value.
    misplaced_fat_arrow() "this `=>` cannot be outside a type";

    // Strings, tuples and records.
    /// `f"text {name}"`. `written` is the string with Faun's `${name}`.
    string_with_prefix(written: Option<&str>) "this string cannot have an `f` before it"
        help (written => "write a value as `${{…}}`: `{written}`"
                       | "remove the `f`, and write a value as `${{…}}`");
    /// `|p| p.0`. `lambda` names the member in its parameter, such as `|(first, _)| first`.
    tuple_position_in_lambda(written, lambda) "`{written}` does not read a member of a tuple"
        help "name the member in the parameter: `{lambda}`";
    /// `f(p) -> p.0`. `clause` names the member in its parameter, such as `f((first, _)) -> first`.
    tuple_position_in_clause(written, clause) "`{written}` does not read a member of a tuple"
        help "name the member in the parameter: `{clause}`";
    /// `expect pair.0 == 3`. `test` is the same test with a pattern.
    tuple_position_in_expectation(written, test = "expect pair is (first, _) & first == …")
        "`{written}` does not read a member of a tuple"
        help "test the tuple with a pattern: `{test}`";
    /// `[...xs]`, `[..xs]` or `{...record}`. `written` is the same code with a `*`.
    copy_with_dots(dots, written: Option<&str>) "this copy needs `*`, not `{dots}`"
        help (written => "write `{written}`" | "write `*` in place of `{dots}`");
    /// `{"key": value}` or `{1: value}`. `fields` is a record with the keys as
    /// field names, or `None` if they cannot be names.
    record_with_keys(key, entries = "(…, …)", fields: Option<&str>) "this field cannot be named `{key}`"
        help (fields => "build a map: `Map.of_list([{entries}])`, or name the fields of a record: `{{{fields}}}`"
                      | "build a map: `Map.of_list([{entries}])`");
    /// `{*record, x: 1}`. `written` has `copied`, the code `*record`, at the end.
    field_after_copy(copied, written = "{…, *record}") "this record cannot have fields after `{copied}`"
        help "write it last: `{written}`";
    /// `{field = …}`.
    field_with_equals(field, value = "…") "field `{field}` needs `:`, not `=`"
        help "write `{field}: {value}`";
    /// `{record | field = …}`.
    update_with(separator, record, fields = "…") "this record cannot be updated with `{separator}`"
        help "write the new fields, then the record: `{{{fields}, *{record}}}`";
    /// `[x | rest]`. `written` is the same pattern with a `*`.
    list_rest_with_bar(written) "this list pattern needs `*` for its rest, not `|`"
        help "write `{written}`";
    /// `+a` or `&a`.
    sign_without_value(sign, operand: Option<&str>) "this `{sign}` has no value before it"
        help (operand => "remove the `{sign}`: `{operand}`" | "remove the `{sign}`");
}

messages! { literals: Message;
    unfinished_escape() "this text cannot end with a backslash";
    /// `\u41`, whose `code` is the digits after the `u`.
    malformed_unicode_escape(code = "…")
        "this `\\u` escape needs one to six hexadecimal digits in braces"
        help "write the character's code in braces: `\\u{{{code}}}`";
    unclosed_string() "this string needs a closing `\"`";
    unclosed_character() "this character needs a closing `'`";
    empty_character() "this character is empty"
        help "write an empty string in double quotes: `\"\"`";
    /// `'text'`. `string` is the same text with the escapes that a string needs.
    several_characters(text, string) "`'{text}'` is more than one character"
        help "write a string in double quotes: `\"{string}\"`";
    not_one_character(written) "`{written}` is not one character";
    decimal_as_integer(written) "`{written}` is a decimal, not an integer";
    /// A number with nothing after its `0x` or `0b`.
    number_needs_digits(prefix) "this number needs digits after its `{prefix}`";
    /// `1.5e`, where `written` is all of that code.
    number_needs_exponent(written) "this number needs digits after its `e`"
        help "write the exponent: `{written}…`";
    /// `5u8` or `1.5f`.
    number_with_type(number, suffix) "this number cannot have a type after it, `{suffix}`"
        note "a signature or the number's use decides its type"
        help "remove the `{suffix}`: `{number}`";
    /// `0o17`, which is `decimal` in base 10.
    octal_number(decimal) "this number cannot be in base 8"
        help "write it in base 10: `{decimal}`";
    /// `1_000`, which is `joined` without the `_`.
    number_with_underscore(joined) "this number cannot contain `_`"
        help "write the digits together: `{joined}`";
    /// `.5`.
    decimal_needs_whole(digits) "this decimal needs a digit before its `.`"
        help "write `0.{digits}`";
    /// `1.`, or `1.e5`, whose `exponent` is `e5`.
    decimal_needs_fraction(whole, exponent) "this decimal needs a digit after its `.`"
        help "write `{whole}.0{exponent}`";
    /// `limit` applies to both signs.
    exponent_outside_limit(limit: u32) "this exponent is outside ±{limit}"
        note "a float that far from 1 rounds to zero or infinity";
    number_with_character(wrong: char) "this number cannot contain `{wrong}`"
        note "a number is written in base 10, in base 16 after `0x`, or in base 2 after `0b`";
    /// `0x1.8`, which is `decimal` in base 10.
    decimal_in_another_base(decimal: Option<&str>) "this number cannot contain `.`"
        help (decimal => "write a decimal in base 10: `{decimal}`" | "write a decimal in base 10");
}

messages! { patterns: Message;
    /// `[first..last]`, as a value.
    range_in_list(written, listed) "`{written}` cannot list the numbers of a range"
        help "call `List.range`: `{listed}`";
    /// A `*` with nothing after it in a list. `written` is the list with a name after the `*`.
    star_needs_list(written = "[…, *list]") "this `*` needs a list after it"
        help "write the list to copy: `{written}`";
    /// A `*` with nothing after it in a record. `written` is the record with a name after the `*`.
    star_needs_record(written = "{…, *record}") "this `*` needs a record after it"
        help "write the record to copy: `{written}`";
    range_without_ends() "this range has no start and no end"
        help "write `_` to match every value";
    reversed_range(first, last) "range `{first}..{last}` is reversed"
        label "this matches nothing"
        help "write the smaller end first: `{last}..{first}`";
    interpolation_in_pattern() "this string pattern cannot contain `${{…}}`"
        help "name the string, and compare it in a guard";
    second_star_in_pattern() "this list pattern cannot contain a second `*`"
        note "which elements each `*` matches would be ambiguous";
    /// `{x, *rest}`, as a pattern. `written` has the `*` without a name.
    named_record_rest(written = "{x, *}") "this record pattern cannot name its rest"
        help "write `*` alone to ignore the other fields: `{written}`";
    /// `{_: pattern}`.
    wild_field_in_pattern() "this pattern cannot match a field named `_`"
        help "name the field, or match the fields not named with `*`";
    is_needs_name() "this pattern needs a name before `is`"
        help "write a name for the whole value: `name is pattern`";
    /// An arm whose pattern begins with `-`, so the parser reads it as more of the line above.
    negative_begins_line(pattern) "this pattern cannot begin a line"
        note "a line that begins with `-` continues the one above"
        help "group it: `({pattern}) then …`";
    /// An arm whose pattern is `==compared`, so the parser reads it as more of the line above.
    comparison_begins_line(compared) "this pattern cannot begin a line"
        note "a line that begins with `==` continues the one above"
        help "compare in a guard: `x if x == {compared} then …`";
}

messages! { tokens: Message;
    source_too_large() "this file contains 4 GiB or more";
    /// A token at a line's end that needs an operand after it.
    unfinished_line(last) "this `{last}` has nothing after it";
    unopened(close, open) "this `{close}` has no opening `{open}`";
    unclosed(open, close) "this `{open}` needs a closing `{close}`";
    /// A body of several indented lines that ends with `)` but has no `(`. `before` is the token above it, such as `->` or `then`.
    unopened_body(before) "this `{before}` needs a `(` after it"
        help "write `{before} (`";
    /// `(a, b]`. `partner` is the bracket that would close `open`.
    mismatched(open, close, partner) "this `{close}` cannot close a `{open}`"
        help "write `{partner}`";
    nested_too_deeply(deepest: u32) "this code nests more than {deepest} levels deep"
        help "move part of it into a definition of its own";
}
