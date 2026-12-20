/**
 * @file Faun's grammar for tree-sitter, ported from
 * `crates/syntax/src/grammar.ebnf`.
 *
 * No token marks a line's end: a line ends where what follows cannot go on
 * with it. `src/scanner.c` says whether a `(` begins a line, which opens no
 * call, and whether a name's `!` is its own. Space means nothing but inside
 * a string. A body of several lines is a block, `( )`, and a `where` list's
 * constraints are parted by commas.
 */

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

// Infix operators, loosest first, each level left-associative. The
// compiler gives `^` no order with `&` and `|` and refuses it beside either
// unparenthesized; here it reads between them, as C's does, so an editor
// still highlights a line the compiler will refuse. Likewise a shift has no
// order with arithmetic, `&`, `|`, `^` or a shift, and is refused beside
// any of them; here it reads between the comparisons and `+`, as C's does.
const INFIX = [
  ['|'],
  ['^'],
  ['&'],
  ['==', '!=', '<', '<=', '>', '>='],
  ['<<', '>>'],
  ['+', '-'],
  ['/', '%', '*'],
];

/**
 * One or more of `rule`, commas between, and perhaps one after.
 *
 * @param {RuleOrLiteral} rule
 */
function commaSep1(rule) {
  return seq(rule, repeat(seq(',', rule)), optional(','));
}

/** @param {RuleOrLiteral} rule */
function commaSep(rule) {
  return optional(commaSep1(rule));
}

/**
 * Elements parted by commas, a rest only last: `{a, b, *rest}`.
 *
 * @param {RuleOrLiteral} element
 * @param {RuleOrLiteral} rest
 */
function elements(element, rest) {
  return seq(
    repeat(seq(element, ',')),
    optional(choice(element, seq(rest, optional(',')))),
  );
}

/**
 * A list's elements and the lists it copies, in any order:
 * `[a, *front, b, *back]`. A pattern has one rest, which a check after
 * parsing enforces.
 *
 * @param {RuleOrLiteral} element
 * @param {RuleOrLiteral} rest
 */
function listElements(element, rest) {
  const item = choice(element, rest);
  return seq(repeat(seq(item, ',')), optional(item));
}


module.exports = grammar({
  name: 'faun',

  // A `(` beginning a line, and a name's `!`: see `src/scanner.c`.
  // `_splice_content` is empty: the scanner returns it after `${` only where
  // no string, brace or comment stands before the next `}`.
  externals: $ => [
    $._line_paren,
    $.effect_identifier,
    $._splice_content,
  ],

  extras: $ => [/\s/, $.comment],

  word: $ => $.identifier,

  supertypes: $ => [$._expression, $._type],

  // `Name(a)` begins an alias or a declaration, and which only the `=` or
  // `:` after it says.
  conflicts: $ => [
    [$.type_parameters, $._primary],
  ],

  rules: {
    source_file: $ => repeat($._line),

    _line: $ => choice(
      $.package,
      $.import,
      $.export,
      $.expect,
      $.type_alias,
      $.signature,
      $.clause,
      $.value,
    ),

    // Directives.

    package: $ => seq('package', '{', commaSep($.header_field), '}'),

    header_field: $ => seq(
      field('name', $.identifier),
      ':',
      field('value', choice($.string, $.dependencies)),
    ),

    dependencies: $ => seq('{', commaSep($.dependency), '}'),

    dependency: $ => seq(
      field('name', $.identifier),
      ':',
      field('path', $.string),
    ),

    import: $ => seq(
      'import',
      field('module', $.module_path),
      optional(seq('{', commaSep($.exposure), '}')),
    ),

    module_path: $ => seq($.identifier, repeat(seq('.', $.identifier))),

    export: $ => seq('export', '{', commaSep($.exposure), '}'),

    exposure: $ => seq(
      field('name', $._any_name),
      optional(seq('.', '*')),
      optional(seq(':', field('alias', $._any_name))),
    ),

    _any_name: $ => choice($.identifier, $.effect_identifier, $.type_identifier),

    // Lines headed by a name and its arguments, told apart by what follows
    // them. A pattern is written as the expression that builds what it
    // matches.

    _head: $ => choice(
      $.identifier,
      $.effect_identifier,
      $.type_identifier,
      alias($.head_call, $.call_expression),
    ),

    head_call: $ => seq(
      field('function', choice($.identifier, $.effect_identifier, $.type_identifier)),
      field('arguments', $.arguments),
    ),

    expect: $ => seq('expect', $._expression),

    // After a type's name, and its parameters, `=` names a type.
    type_alias: $ => seq(
      field('name', $.type_identifier),
      optional(field('parameters', $.type_parameters)),
      '=',
      field('type', choice($._type, $.constraints)),
    ),

    type_parameters: $ => seq(
      '(',
      commaSep1(alias($.identifier, $.type_variable)),
      ')',
    ),

    signature: $ => seq(
      field('name', $._head),
      ':',
      field('type', $._type),
      optional($.constraints),
      optional($.methods),
    ),

    binding: $ => seq(
      field('pattern', $._expression),
      '=',
      // Faun's parser reads a lambda only after a name in a block.
      field('value', choice($._expression, $.constraints, $.lambda)),
    ),

    clause: $ => seq(
      field('head', $._head),
      choice(
        seq('->', field('body', $._expression)),
        $._choice,
      ),
    ),

    // Conditions tried in order, written alike for a value, a clause and an
    // arm. With no `otherwise`, a clause or an arm continues with the next;
    // the compiler rejects a value without one.
    _choice: $ => prec.right(seq(
      repeat1($.guard),
      optional($.otherwise),
    )),

    guard: $ => prec.right(seq(
      'if',
      field('condition', $._expression),
      'then',
      field('value', $._expression),
    )),

    otherwise: $ => prec.right(seq('else', field('value', $._expression))),

    // After a value's name, `=` gives the value: a definition of no
    // parameters.
    value: $ => seq(
      field('name', $.identifier),
      '=',
      field('value', $._expression),
    ),

    // A type's methods: lines in `.( )`.
    methods: $ => seq('.', '(', repeat($._line), ')'),

    // Constraints: `where Show(a), a.show : a -> Str`.

    constraints: $ => seq(
      'where',
      $._constraint,
      repeat(seq(',', $._constraint)),
    ),

    _constraint: $ => choice($.class_constraint, $.member_constraint),

    class_constraint: $ => seq(
      field('class', $.type_identifier),
      field('arguments', $.type_arguments),
    ),

    member_constraint: $ => seq(
      field('type', alias($.identifier, $.type_variable)),
      '.',
      field('member', choice($.identifier, $.effect_identifier)),
      ':',
      field('signature', $._type),
    ),

    // Types. A function type's parameters are the parenthesized types before
    // its arrow, or the one type there.

    _type: $ => choice($.function_type, $._type_operand),

    function_type: $ => seq(
      field('parameters', $._type_operand),
      choice('->', '=>'),
      field('result', $._type_operand),
    ),

    _type_operand: $ => choice(
      $.generic_type,
      $.type_identifier,
      alias($.identifier, $.type_variable),
      $.wildcard,
      $.tuple_type,
      $.variant_type,
      $.record_type,
    ),

    generic_type: $ => prec(1, seq(
      field('name', $.type_identifier),
      field('arguments', $.type_arguments),
    )),

    type_arguments: $ => seq('(', commaSep1($._type), ')'),

    tuple_type: $ => seq('(', commaSep1($._type), ')'),

    variant_type: $ => seq('[', elements($.variant, $.rest), ']'),

    variant: $ => seq(
      field('name', $.type_identifier),
      optional(field('arguments', $.type_arguments)),
    ),

    record_type: $ => seq('{', elements($.field_type, $.rest), '}'),

    field_type: $ => seq(
      field('name', $.identifier),
      ':',
      field('type', $._type),
    ),

    // Expressions.

    // An `if` takes everything after its `else`, so nothing follows it.
    _expression: $ => choice(
      $.binary_expression,
      $.is_expression,
      $._operand,
      $.if_expression,
    ),

    // A block's line: go on where the condition holds, else leave.
    else_line: $ => seq(
      field('condition', $._expression),
      'else',
      field('otherwise', $.return_expression),
    ),

    _block_line: $ => choice($._statement_line, $._expression),

    _statement_line: $ => choice(
      $.binding,
      $.else_line,
      $.if_line,
    ),

    // A block's line: leave where the condition holds, else go on.
    if_line: $ => seq(
      'if',
      field('condition', $._expression),
      field('leave', $.return_expression),
    ),

    return_expression: $ => prec.right(seq('return', field('value', $._expression))),

    binary_expression: $ => choice(...INFIX.map((operators, level) =>
      prec.left(level + 1 + (level >= 3 ? 1 : 0), seq(
        field('left', $._expression),
        field('operator', operators.length === 1 ? operators[0] : choice(...operators)),
        field('right', $._expression),
      )),
    )),

    // `value is pattern`, between `&` and the comparisons; its pattern is
    // one operand, or arms.
    is_expression: $ => prec.left(4, seq(
      field('value', $._expression),
      'is',
      field('pattern', choice($._operand, $.arms)),
    )),

    // `value is ( arms )`: the first arm that matches answers, a line
    // apiece. Only `is` takes arms.
    arms: $ => seq($._open, $.arm, repeat($.arm), ')'),

    // Its value after `then`, how it leaves, or its guards.
    arm: $ => prec(1, seq(
      field('pattern', $._expression),
      choice(
        seq('then', field('value', $._expression)),
        field('leave', $.return_expression),
        $._choice,
      ),
    )),

    _operand: $ => choice($.unary_expression, $.equal_pattern, $._postfix),

    // A pattern's: a value equal to the name.
    equal_pattern: $ => seq('==', field('name', $.identifier)),

    unary_expression: $ => seq(
      field('operator', choice('-', '!')),
      field('operand', $._operand),
    ),

    _postfix: $ => choice(
      $.call_expression,
      $.field_expression,
      $.build_expression,
      $.range,
      $.try_expression,
      $.section_receiver,
      $._primary,
    ),

    // `.cost` beginning an argument, `.trim().len()`: a section, a lambda
    // of one parameter it does not write, a chain of members read from
    // that parameter. The compiler refuses one anywhere else, an operator
    // after one, and a tuple's position, `.0`, all read here so each
    // refusal can say what to write.
    section_receiver: $ => seq(
      '.',
      field('field', choice($.identifier, $.effect_identifier, $.type_identifier, $.number)),
    ),

    // `f.{a: x, b: y}`: a record built a field at a time by `f`. The
    // compiler refuses a record with a base here.
    build_expression: $ => prec(1, seq(
      field('function', $._postfix),
      '.',
      field('record', $.record),
    )),

    call_expression: $ => prec(1, seq(
      field('function', $._postfix),
      field('arguments', $.arguments),
    )),

    arguments: $ => seq(
      '(',
      commaSep(choice($.lambda, $._expression)),
      ')',
    ),

    lambda: $ => seq(
      field('parameters', $.lambda_parameters),
      field('body', $._expression),
    ),

    // A parameter may name the whole and destructure it: `|f is Finder(s)|`.
    lambda_parameters: $ => seq(
      '|',
      commaSep1(seq($._operand, optional(seq('is', $._operand)))),
      '|',
    ),

    field_expression: $ => prec(1, seq(
      field('value', $._postfix),
      '.',
      field('field', choice($.identifier, $.effect_identifier, $.type_identifier)),
    )),

    try_expression: $ => seq($._postfix, '?'),

    _primary: $ => choice(
      $.identifier,
      $.effect_identifier,
      $.type_identifier,
      $.number,
      $.decimal,
      $.char,
      $.wildcard,
      $.string,
      $.tuple,
      $.block,
      $.list,
      $.record,
    ),

    // Its `else` as far as an expression goes.
    if_expression: $ => $._choice,

    // A range's end may be negated, or `_` to leave that side open. Its
    // start is read as a value is, and the compiler refuses one that is not
    // a whole number, a character or `_` alone.
    range: $ => prec(1, seq(
      field('start', $._postfix),
      '.',
      '.',
      field('end', choice(
        $.number,
        $.char,
        $.wildcard,
        alias($._negative_bound, $.unary_expression),
      )),
    )),

    _negative_bound: $ => seq(
      field('operator', '-'),
      field('operand', choice($.number, $.char)),
    ),

    tuple: $ => seq($._open, commaSep1($._expression), ')'),

    // A `(` that opens no call.
    _open: $ => choice('(', alias($._line_paren, '(')),

    // Lines, answering the last where it is a
    // value and `{}` where it is not; one line is a block only where it is
    // no value, which would be grouped.
    block: $ => seq(
      $._open,
      choice(seq($._block_line, repeat1($._block_line)), $._statement_line),
      ')',
    ),

    list: $ => seq('[', listElements($._expression, $.rest), ']'),

    record: $ => seq('{', elements($.field, $.rest), '}'),

    // A path, `a.b: e`, replaces a field of a field in an update, and a
    // builder evaluates a field named `_` and leaves it out.
    field: $ => choice(
      seq(
        field('name', $.identifier),
        repeat(seq('.', field('name', $.identifier))),
        optional(seq(':', field('value', $._expression))),
      ),
      seq(field('name', $.wildcard), ':', field('value', $._expression)),
    ),

    rest: $ => seq('*', optional($._expression)),

    // Strings: text, escapes, and `${…}` splices. A splice ends at its first
    // `}` and holds no string, brace or comment, which the scanner checks.

    string: $ => seq(
      '"',
      repeat(choice(
        $.string_content,
        alias(token.immediate('$'), $.string_content),
        $.escape_sequence,
        $.interpolation,
      )),
      token.immediate('"'),
    ),

    string_content: _ => token.immediate(prec(1, /[^"\\$]+/)),

    escape_sequence: _ => token.immediate(prec(1, /\\(u\{[0-9a-fA-F]+\}|.)/)),

    interpolation: $ => seq(
      token.immediate(prec(1, '${')),
      $._splice_content,
      $._expression,
      optional($.width),
      '}',
    ),

    // A splice's width: `<` keeps its text left, `>` right.
    width: $ => seq(':', choice('<', '>'), $.number),

    // Tokens.

    identifier: _ => /[a-z_][a-zA-Z0-9_]*/,

    type_identifier: _ => /[A-Z][a-zA-Z0-9_]*/,

    wildcard: _ => '_',

    number: _ => /0x[0-9a-fA-F]+|0b[01]+|[0-9]+/,

    // An exponent with no digits yet is still read as one decimal, as it is
    // while it is being typed; the compiler refuses it with its own message.
    decimal: _ => /[0-9]+\.[0-9]+([eE][+-]?[0-9]*)?/,

    char: _ => /'([^'\\\r\n]|\\(u\{[0-9a-fA-F]+\}|.))'/,

    comment: _ => token(seq('#', /.*/)),
  },
});
