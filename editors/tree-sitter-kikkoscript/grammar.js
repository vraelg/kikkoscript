// Tree-sitter grammar for KikkoScript (.kk) v2.1
// Build with `tree-sitter generate` inside this directory.

module.exports = grammar({
  name: 'kikkoscript',

  extras: $ => [
    /[ \t\r\n]/,
    $.comment,
  ],

  word: $ => $.identifier,

  conflicts: $ => [
    [$.type_union, $.type_intersection],
  ],

  rules: {
    source_file: $ => repeat($._statement),

    comment: $ => token(seq(';', /.*/)),

    _statement: $ => choice(
      $.pub_declaration,
      $.type_declaration,
      $.record_declaration,
      $.grammar_declaration,
      $.trait_declaration,
      $.impl_declaration,
      $.effect_declaration,
      $.macro_declaration,
      $.use_statement,
      $.block_phaser,
      $.type_signature,
      $.mut_declaration,
      $.assignment,
      $.mut_assignment,
      $._expression,
    ),

    pub_declaration: $ => choice(
      seq('@pub', '{', repeat(seq($.use_item, optional(','))), '}'),
      seq('@pub', $.use_statement),
    ),

    block_phaser: $ => choice(
      seq('on-restart', 'do', repeat($.match_arm), 'end'),
      seq(choice('on-raise', 'on-warn'), optional($.identifier), 'do', repeat($.match_arm), 'end'),
      seq('on-effect', optional($.identifier), 'do', repeat($.handle_arm), 'end'),
    ),

    type_declaration: $ => seq(
      optional('opaque'),
      'type',
      $.label,
      repeat($.identifier),
      '=',
      $._type_body,
    ),

    record_declaration: $ => seq(
      optional('opaque'),
      'record',
      $.label,
      repeat($.identifier),
      '=',
      '{',
      repeat(seq($.identifier, '::', $._type_expr, optional(','))),
      '}',
      optional(seq('where', $._expression)),
    ),

    grammar_declaration: $ => seq(
      'grammar',
      optional($.label),
      'do',
      repeat(choice(
        seq('include', $.label),
        seq(
          choice('token', 'rule', 'regex'),
          repeat(seq(':', /[a-z]+/)),
          $.identifier,
          '{',
          repeat(choice(/\\./, /[^{}\\]+/)),
          '}',
        ),
      )),
      'end',
    ),

    _type_body: $ => choice(
      seq($._type_expr, 'where', $._expression),
      $._type_expr,
    ),

    trait_declaration: $ => seq(
      'trait',
      $.label,
      $.identifier,
      optional(seq('can', $.identifier)),
      optional('='),
      $.block,
    ),

    impl_declaration: $ => seq(
      'impl',
      optional(seq($._type_expr, '=>')),
      $.label,
      optional('for'),
      $._type_expr,
      optional(seq('can', $._effect_row)),
      optional(seq('where', $._type_expr)),
      optional('='),
      $.block,
    ),

    effect_declaration: $ => seq(
      'effect',
      $.label,
      optional(choice(
        seq('::', $._type_expr),
        seq('=', $._effect_row),
      )),
    ),

    macro_declaration: $ => seq(
      'macro',
      $.identifier,
      '=',
      $._expression,
    ),

    use_statement: $ => seq(
      'use',
      $.identifier,
      repeat(seq('.', choice($.identifier, $.label, $.use_list))),
      optional(seq('as', $.identifier)),
    ),

    use_list: $ => seq(
      '{',
      optional(choice(
        '..',
        seq($.use_item, repeat(seq(',', $.use_item)), optional(',')),
      )),
      '}',
    ),

    use_item: $ => seq(
      choice($.identifier, $.label),
      optional(seq('as', choice($.identifier, $.label))),
    ),

    type_signature: $ => seq($.identifier, '::', $._type_expr),

    mut_declaration: $ => seq('mut', $.pattern, '=', $._expression),

    assignment: $ => seq(
      $.pattern,
      optional(seq('::', $._type_expr)),
      '=',
      $._expression,
    ),

    mut_assignment: $ => seq($.identifier, ':=', $._expression),

    _expression: $ => choice(
      $.lambda,
      $.thunk,
      $.if_expression,
      $.when_unless_expression,
      $.match_expression,
      $.handle_expression,
      $.handler_expression,
      $.restart_expression,
      $.module_expression,
      $.quote_expression,
      $.raise_expression,
      $.warn_expression,
      $.defer_expression,
      $.pipeline_expression,
      $.binary_expression,
      $.unary_expression,
      $.call_expression,
      $.field_expression,
      $._primary_expression,
    ),

    lambda: $ => prec.right(1, seq($.pattern, '->', $._expression)),

    thunk: $ => prec.right(1, seq('->', $._expression)),

    if_expression: $ => prec.right(2, seq(
      'if',
      $._expression,
      'then',
      $._expression,
      'else',
      $._expression,
    )),

    when_unless_expression: $ => seq(
      choice('when', 'unless'),
      $._expression,
      $.block,
    ),

    match_expression: $ => seq(
      'match',
      optional($._expression),
      'do',
      repeat($.match_arm),
      'end',
    ),

    match_arm: $ => seq(
      '|',
      $.pattern,
      optional(seq('if', $._expression)),
      '->',
      $._expression,
    ),

    handle_expression: $ => seq(
      'handle',
      $._expression,
      'with',
      optional($.identifier),
      'do',
      repeat($.handle_arm),
      'end',
    ),

    handler_expression: $ => seq(
      'handler',
      optional($.identifier),
      'do',
      repeat($.handle_arm),
      'end',
    ),

    handle_arm: $ => seq(
      '|',
      optional(choice('raise', 'warn')),
      choice($.label, $.field_expression, $.pattern),
      optional($.pattern),
      optional(seq('if', $._expression)),
      '->',
      $._expression,
    ),

    restart_expression: $ => seq(
      'restart',
      $._expression,
      'with',
      'do',
      repeat($.match_arm),
      'end',
    ),

    module_expression: $ => seq('mod', $.block),

    quote_expression: $ => seq('quote', choice($.block, $.map_literal, $.tuple_or_group, $.list_literal)),

    raise_expression: $ => prec.right(3, seq('raise', $._expression)),

    warn_expression: $ => prec.right(3, seq('warn', $._expression)),

    defer_expression: $ => prec.right(3, seq('defer', $._expression)),

    pipeline_expression: $ => prec.left(4, seq($._expression, '|>', $._expression)),

    binary_expression: $ => choice(
      prec.left(5, seq($._expression, choice('or', 'and'), $._expression)),
      prec.left(6, seq($._expression, choice('==', '!=', '<', '<=', '>', '>='), $._expression)),
      prec.left(7, seq($._expression, choice('+', '-', '~'), $._expression)),
      prec.left(8, seq($._expression, choice('*', '/', '%'), $._expression)),
    ),

    unary_expression: $ => prec(9, seq(choice('-', 'not'), $._expression)),

    call_expression: $ => prec.left(10, seq($._expression, $._primary_expression)),

    field_expression: $ => prec.left(11, seq($._expression, '.', $.identifier)),

    field_section: $ => seq('.', $.identifier, repeat(seq('.', $.identifier))),

    _primary_expression: $ => choice(
      $.identifier,
      $.keyword,
      $.nominal_record_literal,
      $.label,
      $.field_section,
      $.boolean,
      $.number,
      $.string,
      $.single_string,
      $.backtick_command,
      $.regex_literal,
      $.list_literal,
      $.set_literal,
      $.map_literal,
      $.tuple_or_group,
      $.block,
    ),

    block: $ => seq('do', repeat($._statement), 'end'),

    tuple_or_group: $ => seq(
      '(',
      optional(seq($._expression, repeat(seq(',', $._expression)), optional(','))),
      ')',
    ),

    list_literal: $ => seq(
      '[',
      repeat(seq($._expression, optional(','))),
      ']',
    ),

    set_literal: $ => seq(
      '#{',
      optional(seq('..', $._expression, optional(','))),
      repeat(seq($._expression, optional(','))),
      '}',
    ),

    map_literal: $ => seq(
      '{',
      optional(seq('..', $._expression, optional(','))),
      repeat(seq($._expression, $._expression, optional(','))),
      '}',
    ),

    nominal_record_literal: $ => seq(
      $.label,
      '{',
      optional(seq('..', $._expression, optional(','))),
      repeat(seq($.record_field, optional(','))),
      '}',
    ),

    record_field: $ => seq($.identifier, optional(seq('=', $._expression))),

    pattern: $ => choice(
      '_',
      $.identifier,
      $.keyword,
      $.boolean,
      $.number,
      $.string,
      $.single_string,
      prec.left(2, seq($.pattern, 'as', $.identifier)),
      seq($.label, '{', repeat(seq($.identifier, optional(seq('=', $.pattern)), optional(','))), optional('..'), '}'),
      seq($.label, optional($.pattern)),
      seq('(', optional(seq($.pattern, repeat(seq(',', $.pattern)))), ')'),
      seq('[', optional(seq($.pattern, repeat(seq(',', $.pattern)), optional(seq('..', $.pattern)))), ']'),
    ),

    _type_expr: $ => choice(
      $.type_function,
      $.type_union,
      $.type_intersection,
      $.type_primary,
    ),

    type_function: $ => prec.right(1, seq(
      $._type_expr,
      '->',
      $._type_expr,
      optional(seq('can', $._effect_row)),
    )),

    _effect_row: $ => choice(
      $.label,
      $.identifier,
      '..',
      seq('..', $.identifier),
      seq(choice('raise', 'warn'), choice($.keyword, seq('(', $.keyword, repeat(seq(',', $.keyword)), optional(','), ')'))),
      seq('(', optional(seq($._effect_row, repeat(seq(',', $._effect_row)), optional(','))), ')'),
    ),

    type_union: $ => prec.left(2, seq($._type_expr, '|', $._type_expr)),

    type_intersection: $ => prec.left(3, seq($._type_expr, '&', $._type_expr)),

    type_primary: $ => choice(
      $.label,
      $.identifier,
      $.keyword,
      $.single_string,
      $.number,
      seq('[', $._type_expr, ']'),
      seq('(', optional(seq($._type_expr, repeat(seq(',', $._type_expr)))), ')'),
      seq('{', repeat(seq($.identifier, '::', $._type_expr, optional(','))), optional('..'), '}'),
    ),

    boolean: _ => choice('True', 'False'),

    keyword: _ => token(seq(':', /[a-zA-Z_][a-zA-Z0-9_.-]*(?:\/[a-zA-Z_][a-zA-Z0-9_-]*)?/)),

    number: _ => token(choice(
      /0[xX][0-9a-fA-F_]+/,
      /0[bB][01_]+/,
      /0[oO][0-7_]+/,
      /[0-9][0-9_]*\.[0-9][0-9_]*(?:[eE][+-]?[0-9_]+)?/,
      /[0-9][0-9_]*/,
    )),

    string: $ => seq(
      '"',
      repeat(choice(
        $.string_interpolation,
        /\\./,
        /[^"\\$]+/,
        /\$[^{"]/,
      )),
      '"',
    ),

    string_interpolation: $ => seq('${', $._expression, '}'),

    single_string: _ => token(seq("'", repeat(choice(/\\./, /[^'\\]/)), "'")),

    backtick_command: $ => seq(
      '`',
      repeat(choice(
        $.string_interpolation,
        /\\./,
        /[^`\\$]+/,
        /\$[^{`]/,
      )),
      '`',
    ),

    regex_literal: _ => token(seq(
      '/',
      repeat1(choice(/\\./, /[^/\\]/)),
      '/',
    )),

    label: _ => /[A-Z][A-Za-z0-9_-]*/,

    identifier: _ => /[a-z_][a-zA-Z0-9_-]*/,
  },
});
