// Tree-sitter grammar for KikkoScript (.kk)
// Build with `tree-sitter generate` inside this directory.

module.exports = grammar({
  name: 'kikkoscript',

  extras: $ => [
    /[ \t\r\n]/,
    $.comment,
  ],

  word: $ => $.identifier,

  conflicts: $ => [
    [$.record_literal, $.block],
    [$.type_union, $.type_intersection],
  ],

  rules: {
    source_file: $ => repeat($._statement),

    comment: $ => token(seq('#', /.*/)),

    _statement: $ => choice(
      $.type_declaration,
      $.trait_declaration,
      $.impl_declaration,
      $.effect_declaration,
      $.macro_declaration,
      $.use_statement,
      $.block_phaser,
      $.mut_declaration,
      $.assignment,
      $.mut_assignment,
      $._expression,
    ),

    block_phaser: $ => choice(
      seq('on-restart', '{', repeat($.match_arm), '}'),
      seq(choice('on-raise', 'on-warn'), optional($.identifier), '{', repeat($.match_arm), '}'),
      seq('on-effect', optional($.identifier), '{', repeat($.handle_arm), '}'),
    ),

    type_declaration: $ => seq(
      optional('opaque'),
      'type',
      $.label,
      repeat($.identifier),
      '=',
      $._type_body,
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
        seq(':', $._type_expr),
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
      repeat1(seq('.', choice($.identifier, $.label, $.use_list))),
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
      optional(seq(':', choice($.identifier, $.label))),
    ),

    mut_declaration: $ => seq('mut', $.pattern, '=', $._expression),

    assignment: $ => seq(
      $.pattern,
      optional(seq(':', $._type_expr)),
      '=',
      $._expression,
    ),

    mut_assignment: $ => seq($.identifier, ':=', $._expression),

    _expression: $ => choice(
      $.lambda,
      $.if_expression,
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

    if_expression: $ => prec.right(2, seq(
      'if',
      $._expression,
      'then',
      $._expression,
      'else',
      $._expression,
    )),

    match_expression: $ => seq(
      'match',
      $._expression,
      '{',
      repeat($.match_arm),
      '}',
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
      '{',
      repeat($.handle_arm),
      '}',
    ),

    handler_expression: $ => seq(
      'handler',
      optional($.identifier),
      '{',
      repeat($.handle_arm),
      '}',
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
      '{',
      repeat($.match_arm),
      '}',
    ),

    module_expression: $ => seq('mod', $.block),

    quote_expression: $ => seq('quote', choice($.block, $.tuple_or_group, $.list_literal)),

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
      $.label,
      $.field_section,
      $.boolean,
      $.number,
      $.string,
      $.single_string,
      $.raku_quote,
      $.list_literal,
      $.record_literal,
      $.tuple_or_group,
      $.block,
    ),

    block: $ => seq('{', repeat($._statement), '}'),

    tuple_or_group: $ => seq(
      '(',
      optional(seq($._expression, repeat(seq(',', $._expression)), optional(','))),
      ')',
    ),

    list_literal: $ => seq(
      '[',
      optional(seq($._expression, repeat(seq(',', $._expression)), optional(','))),
      ']',
    ),

    record_literal: $ => seq(
      '{',
      optional(seq('..', $._expression, optional(','))),
      $.record_field,
      repeat(seq(',', $.record_field)),
      optional(','),
      '}',
    ),

    record_field: $ => seq($.identifier, optional(seq(':', $._expression))),

    pattern: $ => choice(
      '_',
      $.identifier,
      $.boolean,
      $.number,
      $.string,
      $.single_string,
      prec.right(2, seq($.identifier, '@', $.pattern)),
      seq($.label, optional($.pattern)),
      seq('(', optional(seq($.pattern, repeat(seq(',', $.pattern)))), ')'),
      seq('[', optional(seq($.pattern, repeat(seq(',', $.pattern)), optional(seq('..', $.pattern)))), ']'),
      seq('{', optional(seq($.identifier, optional(seq(':', $.pattern)), repeat(seq(',', $.identifier, optional(seq(':', $.pattern)))), optional(seq(',', '..', optional($.pattern))))), '}'),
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
      optional(choice(
        seq('can', $._effect_row),
        seq('/', $._type_expr),
      )),
    )),

    _effect_row: $ => choice(
      $.label,
      $.identifier,
      '..',
      seq('..', $.identifier),
      seq(choice('raise', 'warn'), choice($.label, seq('(', $.label, repeat(seq(',', $.label)), optional(','), ')'))),
      seq('(', optional(seq($._effect_row, repeat(seq(',', $._effect_row)), optional(','))), ')'),
    ),

    type_union: $ => prec.left(2, seq($._type_expr, '|', $._type_expr)),

    type_intersection: $ => prec.left(3, seq($._type_expr, '&', $._type_expr)),

    type_primary: $ => choice(
      $.label,
      $.identifier,
      $.single_string,
      $.number,
      seq('[', $._type_expr, ']'),
      seq('(', optional(seq($._type_expr, repeat(seq(',', $._type_expr)))), ')'),
      seq('{', repeat(seq($.identifier, ':', $._type_expr, optional(','))), optional('..'), '}'),
    ),

    boolean: _ => choice('True', 'False'),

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
        /[^"\\#]+/,
        /#[^{"]/,
      )),
      '"',
    ),

    string_interpolation: $ => seq('#{', $._expression, '}'),

    single_string: _ => token(seq("'", repeat(choice(/\\./, /[^'\\]/)), "'")),

    raku_quote: _ => token(seq(
      choice('QQx', 'Qx', 'Qr', 'QQ', 'Q'),
      optional(seq(':', /[a-z]+/)),
      '{',
      repeat(choice(/\\./, /[^{}\\]+/)),
      '}',
    )),

    label: _ => /[A-Z][A-Za-z0-9_-]*/,

    identifier: _ => /[a-z_][a-zA-Z0-9_-]*/,
  },
});
