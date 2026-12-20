// Tree-sitter grammar for KikkoScript (.kk) and inert data (.ii)
// Build with `tree-sitter generate` inside this directory.

const sep = (rule) => optional(seq(rule, repeat(seq(',', rule)), optional(',')));

module.exports = grammar({
  name: 'kikkoscript',

  extras: $ => [
    /[ \t\r]/,
    $.comment,
  ],

  word: $ => $.identifier,

  conflicts: $ => [
    [$.impl_declaration, $.type_primary],
    [$.use_list],
    [$.nominal_record_literal],
    [$.tuple_or_group],
    [$.type_primary],
    [$.type_primary, $.type_union],
    [$._statement],
    [$._primary_expression, $.pattern],
    [$._primary_expression, $.nominal_record_literal, $.pattern],
    [$.type_signature, $.pattern],
    [$._discard_form, $.nominal_record_literal],
    [$.use_statement],
    [$.field_section],
    [$.tuple_or_group, $.pattern],
    [$.list_literal, $.pattern],
    [$._primary_expression, $.nominal_record_literal],
    [$.when_unless_expression, $._primary_expression],
    [$.match_expression, $.block],
    [$.when_pipe_expression, $.block],
    [$.some_pipe_expression, $.block],
    [$._statement, $.some_pipe_expression],
    [$.nominal_record_literal, $.pattern],
    [$.record_field, $.pattern],
    [$.handle_arm, $.pattern],
    [$.handle_arm, $._primary_expression, $.pattern],
    [$._expression, $.handle_arm],
    [$._effect_row],
    [$.pattern],
    [$._primary_expression, $.record_field],
    [$.lambda, $.handle_arm],
    [$.lambda, $.pattern],
  ],

  rules: {
    source_file: $ => seq(
      optional($.shebang),
      repeat(choice('\n', $._statement)),
    ),

    shebang: _ => token(seq('#!', /.*/)),

    comment: _ => token(seq(';', /.*/)),

    discard: $ => choice(
      seq('#_', repeat('\n'), $._discard_form),
      seq('#_', repeat('\n'), $.discard, repeat('\n'), $._discard_form),
    ),

    _discard_form: $ => choice(
      $.identifier,
      $.keyword,
      $.boolean,
      $.number,
      $.multiline_string,
      $.string,
      $.multiline_single_string,
      $.single_string,
      $.regex_literal,
      $.field_section,
      $.nominal_record_literal,
      $.label,
      $.list_literal,
      $.set_literal,
      $.namespaced_map_literal,
      $.tagged_literal,
      $.map_literal,
      $.tuple_or_group,
      $.block,
      seq(choice('-', '+', '..', '@'), $._discard_form),
    ),

    _statement: $ => seq(
      choice(
        $.discard,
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
      repeat('\n'),
    ),

    pub_declaration: $ => choice(
      seq('@pub', '{', repeat(choice('\n', seq($.use_item, optional(',')))), '}'),
      seq('@pub', $.use_statement),
    ),

    block_phaser: $ => choice(
      seq('on-restart', 'do', repeat(choice('\n', $.match_arm)), 'end'),
      seq(choice('on-raise', 'on-warn'), optional($.identifier), 'do', repeat(choice('\n', $.match_arm)), 'end'),
      seq('on-effect', optional($.identifier), 'do', repeat(choice('\n', $.handle_arm)), 'end'),
    ),

    type_declaration: $ => seq(
      optional('opaque'),
      'type',
      $.label,
      repeat($.identifier),
      '=',
      repeat('\n'),
      $._type_body,
    ),

    record_declaration: $ => seq(
      optional('opaque'),
      'record',
      $.label,
      repeat($.identifier),
      '=',
      '{',
      repeat(choice('\n', seq($.identifier, '::', $._type_expr, optional(',')))),
      '}',
      optional(seq('where', $._expression)),
    ),

    grammar_declaration: $ => seq(
      'grammar',
      optional($.label),
      'do',
      repeat(choice(
        '\n',
        $.discard,
        seq('..', choice($.label, $.identifier)),
        seq(
          optional(choice('proto', 'multi')),
          choice('token', 'rule', 'regex'),
          repeat($.grammar_adverb),
          choice($.identifier, $.label),
          optional($.grammar_sym),
          optional($.grammar_params),
          $.grammar_rule_body,
        ),
      )),
      'end',
    ),

    grammar_adverb: _ => token.immediate(seq(':', /[a-zA-Z]+/)),

    grammar_sym: _ => token.immediate(choice(
      seq(':sym<', /[^>]+/, '>'),
      seq(":sym('", /(?:\\['\\]|[^'\r\n])+/, "')"),
    )),

    grammar_params: _ => token.immediate(seq(
      '(',
      /[ \t]*\$[a-zA-Z_][a-zA-Z0-9_-]*(?:[ \t]*,[ \t]*\$[a-zA-Z_][a-zA-Z0-9_-]*)*[ \t]*/,
      ')',
    )),

    grammar_rule_body: $ => seq(
      '{',
      repeat(choice(
        '\n',
        $.comment,
        $.grammar_rule_body,
        /\\./,
        /'(?:\\.|[^'\\])*'/,
        /"(?:\\.|[^"\\])*"/,
        /<-?\[[^\]]*\]>/,
        $.grammar_operator,
        /[^{}\\"';<&|~:%>\n]+/,
        /[<:>%]/,
      )),
      '}',
    ),

    grammar_operator: _ => choice('&&', '&', '||', '|', '~', ':::', '::', '%%', '%', '<<', '>>'),

    _type_body: $ => choice(
      seq($._type_expr, 'where', $._expression),
      $._type_expr,
    ),

    trait_declaration: $ => seq(
      'trait',
      $.label,
      repeat1($.identifier),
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
      optional(seq('=', $._effect_row)),
    ),

    macro_declaration: $ => seq(
      'macro',
      $.identifier,
      '=',
      repeat('\n'),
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
      repeat('\n'),
      optional(choice(
        '..',
        seq($.use_item, repeat(seq(optional(','), repeat('\n'), $.use_item)), optional(',')),
      )),
      repeat('\n'),
      '}',
    ),

    use_item: $ => seq(
      choice($.identifier, $.label),
      optional(seq('as', choice($.identifier, $.label))),
    ),

    type_signature: $ => seq($.identifier, '::', $._type_expr),

    mut_declaration: $ => seq('mut', $.pattern, '=', repeat('\n'), $._expression),

    assignment: $ => prec.right(0, seq(
      $.pattern,
      optional(seq('::', $._type_expr)),
      '=',
      repeat('\n'),
      $._expression,
    )),

    mut_assignment: $ => prec.right(0, seq($.identifier, ':=', repeat('\n'), $._expression)),

    _expression: $ => choice(
      $.lambda,
      $.thunk,
      $.if_expression,
      $.if_let_expression,
      $.when_match_expression,
      $.when_pipe_expression,
      $.some_pipe_expression,
      $.comment_expression,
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

    lambda: $ => prec.dynamic(2, prec.right(1, seq(repeat1($.pattern), '->', repeat('\n'), $._expression))),

    thunk: $ => prec.right(1, seq('->', repeat('\n'), $._expression)),

    if_expression: $ => prec.right(2, seq(
      'if',
      $._expression,
      repeat('\n'),
      'then',
      repeat('\n'),
      $._expression,
      repeat('\n'),
      'else',
      repeat('\n'),
      $._expression,
    )),

    when_unless_expression: $ => seq(
      choice('when', 'unless'),
      $._expression,
      $.block,
    ),

    if_let_expression: $ => prec.right(2, seq(
      'if-let',
      $.pattern,
      '=',
      repeat('\n'),
      $._expression,
      repeat('\n'),
      choice(
        seq('then', repeat('\n'), $._expression),
        $.block,
      ),
      optional(seq(repeat('\n'), 'else', repeat('\n'), $._expression)),
    )),

    when_match_expression: $ => prec.right(2, seq(
      'when-match',
      $.pattern,
      optional(seq('if', $._expression)),
      '=',
      repeat('\n'),
      $._expression,
      repeat('\n'),
      choice(
        seq('then', repeat('\n'), $._expression),
        $.block,
      ),
      optional(seq(repeat('\n'), 'else', repeat('\n'), $._expression)),
    )),

    when_pipe_expression: $ => seq(
      'when-pipe',
      $._expression,
      'do',
      repeat(choice('\n', $.when_pipe_clause)),
      'end',
    ),

    when_pipe_clause: $ => seq(
      '|',
      $._expression,
      '->',
      repeat('\n'),
      $._expression,
    ),

    some_pipe_expression: $ => seq(
      'some-pipe',
      $._expression,
      'do',
      repeat(choice('\n', seq(optional('|'), $._expression))),
      'end',
    ),

    comment_expression: $ => prec.right(2, seq(
      'comment',
      choice($.block, $._expression),
    )),

    match_expression: $ => seq(
      'match',
      optional($._expression),
      'do',
      repeat(choice('\n', $.match_arm)),
      'end',
    ),

    match_arm: $ => seq(
      '|',
      $.pattern,
      optional(seq('if', $._expression)),
      '->',
      repeat('\n'),
      $._expression,
    ),

    handle_expression: $ => seq(
      'handle',
      $._expression,
      'with',
      optional($.identifier),
      'do',
      repeat(choice('\n', $.handle_arm)),
      'end',
    ),

    handler_expression: $ => seq(
      'handler',
      optional($.identifier),
      'do',
      repeat(choice('\n', $.handle_arm)),
      'end',
    ),

    handle_arm: $ => seq(
      '|',
      optional(choice('raise', 'warn')),
      choice($.label, $.field_expression, $.pattern),
      optional($.pattern),
      optional(seq('if', $._expression)),
      '->',
      repeat('\n'),
      $._expression,
    ),

    restart_expression: $ => seq(
      'restart',
      $._expression,
      'with',
      'do',
      repeat(choice('\n', $.match_arm)),
      'end',
    ),

    module_expression: $ => seq('mod', $.block),

    quote_expression: $ => seq(
      'quote',
      choice(
        $.block,
        $.map_literal,
        $.namespaced_map_literal,
        $.set_literal,
        $.tuple_or_group,
        $.list_literal,
      ),
    ),

    raise_expression: $ => prec.right(3, seq('raise', $._expression)),

    warn_expression: $ => prec.right(3, seq('warn', $._expression)),

    defer_expression: $ => prec.right(3, seq('defer', $._expression)),

    pipeline_expression: $ => prec.left(6, seq(
      $._expression,
      choice(
        '|>',
        '|?>',
        token(seq(repeat1(/[ \t]*\r?\n[ \t]*/), choice('|>', '|?>'))),
      ),
      repeat('\n'),
      $._expression,
    )),

    binary_expression: $ => choice(
      prec.left(4, seq($._expression, 'or', repeat('\n'), $._expression)),
      prec.left(5, seq($._expression, 'and', repeat('\n'), $._expression)),
      prec.left(7, seq($._expression, choice('==', '!=', '<', '<=', '>', '>=', '~~'), repeat('\n'), $._expression)),
      prec.left(8, seq($._expression, choice('+', '-', '~', '++'), repeat('\n'), $._expression)),
      prec.left(9, seq($._expression, choice('*', '/', '%'), repeat('\n'), $._expression)),
      prec.right(10, seq($._expression, '**', repeat('\n'), $._expression)),
    ),

    unary_expression: $ => prec(12, seq(
      choice('-', '+'),
      choice($.unary_expression, $.field_expression, $._primary_expression),
    )),

    call_expression: $ => prec.left(11, seq(
      $._expression,
      $._primary_expression,
    )),

    field_expression: $ => prec.left(12, seq($._expression, '.', $.identifier)),

    field_section: $ => seq('.', $.identifier, repeat(seq('.', $.identifier))),

    _primary_expression: $ => choice(
      $.identifier,
      $.keyword,
      $.nominal_record_literal,
      $.label,
      $.field_section,
      $.boolean,
      $.number,
      $.multiline_string,
      $.string,
      $.multiline_single_string,
      $.single_string,
      $.regex_literal,
      $.list_literal,
      $.set_literal,
      $.namespaced_map_literal,
      $.tagged_literal,
      $.map_literal,
      $.tuple_or_group,
      $.block,
    ),

    block: $ => seq('do', repeat(choice('\n', $._statement)), 'end'),

    tuple_or_group: $ => seq(
      '(',
      repeat('\n'),
      optional(seq(
        repeat(choice('\n', $.discard)),
        $._expression,
        repeat(seq(optional(','), repeat(choice('\n', $.discard)), $._expression)),
        repeat(choice('\n', $.discard)),
        optional(','),
      )),
      repeat('\n'),
      ')',
    ),

    list_literal: $ => seq(
      '[',
      repeat(choice(
        '\n',
        seq($.discard, optional(',')),
        seq(optional('..'), $._expression, optional(',')),
      )),
      ']',
    ),

    set_literal: $ => seq(
      '#{',
      repeat(choice(
        '\n',
        seq($.discard, optional(',')),
        seq(optional('..'), $._expression, optional(',')),
      )),
      '}',
    ),

    namespaced_map_literal: $ => seq(
      $.map_namespace_open,
      repeat(choice(
        '\n',
        seq($.discard, optional(',')),
        seq('..', $._expression, optional(',')),
        seq($._expression, $._expression, optional(',')),
      )),
      '}',
    ),

    map_namespace_open: _ => token(seq(
      '#:',
      /[a-zA-Z_][a-zA-Z0-9_-]*(?:\.[a-zA-Z_][a-zA-Z0-9_-]*)*/,
      '{',
    )),

    // Inert `.ii` extensible tagged literals (`#inst "..."`, `#uuid "..."`, `#cents -100`, `#ns/tag val`).
    tagged_literal: $ => prec.right(12, seq($.tag_name, optional(choice('-', '+')), $._primary_expression)),

    tag_name: _ => token(seq(
      '#',
      /[a-zA-Z][a-zA-Z0-9_-]*(?:\.[a-zA-Z_][a-zA-Z0-9_-]*)*(?:\/[a-zA-Z_][a-zA-Z0-9_-]*)?/,
    )),

    map_literal: $ => seq(
      '{',
      repeat(choice(
        '\n',
        seq($.discard, optional(',')),
        seq('..', $._expression, optional(',')),
        seq($._expression, $._expression, optional(',')),
      )),
      '}',
    ),

    nominal_record_literal: $ => seq(
      $.label,
      '{',
      repeat('\n'),
      optional(seq('..', $._expression, optional(','))),
      repeat(choice('\n', seq($.discard, optional(',')), seq($.record_field, optional(',')))),
      '}',
    ),

    record_field: $ => seq($.identifier, optional(seq('=', $._expression))),

    pattern: $ => choice(
      '_',
      $.identifier,
      $.keyword,
      $.boolean,
      seq(choice('-', '+'), $.number),
      $.number,
      $.string,
      $.single_string,
      prec.left(2, seq($.pattern, 'as', $.identifier)),
      seq($.label, '{', repeat(choice('\n', seq($.identifier, optional(seq('=', $.pattern)), optional(',')))), optional('..'), repeat('\n'), '}'),
      seq($.label, optional($.pattern)),
      seq('(', repeat('\n'), sep($.pattern), repeat('\n'), ')'),
      seq('[', repeat('\n'), optional(seq($.pattern, repeat(seq(',', repeat('\n'), $.pattern)), optional(seq(',', repeat('\n'), '..', $.pattern)), optional(','))), repeat('\n'), ']'),
    ),

    _type_expr: $ => choice(
      $.type_constraint,
      $.type_function,
      $.type_union,
      $.type_intersection,
      $.type_negation,
      $.type_application,
      $.type_primary,
    ),

    type_constraint: $ => prec.right(0, seq($._type_expr, '=>', $._type_expr)),

    type_negation: $ => prec.right(4, seq('not', choice($.type_negation, $.type_application, $.type_primary))),

    type_application: $ => prec.left(5, seq(choice($.type_application, $.type_primary), $.type_primary)),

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
      $.boolean,
      $.string,
      $.single_string,
      $.number,
      seq('[', $._type_expr, ']'),
      seq('(', optional(seq($._type_expr, repeat(seq(',', $._type_expr)))), ')'),
      seq(
        '{',
        repeat(choice('\n', prec(2, seq($.identifier, '::', $._type_expr, optional(','))))),
        optional(choice('..', prec.dynamic(1, seq('|', $.identifier)))),
        repeat('\n'),
        '}',
      ),
    ),

    boolean: _ => choice('true', 'false'),

    keyword: _ => token(seq(':', /[a-zA-Z_][a-zA-Z0-9_.-]*(?:\/[a-zA-Z_][a-zA-Z0-9_-]*)?/)),

    number: _ => token(choice(
      /0[xX][0-9a-fA-F_]+/,
      /0[bB][01_]+/,
      /0[oO][0-7_]+/,
      /[0-9][0-9_]*\.[0-9][0-9_]*(?:[eE][+-]?[0-9][0-9_]*)?/,
      /[0-9][0-9_]*[eE][+-]?[0-9][0-9_]*/,
      /[0-9][0-9_]*/,
    )),

    multiline_string: $ => choice(
      seq(
        '""""',
        repeat(choice(
          $.string_interpolation,
          /\\./,
          /[^"\\$]+/,
          /"[^"]/,
          /""[^"]/,
          /"""[^"]/,
          /\$[^{"]/,
        )),
        '""""',
      ),
      seq(
        '"""',
        repeat(choice(
          $.string_interpolation,
          /\\./,
          /[^"\\$]+/,
          /"[^"]/,
          /""[^"]/,
          /\$[^{"]/,
        )),
        '"""',
      ),
    ),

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

    string_interpolation: $ => choice(
      seq('${===', $._expression, '===}'),
      seq('${==', $._expression, '==}'),
      seq('${=', $._expression, '=}'),
      seq('${', $._expression, '}'),
    ),

    multiline_single_string: _ => token(choice(
      seq(
        "''''",
        repeat(choice(/[^']+/, /'[^']/, /''[^']/, /'''[^']/)),
        "''''",
      ),
      seq(
        "'''",
        repeat(choice(/[^']+/, /'[^']/, /''[^']/)),
        "'''",
      ),
    )),

    single_string: _ => token(seq("'", repeat(choice(/\\./, /[^'\\]/)), "'")),

    regex_literal: _ => token(seq(
      '/',
      repeat1(choice(
        /\\./,
        /'(?:\\.|[^'\\])*'/,
        /"(?:\\.|[^"\\])*"/,
        /<-?\[[^\]]*\]>/,
        /;[^/\n]*/,
        /[^/\\"';<\n]/,
        /</,
      )),
      '/',
    )),

    label: _ => /[A-Z][A-Za-z0-9_-]*/,

    identifier: _ => /[a-z_][a-zA-Z0-9_-]*/,
  },
});
