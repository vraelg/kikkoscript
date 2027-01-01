// Tree-sitter grammar for KikkoScript (.kk) and inert data (.ii)
// Build with `tree-sitter generate` inside this directory.

const sep = (rule) => optional(seq(rule, repeat(seq(',', rule)), optional(',')));

const contOp = (op) => choice(
  op,
  token(seq(repeat1(/[ \t]*\r?\n[ \t]*/), op)),
);

const contSpacedOp = (op) => choice(
  op,
  token(seq(repeat1(/[ \t]*\r?\n[ \t]*/), op, /[ \t]+/)),
);

module.exports = grammar({
  name: 'kikkoscript',

  extras: $ => [
    /[ \t\r]/,
    $.comment,
  ],

  word: $ => $.identifier,

  conflicts: $ => [
    [$.use_list],
    [$.nominal_record_literal],
    [$.tuple_or_group],
    [$._statement],
    [$._primary_expression, $.pattern],
    [$._primary_expression, $.nominal_record_literal, $.pattern],
    [$.multi_declaration, $.type_signature, $._primary_expression, $.pattern],
    [$._discard_form, $.nominal_record_literal],
    [$.use_statement],
    [$.field_section],
    [$.tuple_or_group, $.pattern],
    [$.list_literal, $.pattern],
    [$._primary_expression, $.nominal_record_literal],
    [$.match_expression, $.block],
    [$._if_body, $.block],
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
    [$.lambda, $.handle_arm],
    [$.lambda, $.pattern],
    [$.function_clause, $._primary_expression, $.pattern],
    [$.record_field, $.block],
    [$.assignment, $.block],
    [$.assignment, $._if_body],
    [$._ident, $.actions_declaration],
    [$._ident, $.grammar_declaration],
    [$._ident, $.cond_expression],
    [$._ident, $.multi_declaration],
    [$.recited_multi_clause, $.pattern],
    [$.recited_multi_clause, $._primary_expression, $.pattern],
    [$.type_has_fields, $.type_primary],
  ],

  rules: {
    source_file: $ => seq(
      optional($.shebang),
      repeat(choice('\n', ';', $._statement)),
    ),

    shebang: _ => token(seq('#!', /.*/)),

    comment: _ => token(seq(';;', /.*/)),

    _ident: $ => choice($.identifier, 'actions', 'grammar', 'has', 'flags', 'cond', 'multi'),

    discard: $ => choice(
      seq('#_', repeat('\n'), $._discard_form),
      seq('#_', repeat('\n'), $.discard, repeat('\n'), $._discard_form),
    ),

    _discard_form: $ => choice(
      $._ident,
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
      $.placeholder_lambda,
      $.placeholder,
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
        $.actions_declaration,
        $.trait_declaration,
        $.impl_declaration,
        $.effect_declaration,
        $.macro_declaration,
        $.use_statement,
        $.block_phaser,
        $.multi_declaration,
        $.recited_multi_clause,
        $.type_signature,
        $.mut_declaration,
        $.function_clause,
        $.assignment,
        $._expression,
      ),
      repeat('\n'),
    ),

    pub_declaration: $ => choice(
      seq('@pub', '{', repeat(choice('\n', seq($.use_item, optional(',')))), '}'),
      seq('@pub', $.use_statement),
    ),

    block_phaser: $ => choice(
      seq('on-restart', 'do', repeat(choice('\n', ';', $.condition_arm)), 'end'),
      seq(choice('on-raise', 'on-warn'), optional($._ident), 'do', repeat(choice('\n', ';', $.condition_arm)), 'end'),
      seq('on-effect', optional($._ident), 'do', repeat(choice('\n', ';', $.handle_arm)), 'end'),
    ),

    type_params: $ => seq(
      '[',
      repeat('\n'),
      $._ident,
      repeat(seq(',', repeat('\n'), $._ident)),
      optional(','),
      repeat('\n'),
      ']',
    ),

    type_declaration: $ => choice(
      seq(
        'opaque',
        'type',
        $.label,
        optional($.type_params),
        '=',
        repeat('\n'),
        choice($.adt_block, $.adt_variants),
      ),
      seq(
        'type',
        $.label,
        optional($.type_params),
        '=',
        repeat('\n'),
        $._type_body,
      ),
    ),

    _type_body: $ => choice(
      $.adt_block,
      $.leading_bar_type_body,
      seq($._type_expr, 'where', $._expression),
      $._type_expr,
    ),

    leading_bar_type_body: $ => prec.right(seq(
      '|',
      $.type_bar_branch,
      repeat(seq(contOp('|'), $.type_bar_branch)),
      optional(seq('where', $._expression)),
    )),

    type_bar_branch: $ => choice(
      prec.right(5, seq($.label, choice($.type_negation, $.type_application, $.type_primary))),
      prec(4, $._type_non_union_expr),
    ),

    adt_block: $ => seq(
      'do',
      repeat(choice('\n', $.adt_variant)),
      'end',
    ),

    adt_variants: $ => prec.right(seq(
      $.adt_variant,
      repeat($.adt_variant_cont),
    )),

    adt_variant: $ => prec.right(seq(
      '|',
      $.label,
      optional(choice($.type_negation, $.type_application, $.type_primary)),
    )),

    adt_variant_cont: $ => prec.right(seq(
      contOp('|'),
      $.label,
      optional(choice($.type_negation, $.type_application, $.type_primary)),
    )),

    record_declaration: $ => seq(
      optional('opaque'),
      'record',
      $.label,
      optional($.type_params),
      '=',
      '{',
      repeat(choice('\n', seq($._field_name, '::', $._type_expr, optional(seq('=', $._expression)), optional(',')))),
      '}',
      optional(seq('where', $._expression)),
    ),

    grammar_declaration: $ => seq(
      'grammar',
      optional(choice($.label, $._ident)),
      'do',
      repeat(choice(
        '\n',
        ';',
        $.discard,
        seq('flags', $.set_literal),
        seq('..', $._expression),
        seq(
          optional(choice('proto', 'multi')),
          choice('token', 'rule', 'regex'),
          choice($._ident, $.label, 'do', 'end'),
          optional($.grammar_sym),
          optional($.grammar_params),
          $.grammar_rule_body,
        ),
      )),
      'end',
    ),

    actions_declaration: $ => seq(
      'actions',
      choice($.label, $._ident),
      'for',
      seq(choice($.label, $._ident), repeat(seq('.', choice($.label, $._ident)))),
      'do',
      repeat(choice('\n', ';', $.discard, $.action_rule)),
      'end',
    ),

    action_rule: $ => seq(
      choice($._ident, $.label, 'do', 'end'),
      optional($.grammar_sym),
      '=',
      repeat('\n'),
      $._expression,
    ),

    grammar_sym: _ => token.immediate(choice(
      seq(':sym<', /[^>\r\n]+/, '>'),
      seq(":sym('", /(?:\\['\\]|[^'\r\n])+/, "')"),
    )),

    grammar_params: _ => token.immediate(seq(
      '(',
      /[ \t]*\$[a-zA-Z_][a-zA-Z0-9_-]*(?:[ \t]*,[ \t]*\$[a-zA-Z_][a-zA-Z0-9_-]*)*[ \t]*,?[ \t]*/,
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
        /<-?\[(?:\\.|[^\]\\])*\]>/,
        $.grammar_operator,
        /[^{}\\"';<&|~:%>\n]+/,
        /[<:>%]/,
      )),
      '}',
    ),

    grammar_operator: _ => choice('&&', '&', '||', '|', '~', ':::', '::', '%%', '%', '<<', '>>'),

    trait_declaration: $ => seq(
      'trait',
      $.label,
      $.type_params,
      optional(seq('can', $._ident)),
      optional('='),
      $.block,
    ),

    _impl_constraint_atom: $ => seq(
      $.type_application,
      optional(seq('can', $._effect_row)),
    ),

    _impl_constraints: $ => choice(
      $._impl_constraint_atom,
      seq(
        '(',
        repeat('\n'),
        $._impl_constraint_atom,
        repeat(seq(',', repeat('\n'), $._impl_constraint_atom)),
        optional(','),
        repeat('\n'),
        ')',
      ),
    ),

    impl_multi_target: $ => seq(
      '[',
      repeat('\n'),
      $._type_expr,
      ',',
      repeat('\n'),
      $._type_expr,
      repeat(seq(',', repeat('\n'), $._type_expr)),
      optional(','),
      repeat('\n'),
      ']',
    ),

    impl_declaration: $ => seq(
      'impl',
      optional(seq($._impl_constraints, '=>')),
      $.label,
      'for',
      choice(
        seq($.impl_multi_target, optional(seq('can', $._effect_row))),
        $._type_expr,
      ),
      optional(seq('where', $._type_expr)),
      optional('='),
      $.impl_block,
    ),

    impl_block: $ => seq(
      'do',
      repeat(choice('\n', ';', seq($._statement, optional(',')))),
      'end',
    ),

    effect_declaration: $ => seq(
      'effect',
      $.label,
      optional(seq('=', $._effect_row)),
    ),

    macro_declaration: $ => seq(
      'macro',
      $._ident,
      '=',
      repeat('\n'),
      $._expression,
    ),

    use_statement: $ => seq(
      'use',
      $._ident,
      repeat(seq('.', choice($._ident, $.label, $.use_list))),
      optional(seq('as', $._ident)),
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
      choice($._ident, $.label),
      optional(seq('as', choice($._ident, $.label))),
    ),

    multi_declaration: $ => prec.dynamic(3, prec.right(seq(
      $._ident,
      '::',
      'multi',
      repeat1($.multi_arm),
    ))),

    multi_arm: $ => prec.right(seq(
      contOp('|'),
      repeat1($.pattern),
      repeat(seq(contOp('|'), repeat1($.pattern))),
      '->',
      repeat('\n'),
      $._expression,
    )),

    recited_multi_clause: $ => prec.dynamic(3, prec.right(seq(
      $._ident,
      '|',
      repeat1($.pattern),
      repeat(seq(contOp('|'), repeat1($.pattern))),
      '->',
      repeat('\n'),
      $._expression,
    ))),

    type_signature: $ => seq($._ident, '::', $._type_expr),

    mut_declaration: $ => seq('mut', $.pattern, '=', repeat('\n'), $._expression),

    function_clause: $ => prec.right(0, seq(
      $._ident,
      repeat1($.pattern),
      optional(seq('if', $._expression)),
      '=',
      repeat('\n'),
      $._expression,
    )),

    assignment: $ => prec.right(0, seq(
      choice($.pattern, 'do', 'end'),
      '=',
      repeat('\n'),
      $._expression,
    )),

    mut_assignment: $ => prec.right(0, seq($.pattern, ':=', repeat('\n'), $._expression)),

    _expression: $ => choice(
      $.discard_expression,
      $.mut_assignment,
      $.lambda,
      $.thunk,
      $.if_expression,
      $.cond_expression,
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
      $.grammar_declaration,
      $.quote_expression,
      $.raise_expression,
      $.warn_expression,
      $.defer_expression,
      $.type_ascription,
      $.pipeline_expression,
      $.binary_expression,
      $.unary_expression,
      $.call_expression,
      $.field_expression,
      $._primary_expression,
    ),

    discard_expression: $ => prec.right(-1, seq($.discard, repeat('\n'), $._expression)),

    type_ascription: $ => prec.left(3, seq($._expression, '::', $._type_expr)),

    lambda: $ => prec.dynamic(2, prec.right(1, seq(
      repeat1($.pattern),
      '->',
      repeat('\n'),
      $._expression,
    ))),

    thunk: $ => prec.right(1, seq('->', repeat('\n'), $._expression)),

    if_expression: $ => prec(1, seq(
      'if',
      $._expression,
      $._if_body,
    )),

    when_unless_expression: $ => prec(2, seq(
      choice('when', 'unless'),
      $._expression,
      $.block,
    )),

    if_let_expression: $ => prec(1, seq(
      'if-let',
      $.pattern,
      '=',
      repeat('\n'),
      $._expression,
      $._if_body,
    )),

    when_match_expression: $ => prec(1, seq(
      'when-match',
      $.pattern,
      optional(seq('if', $._expression)),
      '=',
      repeat('\n'),
      $._expression,
      $._if_body,
    )),

    _if_body: $ => seq(
      'do',
      repeat(choice('\n', ';', $._statement)),
      choice(
        'end',
        $._if_else,
      ),
    ),

    _if_else: $ => seq(
      'else',
      choice(
        $.else_if_clause,
        $.else_if_let_clause,
        $.else_when_match_clause,
        seq($.else_clause, 'end'),
      ),
    ),

    else_if_clause: $ => prec(2, seq(
      'if',
      $._expression,
      $._if_body,
    )),

    else_if_let_clause: $ => prec(2, seq(
      'if-let',
      $.pattern,
      '=',
      repeat('\n'),
      $._expression,
      $._if_body,
    )),

    else_when_match_clause: $ => prec(2, seq(
      'when-match',
      $.pattern,
      optional(seq('if', $._expression)),
      '=',
      repeat('\n'),
      $._expression,
      $._if_body,
    )),

    else_clause: $ => prec(1, repeat1(choice('\n', ';', $._statement))),

    cond_expression: $ => seq(
      'cond',
      'do',
      repeat(choice('\n', ';', $.cond_arm)),
      'end',
    ),

    cond_arm: $ => seq(
      '|',
      choice('else', $._expression),
      '->',
      repeat('\n'),
      $._expression,
    ),

    when_pipe_expression: $ => prec(1, seq(
      'when-pipe',
      $._expression,
      'do',
      repeat(choice('\n', ';', $.when_pipe_clause)),
      'end',
    )),

    when_pipe_clause: $ => seq(
      '|',
      $._expression,
      '->',
      repeat('\n'),
      $._expression,
    ),

    some_pipe_expression: $ => prec(1, seq(
      'some-pipe',
      $._expression,
      'do',
      repeat(choice('\n', ';', seq(optional('|'), $._expression))),
      'end',
    )),

    comment_expression: $ => prec.right(2, seq(
      'comment',
      choice($.block, $._expression),
    )),

    match_expression: $ => prec(1, seq(
      'match',
      $._expression,
      'do',
      repeat(choice('\n', ';', $.match_arm)),
      'end',
    )),

    match_arm: $ => seq(
      '|',
      $.pattern,
      repeat(seq(repeat1('\n'), '|', $.pattern)),
      optional(seq('if', $._expression)),
      '->',
      repeat('\n'),
      $._expression,
    ),

    condition_arm: $ => seq(
      '|',
      $.pattern,
      optional($.pattern),
      optional(seq('if', $._expression)),
      '->',
      repeat('\n'),
      $._expression,
    ),

    handle_expression: $ => seq(
      'handle',
      $._expression,
      'with',
      optional($._ident),
      'do',
      repeat(choice('\n', ';', $.handle_arm)),
      'end',
    ),

    handler_expression: $ => seq(
      'handler',
      optional($._ident),
      'do',
      repeat(choice('\n', ';', $.handle_arm)),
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
      repeat(choice('\n', ';', $.condition_arm)),
      'end',
    ),

    module_expression: $ => seq('module', $.block),

    quote_expression: $ => seq(
      'quote',
      choice(
        $.block,
        $.map_literal,
        $.set_literal,
        $.placeholder_lambda,
        $.tuple_or_group,
        $.list_literal,
      ),
    ),

    unquote_expression: $ => prec(12, seq(
      choice('..$', '$$', '$'),
      choice($._ident, $.label, $.tuple_or_group),
    )),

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
      prec.left(7, seq($._expression, choice(
        contOp('=='),
        contOp('!='),
        contOp('<='),
        contOp('>='),
        contOp('<'),
        contOp('>'),
        contOp('~~'),
      ), repeat('\n'), $._expression)),
      prec.left(8, seq($._expression, choice(
        contSpacedOp('+'),
        contSpacedOp('-'),
        contOp('~'),
        contOp('++'),
      ), repeat('\n'), $._expression)),
      prec.left(9, seq($._expression, choice(
        contOp('*'),
        contOp('/'),
        'mod',
        'rem',
      ), repeat('\n'), $._expression)),
      prec.right(10, seq($._expression, contOp('**'), repeat('\n'), $._expression)),
    ),

    unary_expression: $ => prec(12, seq(
      choice('-', '+'),
      choice($.unary_expression, $.field_expression, $._primary_expression),
    )),

    call_expression: $ => choice(
      prec.left(11, seq($._expression, choice(
        $._ident,
        $.keyword,
        $.unquote_expression,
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
        $.placeholder_lambda,
        $.placeholder,
        $.tagged_literal,
        $.map_literal,
        $.tuple_or_group,
      ))),
      prec.left(1, seq($._expression, $.block)),
    ),

    _field_name: $ => choice($._ident, $.label, 'do', 'end', 'else'),

    tuple_index_access: _ => token(seq('.', /[0-9]+/)),

    field_expression: $ => prec.left(12, choice(
      seq($._expression, '.', $._field_name),
      seq($._expression, $.tuple_index_access),
    )),

    field_section: $ => choice(
      seq('.', $._field_name, repeat(choice(seq('.', $._field_name), $.tuple_index_access))),
      seq($.tuple_index_access, repeat(choice(seq('.', $._field_name), $.tuple_index_access))),
    ),

    _primary_expression: $ => choice(
      $._ident,
      $.keyword,
      $.unquote_expression,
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
      $.placeholder_lambda,
      $.placeholder,
      $.tagged_literal,
      $.map_literal,
      $.tuple_or_group,
      $.block,
    ),

    block: $ => seq('do', repeat(choice('\n', ';', $._statement)), 'end'),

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

    placeholder_lambda: $ => seq(
      '#(',
      repeat('\n'),
      $._expression,
      repeat('\n'),
      ')',
    ),

    placeholder: _ => token(/%(?:1[0-6]|[1-9])?/),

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
      choice(
        seq(
          '..',
          $._expression,
          optional(','),
          repeat(choice('\n', seq($.discard, optional(',')), seq($.record_field, optional(',')))),
        ),
        seq(
          repeat(choice('\n', seq($.discard, optional(',')), seq($.record_field, optional(',')))),
          optional(seq('..', optional(','), repeat('\n'))),
        ),
      ),
      '}',
    ),

    record_field: $ => seq(choice($._ident, 'do', 'end', 'else'), optional(seq('=', $._expression))),

    pattern: $ => choice(
      '_',
      $._ident,
      $.keyword,
      $.boolean,
      seq(choice('-', '+'), $.number),
      $.number,
      $.string,
      $.single_string,
      prec.left(3, seq($.pattern, 'as', $._ident)),
      prec.left(2, seq($.pattern, '::', $._type_expr)),
      $.pattern_or,
      seq($.label, '{', repeat(choice('\n', seq(choice($._ident, 'do', 'end', 'else'), optional(seq('=', $.pattern)), optional(',')))), optional('..'), repeat('\n'), '}'),
      seq($.label, optional($.pattern)),
      seq('(', repeat('\n'), sep($.pattern), repeat('\n'), ')'),
      seq(
        '[',
        repeat('\n'),
        optional(choice(
          seq('..', optional($.pattern), optional(',')),
          seq(
            $.pattern,
            repeat(seq(',', repeat('\n'), $.pattern)),
            optional(seq(',', repeat('\n'), '..', optional($.pattern))),
            optional(','),
          ),
        )),
        repeat('\n'),
        ']',
      ),
    ),

    pattern_or: $ => prec.left(1, seq($.pattern, '|', $.pattern)),

    _type_non_union_expr: $ => choice(
      $.type_constraint,
      $.type_effect,
      $.type_function,
      $.type_intersection,
      $.type_has_fields,
      $.type_negation,
      $.type_application,
      $.type_primary,
    ),

    _type_expr: $ => choice(
      $.type_union,
      $._type_non_union_expr,
    ),

    type_constraint: $ => prec.right(0, seq(
      $._type_expr,
      '=>',
      $._type_expr,
    )),

    type_effect: $ => prec.left(1, seq(
      $._type_expr,
      'can',
      $._effect_row,
    )),

    type_has_fields: $ => seq($._ident, 'has', $.type_record),

    type_negation: $ => prec.right(4, seq('not', choice($.type_negation, $.type_application, $.type_primary))),

    type_application: $ => prec(5, seq(
      $.label,
      '[',
      repeat('\n'),
      $._type_expr,
      repeat(seq(',', repeat('\n'), $._type_expr)),
      optional(','),
      repeat('\n'),
      ']',
    )),

    type_function: $ => prec.right(2, seq(
      $._type_expr,
      '->',
      $._type_expr,
    )),

    _effect_row: $ => choice(
      $.label,
      $._ident,
      seq('..', $._ident),
      seq(choice('raise', 'warn'), choice($.keyword, seq('(', repeat('\n'), $.keyword, repeat(seq(',', repeat('\n'), $.keyword)), optional(','), repeat('\n'), ')'))),
      seq(
        '(',
        repeat('\n'),
        optional(seq(
          $._effect_row,
          repeat(seq(',', repeat('\n'), $._effect_row)),
          optional(choice(',', seq(repeat('\n'), '|', repeat('\n'), $._ident))),
        )),
        repeat('\n'),
        ')',
      ),
    ),

    type_union: $ => prec.left(3, seq($._type_expr, contOp('|'), $._type_expr)),

    type_intersection: $ => prec.left(4, seq($._type_expr, '&', $._type_expr)),

    type_record: $ => seq(
      '{',
      repeat(choice('\n', prec(2, seq($._field_name, '::', $._type_expr, optional(','))))),
      optional(seq('..', repeat('\n'))),
      '}',
    ),

    type_primary: $ => choice(
      $.label,
      $._ident,
      $.keyword,
      $.boolean,
      $.string,
      $.single_string,
      seq(choice('-', '+'), $.number),
      $.number,
      seq(
        '(',
        repeat('\n'),
        optional(seq(
          optional('|'),
          $._type_expr,
          repeat(seq(',', repeat('\n'), $._type_expr)),
          optional(','),
          repeat('\n'),
        )),
        ')',
      ),
      $.type_record,
    ),

    boolean: _ => choice('true', 'false'),

    keyword: _ => token(seq(':', /[a-zA-Z_][a-zA-Z0-9_-]*(?:\.[a-zA-Z_][a-zA-Z0-9_-]*)*(?:\/[a-zA-Z_][a-zA-Z0-9_-]*)?/)),

    number: _ => token(choice(
      /0x[0-9a-fA-F_]*[0-9a-fA-F][0-9a-fA-F_]*/,
      /0b[01_]*[01][01_]*/,
      /0o[0-7_]*[0-7][0-7_]*/,
      /0d[0-9_]*[0-9][0-9_]*/,
      /[0-9][0-9_]*\.[0-9][0-9_]*(?:[eE][+-]?[0-9_]*[0-9][0-9_]*)?/,
      /[0-9][0-9_]*[eE][+-]?[0-9_]*[0-9][0-9_]*/,
      /[0-9][0-9_]*/,
    )),

    multiline_string: $ => choice(
      seq(
        '""""',
        repeat(choice(
          $.string_interpolation,
          token.immediate(prec(1, /\\./)),
          token.immediate(prec(1, /[^"\\$]+/)),
          token.immediate(prec(1, /"[^"]/)),
          token.immediate(prec(1, /""[^"]/)),
          token.immediate(prec(1, /"""[^"]/)),
          token.immediate(prec(1, /\$[^{"]/)),
        )),
        token.immediate(prec(1, '""""')),
      ),
      seq(
        '"""',
        repeat(choice(
          $.string_interpolation,
          token.immediate(prec(1, /\\./)),
          token.immediate(prec(1, /[^"\\$]+/)),
          token.immediate(prec(1, /"[^"]/)),
          token.immediate(prec(1, /""[^"]/)),
          token.immediate(prec(1, /\$[^{"]/)),
        )),
        token.immediate(prec(1, '"""')),
      ),
    ),

    string: $ => seq(
      '"',
      repeat(choice(
        $.string_interpolation,
        token.immediate(prec(1, /\\./)),
        token.immediate(prec(1, /[^"\\$]+/)),
        token.immediate(prec(1, /\$[^{"]/)),
      )),
      token.immediate(prec(1, '"')),
    ),

    _interp_body: $ => seq(
      repeat(choice('\n', ';')),
      $._statement,
      repeat(choice('\n', ';', $._statement)),
    ),

    string_interpolation: $ => choice(
      seq(token.immediate(prec(1, '${===')), $._interp_body, '===}'),
      seq(token.immediate(prec(1, '${==')), $._interp_body, '==}'),
      seq(token.immediate(prec(1, '${=')), $._interp_body, '=}'),
      seq(token.immediate(prec(1, '${')), $._interp_body, '}'),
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
      choice(
        /\\./,
        /'(?:\\.|[^'\\])*'/,
        /"(?:\\.|[^"\\])*"/,
        /<-?\[(?:\\.|[^\]\\])*\]>/,
        /[^/\\"';<\s=\n]/,
        /</,
      ),
      repeat(choice(
        /\\./,
        /'(?:\\.|[^'\\])*'/,
        /"(?:\\.|[^"\\])*"/,
        /<-?\[(?:\\.|[^\]\\])*\]>/,
        /;;[^/\n]*/,
        /[^/\\"';<\n]/,
        /</,
      )),
      '/',
    )),

    label: _ => /[A-Z][A-Za-z0-9_-]*/,

    identifier: _ => /[a-z_][a-zA-Z0-9_-]*/,
  },
});
