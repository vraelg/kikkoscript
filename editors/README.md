# KikkoScript Editor Support

This directory contains first-party editor syntax grammars and Language Server Protocol (`kk lsp`) configuration snippets.

## Language Server (`kk lsp`)

`kk lsp` runs a zero-dependency JSON-RPC 2.0 language server over `stdio` backed directly by the KikkoScript compiler front-end (`kikkoscript::inspect::analyze_document`).

Supported LSP capabilities:
- Live diagnostics (`textDocument/publishDiagnostics`), including nested macro-expansion provenance frames and unused-variable warnings (marked with `DiagnosticTag.Unnecessary`)
- Hover (`textDocument/hover`) displaying inferred Hindley-Milner / Castagna types, Koka effect rows, built-in `:keyword` conditions/restarts, and `;;;` doc comments
- Go-to-definition (`textDocument/definition`) resolved across hoisted lexical scopes, `use` imports, traits, and types
- Completion (`textDocument/completion`) for document symbols, prelude/std bindings, built-in primitives, `:keyword` conditions/restarts, and `@pub` / core keywords
- Signature help (`textDocument/signatureHelp`) for curried applications, pipelines, and tuple calls
- Document outline (`textDocument/documentSymbol`) covering functions, variables, modules, types, traits, effects, and macros
- Format on save (`textDocument/formatting`) using canonical `kikkoscript::format_source`

### Neovim (`nvim-lspconfig` / native `vim.lsp.config`)

```lua
vim.filetype.add({ extension = { kk = "kikkoscript", ii = "kikkoscript" } })

vim.lsp.config("kikkoscript", {
  cmd = { "kk", "lsp" },
  filetypes = { "kikkoscript" },
  root_markers = { "Umibudo.toml", ".git" },
})
vim.lsp.enable("kikkoscript")
```

Note: Neovim and Vim default `.ii` to `initng`, and Helix / VS Code default `.ii` to C++. Registering `ii` explicitly above overrides those defaults for `.ii` inert data files.

### Helix (`~/.config/helix/languages.toml`)

```toml
[[language]]
name = "kikkoscript"
scope = "source.kikkoscript"
file-types = ["kk", "ii"]
roots = ["Umibudo.toml", ".git"]
comment-token = ";"
language-servers = ["kk-lsp"]
auto-format = true

[language-server.kk-lsp]
command = "kk"
args = ["lsp"]
```

### VS Code / TextMate

Install or copy the TextMate grammar and language configuration from `editors/vscode/`:
- `editors/vscode/syntaxes/kikkoscript.tmLanguage.json` (covers `.kk` and `.ii`)
- `editors/vscode/language-configuration.json`

To override VS Code's built-in C++ association for `.ii` files in workspace or user `settings.json`:

```json
{
  "files.associations": {
    "*.ii": "kikkoscript"
  }
}
```

### Tree-sitter

The Tree-sitter grammar lives in `editors/tree-sitter-kikkoscript/grammar.js`. Generate the C parser locally with `tree-sitter generate`.
