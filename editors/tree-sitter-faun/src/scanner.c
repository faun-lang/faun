// What `crates/frontend/src/lex.rs` reads by looking past a token: where a line
// ends, and whether a name's `!` is its own.
//
// The grammar allows a line end only after what a line can end with, and
// never inside a bracket but a method block's `.( )` and a block's `( )`.
// What is left is the next line's first token: a line break ends the line
// unless that token carries it on, as `.`, an infix operator, `where`,
// `then`, `else` or a closing bracket does, and `if` where items are
// written, as a guard, or where the conditions before it have no `else`
// yet, which the parser says by accepting `UNFINISHED_CHOICE`. Any other
// line of a block beginning `if` begins an `if`, which the parser says by
// asking for a block's line end. A `-` carries a line on only where space
// follows it; held to what follows, it negates.
//
// A name's trailing `!` makes it an effect's, unless it begins `!=`.
//
// A splice ends at its first `}`, and no `"`, `{` or comment stands before
// it. `SPLICE_CONTENT` is an empty token returned after `${` only where that
// holds, so a splice the compiler refuses is an error here too.
//
// The scanner keeps no state: the brackets are the parser's.

#include "tree_sitter/parser.h"

enum TokenType {
  NEWLINE,
  EFFECT_IDENTIFIER,
  BLOCK_NEWLINE,
  UNFINISHED_CHOICE,
  SPLICE_CONTENT
};

void *tree_sitter_faun_external_scanner_create(void) { return NULL; }

void tree_sitter_faun_external_scanner_destroy(void *payload) { (void)payload; }

unsigned tree_sitter_faun_external_scanner_serialize(void *payload, char *buffer) {
  (void)payload;
  (void)buffer;
  return 0;
}

void tree_sitter_faun_external_scanner_deserialize(void *payload, const char *buffer,
                                                   unsigned length) {
  (void)payload;
  (void)buffer;
  (void)length;
}

static bool is_space(int32_t c) { return c == ' ' || c == '\t' || c == '\r' || c == '\n'; }

static bool is_word_char(int32_t c) {
  return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
         c == '_';
}

// Whether `word` is next, whole.
static bool next_is_word(TSLexer *lexer, const char *word) {
  for (const char *c = word; *c; c++) {
    if (lexer->lookahead != *c) {
      return false;
    }
    lexer->advance(lexer, false);
  }
  return !is_word_char(lexer->lookahead);
}

// Whether a line beginning here continues the line before, as one beginning
// `if` does only where `guard` is true.
static bool continues_line(TSLexer *lexer, bool guard) {
  switch (lexer->lookahead) {
    case ')':
    case ']':
    case '}':
    case '.':
    case '?':
    case ':':
    case '=':
    case '<':
    case '>':
    case '+':
    case '*':
    case '/':
    case '%':
    case '&':
    case '|':
    case '^':
      return true;
    case '!':
      lexer->advance(lexer, false);
      return lexer->lookahead == '=';
    case '-':
      lexer->advance(lexer, false);
      return lexer->lookahead == '>' || lexer->lookahead == '#' || is_space(lexer->lookahead) ||
             lexer->eof(lexer);
    case 'w':
      return next_is_word(lexer, "where");
    case 'i':
      return guard && next_is_word(lexer, "if");
    case 't':
      return next_is_word(lexer, "then");
    case 'e':
      return next_is_word(lexer, "else");
    default:
      return false;
  }
}

// From a line break: the break and the space after it, if the line ends. A
// comment after that is left to be read as one, but looked past for the next
// line's first token.
static bool scan_newline(TSLexer *lexer, bool block, bool guard) {
  while (is_space(lexer->lookahead)) {
    lexer->advance(lexer, false);
  }
  lexer->mark_end(lexer);
  for (;;) {
    if (lexer->lookahead == '#') {
      while (!lexer->eof(lexer) && lexer->lookahead != '\n') {
        lexer->advance(lexer, false);
      }
    } else if (is_space(lexer->lookahead)) {
      lexer->advance(lexer, false);
    } else {
      break;
    }
  }
  if (lexer->eof(lexer) || continues_line(lexer, guard)) {
    return false;
  }
  lexer->result_symbol = block ? BLOCK_NEWLINE : NEWLINE;
  return true;
}

static bool scan_effect_identifier(TSLexer *lexer) {
  if (!(lexer->lookahead >= 'a' && lexer->lookahead <= 'z') && lexer->lookahead != '_') {
    return false;
  }
  while (is_word_char(lexer->lookahead)) {
    lexer->advance(lexer, false);
  }
  if (lexer->lookahead != '!') {
    return false;
  }
  lexer->advance(lexer, false);
  if (lexer->lookahead == '=') {
    return false;
  }
  lexer->result_symbol = EFFECT_IDENTIFIER;
  return true;
}

// Looks to the splice's `}` and consumes nothing. A `#` is a character's
// only between two quotes.
static bool scan_splice_content(TSLexer *lexer) {
  lexer->mark_end(lexer);
  int32_t before = 0;
  while (!lexer->eof(lexer) && lexer->lookahead != '}') {
    int32_t c = lexer->lookahead;
    lexer->advance(lexer, false);
    if (c == '"' || c == '{' || (c == '#' && !(before == '\'' && lexer->lookahead == '\''))) {
      return false;
    }
    before = c;
  }
  if (lexer->eof(lexer)) {
    return false;
  }
  lexer->result_symbol = SPLICE_CONTENT;
  return true;
}

bool tree_sitter_faun_external_scanner_scan(void *payload, TSLexer *lexer,
                                            const bool *valid_symbols) {
  (void)payload;
  // While the parser recovers from an error it accepts every token.
  if (valid_symbols[SPLICE_CONTENT] && !valid_symbols[NEWLINE] && !valid_symbols[BLOCK_NEWLINE]) {
    return scan_splice_content(lexer);
  }
  while (lexer->lookahead == ' ' || lexer->lookahead == '\t' || lexer->lookahead == '\r') {
    lexer->advance(lexer, true);
  }
  if (lexer->lookahead == '\n') {
    if (valid_symbols[NEWLINE] || valid_symbols[BLOCK_NEWLINE]) {
      bool block = !valid_symbols[NEWLINE];
      return scan_newline(lexer, block, !block || valid_symbols[UNFINISHED_CHOICE]);
    }
    while (is_space(lexer->lookahead)) {
      lexer->advance(lexer, true);
    }
  }
  if (valid_symbols[EFFECT_IDENTIFIER]) {
    return scan_effect_identifier(lexer);
  }
  return false;
}
