# Grammar

`x?` is optional, `x*` is zero or more, `x,*` is a comma-separated list that may end with a comma, and quoted text is literal.

## Tokens

```text
ident      = (letter | '_') (letter | digit | '_')*  | 'r#' ident
int        = digits | '0x' hex | '0o' octal | '0b' binary, with '_' anywhere after the first digit, and an optional type suffix
float      = digits '.' digits exponent? suffix? | digits exponent suffix?
char       = "'" (character | escape) "'"
string     = '"' (character | escape | '{{' | '}}' | '{' expr (':?')? '}')* '"'
raw string = 'r' '#'* '"' ... '"' '#'*
escape     = '\n' '\r' '\t' '\0' '\\' '\"' '\'' '\xNN' '\u{N..}'
comment    = '//' to end of line | '/*' ... '*/' (nests)
doc        = '///' (next item) | '//!' (enclosing file)
```

Reserved words:

```text
as break catch const continue crate defer dyn else enum errdefer extern fail false fn for ghost if impl
in let loop match mod move mut provide pub race return scope self Self static struct super trait true try
type unsafe use where while
```

These have a meaning only where the grammar expects them, and are ordinary names elsewhere:
`needs fails requires ensures modifies decreases example edge invariant from service layer linear test module attribute imports exports controllers`.

## Items

```text
file     = item*
item     = attr* vis? kind
vis      = 'pub' ('(' ('crate' | 'super') ')')?
attr     = '#[' path ('(' (path ('=' literal)? | literal),* ')' | '=' literal)? ']'
kind     = function | struct | enum | trait | impl | type | const | static | mod | use | extern | service | layer | test
         | module | attribute

function = 'const'? 'unsafe'? 'fn' ident generics? '(' param,* ')' ('->' type origin?)? clause* where? (block | ';')
param    = attr* ('self' | '&' 'mut'? 'self' | 'mut' 'self' | pattern ':' type)
origin   = 'from' (ident | '{' ident,* '}')
clause   = 'needs' '{' type,* '}' | 'fails' '{' type,* '}' | 'requires' expr | 'ensures' expr
         | 'modifies' '{' expr,* '}' | 'decreases' expr | 'example' expr
         | 'edge' ident ':' expr '=>' (expr | 'fails' pattern)
generics = '<' (ident (':' bounds)? ('=' type)? | 'const' ident ':' type),* '>'
bounds   = type ('+' type)*
where    = 'where' (type ':' bounds),*

struct   = 'linear'? 'struct' ident generics? where? ('{' (attr* vis? ident ':' type),* ghost* '}' | '(' (vis? type),* ')' ';' | ';')
ghost    = 'invariant' expr ','
enum     = 'enum' ident generics? where? '{' variant,* '}'
variant  = attr* ident ('(' type,* ')' | '{' (ident ':' type),* '}')? ('=' expr)?
trait    = 'trait' ident generics? (':' bounds)? where? '{' member* derive? '}'
derive   = 'derive' '{' member* '}'
impl     = 'unsafe'? 'impl' generics? (type 'for')? type where? '{' member* '}'
member   = attr* vis? (function | const | 'type' ident generics? (':' bounds)? ('=' type)? where? ';')
type     = 'type' ident generics? '=' type ('where' expr)? ';'
const    = 'const' ident ':' type ('=' expr)? ';'
static   = 'static' ident ':' type '=' expr ';'
mod      = 'mod' ident (';' | '{' item* '}')
use      = 'use' tree ';'
tree     = path ('::' ('*' | '{' tree,* '}') | 'as' ident)?
extern   = 'unsafe'? 'extern' string '{' function* '}'
service  = 'service' ident generics? '{' function* '}'
layer    = 'layer' path (':' type) ('(' param,* ')')? clause* '{' function* '}'
module   = 'module' ident clause* '{' part* '}'
part     = 'provide' '{' expr,* '}' | ('imports' | 'exports' | 'controllers') '{' path,* '}'
attribute = 'attribute' ident '(' param,* ')' '->' type block
test     = 'test' string ('(' param,* ')')? block
```

An expression in a clause, a `where` refinement, or before a block (`if`, `while`, `match`, `for`) cannot be a bare struct literal; wrap it in parentheses.

## Types

```text
type = path | '&' 'mut'? type | '*' ('const' | 'mut') type | '[' type ']' | '[' type ';' expr ']'
     | '(' type,* ')' | 'fn' '(' type,* ')' ('->' type)? | 'dyn' bounds | 'impl' bounds | '!' | '_' | 'Fn' '(' type,* ')' ('->' type)?
path = '::'? segment ('::' segment)*
segment = (ident | 'self' | 'Self' | 'super' | 'crate') ('<' (type | ident '=' type),* '>')?
```

In expressions, generic arguments need `::<`, as in `Vec::<u8>::new()`.

## Patterns

```text
pattern = '|'? single ('|' single)*
single  = '_' | '..' | 'mut'? ident ('@' single)? | literal | literal ('..' | '..=') literal | '&' 'mut'? single
        | '(' pattern,* ')' | '[' pattern,* ']' | path | path '(' pattern,* ')' | path '{' (ident (':' pattern)?),* '..'? '}'
```

## Statements and expressions

```text
block = '{' stmt* expr? '}'
stmt  = 'let' pattern (':' type)? ('=' expr ('else' block)?)? ';' | item | expr ';' | block-like expr | ('defer' | 'errdefer') expr ';'
      | 'invariant' expr ';' | 'decreases' expr ';' | 'ghost' block
```

`invariant` and `decreases` statements may appear only at the start of a loop body.

Operators, from tightest to loosest:

| Level | Operators | Grouping |
|---|---|---|
| 1 | `a.b` `a.f()` `a()` `a[i]` `a?` `a catch { .. }` | left |
| 2 | `-a` `!a` `*a` `&a` `&mut a` | prefix |
| 3 | `as` | left |
| 4 | `*` `/` `%` | left |
| 5 | `+` `-` | left |
| 6 | `<<` `>>` | left |
| 7 | `&` | left |
| 8 | `^` | left |
| 9 | `\|` | left |
| 10 | `==` `!=` `<` `>` `<=` `>=` | none: `a < b < c` is an error |
| 11 | `&&` | left |
| 12 | `\|\|` | left |
| 13 | `..` `..=` | none |
| 14 | `=` `+=` `-=` `*=` `/=` `%=` `&=` `\|=` `^=` `<<=` `>>=` | none |
| 15 | `return` `break` `fail` closures | prefix |

```text
primary = literal | path | path '{' (ident (':' expr)?),* ('..' expr)? '}' | '(' expr,* ')' | '[' expr,* ']' | '[' expr ';' expr ']'
        | block | 'unsafe' block | 'if' cond block ('else' (if | block))? | 'match' expr '{' arm* '}'
        | label? ('loop' block | 'while' cond block | 'for' pattern 'in' expr block) | 'break' label? expr? | 'continue' label?
        | 'return' expr? | 'fail' expr | 'move'? ('|' (pattern (':' type)?),* '|') ('->' type block | expr)
        | 'try' block ('catch' '{' caught* '}')? | 'provide' '{' expr,* '}' block | 'scope' block | 'race' '{' expr,* '}'
cond    = ('let' pattern '=' expr | expr), joined by '&&'
arm     = pattern ('if' expr)? '=>' expr ','?
caught  = pattern (':' type)? ('if' expr)? '=>' expr ','?
label   = "'" ident ':'
```
