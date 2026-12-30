# The Ahom language specification

This is the reference for the whole language. The compiler follows it; where they disagree, one of them has a bug.

- [Grammar](grammar.md): every form the parser accepts.
- [Rules](rules.md): what programs mean, and which ones are rejected.

Each rule has an ID such as `int.overflow` and a status:

- **now**: implemented. `tests/spec/` holds at least one program for it, and the test suite fails if one is missing.
- **step N**: specified, but built in that step of [the plan](../plan.md). The parser and formatter accept the syntax today. The checker refuses it with error `E0900` instead of ignoring it.

Files end in `.ah` and are UTF-8.
