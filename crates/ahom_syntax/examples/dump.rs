//! Prints what the parser finds, in the same form as the compiler that is written in Ahom.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut map = ahom_syntax::source::SourceMap::default();
    for path in &args[1..] {
        let text = std::fs::read_to_string(path).unwrap();
        let id = map.add(path.clone(), text.clone());
        let diags = if args[0] == "tokens" {
            let lexed = ahom_syntax::lexer::lex(id, &text);
            println!("{:?}\n{:?}", lexed.tokens, lexed.comments);
            lexed.diags
        } else {
            let parsed = ahom_syntax::parser::parse(id, &text);
            println!("{:?}", parsed.file);
            parsed.diags
        };
        diags.iter().for_each(|d| print!("{}", d.render(&map)));
    }
}
