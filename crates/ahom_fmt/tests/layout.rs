use ahom_syntax::SourceMap;

fn format(text: &str) -> String {
    let id = SourceMap::default().add("test.ah".into(), text.into());
    match ahom_fmt::format(id, text) {
        Ok(t) => t,
        Err(ahom_fmt::Error::Syntax(d)) => {
            panic!("{:?}", d.iter().map(|d| &d.message).collect::<Vec<_>>())
        }
        Err(ahom_fmt::Error::Internal) => panic!("the formatter changed the program:\n{text}"),
    }
}

fn check(messy: &str, tidy: &str) {
    assert_eq!(format(messy), tidy);
    assert_eq!(format(tidy), tidy, "stable");
}

#[test]
fn spacing() {
    check(
        "fn  f(a:i32,b :&mut Vec<u8>)->i32{let x=a+1*2;if x>1{x}else{-x}}",
        "fn f(a: i32, b: &mut Vec<u8>) -> i32 {\n    let x = a + 1 * 2;\n    if x > 1 { x } else { -x }\n}\n",
    );
}

#[test]
fn comments_stay() {
    check(
        "// top\n\n\n\n/// doc\nfn f() { // open\n  // first\n  a(); // after a\n\n\n  b(\n// arg\n1);\n  // last\n}\n// end",
        "// top\n\n/// doc\nfn f() {\n    // open\n    // first\n    a(); // after a\n\n    // arg\n    b(1);\n    // last\n}\n// end\n",
    );
}

#[test]
fn comments_in_lists() {
    check(
        "enum E { // one\n A, /* two */ B,\n // three\n}\nfn f() { match x { // four\n 1 => {} // five\n _ => {} } }",
        "enum E {\n    // one\n    A, /* two */\n    B,\n    // three\n}\n\nfn f() {\n    match x {\n        // four\n        1 => {} // five\n        _ => {}\n    }\n}\n",
    );
}

#[test]
fn long_lines_break() {
    let long = "a_rather_long_argument_name";
    check(
        &format!("fn f() {{ call({long}, {long}, {long}, {long}); }}"),
        &format!(
            "fn f() {{\n    call(\n        {long},\n        {long},\n        {long},\n        {long},\n    );\n}}\n"
        ),
    );
}
