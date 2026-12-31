# Rules

## Names and modules

- `name.resolve` (now): a path must name something in scope. Local names hide items, and items hide the prelude.
- `name.duplicate` (now): two items in one module cannot share a name in the same namespace. Types and values are separate namespaces.
- `mod.file` (now): `mod a;` loads `a.ah` or `a/mod.ah` next to the root file, or inside the parent module's folder. Having both is an error.
- `mod.package` (now): a folder with a file `ahom.toml` is a package. Its library starts at `src/lib.ah`, and its program at `src/main.ah`, which uses the library by the name of the package. Names in `[dependencies]` stand for the libraries of other packages, from a `path` or from `git` and `rev`. Items of the same name hide them, but not after `::`, as in `::name::item`. Each package only sees the ones that it names itself. `ahom.lock` keeps the commits, so that the same program is built again.
- `mod.rights` (now): a package that another one uses cannot have `unsafe` code or make a `host` layer of `std`, unless `allow` names `unsafe` or `system` for it. It cannot pass on a right that it does not have.
- `mod.api` (now): `ahom api` writes what a library offers to others to `api.txt`: its public items with their types and contracts. `ahom api check` compares it with the library, and fails if a change can break the code of others but the version does not say so. A new `requires`, a dropped `ensures` or a new variant are such changes. Before version 1.0 the second number of the version stands for them, and after that the first.
- `mod.private` (now): an item or field without `pub` is visible only in its own module and the modules inside it.
- `mod.use` (now): `use` brings an item into scope, optionally renamed with `as`. `use a::*` brings in every visible item, and named items win over those.
- `name.late` (now): `let x;` declares a variable without a value. It needs one on every way to a use of it. Without `mut` it gets a value only once.
- `name.shadow` (now): a `let` may reuse a name. The new variable hides the old one.

## Types

- `type.int` (now): `i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize`. `isize` and `usize` have 64 bits on every current target.
- `type.literal` (now): an integer literal takes the type its context needs, or `i32`. A float literal takes `f32` or `f64`, or else `f64`. A literal that does not fit its type is an error.
- `type.mismatch` (now): every expression has one type, and it must be the one its context needs. There are no implicit numeric conversions.
- `type.annotate` (now): a type that cannot be inferred is an error.
- `type.tuple` (now): `(A, B)` groups values, read with `.0` and `.1`. `()` is the empty tuple.
- `type.array` (now): `[T; N]` holds exactly `N` values. `&[T]` is a view of any number of them.
- `type.struct` (now): a struct literal gives every field exactly once, or takes the rest from `..base`.
- `type.enum` (now): an enum value is one of its variants. `as` gives the number of a variant without fields: the one written after `=`, or else one more than that of the variant before, starting with 0.
- `type.recursive` (now): a type cannot contain itself directly. Use `Box` or `Vec`.
- `type.generic` (now): types and functions can take type parameters. Nothing is assumed about a parameter without a bound, except that it can be moved. A bound on a type's own parameter holds for every value of the type, so an `impl` need not repeat it.
- `type.never` (now): `!` is the type of an expression that never finishes. It fits any other type.
- `type.alias` (now): `type A = B;` gives `B` another name.
- `type.derive` (now): `#[derive(..)]` accepts `Copy`, `Clone`, `Eq`, `Ord` and `Debug`. Each field must support it too. `Copy` needs `Clone`, and `Ord` needs `Eq`.
- `type.const` (now): `const` names a value that is computed when used. It has no fixed address.
- `type.refined` (now): `type Percent = u8 where self <= 100` is `u8` with a condition. It can be the whole type of a parameter, a result, a field of a struct or a `let`, or follow `as`. Values are checked when they arrive there: a parameter works like `requires`, a result like `ensures`, and a field like `invariant`. A variable is checked again after each assignment, and cannot be borrowed as `&mut`. Everywhere else the value is an ordinary `u8`.
- `trait.impl` (now): `impl Trait for Type` gives every function, constant and type that the trait has no default for, with the same signatures. A type implements a trait at most once.
- `trait.bound` (now): inside generic code, a type parameter can do what its bounds say, and nothing else. A caller's types must meet the bounds. Bounds on a trait's own parameters are met by each `impl`.
- `trait.method` (now): a method is looked up on the type itself first, then among the traits it implements, which need no import. If several traits fit, the ones that the module knows by name count, and then the ones that are not from `std`. If there are still two, name one: `Trait::method(x)`.
- `trait.assoc` (now): `type Output;` in a trait is chosen by each `impl`, and `type Output = T;` can be left out there. `T::Output` names it, and `T: Add<Output = T>` fixes it.
- `trait.operator` (now): `+ - * / % & | ^ << >>` and unary `-` and `!` call `Add`, `Sub`, `Mul`, `Div`, `Rem`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`, `Neg` and `Not`. `a += b` means `a = a + b`.
- `trait.core` (now): `==`, `<`, `.clone()`, `"{x}"` and `"{x:?}"` use `Eq`, `Ord`, `Clone`, `Display` and `Debug`. Derive them, or write an `impl`, which also applies when the value is inside another one.
- `trait.dyn` (now): `&dyn Trait` and `Box<dyn Trait>` hold a value of any type with the trait, and pick its functions while running. Each function of the trait must take `&self` or `&mut self`, have no type parameters, and not mention `Self`.
- `trait.owned` (now): types without references have the trait `Owned` by themselves. If a trait asks for it, as in `trait Shape: Owned`, a `dyn Shape` never holds anything borrowed, and a value with one inside can go anywhere.
- `trait.hidden` (now): `impl Trait` as a parameter accepts any type with the trait. As a result it hides the type, and callers only know the trait.
- `const.fn` (now): a constant can only call a `const fn`, whose body in turn uses no other functions of the program, no `static`, and no `unsafe`. Constants with a plain number, text, `char` or `bool` can stand in patterns.
- `const.static` (now): `static` names a value that has one address and never ends. It is computed when it is first used, and cannot be changed. What a `const` refers to, as in `const WORDS: &[&str] = &["a", "b"];`, stays in the same way.
- `const.generic` (now): a type parameter can be a whole number, as in `struct Block<const N: usize>`. Its argument is a number, a constant, or anything between braces that can be computed. A type can use such a parameter only on its own, not in `N + 1`. In code it is a value like any other, and calls find it from array lengths.
- `const.length` (now): array lengths and constant arguments are computed before anything is checked. They can use whole numbers, `bool`, constants, and `const fn` with simple code. Overflow, a broken `requires` or `ensures`, and code that runs too long are errors.
- `derive.own` (now): a trait can end with a `derive { .. }` block, which holds the functions that a struct or enum gets by `#[derive(Trait)]`. In it, `for f in fields(self)` repeats its body for each field, with `f.name`, `f.index` and `f.value`; for an enum these are the fields of the variant that `self` is. `build(|f| x)` makes a struct from a value for each field, and `build(name, |f| x)` gives `Some` of the variant with that name, or `None`. `type_name()`, `variant_name(self)` and `variant_names()` give names. The code is written out for each type and then checked like any other, and it may use private fields. Each type parameter needs the trait as well.

## Expressions

- `int.overflow` (now): `+ - * / %`, unary `-` and shifts panic when the exact result does not fit. `wrapping_*` and `checked_*` methods say otherwise.
- `int.divide` (now): integer division truncates toward zero. Dividing by zero panics.
- `num.cast` (now): `as` converts between numbers. It panics if an integer does not fit, and a float to integer cast drops the fraction first. It never wraps.
- `expr.bounds` (now): indexing outside an array, slice, `Vec` or string panics. A string slice must fall on character boundaries.
- `expr.order` (now): operands and arguments are evaluated left to right. `&&` and `||` skip the right side when the left decides.
- `expr.block` (now): a block's value is its last expression without `;`, or `()`.
- `expr.if` (now): both branches have the same type. Without `else` the type is `()`. A condition is `bool`; numbers do not convert.
- `expr.loop` (now): `loop` gives the value passed to `break`. `while` and `for` give `()`. Labels pick an outer loop.
- `expr.range` (now): `a..b` goes from `a` up to but not including `b`, and `a..=b` includes it. Either end can be left out. `rev()` starts at the other end, and `Range<T>` is the type.
- `expr.for` (now): `for` walks integer ranges, arrays, `Vec`, and references to them. It also walks every type that implements `Iterator`, by calling `next` until it gives `None`.
- `trait.iterator` (now): `Iterator` needs `type Item` and `next`, and brings `map`, `filter`, `filter_map`, `flat_map`, `enumerate`, `zip`, `chain`, `take`, `skip`, `take_while`, `skip_while`, `for_each`, `fold`, `collect`, `count`, `last`, `all`, `any`, `find`, `find_map`, `nth`, `min_by_key`, `max_by_key` and `position`. Nothing runs until items are asked for. Ranges are iterators; `iter`, `iter_mut` and `into_iter` make one from a `Vec`.
- `expr.text` (now): `"{x}"` puts the text of a number, `bool`, `char` or string into a `String`. `"{x:?}"` does so for any type with `Debug`. `{{` and `}}` are plain braces. A string literal without insertions is a `&str`.
- `expr.eq` (now): `==` and `<` compare values of one type, which needs `Eq` or `Ord`. Operators look through references. Floats follow IEEE 754, so NaN equals nothing.
- `expr.assign` (now): only a `mut` variable, or what a `&mut` points to, can be changed. The new value is computed before the place that receives it. `(a, b) = (b, a)` sets several places at once.
- `expr.method` (now): `x.f()` finds `f` on the type of `x`, then on what `x` refers to, and borrows `x` as `f` needs.
- `expr.closure` (now): `|x| x + n` is a function that can use the variables around it. It borrows them, or takes them if it moves them or starts with `move`. It is `Fn`, or `FnMut` if it changes something outside, or `FnOnce` if it moves something out.
- `expr.function` (now): the name of a function or constructor is a value of type `fn(A) -> B`, and so is a closure that uses nothing from outside.
- `unsafe.block` (now): only code inside of `unsafe { .. }` may follow a raw pointer, or call an `unsafe fn` or a function of C. There, the programmer promises what the compiler cannot check. The body of an `unsafe fn` needs such blocks too.
- `unsafe.pointer` (now): `*const T` and `*mut T` are addresses. `&T` becomes `*const T` and `&mut T` becomes `*mut T` where one is wanted; `as` converts between pointers, and to and from `usize`. `*p` is the value there, `p.read()` moves it out, and `p.write(x)` puts one in without dropping what was there. `p.add(n)` and `p.offset(n)` move by whole values. `as_ptr` and `as_mut_ptr` give the address of the first item of a list, or byte of a text. `size_of::<T>()` is in bytes.
- `unsafe.extern` (now): `extern "C" { fn abs(n: i32) -> i32; }` declares functions of C. They take and give numbers, `bool`, raw pointers and `fn(..)` of those, may have contracts, and cannot take a varying number of arguments. `#[link(name = "z")]` and `#[link(framework = "AppKit")]` before the block name libraries, and `#[link_name = "abs"]` before a function gives its name in C. Programs that use raw pointers or C always run as native code.

## Patterns

- `match.exhaustive` (now): a `match` must cover every value. The error names one that is missing.
- `match.unreachable` (now): an arm that can never run is a warning.
- `match.bind` (now): alternatives joined by `|` bind the same names with the same types.
- `match.reference` (now): matching through a reference binds references to the parts.
- `match.refutable` (now): a pattern in `let` or a parameter must always match, unless the `let` has an `else` that leaves.

## Memory

- `move.value` (now): using a value whose type is not `Copy` moves it. Using it again is an error if any way through the function may have moved it. A part can be moved on its own, and assigning gives a moved variable or part a value again. `replace(&mut place, new)` puts in a new value and returns the old one.
- `borrow.inside` (now): a struct or enum may hold references, without naming how long they live. A value of the type then counts as one borrow of everything that its references lead to.
- `borrow.rules` (now): many `&` or one `&mut` at a time, checked at compile time. A borrow lasts until its last use, and fields can be borrowed apart. A value without a name ends with the block around it. A returned reference is borrowed from `self`, or from the only parameter with a reference. `from a` or `from {a, b}` says it where that is not clear.
- `drop.order` (now): `impl Drop for T` gives a struct or enum a destructor, which runs once when a value ends and was not moved away. Variables end in reverse order of declaration, a value without a name when its statement or block ends, and the old value when a variable is assigned. Fields and items end after their owner, in order. `drop(x)` ends a value early. Nothing can be moved out of a value with a destructor. A panic ends the program without running destructors.
- `linear.consume` (now): a value of a `linear struct` must be used up exactly once on every way through the program, by moving it into a function or a result, or by taking it apart with a pattern. It can be in a variable, a tuple, an `Option`, a `Result` or another `linear struct`, but not in a list, a closure or a type parameter. It cannot be copied and has no destructor.

## Effects, failures and panics

- `panic.abort` (now): a panic prints its message and position to standard error and ends the process with status 101. Nothing is unwound.
- `need.declare` (now): a function that uses a service, directly or through a call, lists it in `needs`. A closure can use what the function that makes it may use, and calling it needs nothing more.
- `need.provide` (now): `service Store { fn load(key: &str) -> String; }` lists functions, which are called as `Store::load(..)` by whoever has `needs { Store }`. A layer has their code: `layer Store::memory(mut items: Vec<String>) { .. }`, or `layer Memory: Store (..) { .. }`. `provide { Store::memory(..) } { .. }` makes a layer and gives its service to the block, and the closest `provide` counts. A layer lists in `needs` what it uses itself, and gets that from the layers before it or from outside. Its parameters are its state, which lives as long as the block. Functions change the ones marked `mut`, and cannot move them away or keep references to their own arguments in them. Calling a layer whose state can change while a call of it runs is a panic. A closure keeps the services from where it was made. The functions have no type parameters, and their contracts bind every layer.
- `need.host` (now): `main` and tests have the services of the system without listing them. `Stdio` is one of them, and `print`, `println`, `eprint` and `eprintln` use it. A program can put its own layer in its place, or one of `std`: `Stdio::into(&mut text)` collects the output.
- `fail.question` (now): `x?` gives the value inside `Some` or `Ok`. For `None` or `Err` it returns that from the function, whose result must have the same kind and the same error type.
- `fail.row` (now): `fails { A, B }` in a header lists the types that a function can fail with, at most eight, and `fail x` fails. A call of such a function has to be followed by `?`, which passes the failure on, or by `catch { .. }`, whose arms handle every failure. An arm is about the type that its pattern names; `e: A => ..` says it, `_` stands for all of them. `try { .. } catch { .. }` handles the failures of a whole block, and `try { .. }` alone gives a `Result`. `?` and `catch` also work on a `Result`. A failure goes to the closest `try`, or else out of the function, which has to list its type or return a `Result` with it. If `main` or a test fails, the program panics with the failure. A trait's function lists what every `impl` may fail with. `ensures` is about calls that do not fail.
- `defer.run` (now): `defer x;` runs `x` when the block around it is left, in whatever way except a panic. Several run from the last to the first, after the value of the block is known and before its variables end. `errdefer x;` runs only when `?` or `fail` leaves the block. The deferred code cannot leave the block itself, and may only use what is still there at that time.
- `task.scope` (now): `spawn(f)` calls `f` in a new task, while the code after it goes on. It has to stand in a `scope { .. }`, not in a closure there, and gives a `Task`, whose `join()` waits and returns the result. The end of the scope waits for all its tasks, in whatever way it is left. A task can use everything that lives longer than the scope, and the usual rules of borrowing hold until the scope ends, so two tasks never change the same thing at once. `race { a, b }` runs each expression in a task and has the value of the first that ends. The others are asked to stop: `sleep`, `recv` and `send` end early, `stopped()` says so to those who ask, and `race` waits for them. A panic in a task ends the program. If every task waits for another one, that is a panic too.
- `task.share` (now): `std::sync` has what tasks share. `Shared::new(x)` is a value with several owners: `clone()` adds one, and `get()` lends the value. `Lock::new(x)` lends its value to one task at a time, for the length of a call: `lock.with(|x| ..)`. `lock.when(ready, f)` waits until `ready` holds, too. `channel(room)` gives a `Sender` and a `Receiver`; both can be cloned, and a receiver is an iterator that ends when all senders are gone. The calls of a layer take turns if something in its state can change, and run at the same time if not. Code that wraps raw pointers in a safe function promises that several tasks can use it. Programs with tasks always run as native code.
- `test.bench` (now): `#[bench]` on a test without parameters also lets `ahom bench` measure it. That runs its body many times, and shows the usual time.
- `task.order` (now): `#[every_order]` on a test without parameters runs it in every order in which its tasks can touch what they share, and shows the steps of the first order that fails. Orders that differ only in steps that do not affect each other count as one. Time only passes when every task waits, and such a test cannot use the network. If there are too many orders, `ahom test` says how many it ran.

## Contracts

A contract says what code promises, next to the code. It is checked while the program runs, and a broken one is a panic that shows the condition, the values it talks about, and the place at fault. Later, `ahom verify` proves the same clauses.

- `contract.pure` (now): a contract only looks at values. It cannot change anything outside of itself or use a service. Nothing moves when a contract reads it, whether or not its type is `Copy`. Functions that a contract calls run without checks of their own contracts.
- `contract.requires` (now): `requires e` must hold when the function is called. If it does not, the caller is at fault.
- `contract.ensures` (now): `ensures e` must hold when the function returns. `result` is what it returns. A parameter stands for the argument that was passed, and a `&mut` parameter shows what is behind it at the end.
- `contract.old` (now): `old(e)` in `ensures`, or in the contract of a loop, is what `e` was when the function started, together with everything behind references. It can only use the function's parameters, so `old(xs)[i]` is right and `old(xs[i])` is not if `i` belongs to a closure.
- `contract.modifies` (now): `modifies { self.count, xs[i] }` lists all that may change behind `&mut` parameters. Without it, everything there may change.
- `contract.decreases` (now): `decreases e` on a function gets smaller with every call to itself, and on a loop with every turn. It is an integer that stays at zero or above, or a tuple of them, in which the first part that differs decides.
- `contract.loop` (now): `invariant e;` at the start of a loop's body holds before each turn. For `while` it also holds after the last one, and it cannot use names from the loop's condition. For `for` it can use the loop's variable.
- `contract.struct` (now): `invariant e` after the fields of a struct holds for each value that a literal makes, and when a function of the struct's `impl`s returns to code outside of them. Only those functions can change the fields.
- `contract.trait` (now): the contract of a trait's function binds every `impl`. An `impl` can ensure more, but cannot require more.
- `contract.implies` (now): `a ==> b` is false only if `a` holds and `b` does not. It groups to the right, below `||`.
- `contract.forall` (now): `forall(items, |x| e)` and `exists(items, |x| e)` take whatever `for` can walk.
- `contract.example` (now): `example e` on a function is a condition that uses no parameters, usually a call and its result. `ahom test` checks it.
- `contract.search` (now): `ahom test` also calls each function that has a contract and needs no service with made-up arguments that its `requires` and the invariants allow. Numbers stand in for type parameters. It reports the smallest failing arguments that it finds. The arguments are the same on every run.
- `test.item` (now): `ahom test` runs each `test "name" { .. }`, which fails if it panics. A test with parameters, `test "name" (n: i32, xs: Vec<u8>) { .. }`, runs with many made-up values. They are the same on every run; `--seed` picks others. A failure is shown with the smallest values that were found for it.
- `contract.proof` (now): `ahom verify` proves for all arguments that functions keep their contracts and do not panic, with the solver Z3, and shows values for which that may fail. `#[verified]` on a function makes it an error if it is not proved. A call of a function with a contract counts for what its contract says and no more. Functions without one are looked into. A generic function is proved for each set of types that the program uses, or else for `i32`. A clause is checked while the program runs even if it was proved. Proofs trust Z3, the compiler, `Drop` functions, and that functions of `std` with loops do what they say.
- `contract.total` (now): `#[total]` is `#[verified]`, and the function also comes to an end: its loops and calls to itself have a `decreases`, and it waits for nothing.

## Programs

- `main.shape` (now): a program starts at `fn main()` in its root file. It returns `()` or a `u8` exit status.

## Standard library

- `std.text` (now): text has `split`, `split_once`, `rsplit_once`, `replace`, `strip_prefix`, `strip_suffix`, `trim_start`, `trim_end`, `char_indices`, `rfind`, `repeat`, `pad_start`, `pad_end` and the `to_ascii_..` functions besides those that the compiler knows. `"12".parse::<i32>()` gives an `Option`, for any type that implements `Parse`.
- `std.number` (now): whole numbers have `saturating_add`, `saturating_sub` and `saturating_mul`, which stop at the nearest number that fits, and `u8::from_digits("ff", 16)`.
- `std.list` (now): lists have `sort_by`, `sort_by_key`, `binary_search`, `partition_point`, `split_first`, `split_last`, `join`, `first_mut`, `last_mut` and `get_mut`, and a `Vec` also `extend`, `append`, `retain`, `dedup`, `swap_remove`, `split_off` and `extend_from_slice`. Sorting keeps the order of equal items.
- `std.map` (now): `HashMap` and `HashSet` need keys with `Hash` and `Eq`, which can be derived. Entries keep the order in which their keys came, so a program does the same each time it runs.
- `std.system` (now): `Files`, `Clock`, `Env`, `Random`, `Stdin` and `Net` are services, in the modules `fs`, `time`, `env`, `random`, `io` and `net` of `std`. Each has a layer `host`, which `main` and tests get by themselves, and most have one that needs no system: `Files::memory(..)`, `Clock::fixed(..)`, `Env::fixed(..)`, `Random::seeded(..)` and `Stdin::text(..)`. What goes wrong is an `IoError`.
- `std.json` (now): `Json` is any JSON value, `json::write(&x)` gives the text of a value, and `json::read::<T>(text)` the value of a text. A type takes part with `#[derive(ToJson, FromJson)]`. A field without a member counts as `null`, members without a field are ignored, and a number that does not fit is an error. A `JsonError` says where it happened, such as `roles[1].name`.
- `std.http` (now): `http::serve(&*listener, &limits, handler)` answers requests, each connection in its own task, until its task has to stop. A handler takes a `&Request` and gives a `Response`, so that a test can call it without a network. `limits` bounds headers, bodies, connections and silence. A request whose end is not clear is refused. `http::send` and `http::get` ask other servers, so far without encryption.
- `std.app` (now): `app::run(work)` ends `work` in an orderly way when someone asks the program to end. `app::config` reads settings from a JSON file and the environment. `Log` takes what a program reports: lines on standard error, `Log::json(level)`, or `Log::into(&mut lines)`.
- `std.crypto` (now): `sha256`, `hmac_sha256`, `pbkdf2_sha256`, `hash_password`, `check_password`, `random_token`, `hex` and `base64`. The library of the system does the work.
- `std.db` (now): `Db` is a service for SQL databases, and `Db::postgres(Pool::new(address, most)?)` its layer for PostgreSQL. Values stand in a statement as `$1` and are given apart from it. `db::all::<T>` and `db::first::<T>` make structs with `#[derive(FromRow)]` out of rows. `Db::begin()` gives a transaction, `Db::within(&mut t)` is a layer that works in it, and without `t.commit()` nothing of it is kept. `db::migrate` runs each of its steps once in the life of a database. Connections are not encrypted yet.
- `std.ui` (now): `ui::run(window, state, view, update)` opens a window. `view(&state, &mut v)` describes what it shows with elements such as `v.column(|v| ..)`, `v.text(..)`, `v.field(..)` and `v.button("Add", Msg::Add)`, and `update(&mut state, message)` changes the state when an element sends its message. `view` runs again after each change, and an element keeps its focus and place by its kind and label, or by `v.key(name)` before it. `ui::run_with_jobs` also has work that takes a while, such as asking a server: `update` returns jobs, `work(job)` runs in other tasks, and its result is the next message. Every element works with the keyboard and with screen readers. `Tester` runs the same three functions without a window: `t.click("Add")`, `t.fill("Name", "Ada")`, `t.press("Enter")`, `t.shows("Ada")`. The service `Screen` is all that this needs of the system.
