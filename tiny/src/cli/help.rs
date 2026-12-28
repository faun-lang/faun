//! The help texts. `$faun` is the command's name, and `$targets` the names of
//! its targets.

pub(super) const COMMANDS: &str = "\
The Faun compiler

Usage: $faun COMMAND ...

Commands:
    run            Compile a program and run it
    build          Compile a program into an executable
    check          Check a program for errors without building it

Options:
    -h, --help     Print this help, or a command's after its name
    -V, --version  Print the version

Examples:
    $faun run hello.fn        Compile hello.fn and run it
    $faun run hello.fn a b    Run it with the arguments a and b
    $faun build hello.fn      Compile hello.fn into ./hello
    $faun check hello.fn      Check hello.fn for errors
";

pub(super) const RUN: &str = "\
Compile a program and run it

Usage: $faun run [--target=TARGET] [PATH] [ARGS]...

Arguments:
    PATH                 The source file, or a folder with a `main.fn`; by default
                         the folder you are in
    ARGS                 The program's own arguments: all that follows PATH

Options:
        --target=TARGET  Machine to compile for: $targets
    -h, --help           Print this help
";

pub(super) const BUILD: &str = "\
Compile a program into an executable

Usage: $faun build [-o PATH] [--target=TARGET] [PATH]

Arguments:
    PATH                 The source file, or a folder with a `main.fn`; by default
                         the folder you are in

Options:
    -o, --output=PATH    Where to write the program; by default a file here, named
                         after the source file, or after its folder for a `main.fn`
        --target=TARGET  Machine to compile for: $targets
    -h, --help           Print this help
";

pub(super) const CHECK: &str = "\
Check a program for errors without building it

Usage: $faun check [PATH]

Arguments:
    PATH                 The source file, or a folder with a `main.fn`; by default
                         the folder you are in

Options:
    -h, --help           Print this help
";

pub(super) const LIBRARY: &str = "\
Show how the compiler reads the standard library

Usage: $faun library [NAME]

Arguments:
    NAME                 A definition, such as `List.map`; by default every one
                         that the compiler has special code for

Options:
    -h, --help           Print this help
";
