//! Tests an arm that many paths select. The compiler makes the arm a function
//! that those paths call.
//!
//! The function must run as a copy of the arm would. It reads the names around
//! it, calls effects in order, and returns early from the function that the arm
//! was written in.

use crate::support::{MACHINES, Package, Ran, faun};
use std::fmt::Write as _;

/// Deep enough that arms are shared. With copies of the arms, the program
/// wouldn't fit the 6502.
const DEPTH: usize = 8;

/// With these numbers, the walk ends at a match, at a `?` and at the last
/// level.
const NUMBERS: [usize; 4] = [0, 7, 9, 13];

fn source() -> String {
    let sum: Vec<String> = (0..DEPTH).map(|at| format!("kept{at}")).collect();
    let walk = (0..DEPTH).fold(format!("Ok({})", sum.join(" + ")), |inner, at| {
        format!(
            "shown!(host, (n + {at}) % 20) is (
               1 then Ok({at})
               m{at} then (
                 kept{at} = kept(m{at})?
                 {inner}
               )
             )"
        )
    });
    let lines = NUMBERS.iter().fold(String::new(), |mut lines, number| {
        let _ = writeln!(
            lines,
            "host.println!(walk!(host, args.size() + {number}).inspect())"
        );
        lines
    });
    format!(
        "import faun.host {{Host}}

         shown! : (Host, Nat) => Nat
         shown!(host, n) -> (
           host.print!(\"${{n}} \")
           n
         )

         kept : Nat -> Result(Nat, [Seven])
         kept(n) -> if n == 7 then Error(Seven) else Ok(n)

         walk! : (Host, Nat) => Result(Nat, [Seven])
         walk!(host, n) -> {walk}

         main!(host) -> (
           args = host.args!()
           {lines}
           host.exit!(0)
         )"
    )
}

fn walked(n: usize) -> String {
    let mut shown = String::new();
    let mut sum = 0;
    for at in (0..DEPTH).rev() {
        let m = (n + at) % 20;
        let _ = write!(shown, "{m} ");
        if m == 1 {
            return format!("{shown}Ok({at})\n");
        }
        if m == 7 {
            return format!("{shown}Error(Seven)\n");
        }
        sum += m;
    }
    format!("{shown}Ok({sum})\n")
}

#[test]
fn deeply_nested_arms_run_as_written() {
    let package = Package::new("nested-matches", &source());
    // The program's name is its one argument.
    let expected = NUMBERS.map(|number| walked(number + 1)).concat();
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {stderr}");
        assert_eq!(stdout, expected, "{target}");
    }
}
