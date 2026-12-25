//! A directory of source files for a test, which is removed when dropped. It
//! can also hold the small standard library that the frontend's own tests use.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

/// The number of directories that this process has made. It tells apart two
/// made in the same nanosecond.
static MADE: AtomicUsize = AtomicUsize::new(0);

pub(crate) struct Scratch(pub(crate) PathBuf);

impl Scratch {
    /// Creates a directory with `name`, the process and a count in its name.
    /// Tests can run at the same time, as in nextest, and must not share a
    /// directory, or one would remove it while another uses it.
    pub(crate) fn new(name: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let process = std::process::id();
        let made = MADE.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("faun-{name}-{process}-{made}-{nanos}"));
        fs::create_dir(&root).unwrap();
        Self(root)
    }

    /// Writes `source` to the file `name` and returns its path.
    pub(crate) fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, source).unwrap();
        path
    }

    /// Writes a small standard library and returns its root.
    ///
    /// It has `Bool`, `Order`, `Nat`, `Int`, `U8`, `List`, `Result` and `Str`,
    /// with only the methods that literals, patterns and comparisons need. Its
    /// prelude exports all of them.
    pub(crate) fn standard(&self) -> PathBuf {
        self.write("bool.fn", "export {Bool.*}\nBool : [False, True].(not : Bool -> Bool\nnot(False) -> True\nnot(True) -> False\nand : (Bool, Bool) -> Bool\nand(True, True) -> True\nand(_, _) -> False\nor : (Bool, Bool) -> Bool\nor(False, False) -> False\nor(_, _) -> True)\n");
        self.write("nat.fn", "export {Nat.*}\nNat : [Zero, Succ(Nat)].(add : (Nat, Nat) -> Nat\nadd(0, y) -> y\nadd(Succ(n), y) -> Succ(n.add(y)))\n");
        self.write(
            "int.fn",
            "export {Int.*}\nInt : [Pos(Nat), NegSucc(Nat)].(from_nat : Nat -> Result(Int, [])\nfrom_nat(n) -> Ok(Pos(n))\nneg : Int -> Int\nneg(i) -> i)\n",
        );
        self.write("u8.fn", "export {U8}\nU8 : Nat\n");
        self.write(
            "list.fn",
            "export {List.*}\nList(a) : [Nil, Cons(a, List(a))].(size : List(a) -> Nat\nsize(_) -> 0\nkeep : (List(a), Nat) -> List(a)\nkeep(values, _) -> values\ndrop : (List(a), Nat) -> List(a)\ndrop(values, _) -> values)\n",
        );
        self.write(
            "str.fn",
            "export {Str}\nStr : List(U8).(concat : (Str, Str) -> Str\nconcat(left, _) -> left\nequals : (Str, Str) -> Bool\nequals(_, _) -> False)\n",
        );
        self.write(
            "result.fn",
            "export {Result.*}\nResult(a, e) : [Ok(a), Error(e)]\n",
        );
        self.write(
            "order.fn",
            "export {Order.*}\nOrder : [Lt, Eq, Gt].(lt : Order -> Bool\nlt(Lt) -> True\nlt(_) -> False\nle : Order -> Bool\nle(Gt) -> False\nle(_) -> True\ngt : Order -> Bool\ngt(Gt) -> True\ngt(_) -> False\nge : Order -> Bool\nge(Lt) -> False\nge(_) -> True\neq : Order -> Bool\neq(Eq) -> True\neq(_) -> False\nor : (Order, Order) -> Order\nor(Eq, next) -> next\nor(decided, _) -> decided)\n",
        );
        self.write(
            "prelude.fn",
            "import bool {Bool.*}\nimport order {Order.*}\nimport nat {Nat.*}\nimport int {Int.*}\nimport u8 {U8}\nimport list {List.*}\nimport result {Result.*}\nimport str {Str}\nexport {Bool.*, Order.*, Nat.*, Int.*, U8, List.*, Result.*, Str}\n",
        );
        self.write(
            "faun.fn",
            "package {}\nimport prelude {Bool.*, Order.*, Nat.*, Int.*, U8, List.*, Result.*, Str}\nexport {Bool.*, Order.*, Nat.*, Int.*, U8, List.*, Result.*, Str}\n",
        )
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
