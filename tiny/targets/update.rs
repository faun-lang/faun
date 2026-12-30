//! Change a list in place. If something else refers to the list, or if it has no
//! room, code after the function calls the routine.
use super::{Code, Loc, RESULT};
use faun_tiny::ssa::{Constants, Host, Val};

impl Code {
    /// The constant says how to count the items and, from bit 2, how many bytes one
    /// takes.
    pub(super) fn update(&mut self, op: Host, v: Val, args: &[Val], constants: Constants) {
        let more = i32::from(constants[0].unwrap_or(0));
        let home = self.homes.loc(v);
        let to = Self::source(home, RESULT);
        // The other operands are still needed after the list is in its new home.
        self.homes.occupy(home);
        let mut operands = [Loc::None; 3];
        for (loc, &x) in operands[1..].iter_mut().zip(&args[1..]) {
            *loc = self.homes.read(x, 0);
        }
        self.homes.release(home);
        operands[0] = self.homes.read(args[0], home.register().unwrap_or(0));
        let end = self.position();
        let mut tests = [0; 3];
        match op {
            Host::SetWord => {
                tests[1] = self.set_item((v, args[1]), args[2], more & 3);
                tests[2] = self.check_bound(to, operands[1]);
            }
            Host::Append => {
                if more & 3 == 1 {
                    self.manage(to);
                }
                self.add_one(to);
                // Before the first item come the size, the count and the length.
                let stride = more >> 2;
                tests[1] = self.check_room(to, operands[1], stride, 24 + stride);
            }
            _ => {}
        }
        tests[0] = self.check_private(to);
        self.copy(home, Loc::Reg(to));
        self.copy(Loc::Reg(to), operands[0]);
        self.leave_with(op, operands, home, end, &tests, more);
    }

    /// Write over an item. Return the test for one that has to be released.
    fn set_item(&mut self, (list, at): (Val, Val), item: Val, mode: i32) -> usize {
        self.store((list, at, 0), item);
        match mode {
            1 => {
                self.manage(self.input(list, RESULT));
                self.check_empty(list, at)
            }
            2 => {
                self.drop_slot(list, at, 0);
                0
            }
            _ => 0,
        }
    }
}
