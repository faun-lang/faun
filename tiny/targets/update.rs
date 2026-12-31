//! Change a list in place. If something else refers to the list, or if it has no
//! room, code after the function calls the routine.
use super::{Code, Loc, RESULT, RESULTS};
use faun_tiny::ssa::{Constants, Host, Val};

impl Code {
    /// Swap only needs the stride. Other updates keep it above the two bits
    /// that say how to count the items.
    pub(super) fn update(&mut self, op: Host, v: Val, args: &[Val], constants: Constants) {
        let more = i32::from(constants[0].or(constants[1]).unwrap());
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
            Host::Swap => {
                // Keep both addresses in scratch registers. The floating point
                // registers move whole words, including pointers, unchanged.
                let left = RESULT;
                let right = RESULTS[1].register().unwrap();
                for offset in (8..=more).step_by(8) {
                    let a = Self::memory_at(left, offset);
                    let b = Self::memory_at(right, offset);
                    self.write_item(Loc::Double(1), a, 8);
                    self.write_item(Loc::Double(0), b, 8);
                    self.load(Loc::Double(1), b, 8);
                    self.load(Loc::Double(0), a, 8);
                }
                self.item_address(to, operands[2], more, right);
                self.item_address(to, operands[1], more, left);
                tests[2] = self.check_bound(to, operands[2]);
                tests[1] = self.check_bound(to, operands[1]);
            }
            Host::SetWord => {
                self.store((v, args[1], 0), args[2], None);
                let items = more & 3;
                if items == 1 {
                    self.drop_pointer(v, args[1]);
                    self.manage(to);
                } else if items == 2 {
                    self.drop_slot(v, args[1], 0);
                }
                tests[1] = self.check_bound(to, operands[1]);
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
}
