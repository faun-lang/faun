"""switches.py ROOT: an example of putting environment switches (FAUN_X=letters, each turning one change off) in a tree, so that one build measures every change by itself. Its edits fit branch loops-held; never commit them."""
import sys
R=sys.argv[1]+'/crates/'
X=lambda c:"std::env::var(\"FAUN_X\").is_ok_and(|x| x.contains('%s'))"%c
def sub(p,a,b):
    s=open(R+p).read(); assert s.count(a)==1,(p,s.count(a),a); open(R+p,'w').write(s.replace(a,b))
m='machine/src/ir/'
a="pub(super) fn arm_sums(source: &Program, word_bits: u16) -> Option<Program> {\n"
sub(m+'arm_sums.rs',a,a+"    if %s {\n        return None;\n    }\n"%X('a'))
a="        let &[result] = results else { return false };\n"
sub(m+'simplify/bits.rs',a,a+"        if %s {\n            return false;\n        }\n"%X('b'))
sub(m+'choices.rs',"                if program.constant_value(other).is_some() {","                if %s || program.constant_value(other).is_some() {"%X('c'))
sub(m+'choices.rs',"            read(condition)\n                ||","            !%s && read(condition)\n                || !%s &&"%(X('c'),X('c')))
sub(m+'lower/demand.rs',"        word >= NARROWEST_SIGNED && ctors.len() == 2","        !%s && word >= NARROWEST_SIGNED && ctors.len() == 2"%X('s'))
sub(m+'unroll.rs',"self.written <= MOST_WRITTEN || pays(self.turned);","self.written <= MOST_WRITTEN || (!%s && pays(self.turned));"%X('u'))
a="        Some(rows) => division::carry"
sub(m+'counters.rs',a,"        Some(rows) if %s => rows,\n"%X('g')+a)
a="        let Choice { test, yes, no } = self.scalar_choice(source, value)?;\n        let (mut test"
sub(m+'simplify/float_order.rs',a,"        if %s {\n            return None;\n        }\n"%X('k')+a)
a="    let (at, cost) = match guard.costs {\n"
sub('barb/src/inline.rs',a,"    if %s {\n        return None;\n    }\n"%X('p')+a)
a="        // Making a bit of a comparison costs what the branch on it does.\n"
sub(m+'simplify/bits.rs',a,"        if %s {\n            return None;\n        }\n"%X('n')+a)
