"""private: apply FAUN_SKIP hooks to a tree"""
import sys
r=sys.argv[1]
def sub(p,*ab):
    t=open(p).read()
    for a,b in ab:
        assert t.count(a)==1,(p,a,t.count(a)); t=t.replace(a,b)
    open(p,'w').write(t)
sub(r+'/crates/machine/src/ir/optimize.rs',("        program = pass(program, machine);\n        watch(name, &program);","        if !skipped(name) { program = pass(program, machine); }\n        watch(name, &program);"),
("        if machine.ample().is_some()\n","        if machine.ample().is_some() && !skipped(name)\n"),
("    if is_written_out {","    if is_written_out && !skipped(\"second\") {"),
("    let accumulated = rewritten(reduced, super::accumulate_if_needed);","    let accumulated = if skipped(\"accumulate\") { reduced } else { rewritten(reduced, super::accumulate_if_needed) };"),
("/// The most times branches are","fn skipped(name: &str) -> bool { std::env::var(\"FAUN_SKIP\").is_ok_and(|skip| skip.split(',').any(|s| s == name)) }\n\n/// The most times branches are"))
sub(r+'/crates/barb/src/optimize.rs',("        transform(program);","        if !std::env::var(\"FAUN_SKIP\").is_ok_and(|skip| skip.split(',').any(|s| s == name)) { transform(program); }"))
sub(r+'/crates/barb/src/solve.rs',("            widen: WIDEN,","            widen: std::env::var(\"FAUN_WIDEN\").map_or(WIDEN, |n| n.parse().unwrap()),"),
("&climbed, NARROWINGS)","&climbed, std::env::var(\"FAUN_NARROW\").map_or(NARROWINGS, |n| n.parse().unwrap()))"))
