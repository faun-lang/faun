f='src/machine/src/ir/prune.rs'; s=open(f).read()
a="    source.region(body).termination != Termination::Ends\n        && "
assert a in s
s=s.replace(a,"""    static OLD: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let old = *OLD.get_or_init(|| std::env::var_os("KNOB_OLD").is_some());
    let t = source.region(body).termination;
    (if old { t == Termination::MayHang } else { t != Termination::Ends }) && """)
open(f,'w').write(s)
f='src/barb/src/facts.rs'; s=open(f).read()
a="self.returns.get(id.index()).copied().unwrap_or(false)"
assert a in s
s=s.replace(a,a+""" || {
            static ALL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            *ALL.get_or_init(|| std::env::var_os("KNOB_ALL").is_some())
        }""")
open(f,'w').write(s)
