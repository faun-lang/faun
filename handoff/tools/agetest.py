"""agetest.py FOLDER : from a Faun checkout, add a test that runs every program of FOLDER through each interpreter.
Then `cargo test -p faun-fuzz ages -- --nocapture | grep AGE`, and `git checkout src/fuzz`."""
import sys
p='src/fuzz/src/reference.rs'
s=open(p).read()
i=s.rindex('}')
s=s[:i]+'''
    #[test]
    fn ages() {
        prepare();
        for entry in std::fs::read_dir("FOLDER").unwrap() {
            let path = entry.unwrap().path();
            for size in [0, 1, 4, 7, 17] {
                let Ok(lowered) = lower(&path) else { println!("AGE {} not lowered", path.display()); continue };
                let limits = Limits { fuel: 10_000_000, output: Limits::OUTPUT };
                for schedule in [Schedule::Skipped, Schedule::Run, Schedule::RunAt32] {
                    let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&lowered, schedule, size, limits)));
                    let said = match got { Ok(Evaluated { observation, live, .. }) => format!("{observation:.150} live {live:?}"), Err(_) => "panicked".into() };
                    println!("AGE {} {size} {schedule:?} {}", path.file_name().unwrap().to_string_lossy(), said.replace('\\n', " ").chars().take(260).collect::<String>());
                }
            }
        }
    }
}
'''
open(p,'w').write(s.replace('FOLDER', sys.argv[1]))
