// Keep the parser's typed calls and let rustc check the format strings.
use serde::Deserialize;
use std::{collections::BTreeMap, env, fmt::Write, fs, path::PathBuf};

#[derive(Deserialize)]
#[serde(untagged)]
enum Argument {
    Required(String),
    Optional(String, String),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    id: String,
    #[serde(default)]
    args: Vec<Argument>,
    example: Option<String>,
    text: String,
    label: Option<String>,
    note: Option<String>,
    help: Option<String>,
}

fn identifier(s: &str) -> &str {
    assert!(
        !s.is_empty() && s.bytes().all(|c| c.is_ascii_lowercase() || c == b'_'),
        "invalid identifier {s}"
    );
    s
}

fn template(text: &str) -> String {
    if text.replace("{{", "").contains('{') || text.replace("}}", "").contains('}') {
        format!("format!({text:?})")
    } else {
        format!("{:?}", text.replace("{{", "{").replace("}}", "}"))
    }
}

impl Entry {
    fn emit(&self, out: &mut String, name: &str, fix: bool) -> std::fmt::Result {
        if let Some(example) = &self.example {
            writeln!(out, "#[doc = {example:?}]")?;
        }
        write!(out, "#[cold]\npub fn {name}(")?;
        for arg in &self.args {
            match arg {
                Argument::Required(key) => write!(out, "{}: &str,", identifier(key))?,
                Argument::Optional(key, _) => write!(out, "{}: Option<&str>,", identifier(key))?,
            }
        }
        let ty = if fix { "Fix" } else { "Message" };
        writeln!(out, ") -> {ty} {{")?;
        for arg in &self.args {
            if let Argument::Optional(key, default) = arg {
                writeln!(out, "let {key} = {key}.unwrap_or({default:?});")?;
            }
        }
        write!(out, "{ty}::new({})", template(&self.text))?;
        for (method, value) in [
            ("label", &self.label),
            ("note", &self.note),
            ("help", &self.help),
        ] {
            if let Some(value) = value {
                assert!(!fix, "a fix only has text: {}", self.id);
                write!(out, ".{method}({})", template(value))?;
            }
        }
        writeln!(out, "\n}}")
    }
}

fn main() {
    println!("cargo:rerun-if-changed=syntax.json");
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut modules = BTreeMap::<_, String>::new();
    let entries: Vec<Entry> =
        serde_json::from_str(include_str!("syntax.json")).expect("syntax.json");
    for entry in entries {
        let (module, name) = entry.id.split_once('.').expect("expected module.function");
        let out = modules.entry(identifier(module).to_owned()).or_default();
        entry
            .emit(out, identifier(name), module == "fixes")
            .unwrap();
    }
    for (module, source) in modules {
        assert!(
            PathBuf::from("src/syntax")
                .join(format!("{module}.rs"))
                .is_file(),
            "unknown syntax module {module}"
        );
        fs::write(dir.join(format!("{module}.rs")), source).unwrap();
    }
}
