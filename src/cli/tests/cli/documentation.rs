//! Tests of `faun docs`: the standard library's website, and the definitions
//! that a package doesn't export, which stay off its pages.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::support::Package;

fn faun_docs(entry: &Path, output: &Path, options: &[&str]) -> Output {
    let standard = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../library");
    Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("docs")
        .args(options)
        .arg(entry)
        .arg("-o")
        .arg(output)
        .env("FAUN_LIBRARY", &standard)
        .output()
        .unwrap()
}

fn document(entry: &Path, output: &Path, options: &[&str]) {
    let ran = faun_docs(entry, output, options);
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

#[test]
fn documents_standard_library() {
    let scratch = Package::empty("standard-docs");
    let site = scratch.root().join("site");
    let standard = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../library");
    document(&standard.join("faun.fn"), &site, &["--deny-warnings"]);
    let front = read(&site.join("index.html"));
    assert!(front.contains(r#"href="List.html""#));
    assert!(front.contains("<title>Standard library</title>"));
    assert!(front.contains("<h1>Standard library <small>module</small></h1>"));
    assert!(front.contains(r#"placeholder="Search the standard library""#));
    let list = read(&site.join("List.html"));
    assert!(list.contains("<title>List · Standard library</title>"));
    assert!(list.contains(r#"id="map""#));
    assert!(list.contains(r#"<pre class="examples">"#));
    assert!(read(&site.join("combinatorics/index.html")).contains(r#"href="../style.css""#));
    let index = read(&site.join("search-index.js"));
    assert!(index.contains(r#"["List.map","List.html#map","#));
    // The type of `fold_lines!` is on the line below its name.
    assert!(index.contains(r#""host/Stdin.html#fold_lines!","(Stdin, s, "#));
    assert!(index.contains("List(a) -> a where a.zero : a & a.add : (a, a) -> a"));
    assert!(index.contains(
        "Hashable(a) = where a.equals : (a, a) -> Bool & a.hash_into : (a, Mixer) -> Mixer"
    ));
    assert!(list.contains(r#"popovertarget="navigation""#));
    let within_host = r#"<li class="within"><a href="../host/Reader.html">Reader</a></li>"#;
    assert!(list.contains(r#"<li><a href="host/index.html">host</a></li>"#));
    assert!(!list.contains(r#"<li class="within">"#));
    assert!(read(&site.join("host/Host.html")).contains(within_host));
    assert!(list.contains(r##"<h3>Constants</h3><ul class="constant"><li><a href="#empty">"##));
    assert!(list.contains(r##"<h3>Functions</h3><ul class="function"><li><a href="#range">"##));
    assert!(list.contains(r##"<h3>Methods</h3><ul class="method"><li><a href="#size">"##));
    assert!(index.contains(r#"["Host.try_run_stdin!","host/Host.html#try_run_stdin!","#));
    assert!(read(&site.join("host/index.html")).contains("x86-64 Linux"));
    assert!(
        !list.contains(r#"class="home""#),
        "no home link unless asked"
    );
}

#[test]
fn parameters_shadow_bare_links_but_not_qualified_ones() {
    let scratch = Package::empty("parameter-docs");
    let entry = scratch.write(
        "boxes.fn",
        "export {Box}
Box : [Box(Nat)].(
  # The number in the box.
  count : Box -> Nat
  count(Box(n)) -> n

  # Adds `count` to the number.
  #
  # See `count` and `Box.count`.
  add : (Box, Nat) -> Nat
  add(Box(n), count) -> n + count
)
",
    );
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    let page = read(&site.join("Box.html"));
    assert!(page.contains("Adds <code>count</code>"));
    assert!(page.contains(
        r#"See <code>count</code> and <a href="Box.html#count"><code>Box.count</code></a>"#
    ));
}

#[test]
fn links_each_page_to_the_home_given() {
    let scratch = Package::empty("home-docs");
    let entry = scratch.write("boxes.fn", BOXES);
    let site = scratch.root().join("site");
    document(&entry, &site, &["--home-url", "https://faun-lang.org/"]);
    let link = r#"<a class="home" href="https://faun-lang.org/">faun-lang.org</a>"#;
    assert!(read(&site.join("index.html")).contains(link));
    assert!(read(&site.join("Box.html")).contains(link));
}

const BOXES: &str = "# Boxes.\n\nexport {Box, wrap}\n\nBox : [Box(Nat)].(\n  \
     # The number inside.\n  get : Box -> Nat\n  get(Box(n)) -> n\n  \
     expect wrap(3).get() == 3\n\n  # Twice what `get` returns.\n  twice : Box -> Nat\n  \
     twice(box) -> box.get() * 2\n)\n\n# A box around `n`.\nwrap : Nat -> Box\n\
     wrap(n) -> Box(helper(n))\n\nhelper : Nat -> Nat\nhelper(n) -> n\n";

#[test]
fn shows_only_what_the_package_exports() {
    let scratch = Package::empty("sealed-docs");
    let entry = scratch.write("boxes.fn", BOXES);
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    assert!(
        !site.join("host").exists(),
        "the host is the standard library's"
    );
    let index = read(&site.join("index.html"));
    assert!(index.contains(r#"id="wrap""#));
    assert!(!index.contains(r#"id="helper""#));
    let page = read(&site.join("Box.html"));
    assert!(page.contains(r#"id="get""#));
    assert!(
        !page.contains("Box(Nat)"),
        "a sealed type hides its constructors"
    );
    assert!(page.contains(r#"<a href="Box.html#get"><code>get</code></a>"#));
}

#[test]
fn writes_every_file_its_pages_load() {
    let scratch = Package::empty("shared-docs");
    let entry = scratch.write("boxes.fn", BOXES);
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    let page = read(&site.join("index.html"));
    let style = read(&site.join("style.css"));
    let loaded: Vec<&str> = page
        .split("src=\"")
        .skip(1)
        .chain(page.split("rel=\"stylesheet\" href=\"").skip(1))
        .chain(style.split("url(").skip(1))
        .filter_map(|rest| rest.split(['"', ')']).next())
        .collect();
    assert!(loaded.contains(&"theme.js"), "{loaded:?}");
    assert!(
        loaded.contains(&"fonts/iAWriterMonoS-Regular.woff2"),
        "{loaded:?}"
    );
    for path in loaded {
        assert!(site.join(path).is_file(), "{path}");
    }
    assert!(read(&site.join("fonts/LICENSE.md")).contains("SIL Open Font License"));
}

#[test]
fn folds_the_source_where_it_has_no_link() {
    let scratch = Package::empty("folded-docs");
    let entry = scratch.write("boxes.fn", BOXES);
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    let page = read(&site.join("Box.html"));
    let fold = r#"<details class="source"><summary title="Source">boxes.fn:7</summary>"#;
    assert!(page.contains(fold), "{page}");
    assert!(page.contains(r#"twice(box) <span class="arrow">-&gt;</span> box.get()"#));
    assert!(!page.contains(r#"<a class="source""#));
}

#[test]
fn links_each_definition_to_its_lines() {
    let scratch = Package::empty("linked-docs");
    let entry = scratch.write("boxes.fn", BOXES);
    let site = scratch.root().join("site");
    let url = "https://example.com/boxes/blob/v1.0.0/";
    document(&entry, &site, &["--source-url", url]);
    let page = read(&site.join("Box.html"));
    let link = r#"<a class="source" href="https://example.com/boxes/blob/v1.0.0/boxes.fn#L7-L8" title="Source">boxes.fn:7</a>"#;
    assert!(page.contains(link), "{page}");
    assert!(
        !page.contains(r#"<details class="source""#),
        "the link is the one way there"
    );
    assert!(read(&site.join("index.html")).contains("boxes.fn#L17-L18"));
}

#[test]
fn warns_of_public_definitions_without_comments() {
    let scratch = Package::empty("bare-docs");
    let entry = scratch.write(
        "bare.fn",
        "export {one}\n\none : Nat\none = helper\n\nhelper : Nat\nhelper = 1\n",
    );
    let site = scratch.root().join("site");
    let warned = faun_docs(&entry, &site, &[]);
    let stderr = String::from_utf8_lossy(&warned.stderr);
    assert!(warned.status.success(), "{stderr}");
    assert!(stderr.contains("`one` has no comment"), "{stderr}");
    assert!(
        !stderr.contains("`helper`"),
        "a private definition needs none"
    );
    let denied = faun_docs(&entry, &site, &["--deny-warnings"]);
    assert!(!denied.status.success());
}

#[test]
fn warns_of_a_module_comment_without_a_blank_line() {
    let scratch = Package::empty("header-docs");
    let source = "# Boxes.\nexport {Box}\n\n# A box.\nBox : [Box(Nat)].(\n  \
         equals : (Box, Box) -> Bool\n)\n";
    let entry = scratch.write("boxes.fn", source);
    let site = scratch.root().join("site");
    let warned = faun_docs(&entry, &site, &[]);
    let stderr = String::from_utf8_lossy(&warned.stderr);
    assert!(
        stderr.contains("the comment above this line is not in the documentation"),
        "{stderr}"
    );
    assert!(
        !stderr.contains("`Box.equals`"),
        "a derived method needs none"
    );
}

#[test]
fn shows_the_inferred_type_of_a_definition_without_a_signature() {
    let scratch = Package::empty("inferred-docs");
    let entry = scratch.write(
        "inferred.fn",
        "export {twice, largest, one}\n\n# Applies a function twice.\n\
         twice(f, x) -> f(f(x))\n\n# Returns the larger.\n\
         largest(a, b) -> if a.compare(b).gt() then a else b\n\n# One.\none = Nat.add(0, 1)\n",
    );
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    let index = read(&site.join("index.html"));
    assert!(
        index.contains(
            r##"<code><a class="name" href="#twice">twice</a> : (a <span class="arrow">-&gt;</span> a, a) <span class="arrow">-&gt;</span> a</code>"##
        ),
        "{index}"
    );
    assert!(
        index.contains(
            r#"largest</a> : (a, a) <span class="arrow">-&gt;</span> a <span class="keyword">where</span> a.compare : (a, a) <span class="arrow">-&gt;</span> <span class="type">Order</span>"#
        ),
        "{index}"
    );
    assert!(
        index.contains(r#"one</a> : <span class="type">Nat</span></code>"#),
        "a value's type is its result's: {index}"
    );
}

const LINUX_SHAPES: &str = "# Shapes.\n#\n# Drawn in a window.\n\n\
    export {Shape.*, Window, area}\n\n\
    # A shape.\nShape : {\n  # In pixels.\n  width: Nat,\n  height: Nat,\n  depth: Nat,\n}.(\n  \
    # The same shape, shown again.\n  again : Shape -> Shape\n  again(shape) -> shape\n\n  \
    # The shape in a window.\n  shown : Shape -> Window\n  shown(shape) -> Window(shape)\n)\n\n\
    # A window.\nWindow : [Window(Shape)].(\n  \
    # The shape within.\n  shape : Window -> Shape\n  shape(Window(shape)) -> shape\n)\n\n\
    # How much a shape covers.\narea : Shape -> Nat\narea(shape) -> shape.width * shape.height\n";

const WASI_SHAPES: &str = "# Shapes.\n#\n# Printed as text.\n\n\
    export {Shape.*, area}\n\n\
    # A shape.\nShape : {\n  # In pixels.\n  width: Nat,\n  height: Nat,\n}.(\n  \
    # The same shape, shown again.\n  again : Shape -> Shape\n  again(shape) -> shape\n)\n\n\
    # How much a shape covers.\narea : Shape -> Nat\narea(shape) -> shape.width * shape.height\n";

/// Builds the website of a package that has a root module for each of two
/// targets. The modules are given out of order.
fn document_shapes(scratch: &Package) -> PathBuf {
    let linux = scratch.write("linux/shapes.fn", LINUX_SHAPES);
    let wasi = scratch.write("wasi/shapes.fn", WASI_SHAPES);
    let site = scratch.root().join("site");
    let first = ["--target", "wasm32-wasi", wasi.to_str().unwrap()];
    document(
        &linux,
        &site,
        &[&first[..], &["--target", "x86_64-linux"]].concat(),
    );
    site
}

#[test]
fn joins_the_root_modules_of_several_targets() {
    let scratch = Package::empty("joined-docs");
    let site = document_shapes(&scratch);
    let linux = r#"<span class="targets">Linux</span>"#;
    let both = r#"<span class="targets">Linux · WASI</span>"#;
    let index = read(&site.join("index.html"));
    assert!(index.contains(&format!("<h1>shapes <small>module</small></h1>{both}")));
    let comment = format!(
        r#"<p>Shapes.</p><div class="only">{linux}<p>Drawn in a window.</p></div><div class="only"><span class="targets">WASI</span><p>Printed as text.</p></div>"#
    );
    assert!(index.contains(&comment), "{index}");
    assert!(index.contains(&format!("<p>A shape.</p></div>{both}</dd>")));
    assert!(index.contains(&format!("<p>A window.</p></div>{linux}</dd>")));
    assert_eq!(index.matches(r#"id="area""#).count(), 1);

    let shape = read(&site.join("Shape.html"));
    assert!(shape.contains(&format!("<h1>Shape <small>type</small></h1>{both}")));
    let depth = format!(r#"<span class="only">{linux}  depth: "#);
    assert!(shape.contains(&depth), "{shape}");
    assert_eq!(shape.matches("In pixels.").count(), 1);
    let (_, methods) = shape.split_once("<h2>Methods</h2>").unwrap();
    let (again, shown) = methods.split_once(r#"id="shown""#).unwrap();
    assert!(!again.contains("targets"), "{again}");
    assert!(shown.contains(linux), "{shown}");
    assert!(read(&site.join("Window.html")).contains(&format!("</h1>{linux}")));
}

#[test]
fn names_no_target_where_there_is_one() {
    let scratch = Package::empty("one-target-docs");
    let entry = scratch.write("shapes.fn", LINUX_SHAPES);
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    assert!(!read(&site.join("index.html")).contains("targets"));
    assert!(!read(&site.join("Shape.html")).contains("targets"));
}

#[test]
fn a_target_has_one_root_module() {
    let scratch = Package::empty("doubled-docs");
    let entry = scratch.write("shapes.fn", LINUX_SHAPES);
    let twice = ["--target", "x86_64-linux", entry.to_str().unwrap()];
    let options = [&twice[..], &twice[..2]].concat();
    let ran = faun_docs(&entry, &scratch.root().join("site"), &options);
    assert!(!ran.status.success());
    let stderr = String::from_utf8_lossy(&ran.stderr);
    assert!(
        stderr.contains("two root modules are for x86_64-linux"),
        "{stderr}"
    );
}

#[test]
fn groups_types_under_the_comments_of_an_export_list() {
    let scratch = Package::empty("grouped-docs");
    let entry = scratch.write(
        "shapes.fn",
        "export {\n  Point,\n  # Flat shapes\n  Circle, # and ovals\n  Square,\n  \
         # Solid shapes,\n  # with a volume\n  Ball,\n}\n\n\
         # A place.\nPoint = Nat\n\n# Round.\nCircle = Nat\n\n\
         # Even.\nSquare = Nat\n\n# Round.\nBall = Nat\n",
    );
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    let index = read(&site.join("index.html"));
    let navigation = r#"<li><a href="Point.html">Point</a></li></ul><h3>Flat shapes</h3><ul><li><a href="Circle.html">Circle</a></li><li><a href="Square.html">Square</a></li></ul><h3>Solid shapes, with a volume</h3><ul><li><a href="Ball.html">Ball</a></li></ul>"#;
    assert!(index.contains(navigation), "{index}");
    let headings: Vec<&str> = index
        .split("<h2>")
        .filter_map(|rest| rest.split_once("</h2><dl").map(|(heading, _)| heading))
        .collect();
    assert_eq!(
        headings,
        ["Types", "Flat shapes", "Solid shapes, with a volume"]
    );
}

#[test]
fn shows_code_in_a_comment_as_code() {
    let scratch = Package::empty("code-docs");
    let entry = scratch.write(
        "greeting.fn",
        "export {greet!}\n\nimport faun.host {Host}\n\n# Greets.\n#\n# ```faun\n\
         # main!(host) -> (\n#   greet!(host)\n#\n#   host.exit!(0)\n# )\n# ```\n\
         greet! : Host => {}\ngreet!(host) -> host.println!(\"Hello\")\n",
    );
    let site = scratch.root().join("site");
    document(&entry, &site, &[]);
    let index = read(&site.join("index.html"));
    let (_, code) = index
        .split_once(r#"<p>Greets.</p><pre class="examples"><code>"#)
        .unwrap();
    let (code, _) = code.split_once("</code></pre>").unwrap();
    assert!(
        code.contains(r#"<span class="effect">greet!</span>(host)"#),
        "{code}"
    );
    assert!(code.contains("(host)\n\n  host."), "{code}");
    assert!(!index.contains("```"));
}
