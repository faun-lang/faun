// Searches the names in `searchIndex` as they are typed. `/` focuses the
// box, the arrow keys choose a result and Enter opens it.
const root = document.body.dataset.root;
const box = document.querySelector(".search");
const input = document.getElementById("search");
const list = document.getElementById("results");
let shown = [];
let chosen = 0;

function rank(name, query) {
  const lower = name.toLowerCase();
  const last = lower.slice(lower.lastIndexOf(".") + 1);
  if (last === query || lower === query) return 0;
  if (last.startsWith(query)) return 1;
  if (lower.startsWith(query)) return 2;
  return lower.includes(query) ? 3 : -1;
}

function search() {
  const query = input.value.trim().toLowerCase();
  shown = query === "" ? [] : searchIndex
    .map((entry) => [rank(entry[0], query), entry])
    .filter(([found]) => found >= 0)
    .sort((a, b) => a[0] - b[0] || a[1][0].length - b[1][0].length)
    .slice(0, 20)
    .map(([, entry]) => entry);
  chosen = 0;
  list.replaceChildren(...shown.map(([name, path, signature], at) => {
    const item = document.createElement("li");
    const link = document.createElement("a");
    link.href = root + path;
    const title = document.createElement("span");
    title.textContent = name;
    const detail = document.createElement("code");
    detail.textContent = signature;
    link.append(title, detail);
    item.append(link);
    item.classList.toggle("chosen", at === chosen);
    return item;
  }));
  list.hidden = shown.length === 0;
  list.scrollTop = 0;
}

function choose(step) {
  if (shown.length === 0) return;
  chosen = (chosen + step + shown.length) % shown.length;
  [...list.children].forEach((item, at) => item.classList.toggle("chosen", at === chosen));
  list.children[chosen].scrollIntoView({ block: "nearest" });
}

function close() {
  list.hidden = true;
  input.blur();
}

input.addEventListener("input", search);
input.addEventListener("focus", search);
input.addEventListener("keydown", (event) => {
  if (event.key === "ArrowDown") choose(1);
  else if (event.key === "ArrowUp") choose(-1);
  else if (event.key === "Enter" && shown.length > 0) list.children[chosen].firstChild.click();
  else if (event.key === "Escape") close();
  else return;
  event.preventDefault();
});
// Pressing a result keeps the focus in the box, so the list stays open for
// the click. A result on the same page then needs it closed.
list.addEventListener("mousedown", (event) => event.preventDefault());
list.addEventListener("click", close);
box.addEventListener("focusout", (event) => {
  if (!box.contains(event.relatedTarget)) list.hidden = true;
});
document.addEventListener("keydown", (event) => {
  if (event.key === "/" && document.activeElement !== input) {
    event.preventDefault();
    input.focus();
  }
});
