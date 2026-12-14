// On a narrow screen the navigation is a panel that the menu button opens.
// Choosing a link, pressing Escape or tapping beside the panel closes it.
const menu = document.querySelector(".menu");
const panel = document.getElementById("navigation");
const backdrop = document.querySelector(".backdrop");

function show(open) {
  panel.classList.toggle("open", open);
  backdrop.hidden = !open;
  menu.setAttribute("aria-expanded", String(open));
}

function close() {
  if (!panel.classList.contains("open")) return;
  show(false);
  menu.focus();
}

menu.addEventListener("click", () => {
  if (panel.classList.contains("open")) return close();
  show(true);
  (panel.querySelector("[aria-current]") || panel.querySelector("a"))?.focus();
});
backdrop.addEventListener("click", close);
panel.addEventListener("click", (event) => {
  if (event.target.closest("a")) show(false);
});
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape") close();
});
matchMedia("(min-width: 901px)").addEventListener("change", () => show(false));
