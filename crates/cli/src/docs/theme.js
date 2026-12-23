// The theme: the system's, light or dark. style.css reads a choice from
// data-theme on the root. This runs before the page is drawn, so that a choice
// made earlier does not flash the other theme first.

(() => {
  const THEMES = ["system", "light", "dark"];
  const root = document.documentElement;
  // What works only with scripts is styled by this.
  root.classList.add("js");

  // What was chosen before, or the system's where storage can't be read.
  function stored() {
    try {
      const theme = localStorage.getItem("faun:theme");
      if (THEMES.includes(theme)) return theme;
    } catch {}
    return "system";
  }

  function apply(theme) {
    if (theme === "system") delete root.dataset.theme;
    else root.dataset.theme = theme;
  }

  let theme = stored();
  apply(theme);

  document.addEventListener("DOMContentLoaded", () => {
    const button = document.querySelector(".theme");
    // The button shows the theme in force by its icon, and names it.
    const show = () => {
      button.dataset.theme = theme;
      button.title = `Theme: ${theme}`;
      button.setAttribute("aria-label", `Theme: ${theme}`);
    };
    button.hidden = false;
    show();
    button.addEventListener("click", () => {
      theme = THEMES[(THEMES.indexOf(theme) + 1) % THEMES.length];
      apply(theme);
      show();
      try {
        localStorage.setItem("faun:theme", theme);
      } catch {}
    });
  });
})();
