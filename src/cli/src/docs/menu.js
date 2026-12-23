// On a narrow screen the browser opens the navigation as a popover. A link
// within the page leaves it open, so choosing one closes it.
const navigation = document.getElementById("navigation");
navigation.addEventListener("click", (event) => {
  if (event.target.closest("a")) navigation.hidePopover?.();
});

// The list of pages is folded where it would push down what this page defines,
// unless the page is itself a list of others.
const pages = navigation.querySelector(".pages");
if (pages && navigation.querySelector(".here")) {
  const apart = matchMedia("(width >= 72rem)");
  const fold = () => { pages.open = apart.matches || document.querySelector(".children") !== null; };
  apart.addEventListener("change", fold);
  fold();
}

// A long list starts where this page is in sight.
const current = pages?.querySelector("[aria-current]");
if (current && current.offsetTop > pages.clientHeight - 48) pages.scrollTop = current.offsetTop - pages.clientHeight / 2;
