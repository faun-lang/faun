// On a narrow screen the browser opens the navigation as a popover. A link
// within the page leaves it open, so choosing one closes it.
const navigation = document.getElementById("navigation");
navigation.addEventListener("click", (event) => {
  if (event.target.closest("a")) navigation.hidePopover?.();
});
