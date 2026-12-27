const button = document.querySelector(".menu");
const nav = document.getElementById("nav");

const show = (open) => {
  button.setAttribute("aria-expanded", String(open));
  nav.classList.toggle("open", open);
};

button.addEventListener("click", () => show(!nav.classList.contains("open")));
nav.addEventListener("click", () => show(false));
document.addEventListener("keydown", (event) => {
  if (event.key !== "Escape" || !nav.classList.contains("open")) return;
  show(false);
  button.focus();
});
