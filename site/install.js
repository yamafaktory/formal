const box = document.querySelector(".install");
const tabs = [...box.querySelectorAll('[role="tab"]')];
const copy = box.querySelector(".copy");
const status = box.querySelector(".copied");
let clear;

const select = (tab) => {
  for (const other of tabs) {
    const chosen = other === tab;
    other.setAttribute("aria-selected", String(chosen));
    other.tabIndex = chosen ? 0 : -1;
    document.getElementById(other.getAttribute("aria-controls")).hidden = !chosen;
  }
  tab.focus();
};

const KEYS = {
  ArrowRight: (i) => i + 1,
  ArrowLeft: (i) => i - 1,
  Home: () => 0,
  End: () => tabs.length - 1,
};

for (const tab of tabs) {
  tab.addEventListener("click", () => select(tab));
  tab.addEventListener("keydown", (event) => {
    const move = KEYS[event.key];
    if (!move) return;
    event.preventDefault();
    select(tabs[(move(tabs.indexOf(tab)) + tabs.length) % tabs.length]);
  });
}

copy.addEventListener("click", async () => {
  const shown = box.querySelector('[role="tabpanel"]:not([hidden])');
  try {
    await navigator.clipboard.writeText(shown.textContent);
    status.textContent = "Copied";
  } catch {
    status.textContent = "Select the text to copy it";
  }
  clearTimeout(clear);
  clear = setTimeout(() => {
    status.textContent = "";
  }, 1600);
});
