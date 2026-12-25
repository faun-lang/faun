const $ = (id) => document.getElementById(id);
const canvas = $("canvas");
const paper = canvas.getContext("2d");
const side = 64;
const home = { x: -0.6, y: 0, scale: 0.0042 };

let socket = null;
let view = { ...home };
let look = 0;

// 0 is inside the set. Outside, neighbouring numbers have neighbouring colours.
const colours = new Uint32Array(256);
for (let n = 1; n < 256; n++) {
  const wave = (shift) => Math.round(128 + 118 * Math.cos(6.2832 * (n / 64 + shift)));
  const fade = Math.min(1, n / 12);
  const [r, g, b] = [wave(0.62), wave(0.5), wave(0.36)].map((c) => c * fade);
  colours[n] = (255 << 24) | (b << 16) | (g << 8) | r;
}
colours[0] = (255 << 24) | (22 << 16) | (16 << 8) | 12;

function drawTile(data) {
  const [number, column, row] = data;
  if (number !== look % 256) return;
  const tile = paper.createImageData(side, side);
  const pixels = new Uint32Array(tile.data.buffer);
  for (let i = 0; i < side * side; i++) pixels[i] = colours[data[i + 3]];
  paper.putImageData(tile, column * side, row * side);
}

// Asks for a view, and shows the last one stretched to it until the tiles come.
function lookAt(next) {
  if (!socket || socket.readyState !== WebSocket.OPEN) return;
  const ratio = view.scale / next.scale;
  const left = canvas.width / 2 + ((view.x - next.x) / next.scale) - (canvas.width / 2) * ratio;
  const top = canvas.height / 2 + ((view.y - next.y) / next.scale) - (canvas.height / 2) * ratio;
  const last = document.createElement("canvas");
  last.width = canvas.width;
  last.height = canvas.height;
  last.getContext("2d").drawImage(canvas, 0, 0);
  paper.fillStyle = "#0c1016";
  paper.fillRect(0, 0, canvas.width, canvas.height);
  paper.drawImage(last, left, top, canvas.width * ratio, canvas.height * ratio);
  view = next;
  look += 1;
  $("drawn").textContent = "Drawing…";
  const numbers = [view.x, view.y, view.scale].map((n) => n.toFixed(18));
  socket.send(`look ${numbers.join(" ")} ${canvas.width} ${canvas.height}`);
}

canvas.addEventListener("click", (event) => {
  const box = canvas.getBoundingClientRect();
  const x = ((event.clientX - box.left) / box.width - 0.5) * canvas.width;
  const y = ((event.clientY - box.top) / box.height - 0.5) * canvas.height;
  const scale = Math.max(view.scale / 3, 1e-16);
  lookAt({ x: view.x + x * (view.scale - scale), y: view.y + y * (view.scale - scale), scale });
});
canvas.addEventListener("keydown", (event) => {
  if (event.key === "Enter") lookAt({ ...view, scale: Math.max(view.scale / 3, 1e-16) });
});
$("out").addEventListener("click", () => lookAt({ ...view, scale: Math.min(view.scale * 3, home.scale * 3) }));
$("home").addEventListener("click", () => lookAt({ ...home }));

function show(name, text) {
  const list = $("said");
  const isAtEnd = list.scrollHeight - list.scrollTop - list.clientHeight < 40;
  const item = document.createElement("li");
  if (name) {
    const who = document.createElement("b");
    who.textContent = name;
    item.append(who, text);
  } else {
    item.className = "note";
    item.textContent = text;
  }
  list.append(item);
  while (list.children.length > 300) list.firstChild.remove();
  if (isAtEnd) list.scrollTop = list.scrollHeight;
}

function heard(message) {
  switch (message.kind) {
    case "said": return show(message.name, message.text);
    case "joined": return show(null, `${message.name} came in`);
    case "left": return show(null, `${message.name} left`);
    case "drawn":
      $("drawn").textContent = `Drawn in ${message.took} ms on ${message.cores} processors`;
      return;
    case "state":
      for (const name of ["people", "requests", "tiles", "written"]) $(name).textContent = message[name];
      $("pulse").textContent = message.pulse === null ? "–" : `${message.pulse} ms`;
  }
}

function connect() {
  socket = new WebSocket(`ws://${location.host}/live`);
  socket.binaryType = "arraybuffer";
  socket.onopen = () => {
    $("link").textContent = "Connected";
    $("link").className = "";
    $("said").replaceChildren();
    look = 0;
    lookAt({ ...view });
  };
  socket.onmessage = ({ data }) =>
    typeof data === "string" ? heard(JSON.parse(data)) : drawTile(new Uint8Array(data));
  socket.onclose = () => {
    $("link").textContent = "The server has gone. Trying again…";
    $("link").className = "off";
    setTimeout(connect, 1000);
  };
}

$("form").addEventListener("submit", (event) => {
  event.preventDefault();
  const text = $("text").value.trim();
  if (text && socket.readyState === WebSocket.OPEN) socket.send(`say ${text}`);
  $("text").value = "";
});

connect();
