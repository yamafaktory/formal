import * as THREE from "three";

const TAUPE = new THREE.Color("#a29587");
const OLIVE = new THREE.Color("#846c5b");
const TAU = Math.PI * 2;
const still = matchMedia("(prefers-reduced-motion: reduce)").matches;

const V = (x, y, z = 0) => new THREE.Vector3(x, y, z);
const X = V(1, 0, 0);
const Y = V(0, 1, 0);
const Z = V(0, 0, 1);

class Pen {
  constructor() {
    this.taupe = [];
    this.olive = [];
  }

  seg(a, b, olive) {
    (olive ? this.olive : this.taupe).push(a.x, a.y, a.z, b.x, b.y, b.z);
  }

  path(points, olive) {
    for (let i = 0; i + 1 < points.length; i++) this.seg(points[i], points[i + 1], olive);
  }

  line(a, b, olive, n = 24) {
    const points = [];
    for (let i = 0; i <= n; i++) points.push(a.clone().lerp(b, i / n));
    this.path(points, olive);
  }

  circle(center, r, olive, u = X, v = Y, n = 160) {
    const points = [];
    for (let i = 0; i <= n; i++) {
      const t = (i / n) * TAU;
      points.push(center.clone().addScaledVector(u, r * Math.cos(t)).addScaledVector(v, r * Math.sin(t)));
    }
    this.path(points, olive);
  }
}

function segments(values, color, opacity) {
  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute("position", new THREE.Float32BufferAttribute(values, 3));
  const material = new THREE.LineBasicMaterial({ color, transparent: true, opacity });
  const lines = new THREE.LineSegments(geometry, material);
  lines.userData.total = values.length / 3;
  return lines;
}

function dot(r = 0.03) {
  return new THREE.Mesh(
    new THREE.CircleGeometry(r, 24),
    new THREE.MeshBasicMaterial({ color: OLIVE, side: THREE.DoubleSide }),
  );
}

function trail(group, n = 2) {
  const geometry = new THREE.BufferGeometry().setFromPoints(Array.from({ length: n }, () => V(0, 0)));
  const line = new THREE.Line(geometry, new THREE.LineBasicMaterial({ color: OLIVE }));
  group.add(line);
  return (points) => {
    geometry.setFromPoints(points);
    geometry.setDrawRange(0, points.length);
  };
}

const ease = (s) => s * s * (3 - 2 * s);

function torus(group) {
  const pen = new Pen();
  const n = 36;
  for (let k = 0; k < n; k++) {
    const phi = (k / n) * TAU;
    const u = V(Math.cos(phi), 0, Math.sin(phi));
    pen.circle(u.clone().multiplyScalar(0.5), 0.5, false, u, Y, 120);
  }
  pen.circle(V(0, 0, 0), 1, true, X, Z);
  pen.circle(V(0, 0, 0), 0.5, true, X, Z);
  pen.line(V(0, -1.2, 0), V(0, 1.2, 0), true);
  group.rotation.x = 0.42;
  const runner = dot(0.035);
  const path = trail(group, 49);
  group.add(runner);
  const meridian = (k, s) => {
    const phi = (k / n) * TAU;
    const u = V(Math.cos(phi), 0, Math.sin(phi));
    const a = s * TAU;
    return u.clone().multiplyScalar(0.5 + 0.5 * Math.cos(a)).addScaledVector(Y, 0.5 * Math.sin(a));
  };
  return {
    pen,
    tick(t) {
      const k = Math.floor(t / 4) * 5;
      const s = ease((t / 4) % 1);
      runner.position.copy(meridian(k, s));
      path(Array.from({ length: 49 }, (_, i) => meridian(k, (s * i) / 48)));
      group.rotation.y = t * 0.12;
      group.rotation.z = Math.sin(t * 0.2) * 0.08;
    },
  };
}

function seed(group) {
  const pen = new Pen();
  pen.circle(V(0, 0, 0), 0.5, true);
  for (let k = 0; k < 6; k++) {
    const a = (k / 6) * TAU + Math.PI / 2;
    pen.circle(V(0.5 * Math.cos(a), 0.5 * Math.sin(a)), 0.5, false);
  }
  pen.circle(V(0, 0, 0), 1, true);
  for (const offset of [Math.PI / 2, -Math.PI / 2]) {
    const corners = [0, 1, 2, 3].map((k) => V(Math.cos(offset + (k * TAU) / 3), Math.sin(offset + (k * TAU) / 3)));
    for (let i = 0; i < 3; i++) pen.line(corners[i], corners[i + 1], false);
  }
  const petals = Array.from({ length: 6 }, (_, k) => {
    const a = (k / 6) * TAU + Math.PI / 2;
    return V(0.5 * Math.cos(a), 0.5 * Math.sin(a));
  });
  const chord = trail(group, 3);
  const ends = [dot(), dot()];
  group.add(...ends);
  return {
    pen,
    tick(t) {
      const k = Math.floor(t / 1.6) % 6;
      const a = petals[k];
      const b = petals[(k + 2) % 6];
      chord([a, V(0, 0), b]);
      ends[0].position.copy(a);
      ends[1].position.copy(b);
      group.rotation.z = t * 0.05;
      group.rotation.x = Math.sin(t * 0.3) * 0.5;
      group.rotation.y = Math.cos(t * 0.23) * 0.4;
    },
  };
}

function star(group) {
  const pen = new Pen();
  const points = Array.from({ length: 12 }, (_, k) => V(Math.cos((k * TAU) / 12), Math.sin((k * TAU) / 12)));
  pen.circle(V(0, 0, 0), 1, true);
  for (let k = 0; k < 12; k++) pen.line(points[k], points[(k + 5) % 12], false, 32);
  for (let k = 0; k < 12; k++) pen.line(points[k], points[(k + 3) % 12], false, 32);
  pen.circle(V(0, 0, 0), Math.cos((5 * Math.PI) / 12), true);
  pen.circle(V(0, 0, 0), Math.cos((3 * Math.PI) / 12), false);
  const chord = trail(group);
  const ends = [dot(), dot()];
  group.add(...ends);
  return {
    pen,
    tick(t) {
      const k = Math.floor(t / 1.8) % 12;
      const a = points[k];
      const b = points[(k + 5) % 12];
      chord([a, b]);
      ends[0].position.copy(a);
      ends[1].position.copy(b);
      group.rotation.z = -t * 0.04;
      group.rotation.x = Math.sin(t * 0.25) * 0.45;
    },
  };
}

function metatron(group) {
  const pen = new Pen();
  const d = 0.42;
  const nodes = [V(0, 0)];
  for (const ring of [1, 2]) {
    for (let k = 0; k < 6; k++) {
      const a = (k / 6) * TAU + Math.PI / 2;
      nodes.push(V(ring * d * Math.cos(a), ring * d * Math.sin(a)));
    }
  }
  for (let i = 0; i < nodes.length; i++) {
    for (let j = i + 1; j < nodes.length; j++) pen.line(nodes[i], nodes[j], false, 16);
  }
  for (const node of nodes) pen.circle(node, d / 2, true, X, Y, 96);
  const walker = dot(0.04);
  const edge = trail(group);
  group.add(walker);
  let from = 0;
  let to = 7;
  let leg = 0;
  return {
    pen,
    opacity: 0.55,
    tick(t) {
      const now = Math.floor(t / 1.2);
      if (now !== leg) {
        leg = now;
        from = to;
        do to = Math.floor(Math.random() * nodes.length);
        while (to === from);
      }
      walker.position.copy(nodes[from]).lerp(nodes[to], ease((t / 1.2) % 1));
      edge([nodes[from], walker.position]);
      group.rotation.z = t * 0.03;
      group.rotation.x = Math.sin(t * 0.21) * 0.5;
      group.rotation.y = Math.cos(t * 0.17) * 0.35;
    },
  };
}

function spiral(group) {
  const pen = new Pen();
  const b = Math.log((1 + Math.sqrt(5)) / 2) / (Math.PI / 2);
  const arm = (turn) => {
    const points = [];
    for (let i = 0; i <= 900; i++) {
      const theta = -6 * Math.PI * (1 - i / 900);
      const r = Math.exp(b * theta);
      points.push(V(r * Math.cos(theta + turn), r * Math.sin(theta + turn)));
    }
    return points;
  };
  const first = arm(0);
  pen.path(first, true);
  pen.path(arm(Math.PI), false);
  pen.circle(V(0, 0, 0), 1, true);
  for (let k = 1; k <= 5; k++) pen.circle(V(0, 0, 0), Math.exp(-b * (Math.PI / 2) * k), false);
  for (let k = 0; k < 4; k++) {
    const a = (k / 4) * TAU;
    pen.line(V(0, 0), V(Math.cos(a), Math.sin(a)), false);
  }
  const walker = dot(0.035);
  group.add(walker);
  return {
    pen,
    tick(t) {
      const s = (t / 7) % 1;
      walker.position.copy(first[Math.floor((1 - s) * (first.length - 1))]);
      group.rotation.z = -t * 0.18;
      group.rotation.x = Math.sin(t * 0.2) * 0.35;
    },
  };
}

function sierpinski(group) {
  const pen = new Pen();
  const corners = [V(1, 1, 1), V(1, -1, -1), V(-1, 1, -1), V(-1, -1, 1)].map((c) => c.normalize());
  const edges = (tetra, olive) => {
    for (let i = 0; i < 4; i++) {
      for (let j = i + 1; j < 4; j++) pen.line(tetra[i], tetra[j], olive, 8);
    }
  };
  const split = (tetra, depth) => {
    if (depth === 0) return edges(tetra, false);
    for (const corner of tetra) split(tetra.map((p) => p.clone().add(corner).multiplyScalar(0.5)), depth - 1);
  };
  edges(corners, true);
  split(corners, 3);
  group.rotation.x = 0.35;
  const walker = dot(0.035);
  const edge = trail(group);
  group.add(walker);
  let from = 0;
  let to = 1;
  let leg = 0;
  return {
    pen,
    tick(t) {
      const now = Math.floor(t / 1.4);
      if (now !== leg) {
        leg = now;
        from = to;
        to = (from + 1 + (leg % 3)) % 4;
      }
      walker.position.copy(corners[from]).lerp(corners[to], ease((t / 1.4) % 1));
      edge([corners[from], walker.position]);
      group.rotation.y = t * 0.15;
      group.rotation.z = Math.sin(t * 0.18) * 0.2;
    },
  };
}

function merkaba(group) {
  const pen = new Pen();
  const up = [V(1, 1, 1), V(1, -1, -1), V(-1, 1, -1), V(-1, -1, 1)].map((c) => c.normalize());
  const down = up.map((p) => p.clone().negate());
  for (const [tetra, olive] of [[up, true], [down, false]]) {
    for (let i = 0; i < 4; i++) {
      for (let j = i + 1; j < 4; j++) pen.line(tetra[i], tetra[j], olive, 24);
    }
  }
  pen.circle(V(0, 0, 0), 1, false, X, Y);
  pen.circle(V(0, 0, 0), 1, false, X, Z);
  pen.circle(V(0, 0, 0), 1, false, Y, Z);
  pen.circle(V(0, 0, 0), 1 / 3, true, X, Z);
  const pair = [dot(0.035), dot(0.035)];
  const link = trail(group);
  group.add(...pair);
  return {
    pen,
    tick(t) {
      const a = t * 0.6;
      pair[0].position.set(Math.cos(a), 0, Math.sin(a));
      pair[1].position.set(Math.cos(-a + Math.PI / 3), 0, Math.sin(-a + Math.PI / 3));
      link(pair.map((p) => p.position));
      group.rotation.y = t * 0.14;
      group.rotation.x = 0.5 + Math.sin(t * 0.16) * 0.25;
    },
  };
}

function sieve(group) {
  const pen = new Pen();
  const steps = 8;
  const height = (i) => 0.75 - (1.5 * i) / (steps - 1);
  const radius = (i) => 0.85 - (0.55 * i) / (steps - 1);
  for (let i = 0; i < steps; i++) pen.circle(V(0, height(i), 0), radius(i), i === 0 || i === steps - 1, X, Z, 120);
  pen.line(V(0, 1, 0), V(0, -1, 0), true);
  const at = (i, a) => V(radius(i) * Math.cos(a), height(i), radius(i) * Math.sin(a));
  for (let k = 0; k < 6; k++) pen.path(Array.from({ length: steps }, (_, i) => at(i, (k / 6) * TAU)), false);
  const walker = dot(0.04);
  const spoke = trail(group);
  const fall = trail(group);
  group.add(walker);
  group.rotation.x = 0.5;
  return {
    pen,
    tick(t) {
      const cycle = t % (steps * 1.1 + 1.2);
      const i = Math.min(Math.floor(cycle / 1.1), steps - 1);
      const s = Math.min((cycle - i * 1.1) / 1.1, 1);
      const a = i * 1.3;
      if (i < steps - 1 && s > 0.6) {
        const d = ease((s - 0.6) / 0.4);
        walker.position.copy(at(i, a)).lerp(at(i + 1, a + 1.3), d);
        fall([at(i, a), walker.position]);
      } else {
        walker.position.copy(at(i, a));
        fall([]);
      }
      spoke([V(0, walker.position.y, 0), walker.position]);
      group.rotation.y = t * 0.1;
      group.rotation.z = Math.sin(t * 0.17) * 0.12;
    },
  };
}

function vesica(group) {
  const pen = new Pen();
  const r = 2 / 3;
  const left = V(-r / 2, 0);
  const right = V(r / 2, 0);
  pen.circle(left, r, false);
  pen.circle(right, r, false);
  pen.circle(V(0, 0, 0), 1, true);
  pen.line(V(0, (-r * Math.sqrt(3)) / 2), V(0, (r * Math.sqrt(3)) / 2), true);
  pen.line(V(-1, 0), V(1, 0), false);
  for (const c of [left, right]) pen.circle(c, r / 2, false, X, Y, 96);
  const runner = dot(0.035);
  const radii = trail(group, 3);
  group.add(runner);
  const lens = (s) => {
    const a = (s * 4 * Math.PI) / 3;
    const [c, phi] = a < (2 * Math.PI) / 3 ? [left, a - Math.PI / 3] : [right, a];
    return V(c.x + r * Math.cos(phi), r * Math.sin(phi));
  };
  return {
    pen,
    tick(t) {
      const s = (t / 6) % 1;
      runner.position.copy(lens(s));
      radii([left, runner.position, right]);
      group.rotation.y = Math.sin(t * 0.2) * 0.5;
      group.rotation.x = Math.cos(t * 0.17) * 0.35;
    },
  };
}

function sphere(group) {
  const pen = new Pen();
  for (let k = 1; k < 6; k++) {
    const y = Math.cos((k * Math.PI) / 6);
    pen.circle(V(0, y, 0), Math.sqrt(1 - y * y), k === 3, X, Z, 120);
  }
  for (let k = 0; k < 6; k++) {
    const a = (k * Math.PI) / 6;
    pen.circle(V(0, 0, 0), 1, false, V(Math.cos(a), 0, Math.sin(a)), Y, 120);
  }
  const stops = Array.from({ length: 7 }, (_, k) => {
    const a = (k * TAU) / 7;
    const y = 0.75 - (1.5 * k) / 6;
    const r = Math.sqrt(1 - y * y);
    return V(r * Math.cos(a), y, r * Math.sin(a));
  });
  const marks = stops.map((stop) => {
    const mark = dot(0.025);
    mark.position.copy(stop);
    return mark;
  });
  const walker = dot(0.04);
  const arc = trail(group, 33);
  group.add(walker, ...marks);
  const between = (a, b, s) => {
    const angle = a.angleTo(b);
    const sin = Math.sin(angle);
    return a.clone().multiplyScalar(Math.sin((1 - s) * angle) / sin).addScaledVector(b, Math.sin(s * angle) / sin);
  };
  return {
    pen,
    opacity: 0.6,
    tick(t) {
      const leg = Math.floor(t / 1.5) % 7;
      const a = stops[leg];
      const b = stops[(leg + 1) % 7];
      const s = ease((t / 1.5) % 1);
      walker.position.copy(between(a, b, s));
      arc(Array.from({ length: 33 }, (_, i) => between(a, b, (s * i) / 32)));
      marks.forEach((mark, i) => {
        mark.visible = i <= leg;
      });
      group.rotation.y = t * 0.12;
      group.rotation.x = 0.35 + Math.sin(t * 0.15) * 0.15;
    },
  };
}

const ARTS = { torus, vesica, sphere, seed, star, metatron, spiral, sierpinski, merkaba, sieve };

function mount(canvas) {
  let renderer;
  try {
    renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true });
  } catch {
    return null;
  }
  renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(30, 1, 0.1, 100);
  camera.position.z = 4.7;
  const group = new THREE.Group();
  scene.add(group);
  const art = ARTS[canvas.dataset.art](group);
  const taupe = segments(art.pen.taupe, TAUPE, art.opacity ?? 0.85);
  const olive = segments(art.pen.olive, OLIVE, 1);
  group.add(taupe, olive);
  const resize = () => {
    const w = canvas.clientWidth;
    const h = canvas.clientHeight;
    if (!w || !h) return;
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
    camera.updateProjectionMatrix();
  };
  new ResizeObserver(resize).observe(canvas);
  resize();
  return {
    canvas,
    visible: false,
    born: null,
    frame(now) {
      if (this.born === null) this.born = now;
      const age = (now - this.born) / 1000;
      const drawn = still ? 1 : 1 - Math.pow(1 - Math.min(age / 3.2, 1), 3);
      for (const lines of [taupe, olive]) {
        lines.geometry.setDrawRange(0, Math.floor((lines.userData.total * drawn) / 2) * 2);
      }
      art.tick(still ? 0 : age);
      renderer.render(scene, camera);
    },
  };
}

const views = [...document.querySelectorAll("canvas[data-art]")].map(mount).filter(Boolean);

const watch = new IntersectionObserver((entries) => {
  for (const entry of entries) {
    const view = views.find((v) => v.canvas === entry.target);
    view.visible = entry.isIntersecting;
    if (still && view.visible) view.frame(performance.now());
  }
});
for (const view of views) watch.observe(view.canvas);

if (!still) {
  const loop = (now) => {
    for (const view of views) if (view.visible) view.frame(now);
    requestAnimationFrame(loop);
  };
  requestAnimationFrame(loop);
}

const KEYWORDS = /\b(def|theorem|namespace|end|import|structure|inductive|where|fun|let|if|then|else|by|with|cases)\b/;
const LEAN = new RegExp(String.raw`(\/-[\s\S]*?-\/|--[^\n]*)|` + KEYWORDS.source, "g");

const escape = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

for (const code of document.querySelectorAll("code.lean")) {
  const text = code.textContent;
  let html = "";
  let last = 0;
  for (const match of text.matchAll(LEAN)) {
    html += escape(text.slice(last, match.index));
    html += `<span class="${match[1] ? "c" : "k"}">${escape(match[0])}</span>`;
    last = match.index + match[0].length;
  }
  code.innerHTML = html + escape(text.slice(last));
}

for (const code of document.querySelectorAll(".panel.out code")) {
  code.innerHTML = code.innerHTML.replace(/^([✓✗]) (\S+)/gm, (_, mark, id) =>
    `<span class="${mark === "✓" ? "ok" : "no"}">${mark} ${id}</span>`,
  );
}
