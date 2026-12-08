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

function trail(group, n = 2, color = OLIVE, opacity = 1) {
  const geometry = new THREE.BufferGeometry().setFromPoints(Array.from({ length: n }, () => V(0, 0)));
  const line = new THREE.Line(geometry, new THREE.LineBasicMaterial({ color, transparent: opacity < 1, opacity }));
  group.add(line);
  return (points) => {
    geometry.setFromPoints(points);
    geometry.setDrawRange(0, points.length);
  };
}

const ease = (s) => s * s * (3 - 2 * s);

const wave = (t, period, hold) => {
  const phase = (t % period) / period;
  const rise = (1 - 2 * hold) / 2;
  if (phase < rise) return ease(phase / rise);
  if (phase < rise + hold) return 1;
  if (phase < 2 * rise + hold) return 1 - ease((phase - rise - hold) / rise);
  return 0;
};

const ring = (center, r, u, v, n = 120) =>
  Array.from({ length: n + 1 }, (_, i) => {
    const a = (i / n) * TAU;
    return center.clone().addScaledVector(u, r * Math.cos(a)).addScaledVector(v, r * Math.sin(a));
  });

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
  pen.circle(V(0, 0, 0), 1, true);
  for (const offset of [Math.PI / 2, -Math.PI / 2]) {
    const corners = [0, 1, 2, 3].map((k) => V(Math.cos(offset + (k * TAU) / 3), Math.sin(offset + (k * TAU) / 3)));
    for (let i = 0; i < 3; i++) pen.line(corners[i], corners[i + 1], false);
  }
  const petals = Array.from({ length: 6 }, (_, k) => {
    const a = (k / 6) * TAU + Math.PI / 2;
    const dir = V(Math.cos(a), Math.sin(a));
    return { dir, side: V(-dir.y, dir.x), draw: trail(group, 121, TAUPE, 0.85) };
  });
  const runner = dot(0.035);
  group.add(runner);
  return {
    pen,
    tick(t) {
      const lift = wave(t, 10, 0.25);
      const circles = petals.map(({ dir, side, draw }, k) => {
        const tilt = (Math.PI / 2) * ease(Math.min(1, Math.max(0, lift * 1.6 - k * 0.12)));
        const w = side.clone().multiplyScalar(Math.cos(tilt)).addScaledVector(Z, Math.sin(tilt));
        const points = ring(dir.clone().multiplyScalar(0.5), 0.5, dir, w);
        draw(points);
        return points;
      });
      const points = circles[Math.floor(t / 2.5) % 6];
      runner.position.copy(points[(Math.floor(((t % 2.5) / 2.5) * 120) + 60) % 120]);
      group.rotation.x = -0.9 + Math.sin(t * 0.2) * 0.25;
      group.rotation.z = t * 0.08;
    },
  };
}

function star(group) {
  const pen = new Pen();
  const flat = Array.from({ length: 12 }, (_, k) => V(Math.cos((k * TAU) / 12), Math.sin((k * TAU) / 12)));
  pen.circle(V(0, 0, 0), 1, true);
  for (let k = 0; k < 12; k++) pen.line(flat[k], flat[(k + 5) % 12], false, 32);
  const n = 600;
  const knot = trail(group, n + 1, OLIVE, 0.85);
  const path = trail(group, 60);
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    opacity: 0.3,
    tick(t) {
      const r = 0.12 + 0.26 * wave(t, 12, 0.4);
      const at = (s) => {
        const radius = 0.66 + r * Math.cos(12 * s);
        return V(radius * Math.cos(5 * s), radius * Math.sin(5 * s), r * Math.sin(12 * s));
      };
      knot(Array.from({ length: n + 1 }, (_, i) => at((i / n) * TAU)));
      const s = (t * 0.05) % TAU;
      runner.position.copy(at(s));
      path(Array.from({ length: 60 }, (_, i) => at(s - 0.06 + (0.06 * i) / 59)));
      group.rotation.x = -0.7 + Math.sin(t * 0.25) * 0.3;
      group.rotation.z = -t * 0.06;
    },
  };
}

function tesseract(group) {
  const pen = new Pen();
  const corners = Array.from({ length: 16 }, (_, i) => [0, 1, 2, 3].map((b) => ((i >> b) & 1 ? 1 : -1)));
  const depth = (i) => [0, 1, 2, 3].filter((b) => (i >> b) & 1).length;
  const edges = [];
  for (let i = 0; i < 16; i++) {
    for (let b = 0; b < 4; b++) if (!((i >> b) & 1)) edges.push([i, i | (1 << b)]);
  }
  const lines = (color, opacity) => {
    const geometry = new THREE.BufferGeometry();
    geometry.setAttribute("position", new THREE.Float32BufferAttribute(new Float32Array(edges.length * 6), 3));
    group.add(new THREE.LineSegments(geometry, new THREE.LineBasicMaterial({ color, transparent: true, opacity })));
    return geometry;
  };
  const all = lines(TAUPE, 0.7);
  const walked = lines(OLIVE, 1);
  const states = corners.map(() => dot(0.032));
  group.add(...states);
  const project = (c, a, b) => {
    const x = c[0] * Math.cos(a) - c[3] * Math.sin(a);
    const w = c[0] * Math.sin(a) + c[3] * Math.cos(a);
    const y = c[1] * Math.cos(b) - c[2] * Math.sin(b);
    const z = c[1] * Math.sin(b) + c[2] * Math.cos(b);
    return V(x, y, z).multiplyScalar(1.3 / (3 - w));
  };
  const put = (geometry, k, p, q) => {
    const array = geometry.attributes.position.array;
    array.set([p.x, p.y, p.z, q.x, q.y, q.z], k * 6);
  };
  return {
    pen,
    tick(t) {
      const points = corners.map((c) => project(c, t * 0.25, t * 0.13));
      const front = Math.min(t % 9, 6.5) / 1.3;
      let shown = 0;
      edges.forEach(([i, j], k) => {
        put(all, k, points[i], points[j]);
        const p = Math.min(1, Math.max(0, front - depth(i)));
        if (p > 0) put(walked, shown++, points[i], points[i].clone().lerp(points[j], ease(p)));
      });
      all.attributes.position.needsUpdate = true;
      walked.attributes.position.needsUpdate = true;
      walked.setDrawRange(0, shown * 2);
      states.forEach((state, i) => {
        state.position.copy(points[i]);
        state.visible = depth(i) <= front;
      });
      group.rotation.x = 0.4 + Math.sin(t * 0.15) * 0.2;
      group.rotation.y = t * 0.08;
    },
  };
}

function lasso(group) {
  const pen = new Pen();
  const goal = V(0, 0.8, 0);
  pen.line(V(0, -1, 0), V(0, 1, 0), false);
  pen.circle(goal, 0.28, true, X, Z, 120);
  pen.circle(V(0, -0.9, 0), 0.75, false, X, Z, 120);
  const climb = Array.from({ length: 241 }, (_, i) => {
    const s = i / 240;
    const r = 0.75 - 0.47 * s;
    const a = s * 3 * TAU;
    return V(r * Math.cos(a), -0.9 + 1.7 * s, r * Math.sin(a));
  });
  pen.path(climb, false);
  const hub = V(-0.5, 0.05, 0.35);
  const loopU = V(1, 0, 0);
  const loopV = V(0, 0.55, 0.83).normalize();
  const cycle = (a) => hub.clone().addScaledVector(loopU, 0.32 * Math.cos(a)).addScaledVector(loopV, 0.32 * Math.sin(a));
  const start = V(0.2, -0.9, -0.73);
  const entry = cycle(-Math.PI / 2);
  const prefix = Array.from({ length: 41 }, (_, i) => {
    const s = i / 40;
    return start.clone().lerp(entry, s).add(V(0, 0, 0.25 * Math.sin(s * Math.PI)));
  });
  pen.path(prefix, false);
  pen.path(Array.from({ length: 121 }, (_, i) => cycle((i / 120) * TAU)), false);
  const good = dot(0.04);
  const bad = dot(0.035);
  const goodTrail = trail(group, 50);
  const badTrail = trail(group, 40, OLIVE, 0.6);
  const pulse = trail(group, 121, OLIVE, 0.6);
  group.add(good, bad);
  const onClimb = (s) => climb[Math.min(240, Math.max(0, Math.round(s * 240)))];
  const onLasso = (u) => {
    if (u < 1) return prefix[Math.round(u * 40)];
    return cycle(-Math.PI / 2 + (u - 1) * TAU);
  };
  return {
    pen,
    opacity: 0.6,
    tick(t) {
      const phase = t % 9;
      const s = ease(Math.min(phase / 6, 1));
      good.position.copy(onClimb(s));
      goodTrail(Array.from({ length: 50 }, (_, i) => onClimb(s - 0.12 + (0.12 * i) / 49)));
      const grow = phase > 6 ? (phase - 6) / 3 : 0;
      pulse(ring(goal, 0.28 + 0.45 * grow, X, Z));
      const lap = t * 0.45 < 1 ? t * 0.45 : 1 + ((t * 0.45 - 1) % 1);
      bad.position.copy(onLasso(lap));
      badTrail(Array.from({ length: 40 }, (_, i) => onLasso(Math.max(0, lap - 0.25 + (0.25 * i) / 39))));
      group.rotation.x = 0.25 + Math.sin(t * 0.15) * 0.1;
      group.rotation.y = t * 0.12;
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

function hopf(group) {
  const pen = new Pen();
  pen.circle(V(0, 0, 0), 1, false, X, Y);
  const fiber = (eta, a, n = 160) =>
    Array.from({ length: n + 1 }, (_, i) => {
      const t = (i / n) * TAU;
      const x1 = Math.sin(eta) * Math.cos(t + a);
      const x2 = Math.sin(eta) * Math.sin(t + a);
      const x3 = Math.cos(eta) * Math.cos(t - a);
      const x4 = Math.cos(eta) * Math.sin(t - a);
      return V(x1, x2, x3).multiplyScalar(0.36 / (1 - x4));
    });
  const sets = [
    { eta: Math.PI / 4, n: 10, color: TAUPE, opacity: 0.8 },
    { eta: Math.PI / 3, n: 6, color: TAUPE, opacity: 0.55 },
  ];
  const fibers = sets.flatMap(({ eta, n, color, opacity }) =>
    Array.from({ length: n }, (_, k) => ({ eta, a: (k / n) * Math.PI, draw: trail(group, 161, color, opacity) })),
  );
  const bold = trail(group, 161);
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    opacity: 0.3,
    tick(t) {
      const slide = t * 0.15;
      for (const { eta, a, draw } of fibers) draw(fiber(eta, a + slide));
      const chosen = fiber(Math.PI / 4, slide + Math.PI / 20);
      bold(chosen);
      runner.position.copy(chosen[Math.floor(((t * 0.12) % 1) * 160)]);
      group.rotation.x = -0.5 + Math.sin(t * 0.17) * 0.3;
      group.rotation.y = t * 0.1;
    },
  };
}

function mobius(group) {
  const pen = new Pen();
  const w = 0.32;
  const at = (u, v) => {
    const r = 0.72 + v * Math.cos(u / 2);
    return V(r * Math.cos(u), r * Math.sin(u), v * Math.sin(u / 2));
  };
  const curve = (v, turns) => Array.from({ length: 241 }, (_, i) => at((i / 240) * TAU * turns, v));
  pen.path(curve(w, 2), true);
  pen.path(curve(0, 1), false);
  pen.path(curve(w / 2, 2), false);
  const stages = 9;
  for (let k = 0; k < stages; k++) pen.line(at((k / stages) * TAU, -w), at((k / stages) * TAU, w), false, 8);
  const runner = dot(0.04);
  const lit = trail(group, 2);
  const path = trail(group, 30);
  group.add(runner);
  group.rotation.x = -1.0;
  return {
    pen,
    tick(t) {
      const u = (t * 0.35) % (2 * TAU);
      runner.position.copy(at(u, w));
      path(Array.from({ length: 30 }, (_, i) => at(u - 0.8 + (0.8 * i) / 29, w)));
      const k = Math.round((u / TAU) * stages) % stages;
      const a = (k / stages) * TAU;
      lit([at(a, -w), at(a, w)]);
      group.rotation.z = t * 0.1;
      group.rotation.y = Math.sin(t * 0.2) * 0.25;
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

function net(group) {
  const pen = new Pen();
  const s = 0.58;
  const square = (color, opacity) => {
    const points = [V(-s / 2, 0), V(s / 2, 0), V(s / 2, s), V(-s / 2, s), V(-s / 2, 0)];
    const line = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints(points),
      new THREE.LineBasicMaterial({ color, transparent: true, opacity }),
    );
    const cross = new THREE.Line(
      new THREE.BufferGeometry().setFromPoints([V(-s / 2, 0), V(s / 2, s), V(-s / 2, s), V(s / 2, 0)]),
      new THREE.LineBasicMaterial({ color: TAUPE, transparent: true, opacity: 0.25 }),
    );
    const face = new THREE.Group();
    face.add(line, cross);
    return face;
  };
  const base = new THREE.Group();
  const floor = square(OLIVE, 1);
  floor.position.y = -s / 2;
  base.add(floor);
  const hinges = [];
  for (let k = 0; k < 4; k++) {
    const hinge = new THREE.Group();
    const arm = new THREE.Group();
    arm.rotation.z = (k * Math.PI) / 2;
    hinge.position.y = s / 2;
    hinge.add(square(TAUPE, 0.9));
    arm.add(hinge);
    base.add(arm);
    hinges.push(hinge);
  }
  const lid = new THREE.Group();
  lid.position.y = s;
  lid.add(square(TAUPE, 0.9));
  hinges[0].add(lid);
  hinges.push(lid);
  base.position.y = (-s / 2) * 1.2;
  group.add(base);
  const corner = dot(0.035);
  lid.add(corner);
  corner.position.set(s / 2, s, 0);
  return {
    pen,
    tick(t) {
      const fold = wave(t, 14, 0.3);
      hinges.forEach((hinge, k) => {
        hinge.rotation.x = (-Math.PI / 2) * ease(Math.min(1, Math.max(0, fold * 5 - k)));
      });
      group.rotation.x = -0.9 + Math.sin(t * 0.15) * 0.2;
      group.rotation.z = t * 0.12;
      group.position.z = (-s / 2) * fold;
    },
  };
}

const ARTS = { torus, vesica, net, seed, star, tesseract, lasso, sierpinski, mobius, hopf };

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
