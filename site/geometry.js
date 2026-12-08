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

function trefoil(group) {
  const pen = new Pen();
  const n = 360;
  const core = (t) => V(Math.sin(t) + 2 * Math.sin(2 * t), Math.cos(t) - 2 * Math.cos(2 * t), -Math.sin(3 * t)).multiplyScalar(0.3);
  const frames = Array.from({ length: n + 1 }, (_, i) => {
    const t = (i / n) * TAU;
    const h = 1e-3;
    const p = core(t);
    const d1 = core(t + h).sub(core(t - h));
    const d2 = core(t + h).add(core(t - h)).sub(p.clone().multiplyScalar(2));
    const T = d1.clone().normalize();
    const B = d1.clone().cross(d2).normalize();
    const N = B.clone().cross(T);
    return { p, N, B };
  });
  const tube = 0.13;
  const on = (i, a) => {
    const { p, N, B } = frames[((i % n) + n) % n];
    return p.clone().addScaledVector(N, tube * Math.cos(a)).addScaledVector(B, tube * Math.sin(a));
  };
  for (let i = 0; i < n; i += 4) pen.path(Array.from({ length: 25 }, (_, k) => on(i, (k / 24) * TAU)), false);
  pen.path(frames.map((f) => f.p), true);
  const threads = [0, Math.PI].map(() => trail(group, n + 1, OLIVE, 0.75));
  const runner = dot(0.04);
  const path = trail(group, 40);
  group.add(runner);
  return {
    pen,
    opacity: 0.3,
    tick(t) {
      threads.forEach((thread, k) =>
        thread(Array.from({ length: n + 1 }, (_, i) => on(i, (i / n) * 4 * TAU + k * Math.PI + t * 0.6))),
      );
      const i = Math.floor(t * 30) % n;
      runner.position.copy(frames[i].p);
      path(Array.from({ length: 40 }, (_, k) => frames[(i - 39 + k + n) % n].p));
      group.rotation.x = Math.sin(t * 0.15) * 0.4;
      group.rotation.y = t * 0.12;
      group.rotation.z = t * 0.05;
    },
  };
}

function dual(group) {
  const pen = new Pen();
  const g = (1 + Math.sqrt(5)) / 2;
  const icosa = [];
  for (const a of [-1, 1]) for (const b of [-g, g]) icosa.push(V(0, a, b), V(a, b, 0), V(b, 0, a));
  icosa.forEach((v) => v.normalize());
  const edge = Math.min(...icosa.slice(1).map((v) => v.distanceTo(icosa[0])));
  const near = (u, v) => Math.abs(u.distanceTo(v) - edge) < 1e-6;
  const faces = [];
  for (let i = 0; i < 12; i++)
    for (let j = i + 1; j < 12; j++)
      for (let k = j + 1; k < 12; k++)
        if (near(icosa[i], icosa[j]) && near(icosa[j], icosa[k]) && near(icosa[i], icosa[k])) faces.push([i, j, k]);
  for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) if (near(icosa[i], icosa[j])) pen.line(icosa[i], icosa[j], false, 12);
  const centers = faces.map((f) => f.reduce((c, i) => c.add(icosa[i]), V(0, 0, 0)).normalize());
  const edges = [];
  for (let a = 0; a < faces.length; a++)
    for (let b = a + 1; b < faces.length; b++)
      if (faces[a].filter((i) => faces[b].includes(i)).length === 2) edges.push([a, b]);
  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute("position", new THREE.Float32BufferAttribute(new Float32Array(edges.length * 6), 3));
  group.add(new THREE.LineSegments(geometry, new THREE.LineBasicMaterial({ color: OLIVE })));
  const corners = centers.map(() => dot(0.028));
  group.add(...corners);
  return {
    pen,
    opacity: 0.32,
    tick(t) {
      const r = 0.62 + 0.5 * wave(t, 9, 0.25);
      const array = geometry.attributes.position.array;
      edges.forEach(([a, b], k) => {
        const p = centers[a].clone().multiplyScalar(r);
        const q = centers[b].clone().multiplyScalar(r);
        array.set([p.x, p.y, p.z, q.x, q.y, q.z], k * 6);
      });
      geometry.attributes.position.needsUpdate = true;
      corners.forEach((c, i) => c.position.copy(centers[i]).multiplyScalar(r));
      group.rotation.x = 0.3 + Math.sin(t * 0.17) * 0.25;
      group.rotation.y = t * 0.14;
    },
  };
}

function star(group) {
  const pen = new Pen();
  const flat = Array.from({ length: 12 }, (_, k) => V(Math.cos((k * TAU) / 12), Math.sin((k * TAU) / 12)));
  pen.circle(V(0, 0, 0), 1, true);
  for (let k = 0; k < 12; k++) pen.line(flat[k], flat[(k + 5) % 12], false, 32);
  const n = 600;
  const knot = trail(group, n + 1, TAUPE, 0.6);
  const path = trail(group, 120);
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    opacity: 0.18,
    tick(t) {
      const r = 0.12 + 0.26 * wave(t, 12, 0.4);
      const at = (s) => {
        const radius = 0.66 + r * Math.cos(12 * s);
        return V(radius * Math.cos(5 * s), radius * Math.sin(5 * s), r * Math.sin(12 * s));
      };
      knot(Array.from({ length: n + 1 }, (_, i) => at((i / n) * TAU)));
      const s = (t * 0.05) % TAU;
      runner.position.copy(at(s));
      path(Array.from({ length: 120 }, (_, i) => at(s - 0.5 + (0.5 * i) / 119)));
      group.rotation.x = -0.7 + Math.sin(t * 0.25) * 0.3;
      group.rotation.z = -t * 0.06;
    },
  };
}

function coral(group) {
  const pen = new Pen();
  let seed = 7;
  const random = () => {
    seed = (seed * 16807) % 2147483647;
    return seed / 2147483647;
  };
  const jitter = () => V(random() - 0.5, random() - 0.5, random() - 0.5);
  const nodes = [{ p: V(0, -0.95, 0), dir: V(0, 1, 0), depth: 0 }];
  const edges = [];
  for (let i = 0; i < nodes.length; i++) {
    const { p, dir, depth } = nodes[i];
    if (depth === 6) continue;
    const children = depth === 0 ? 3 : (random() < 0.7 ? 2 : 1) + (depth < 2 ? 1 : 0);
    for (let c = 0; c < children; c++) {
      const d = dir.clone().add(jitter().multiplyScalar(1.6)).normalize();
      d.y = Math.max(d.y, 0.05);
      d.normalize();
      const q = p.clone().addScaledVector(d, 0.45 * Math.pow(0.84, depth));
      const bend = p.clone().lerp(q, 0.5).add(jitter().multiplyScalar(0.12));
      const curve = Array.from({ length: 13 }, (_, k) => {
        const s = k / 12;
        return p.clone().multiplyScalar((1 - s) * (1 - s)).addScaledVector(bend, 2 * s * (1 - s)).addScaledVector(q, s * s);
      });
      edges.push({ curve, depth });
      nodes.push({ p: q, dir: d, depth: depth + 1 });
    }
  }
  const box = new THREE.Box3().setFromPoints(nodes.map((node) => node.p));
  const middle = box.getCenter(V(0, 0, 0));
  const fit = 1.9 / Math.max(...box.getSize(V(0, 0, 0)).toArray());
  const place = (p) => p.sub(middle).multiplyScalar(fit);
  for (const node of nodes) place(node.p);
  for (const { curve } of edges) curve.forEach(place);
  for (const { curve } of edges) pen.path(curve, false);
  const geometry = new THREE.BufferGeometry();
  geometry.setAttribute("position", new THREE.Float32BufferAttribute(new Float32Array(edges.length * 12 * 6), 3));
  group.add(new THREE.LineSegments(geometry, new THREE.LineBasicMaterial({ color: OLIVE })));
  const states = nodes.map(({ p }) => {
    const state = dot(0.022);
    state.position.copy(p);
    return state;
  });
  group.add(...states);
  return {
    pen,
    opacity: 0.3,
    tick(t) {
      const front = Math.min(t % 11, 8) / 1.2;
      const array = geometry.attributes.position.array;
      let shown = 0;
      for (const { curve, depth } of edges) {
        const steps = Math.round(12 * ease(Math.min(1, Math.max(0, front - depth))));
        for (let k = 0; k < steps; k++) {
          const a = curve[k];
          const b = curve[k + 1];
          array.set([a.x, a.y, a.z, b.x, b.y, b.z], shown * 6);
          shown++;
        }
      }
      geometry.attributes.position.needsUpdate = true;
      geometry.setDrawRange(0, shown * 2);
      states.forEach((state, i) => {
        state.visible = nodes[i].depth <= front;
      });
      group.rotation.y = t * 0.12;
      group.rotation.z = Math.sin(t * 0.2) * 0.06;
    },
  };
}

function lasso(group) {
  const pen = new Pen();
  const R = 0.74;
  const r = 0.3;
  const at = (u, v, tube = r) =>
    V((R + tube * Math.cos(v)) * Math.cos(u), tube * Math.sin(v), (R + tube * Math.cos(v)) * Math.sin(u));
  const meridian = (u, tube = r) => Array.from({ length: 81 }, (_, i) => at(u, (i / 80) * TAU, tube));
  for (let k = 0; k < 20; k++) pen.path(meridian((k / 20) * TAU), false);
  for (let k = 0; k < 6; k++) {
    const v = (k / 6) * TAU;
    pen.path(Array.from({ length: 161 }, (_, i) => at((i / 160) * TAU, v)), false);
  }
  pen.path(meridian(0), true);
  const init = Math.PI;
  const trap = Math.PI * 0.62;
  const fair = (s) => at(init + s * Math.PI, s * 6 * TAU);
  const unfair = (s) => (s < 1 ? at(init - s * (init - trap), s * 1.5 * TAU) : at(trap, s * 1.5 * TAU));
  const good = dot(0.04);
  const bad = dot(0.035);
  const start = dot(0.03);
  start.position.copy(at(init, 0));
  group.add(good, bad, start);
  const goodTrail = trail(group, 400);
  const badTrail = trail(group, 200, OLIVE, 0.75);
  const pulse = trail(group, 81, OLIVE, 0.7);
  group.rotation.x = 0.7;
  return {
    pen,
    opacity: 0.28,
    tick(t) {
      const phase = t % 10;
      const s = ease(Math.min(phase / 7, 1));
      good.position.copy(fair(s));
      goodTrail(Array.from({ length: 400 }, (_, i) => fair((s * i) / 399)));
      const grow = phase > 7 ? (phase - 7) / 3 : 0;
      pulse(meridian(0, r * (1 + 1.4 * grow)));
      const w = (phase / 10) * 3;
      bad.position.copy(unfair(w));
      badTrail(Array.from({ length: 200 }, (_, i) => unfair((Math.min(w, 1.7) * i) / 199)));
      group.rotation.y = t * 0.1;
      group.rotation.z = Math.sin(t * 0.17) * 0.12;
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
    { eta: Math.PI / 4, n: 10, color: TAUPE, opacity: 0.4 },
    { eta: Math.PI / 3, n: 6, color: TAUPE, opacity: 0.25 },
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

function loxodrome(group) {
  const pen = new Pen();
  for (let k = 0; k < 8; k++) {
    const a = (k / 8) * Math.PI;
    pen.circle(V(0, 0, 0), 1, false, V(Math.cos(a), 0, Math.sin(a)), Y, 120);
  }
  for (let k = 1; k < 8; k++) {
    const y = Math.cos((k * Math.PI) / 8);
    pen.circle(V(0, y, 0), Math.sqrt(1 - y * y), false, X, Z, 120);
  }
  const at = (s, turn) => {
    const phi = -1.45 + 2.9 * s;
    const lambda = 2.2 * Math.log(Math.tan(Math.PI / 4 + phi / 2)) + turn;
    return V(Math.cos(phi) * Math.cos(lambda), Math.sin(phi), Math.cos(phi) * Math.sin(lambda));
  };
  const n = 300;
  const curves = [0, Math.PI].map((turn, k) => ({ turn, draw: trail(group, n + 1, OLIVE, k ? 0.45 : 1) }));
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    opacity: 0.28,
    tick(t) {
      const grow = wave(t, 12, 0.3);
      for (const { turn, draw } of curves) draw(Array.from({ length: n + 1 }, (_, i) => at((grow * i) / n, turn)));
      runner.position.copy(at(grow, 0));
      group.rotation.x = 0.35 + Math.sin(t * 0.15) * 0.15;
      group.rotation.y = t * 0.15;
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
      new THREE.LineBasicMaterial({ color: TAUPE, transparent: true, opacity: 0.15 }),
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
    hinge.add(square(TAUPE, 0.45));
    arm.add(hinge);
    base.add(arm);
    hinges.push(hinge);
  }
  const lid = new THREE.Group();
  lid.position.y = s;
  lid.add(square(TAUPE, 0.45));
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

const ARTS = { trefoil, loxodrome, net, dual, star, coral, lasso, sierpinski, mobius, hopf };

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
  const taupe = segments(art.pen.taupe, TAUPE, art.opacity ?? 0.4);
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
