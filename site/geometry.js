import * as THREE from "three";
import { hilbert3D } from "three/addons/utils/GeometryUtils.js";

const TAUPE = new THREE.Color("#a29587");
const OLIVE = new THREE.Color("#846c5b");
const PLUM = new THREE.Color("#8e5572");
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
    new THREE.MeshBasicMaterial({ color: PLUM, side: THREE.DoubleSide }),
  );
}

function trail(group, color = PLUM, opacity = 1) {
  const geometry = new THREE.BufferGeometry();
  group.add(new THREE.Line(geometry, new THREE.LineBasicMaterial({ color, transparent: opacity < 1, opacity })));
  return (points) => {
    if ((geometry.attributes.position?.count ?? 0) < points.length) {
      geometry.setAttribute("position", new THREE.Float32BufferAttribute(new Float32Array(points.length * 3), 3));
    }
    geometry.setFromPoints(points);
    geometry.setDrawRange(0, points.length);
  };
}

const ease = (s) => s * s * (3 - 2 * s);

const lcg = (seed) => () => {
  seed = (seed * 16807) % 2147483647;
  return seed / 2147483647;
};

const wave = (t, period, hold) => {
  const phase = (t % period) / period;
  const rise = (1 - 2 * hold) / 2;
  if (phase < rise) return ease(phase / rise);
  if (phase < rise + hold) return 1;
  if (phase < 2 * rise + hold) return 1 - ease((phase - rise - hold) / rise);
  return 0;
};


function knot(group) {
  const pen = new Pen();
  const R = 0.66;
  const at = (u, v, r) => V((R + r * Math.cos(v)) * Math.cos(u), r * Math.sin(v), (R + r * Math.cos(v)) * Math.sin(u));
  const meridians = Array.from({ length: 30 }, () => trail(group, TAUPE, 0.3));
  const parallels = Array.from({ length: 8 }, () => trail(group, TAUPE, 0.3));
  const n = 700;
  const strand = trail(group);
  const ghost = trail(group, OLIVE, 0.35);
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    tick(t) {
      const r = 0.3 + 0.04 * Math.sin(t * 0.5);
      meridians.forEach((draw, k) => draw(Array.from({ length: 49 }, (_, i) => at((k / 30) * TAU, (i / 48) * TAU, r))));
      parallels.forEach((draw, k) => draw(Array.from({ length: 121 }, (_, i) => at((i / 120) * TAU, (k / 8) * TAU, r))));
      const flow = t * 0.35;
      const on = (s, p, q, shift) => at(p * s + shift, q * s + flow, r);
      strand(Array.from({ length: n + 1 }, (_, i) => on((i / n) * TAU, 3, 7, 0)));
      ghost(Array.from({ length: n + 1 }, (_, i) => on((i / n) * TAU, 2, 5, Math.PI / 5)));
      runner.position.copy(on((t * 0.06) % TAU, 3, 7, 0));
      group.rotation.x = 0.6 + Math.sin(t * 0.13) * 0.15;
      group.rotation.y = t * 0.08;
    },
  };
}

function klein(group) {
  const pen = new Pen();
  const raw = (u, v) => {
    const c = Math.cos(u);
    const s = Math.sin(u);
    const x = (-2 / 15) * c * (3 * Math.cos(v) - 30 * s + 90 * c ** 4 * s - 60 * c ** 6 * s + 5 * c * s * Math.cos(v));
    const y =
      (-1 / 15) *
      s *
      (3 * Math.cos(v) - 3 * c ** 2 * Math.cos(v) - 48 * c ** 4 * Math.cos(v) + 48 * c ** 6 * Math.cos(v) - 60 * s +
        5 * c * s * Math.cos(v) - 5 * c ** 3 * s * Math.cos(v) - 80 * c ** 5 * s * Math.cos(v) + 80 * c ** 7 * s * Math.cos(v));
    const z = (2 / 15) * (3 + 5 * c * s) * Math.sin(v);
    return V(x, y, z);
  };
  const samples = [];
  for (let i = 0; i <= 40; i++) for (let j = 0; j <= 40; j++) samples.push(raw((i / 40) * Math.PI, (j / 40) * TAU));
  const box = new THREE.Box3().setFromPoints(samples);
  const middle = box.getCenter(V(0, 0, 0));
  const fit = 1.95 / Math.max(...box.getSize(V(0, 0, 0)).toArray());
  const at = (u, v) => raw(u, v).sub(middle).multiplyScalar(fit);
  for (let k = 0; k < 36; k++) pen.path(Array.from({ length: 49 }, (_, j) => at((k / 36) * Math.PI, (j / 48) * TAU)), false);
  for (let k = 0; k < 10; k++) pen.path(Array.from({ length: 121 }, (_, i) => at((i / 120) * Math.PI, (k / 10) * TAU)), false);
  const section = trail(group);
  const thread = trail(group, OLIVE, 0.5);
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    opacity: 0.3,
    tick(t) {
      const u = ((t * 0.08) % 1) * Math.PI;
      section(Array.from({ length: 61 }, (_, j) => at(u, (j / 60) * TAU)));
      const v = t * 0.9;
      thread(Array.from({ length: 121 }, (_, i) => at(Math.max(0, u - 0.6 + (0.6 * i) / 120), v - 1.2 + (1.2 * i) / 120)));
      runner.position.copy(at(u, v));
      group.rotation.x = -0.3 + Math.sin(t * 0.15) * 0.3;
      group.rotation.y = t * 0.12;
    },
  };
}

function star(group) {
  const pen = new Pen();
  const flat = Array.from({ length: 12 }, (_, k) => V(Math.cos((k * TAU) / 12), Math.sin((k * TAU) / 12)));
  pen.circle(V(0, 0, 0), 1, true);
  for (let k = 0; k < 12; k++) pen.line(flat[k], flat[(k + 5) % 12], false, 32);
  const n = 600;
  const knot = trail(group, TAUPE, 0.6);
  const path = trail(group);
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
  const random = lcg(7);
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
  const fit = 2.25 / Math.max(...box.getSize(V(0, 0, 0)).toArray());
  const place = (p) => p.sub(middle).multiplyScalar(fit);
  for (const node of nodes) place(node.p);
  for (const { curve } of edges) curve.forEach(place);
  const lines = (color, opacity) => {
    const made = segments(new Float32Array(edges.length * 72), color, opacity);
    group.add(made);
    return made.geometry;
  };
  const skeleton = lines(TAUPE, 0.3);
  const grown = lines(OLIVE, 1);
  const states = nodes.map(() => dot(0.022));
  group.add(...states);
  const sway = (p, t) => {
    const h = (p.y + 1.1) / 2.2;
    return V(p.x + 0.09 * h * h * Math.sin(t * 0.9 + p.z * 2), p.y, p.z + 0.07 * h * h * Math.cos(t * 0.7 + p.x * 2));
  };
  return {
    pen,
    tick(t) {
      const front = Math.min(t % 11, 8) / 1.2;
      const all = skeleton.attributes.position.array;
      const lit = grown.attributes.position.array;
      let k = 0;
      let shown = 0;
      for (const { curve, depth } of edges) {
        const moved = curve.map((p) => sway(p, t));
        const steps = Math.round(12 * ease(Math.min(1, Math.max(0, front - depth))));
        for (let i = 0; i < 12; i++) {
          const a = moved[i];
          const b = moved[i + 1];
          all.set([a.x, a.y, a.z, b.x, b.y, b.z], k++ * 6);
          if (i < steps) lit.set([a.x, a.y, a.z, b.x, b.y, b.z], shown++ * 6);
        }
      }
      skeleton.attributes.position.needsUpdate = true;
      grown.attributes.position.needsUpdate = true;
      grown.setDrawRange(0, shown * 2);
      states.forEach((state, i) => {
        state.position.copy(sway(nodes[i].p, t));
        state.visible = nodes[i].depth <= front;
      });
      group.rotation.y = t * 0.12;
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
  const goodTrail = trail(group);
  const badTrail = trail(group, OLIVE, 0.75);
  const pulse = trail(group, OLIVE, 0.7);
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

function helicoid(group) {
  const pen = new Pen();
  const turns = 1.5;
  const at = (s, w, r = 0.62) => {
    const a = (s - 0.5) * turns * TAU;
    return V(w * r * Math.cos(a), (s - 0.5) * 1.9, w * r * Math.sin(a));
  };
  for (let k = 0; k <= 44; k++) pen.line(at(k / 44, -1), at(k / 44, 1), false, 8);
  for (let k = -3; k <= 3; k++) pen.path(Array.from({ length: 161 }, (_, i) => at(i / 160, k / 4)), false);
  pen.path(Array.from({ length: 241 }, (_, i) => at(i / 240, 1)), true);
  const steps = 12;
  const run = trail(group);
  const rungs = Array.from({ length: steps + 1 }, () => trail(group, OLIVE, 0.75));
  const model = dot(0.04);
  const system = dot(0.04);
  group.add(model, system);
  return {
    pen,
    opacity: 0.28,
    tick(t) {
      const s = ease(Math.min((t % 14) / 11, 1));
      model.position.copy(at(s, 1));
      system.position.copy(at(s, -1));
      run(Array.from({ length: 240 }, (_, i) => at((s * i) / 239, -1)));
      rungs.forEach((draw, k) => {
        const seen = Math.min(k / steps, s);
        const reach = ease(Math.min(Math.max((s - k / steps) * 14, 0), 1));
        draw([at(seen, -1), at(seen, 2 * reach - 1)]);
      });
      group.rotation.x = 0.35 + Math.sin(t * 0.14) * 0.15;
      group.rotation.y = t * 0.12;
      group.rotation.z = 0.35;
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
  const most = 600;
  const cloud = new THREE.BufferGeometry();
  cloud.setAttribute("position", new THREE.Float32BufferAttribute(new Float32Array(most * 3), 3));
  cloud.setDrawRange(0, 0);
  group.add(new THREE.Points(cloud, new THREE.PointsMaterial({ color: OLIVE, size: 3, sizeAttenuation: false })));
  const walker = dot(0.035);
  const pull = trail(group, OLIVE, 0.45);
  group.add(walker);
  const random = lcg(11);
  const pick = () => Math.floor(random() * 4);
  let from = V(0, 0, 0);
  let to = from.clone().add(corners[0]).multiplyScalar(0.5);
  let toward = 0;
  let leg = 0;
  let landed = 0;
  return {
    pen,
    tick(t) {
      const now = Math.floor(t / 0.35);
      while (leg < now) {
        leg++;
        from = to;
        cloud.attributes.position.array.set([from.x, from.y, from.z], (landed % most) * 3);
        landed++;
        toward = pick();
        to = from.clone().add(corners[toward]).multiplyScalar(0.5);
      }
      cloud.attributes.position.needsUpdate = true;
      cloud.setDrawRange(0, Math.min(landed, most));
      walker.position.copy(from).lerp(to, ease((t / 0.35) % 1));
      pull([walker.position, corners[toward]]);
      group.rotation.x = 0.35;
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
    Array.from({ length: n }, (_, k) => ({ eta, a: (k / n) * Math.PI, draw: trail(group, color, opacity) })),
  );
  const bold = trail(group);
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
  const lit = trail(group);
  const path = trail(group);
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
  const curves = [0, Math.PI].map((turn, k) => ({ turn, draw: trail(group, OLIVE, k ? 0.45 : 1) }));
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

function hilbert(group) {
  const pen = new Pen();
  const path = hilbert3D(V(0, 0, 0), 1, 1);
  const box = new THREE.Box3().setFromPoints(path);
  path.forEach((p) => p.multiplyScalar(1.3 / box.getSize(V(0, 0, 0)).x));
  const corners = [-1, 1].flatMap((x) => [-1, 1].flatMap((y) => [-1, 1].map((z) => V(x, y, z).multiplyScalar(0.78))));
  for (let i = 0; i < 8; i++) {
    for (let j = i + 1; j < 8; j++) if (corners[i].distanceTo(corners[j]) < 1.6) pen.line(corners[i], corners[j], false, 8);
  }
  pen.path(path, false);
  const drawn = trail(group);
  const runner = dot(0.04);
  group.add(runner);
  const along = (x) => {
    const i = Math.min(Math.floor(x), path.length - 2);
    return path[i].clone().lerp(path[i + 1], x - i);
  };
  return {
    pen,
    opacity: 0.3,
    tick(t) {
      const x = wave(t, 14, 0.2) * (path.length - 1);
      const points = path.slice(0, Math.floor(x) + 1);
      points.push(along(x));
      drawn(points);
      runner.position.copy(along(x));
      group.rotation.x = 0.5 + Math.sin(t * 0.15) * 0.2;
      group.rotation.y = t * 0.12;
    },
  };
}

function villarceau(group) {
  const pen = new Pen();
  const R = 0.78;
  const r = 0.34;
  const alpha = Math.asin(r / R);
  const torus = (u, v) => V((R + r * Math.cos(v)) * Math.cos(u), (R + r * Math.cos(v)) * Math.sin(u), r * Math.sin(v));
  const loop = (f, m) => Array.from({ length: m + 1 }, (_, i) => f((i / m) * TAU));
  for (let k = 0; k < 36; k++) pen.path(loop((v) => torus((k / 36) * TAU, v), 24), false);
  const circle = (phi, side) => (t) => {
    const e1 = V(Math.cos(alpha), 0, side * Math.sin(alpha));
    const p = V(0, r, 0).addScaledVector(e1, R * Math.cos(t)).addScaledVector(Y, R * Math.sin(t));
    return p.applyAxisAngle(Z, phi);
  };
  const families = [1, -1].map((side) => ({ side, draw: trail(group, side > 0 ? OLIVE : TAUPE, side > 0 ? 1 : 0.7) }));
  for (let k = 0; k < 12; k++) pen.path(loop(circle((k / 12) * TAU, -1), 120), false);
  const runner = dot(0.04);
  group.add(runner);
  return {
    pen,
    opacity: 0.22,
    tick(t) {
      const phi = t * 0.25;
      for (const { side, draw } of families) draw(loop(circle(side * phi, side), 160));
      runner.position.copy(circle(phi, 1)(t * 0.9));
      group.rotation.x = -0.9 + Math.sin(t * 0.15) * 0.2;
      group.rotation.z = t * 0.08;
    },
  };
}

const ARTS = { knot, loxodrome, hilbert, klein, star, coral, lasso, helicoid, sierpinski, mobius, hopf, villarceau };

let renderer;
try {
  renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
} catch {
  renderer = null;
}
const ratio = Math.min(devicePixelRatio, 2);
const target = renderer?.domElement;

function grow(w, h) {
  if (w <= target.width && h <= target.height) return;
  renderer.setSize(Math.max(target.width, w), Math.max(target.height, h), false);
}

function mount(canvas) {
  const context = canvas.getContext("2d");
  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(30, 1, 0.1, 100);
  camera.position.z = 4.7;
  const group = new THREE.Group();
  scene.add(group);
  const art = ARTS[canvas.dataset.art](group);
  const taupe = segments(art.pen.taupe, TAUPE, art.opacity ?? 0.4);
  const olive = segments(art.pen.olive, OLIVE, 1);
  group.add(taupe, olive);
  const view = {
    canvas,
    visible: false,
    born: null,
    frame(now) {
      const { width: w, height: h } = canvas;
      if (this.born === null) this.born = now;
      const age = (now - this.born) / 1000;
      const drawn = still ? 1 : 1 - Math.pow(1 - Math.min(age / 3.2, 1), 3);
      for (const lines of [taupe, olive]) {
        lines.geometry.setDrawRange(0, Math.floor((lines.userData.total * drawn) / 2) * 2);
      }
      art.tick(still ? 6 : age);
      grow(w, h);
      renderer.setViewport(0, 0, w, h);
      renderer.render(scene, camera);
      context.clearRect(0, 0, w, h);
      context.drawImage(target, 0, target.height - h, w, h, 0, 0, w, h);
    },
  };
  new ResizeObserver(() => {
    const w = Math.round(canvas.clientWidth * ratio);
    const h = Math.round(canvas.clientHeight * ratio);
    if (!w || !h) return;
    canvas.width = w;
    canvas.height = h;
    camera.aspect = w / h;
    camera.updateProjectionMatrix();
    if (view.visible) view.frame(performance.now());
  }).observe(canvas);
  return view;
}

const views = renderer ? [...document.querySelectorAll("canvas[data-art]")].map(mount) : [];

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
