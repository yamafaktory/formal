function half(n) {
  return Math.floor(n / 2);
}

function classify(n) {
  if (half(n) < 60) {
    return "small";
  }
  return String(Math.abs(n)) + "big";
}
