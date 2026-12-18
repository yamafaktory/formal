function half(n: number): number {
  return Math.floor(n / 2);
}

function classify(n: number): string {
  if (half(n) < 60) {
    return "small";
  }
  return String(Math.abs(n)) + "big";
}
