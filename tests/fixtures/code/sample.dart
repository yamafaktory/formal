int half(int n) {
  return n ~/ 2;
}

String classify(int n) {
  if (half(n) < 60) {
    return "small";
  }
  return n.abs().toString() + "big";
}
