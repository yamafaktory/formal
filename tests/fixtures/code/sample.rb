def half(n)
  n / 2
end

def classify(n)
  return "small" if half(n) < 60

  n.abs.to_s + "big"
end
