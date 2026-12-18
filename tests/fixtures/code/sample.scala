object Sample {
  def half(n: Long): Long = n / 2

  def classify(n: Long): String =
    if (half(n) < 60) "small"
    else math.abs(n).toString + "big"
}
