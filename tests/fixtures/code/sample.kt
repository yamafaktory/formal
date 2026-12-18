import kotlin.math.abs

fun half(n: Long): Long {
    return n / 2
}

fun classify(n: Long): String {
    if (half(n) < 60) {
        return "small"
    }
    return abs(n).toString() + "big"
}
