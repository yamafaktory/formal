const std = @import("std");

fn half(n: i64) i64 {
    return @divFloor(n, 2);
}

fn classify(n: i64) []const u8 {
    if (half(n) < 60) {
        return "small";
    }
    return if (@abs(n) > 0) "big" else "zero";
}
