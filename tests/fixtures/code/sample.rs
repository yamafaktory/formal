fn half(n: i64) -> i64 {
    n / 2
}

fn classify(n: i64) -> String {
    if half(n) < 60 {
        return "small".to_string();
    }
    format!("{}big", n.abs())
}
