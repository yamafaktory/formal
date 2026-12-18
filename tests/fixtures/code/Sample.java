class Sample {
    static long half(long n) {
        return n / 2;
    }

    static String classify(long n) {
        if (half(n) < 60) {
            return "small";
        }
        return Math.abs(n) + "big";
    }
}
