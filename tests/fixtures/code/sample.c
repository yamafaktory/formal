#include <stdlib.h>

long half(long n) {
    return n / 2;
}

const char *classify(long n) {
    if (half(n) < 60) {
        return "small";
    }
    return labs(n) > 0 ? "big" : "zero";
}
