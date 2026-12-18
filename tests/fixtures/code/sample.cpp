#include <cstdlib>
#include <string>

long half(long n) {
    return n / 2;
}

std::string classify(long n) {
    if (half(n) < 60) {
        return "small";
    }
    return std::to_string(std::labs(n)) + "big";
}
