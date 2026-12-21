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

unsigned int narrow(signed char a, unsigned char b, short int c, unsigned short int d) {
    return a + b + c + d;
}

unsigned long int wide(long unsigned int a, long long int b, int c) {
    return a + b + c;
}

double real(long double a, uint64_t b, int32_t c) {
    return a + b + c;
}

unsigned mixed(signed a, char unsigned b, int short c, unsigned const int d, int long unsigned e) {
    return a + b + c + d + e;
}
