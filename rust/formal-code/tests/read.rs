//! What formal reads from a sample in each language it has a grammar for.

use std::{
    fs,
    path::PathBuf,
};

use formal_code::{
    Unread,
    language,
    languages,
    read,
};

#[derive(serde::Deserialize)]
struct Expected {
    read: Vec<Read>,
}

#[derive(serde::Deserialize)]
struct Read {
    file: String,
    function: String,
    uses: Vec<String>,
    numbers: Vec<i128>,
    strings: Vec<String>,
    integers: Vec<String>,
}

fn samples() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/code")
}

fn expected() -> Expected {
    toml::from_str(&fs::read_to_string(samples().join("expected.toml")).expect("readable"))
        .expect("the expected facts parse")
}

#[test]
fn each_sample_gives_its_uses_and_constants() {
    let mut wrong = Vec::new();
    for expected in expected().read {
        let source = fs::read_to_string(samples().join(&expected.file)).expect("readable");
        match read(&expected.file, &source, &expected.function) {
            Ok(function)
                if (
                    function.uses.as_slice(),
                    function.numbers.as_slice(),
                    function.strings.as_slice(),
                    function.integers.as_slice(),
                ) == (
                    expected.uses.as_slice(),
                    expected.numbers.as_slice(),
                    expected.strings.as_slice(),
                    expected
                        .integers
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>()
                        .as_slice(),
                ) => {}
            found => wrong.push(format!(
                "{} {}: {found:?}",
                expected.file, expected.function
            )),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn every_language_has_a_sample() {
    let read = expected().read;
    let missing: Vec<&str> = languages()
        .into_iter()
        .filter(|name| !read.iter().any(|read| language(&read.file) == Some(*name)))
        .collect();
    assert!(missing.is_empty(), "{missing:?}");
}

#[test]
fn a_file_without_a_grammar_or_without_the_function_is_unread() {
    assert_eq!(read("model.xyz", "", "f"), Err(Unread::Language));
    assert_eq!(
        read("sample.py", "def g():\n    return 1\n", "f"),
        Err(Unread::Name)
    );
}

#[test]
fn a_literal_with_a_leading_zero_seeds_its_octal_and_its_decimal_reading() {
    let read = read(
        "mask.c",
        "int mask(int m) { return m & 0755 & 0x1F & 09 & 0; }\n",
        "mask",
    )
    .expect("it reads");
    assert_eq!(read.numbers, [493, 755, 31, 9, 0]);
}

#[test]
fn each_language_gives_its_floats() {
    let samples = [
        (
            "m.c",
            "double f(double x) { return x < 0.25 ? 1.5e-3f : 7; }",
        ),
        (
            "m.cpp",
            "double f(double x) { return x < 0.25 ? 1.5e-3f : 7; }",
        ),
        (
            "m.cs",
            "class M { double f(double x) { return x < 0.25 ? 1.5e-3d : 7; } }",
        ),
        (
            "m.dart",
            "double f(double x) { return x < 0.25 ? 1.5e-3 : 7; }",
        ),
        (
            "m.ex",
            "defmodule M do\n  def f(x) do\n    if x < 0.25, do: 1.5e-3, else: 7\n  end\nend",
        ),
        (
            "m.f90",
            "function f(x)\n  real :: x, f\n  f = x * 0.25_dp + 1.5d-3 + 7\nend function f",
        ),
        (
            "m.go",
            "package m\nfunc f(x float64) float64 { if x < 0.25 { return 1.5e-3 }; return 7 }",
        ),
        ("m.hs", "f x = if x < 0.25 then 1.5e-3 else 7"),
        (
            "M.java",
            "class M { double f(double x) { return x < 0.25 ? 1.5e-3d : 7; } }",
        ),
        ("m.jl", "function f(x)\n  x < 0.25 ? 1.5e-3 : 7\nend"),
        ("m.js", "function f(x) { return x < 0.25 ? 1.5e-3 : 7 }"),
        (
            "m.kt",
            "fun f(x: Double): Double { return if (x < 0.25) 1.5e-3 else 7 }",
        ),
        (
            "m.lua",
            "function f(x)\n  if x < 0.25 then return 1.5e-3 end\n  return 7\nend",
        ),
        ("m.ml", "let f x = if x < 0.25 then 1.5e-3 else float 7"),
        (
            "m.php",
            "<?php function f($x) { return $x < 0.25 ? 1.5e-3 : 7; }",
        ),
        ("m.py", "def f(x):\n    return 1.5e-3 if x < 0.25 else 7"),
        ("m.R", "f <- function(x) if (x < 0.25) 1.5e-3 else 7"),
        ("m.rb", "def f(x)\n  x < 0.25 ? 1.5e-3 : 7\nend"),
        (
            "m.rs",
            "fn f(x: f64) -> f64 { if x < 0.25 { 1.5e-3_f64 } else { 7 } }",
        ),
        ("m.scala", "def f(x: Double) = if (x < 0.25) 1.5e-3 else 7"),
        (
            "m.swift",
            "func f(x: Double) -> Double { return x < 0.25 ? 1.5e-3 : 7 }",
        ),
        (
            "m.ts",
            "function f(x: number) { return x < 0.25 ? 1.5e-3 : 7 }",
        ),
        (
            "m.tsx",
            "function f(x: number) { return x < 0.25 ? 1.5e-3 : 7 }",
        ),
        (
            "m.zig",
            "fn f(x: f64) f64 { return if (x < 0.25) 1.5e-3 else 7; }",
        ),
    ];
    let covered: Vec<_> = samples
        .iter()
        .filter_map(|(file, _)| language(file))
        .collect();
    assert_eq!(covered.len(), languages().len());
    let wrong: Vec<String> = samples
        .iter()
        .filter_map(|(file, source)| {
            let read = read(file, source, "f").expect("it reads");
            let mut floats = read.floats.clone();
            floats.sort();
            (floats != ["0.25", "1.5e-3"] || read.numbers != [7])
                .then(|| format!("{file}: {:?} {:?}", read.floats, read.numbers))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_float_keeps_its_value_whatever_the_way_its_language_writes_it() {
    for (file, source, floats, numbers) in [
        (
            "m.f90",
            "function f(x)\n  f = x * 0.1235_8 + 2._4 + 100_8\nend function f",
            vec!["0.1235", "2."],
            vec![100],
        ),
        (
            "m.jl",
            "f(x) = x * 1.5f-3 + 2f0",
            vec!["1.5e-3", "2e0"],
            vec![],
        ),
        (
            "m.scala",
            "def f(x: Double) = if (x < -0.35) -7 else 1",
            vec!["0.35"],
            vec![7, 1],
        ),
        (
            "m.rs",
            "fn f(x: f64) -> f64 { x * 1_000.5 + 2.5f32 }",
            vec!["1000.5", "2.5"],
            vec![],
        ),
    ] {
        let read = read(file, source, "f").expect("it reads");
        assert_eq!(read.floats, floats, "{file}");
        assert_eq!(read.numbers, numbers, "{file}");
    }
}

#[test]
fn the_width_of_a_float_literal_comes_from_its_text() {
    for (file, source, widths) in [
        ("m.jl", "g(x) = x < 0.1f0", (true, false)),
        ("m.jl", "g(x) = x < 0.1", (false, false)),
        (
            "m.f90",
            "function g(x)\n  real(sp) :: x\n  g = x * 0.1_sp\nend function g",
            (true, false),
        ),
        (
            "m.f90",
            "function g(x)\n  g = x * 0.1\nend function g",
            (true, false),
        ),
        (
            "m.f90",
            "function g(x)\n  g = x * 0.1_dp\nend function g",
            (false, true),
        ),
        (
            "m.f90",
            "function g(x)\n  double precision :: x\n  g = x * 0.1\nend function g",
            (true, true),
        ),
        (
            "m.c",
            "double g(double x) { return x < 0.1 ? 1 : (float) 2; }",
            (true, true),
        ),
        ("m.rs", "fn g(x: u8) -> u8 { x ^ 0x1f }", (false, false)),
        (
            "m.c",
            "int g(real_t x) { return x > -0x1F && x < 0.1; }",
            (false, false),
        ),
        ("m.rs", "fn g(x: T) -> T { x * 0.5f64 }", (false, true)),
    ] {
        let read = read(file, source, "g").expect("it reads");
        assert_eq!((read.single, read.double), widths, "{file} {source}");
    }
    let source = "function g(x)\n  g = x * 1.5d-3\nend function g";
    assert_eq!(
        read("m.f90", source, "g").expect("it reads").floats,
        ["1.5e-3"]
    );
}

#[test]
fn a_method_called_inside_a_macro_is_a_use() {
    let source = "impl S { fn half(&self, n: u64) -> u64 { n } fn third(n: u64) -> u64 { n } fn quarter(&self) {} fn all(&self, n: u64) -> Vec<u64> { let quarter = 1; vec![self.half(n), Self::third(3), quarter] } }";
    assert_eq!(
        read("m.rs", source, "all").expect("it reads").uses,
        ["half", "third"]
    );
}

const WIDE: &[(&str, &str, bool)] = &[
    ("m.py", "def f(n):\n    return n\n", true),
    ("m.rb", "def f(n)\n  n\nend\n", true),
    ("m.ex", "defmodule M do\n  def f(n), do: n\nend\n", true),
    ("m.hs", "f :: Integer -> Integer\nf n = n\n", true),
    (
        "m.hs",
        "f :: Int -> Int\nf n = fromIntegral (fromIntegral n * 2 :: Integer)\n",
        false,
    ),
    (
        "M.java",
        "class M { BigInteger f(BigInteger n, int e) { return n; } }",
        true,
    ),
    (
        "M.java",
        "class M { long f(long n) { BigInteger x = BigInteger.valueOf(n); return 1; } }",
        false,
    ),
    (
        "m.kt",
        "fun f(n: BigInteger): BigInteger { return n }",
        true,
    ),
    (
        "m.kt",
        "fun f(n: Long): Long { val x: BigInteger = n.toBigInteger(); return 1 }",
        false,
    ),
    ("m.scala", "def f(n: BigInt): BigInt = n", true),
    ("m.scala", "def f(n: BigInteger): Long = 1", true),
    ("m.scala", "def f(k: Int)(n: BigInt): BigInt = n", true),
    (
        "m.hs",
        "f :: Int -> Int\nf n = (fromInteger :: Integer -> Int) (toInteger n `mod` 7)\n",
        false,
    ),
    ("m.ml", "let f = fun (n : Z.t) -> n", true),
    ("m.kt", "fun BigInteger.f(k: Int): Int { return k }", true),
    (
        "m.kt",
        "fun f(k: Int): BigInteger { return BigInteger.ONE }",
        false,
    ),
    ("m.ts", "const f: (n: bigint) => bigint = (n) => n;", true),
    (
        "m.ts",
        "function f(n: number): number { const g: (x: bigint) => bigint = helper; return Number(g(BigInt(n))); }",
        false,
    ),
    (
        "m.ts",
        "function f(n: number): number { let g: (x: bigint) => bigint; return 1; }",
        false,
    ),
    (
        "m.scala",
        "def f(n: Long): Long = { val x: BigInt = n; 1 }",
        false,
    ),
    (
        "m.cs",
        "class M { BigInteger f(BigInteger n) { return n; } }",
        true,
    ),
    (
        "m.cs",
        "class M { long f(long n) { return (long)(BigInteger.Multiply(n, n) % 7); } }",
        false,
    ),
    ("m.jl", "function f(n::BigInt)\n  n\nend", true),
    (
        "m.jl",
        "function f(n::Int64)\n  Int64(BigInt(n) % 7)\nend",
        false,
    ),
    ("m.jl", "f(n::BigInt) = n", true),
    ("m.jl", "f(n::Int64) = Int64(BigInt(n) % 7)", false),
    (
        "m.go",
        "package m\nfunc f(n *big.Int) *big.Int { return n }",
        true,
    ),
    (
        "m.go",
        "package m\nfunc f(n int64) int64 { x := new(big.Int); return x.Int64() }",
        false,
    ),
    ("m.dart", "BigInt f(BigInt n) { return n; }", true),
    (
        "m.dart",
        "int f(int n) { BigInt x = BigInt.from(n); return 1; }",
        false,
    ),
    ("m.rs", "fn f(n: BigUint, k: u32) -> BigUint { n }", true),
    (
        "m.rs",
        "fn f(n: u64) -> u64 { let x: BigUint = n.into(); 1 }",
        false,
    ),
    ("m.rs", "fn f(n: u128) -> u128 { n }", true),
    (
        "m.rs",
        "fn f(a: u64, b: u64, m: u64) -> u64 { (a as u128 * b as u128 % m as u128) as u64 }",
        false,
    ),
    ("m.c", "int64_t f(__int128 a) { return a; }", true),
    (
        "m.c",
        "int64_t f(int64_t a) { return (__int128) a * a; }",
        false,
    ),
    ("m.cpp", "mpz_class f(mpz_class n) { return n; }", true),
    ("m.swift", "func f(n: BigInt) -> BigInt { return n }", true),
    ("m.swift", "func f(n: Int128) -> Int128 { return n }", true),
    (
        "m.php",
        "<?php function f(GMP $n): GMP { return $n; }",
        true,
    ),
    ("m.ts", "function f(n: bigint): bigint { return n; }", true),
    ("m.ts", "const f = (n: bigint): bigint => n;", true),
    (
        "m.ts",
        "function f(n: number): number { const x: bigint = BigInt(n); return 1; }",
        false,
    ),
    ("m.js", "function f(n) { return BigInt(n) * 2n; }", false),
    ("m.rs", "fn f(n: Ticks) -> Ticks { n }", false),
    ("m.lua", "function f(n) return n end", false),
];

#[test]
fn only_a_parameter_of_a_big_integer_type_is_wide() {
    for (file, source, wide) in WIDE {
        assert_eq!(
            read(file, source, "f").expect("it reads").wide,
            *wide,
            "{file} {source}"
        );
    }
}

#[test]
fn each_language_names_the_width_of_its_floats() {
    for (file, narrow, wide) in [
        (
            "m.rs",
            "fn f(x: f32) -> bool { x < 0.35 }",
            "fn f(x: f64) -> bool { x < 0.35 }",
        ),
        (
            "m.zig",
            "fn f(x: f32) bool { return x < 0.35; }",
            "fn f(x: f64) bool { return x < 0.35; }",
        ),
        (
            "m.c",
            "int f(float x) { return x < 0.35; }",
            "int f(double x) { return x < 0.35; }",
        ),
        (
            "m.cpp",
            "bool f(auto x) { return x < 0.35f; }",
            "bool f(double x) { return x < 0.35; }",
        ),
        (
            "m.cs",
            "class M { bool f(float x) { return x < 0.35; } }",
            "class M { bool f(double x) { return x < 0.35; } }",
        ),
        (
            "M.java",
            "class M { boolean f(float x) { return x < 0.35; } }",
            "class M { boolean f(double x) { return x < 0.35; } }",
        ),
        (
            "m.go",
            "package m\nfunc f(x float32) bool { return x < 0.35 }",
            "package m\nfunc f(x float64) bool { return x < 0.35 }",
        ),
        (
            "m.swift",
            "func f(x: Float) -> Bool { return x < 0.35 }",
            "func f(x: Double) -> Bool { return x < 0.35 }",
        ),
        (
            "m.kt",
            "fun f(x: Float): Boolean { return x < 0.35 }",
            "fun f(x: Double): Boolean { return x < 0.35 }",
        ),
        (
            "m.jl",
            "function f(x::Float32)\n  x < 0.35\nend",
            "function f(x::Float64)\n  x < 0.35\nend",
        ),
        (
            "m.scala",
            "def f(x: Float) = x < 0.35",
            "def f(x: Double) = x < 0.35",
        ),
        (
            "m.f90",
            "function f(x)\n  real(4) :: x\n  f = x * 0.35\nend function f",
            "function f(x)\n  real(8) :: x\n  f = x * 0.35_8\nend function f",
        ),
    ] {
        let of = |source| {
            let read = read(file, source, "f").expect("it reads");
            (read.single, read.double)
        };
        assert_eq!(of(narrow), (true, false), "{file}");
        assert_eq!(of(wide), (false, true), "{file}");
    }
}

#[test]
fn each_language_with_128_bit_integers_names_them() {
    let samples = [
        ("m.rs", "fn f(a: i128, b: u128) -> i128 { a }"),
        ("m.zig", "fn f(a: i128, b: u128) i128 { return a; }"),
        (
            "m.c",
            "int64_t f(__int128 a, __int128 unsigned b) { return a; }",
        ),
        (
            "m.cpp",
            "int64_t f(__int128_t a, __uint128_t b) { return a; }",
        ),
        (
            "m.cs",
            "class M { bool f(Int128 a, UInt128 b) { return true; } }",
        ),
        ("m.jl", "function f(a::Int128, b::UInt128)\n  a\nend"),
        (
            "m.swift",
            "func f(a: Int128, b: UInt128) -> Int128 { return a }",
        ),
    ];
    let wrong: Vec<String> = samples
        .iter()
        .filter_map(|(file, source)| {
            let read = read(file, source, "f").expect("it reads");
            let wide: Vec<_> = read
                .integers
                .iter()
                .filter(|width| width.ends_with("128"))
                .collect();
            (wide != [&"i128", &"u128"]).then(|| format!("{file}: {:?}", read.integers))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_bare_name_is_not_a_use_of_a_method() {
    let samples = [
        (
            "m.py",
            "class Ring:\n    def min(self, a):\n        return a\n\n    @staticmethod\n    def max(a):\n        return a\n\n    def own(self, a):\n        return self.min(a) + Ring.max(a)\n\n\ndef half(a):\n    return a\n\n\ndef near(a):\n    return min(a, max(half(a), 1))\n",
        ),
        (
            "m.ts",
            "class Ring {\n  min(a) { return a }\n  static max(a) { return a }\n  own(a) { return this.min(a) + Ring.max(a) }\n}\nfunction half(a) { return a }\nfunction near(a) { return min(a, max(half(a), 1)) }\n",
        ),
        (
            "m.rs",
            "struct Ring;\nimpl Ring {\n    fn min(&self, a: i64) -> i64 { a }\n    fn max(a: i64) -> i64 { a }\n    fn own(&self, a: i64) -> i64 { self.min(a) + Self::max(a) }\n}\nfn half(a: i64) -> i64 { a }\nfn near(a: i64) -> i64 { min(a, max(half(a), 1)) }\n",
        ),
    ];
    for (file, source) in samples {
        let uses = |name: &str| read(file, source, name).expect("it reads").uses;
        assert_eq!(uses("near"), ["half"], "{file}");
        assert_eq!(uses("own"), ["min", "max"], "{file}");
    }
}

#[test]
fn a_function_passed_as_a_value_is_a_use() {
    let source =
        "def half(n):\n    return n // 2\n\n\ndef halves(xs):\n    return list(map(half, xs))\n";
    assert_eq!(
        read("m.py", source, "m.halves").expect("it reads").uses,
        ["half"]
    );
}
