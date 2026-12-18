namespace Gcd

def inI64 (a : Int) : Bool := -9223372036854775808 ≤ a && a < 9223372036854775808

def wrap (a : Int) : Int := if a ≥ 9223372036854775808 then a - 18446744073709551616 else a

/-- code: vendor/num-integer/src/lib.rs gcd -/
def gcd (input : Int × Int) : Int := wrap (Int.gcd input.1 input.2)

def gcd.valid (input : Int × Int) : Bool := inI64 input.1 && inI64 input.2

def gcd.inputs : List (Int × Int) := [(12, 18), (-4, 6)]

def six : Prop := gcd (12, 18) = 6

end Gcd
