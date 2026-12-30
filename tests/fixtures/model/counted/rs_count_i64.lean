namespace CountI64

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 4294967295, 999, 998, 1000]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.power (a b : Int) : Option Int :=
  if b < 0 then none
  else if a = 0 ∨ a = 1 then some (if b = 0 then 1 else a)
  else if a = -1 then some (if b % 2 = 0 then 1 else -1)
  else if b > 128 then none
  else some (a ^ b.toNat)

def Lang.turned (low : Int) (bits : Nat) (n : Int) : Int := (n - low) % 2 ^ bits + low

def Lang.rotated (low : Int) (bits : Nat) (n k : Int) : Int :=
  let (m, k) := (n % 2 ^ bits, (k % bits).toNat)
  turned low bits (m * 2 ^ k % 2 ^ bits + m / 2 ^ (bits - k))

def Lang.rotatedRight (low : Int) (bits : Nat) (n k : Int) : Int := rotated low bits n (-k)

def Lang.bitsOf (bits : Nat) (n : Int) : List Bool :=
  (List.range bits).map fun k => (n % 2 ^ bits).toNat.testBit k

def Lang.swappedBytes (low : Int) (bits : Nat) (n : Int) : Int :=
  turned low bits ((List.range (bits / 8)).foldl
    (fun sum k => sum * 256 + n % 2 ^ bits / 256 ^ k % 256) 0)

def Lang.reversedBits (low : Int) (bits : Nat) (n : Int) : Int :=
  turned low bits ((bitsOf bits n).foldl (fun sum bit => sum * 2 + (if bit then 1 else 0)) 0)

def Lang.onesIn (bits : Nat) (n : Int) : Int := Int.ofNat ((bitsOf bits n).count true)

def Lang.zerosIn (bits : Nat) (n : Int) : Int := Int.ofNat ((bitsOf bits n).count false)

def Lang.zerosLast (bits : Nat) (n : Int) : Int :=
  Int.ofNat ((bitsOf bits n).takeWhile (!·)).length

def Lang.onesLast (bits : Nat) (n : Int) : Int := Int.ofNat ((bitsOf bits n).takeWhile (·)).length

def Lang.zerosFirst (bits : Nat) (n : Int) : Int :=
  Int.ofNat ((bitsOf bits n).reverse.takeWhile (!·)).length

def Lang.onesFirst (bits : Nat) (n : Int) : Int :=
  Int.ofNat ((bitsOf bits n).reverse.takeWhile (·)).length

def Lang.logOf (base n : Int) : Option Int :=
  if n ≤ 0 then none
  else some (Int.ofNat ((List.range 128).countP fun k => decide (base ^ (k + 1) ≤ n)))

def Lang.logTwo (n : Int) : Option Int := logOf 2 n

def Lang.logTen (n : Int) : Option Int := logOf 10 n

def Lang.logIn (n base : Int) : Option Int := if base < 2 then none else logOf base n

def Lang.over (low high : Int) (bits : Nat) (n : Int) : Int × Bool :=
  (turned low bits n, decide (n < low ∨ high < n))

def Lang.addedOver (low high : Int) (bits : Nat) (a b : Int) : Int × Bool :=
  over low high bits (a + b)

def Lang.takenOver (low high : Int) (bits : Nat) (a b : Int) : Int × Bool :=
  over low high bits (a - b)

def Lang.timesOver (low high : Int) (bits : Nat) (a b : Int) : Int × Bool :=
  over low high bits (a * b)

def Lang.kept (low high n : Int) : Int := max low (min high n)

def Lang.heldIn (low high n : Int) : Option Int := if low ≤ n ∧ n ≤ high then some n else none

def Lang.timesKept (low high a b : Int) : Int := kept low high (a * b)

def Lang.powerHeld (low high a b : Int) : Option Int := (power a b).bind (heldIn low high)

def Lang.powerKept (low high a b : Int) : Int :=
  match power a b with
  | some n => kept low high n
  | none => if a < 0 ∧ b % 2 = 1 then low else high

def Lang.powerMod (m a : Int) : Nat → Nat → Int
  | 0, _ => 1
  | fuel + 1, b =>
    if b = 0 then 1
    else
      let half := powerMod m (a * a % m) fuel (b / 2)
      if b % 2 = 1 then a * half % m else half

def Lang.powerTurned (low : Int) (bits : Nat) (a b : Int) : Int :=
  turned low bits (powerMod (2 ^ bits) (a % 2 ^ bits) 33 b.toNat)

def Lang.shiftedLeft (low : Int) (bits : Nat) (a k : Int) : Int :=
  turned low bits (a * 2 ^ (k % bits).toNat)

def Lang.shiftedRight (bits : Nat) (a k : Int) : Int := a / 2 ^ (k % bits).toNat

def Lang.shiftedLeftHeld (low : Int) (bits : Nat) (a k : Int) : Option Int :=
  if k < bits then some (shiftedLeft low bits a k) else none

def Lang.shiftedRightHeld (bits : Nat) (a k : Int) : Option Int :=
  if k < bits then some (shiftedRight bits a k) else none

def Lang.dividedHeld (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.tdiv a b)

def Lang.leftHeld (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.tmod a b)

def Lang.euclid (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.ediv a b)

def Lang.euclidLeft (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.emod a b)

def Lang.minusHeld (low high n : Int) : Option Int := heldIn low high (-n)

def Lang.minusTurned (low : Int) (bits : Nat) (n : Int) : Int := turned low bits (-n)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs count_i64 -/
def count_i64 (input : Int × Int × Int) : Option ((List Int) × (List (Option Int)) × (List Int) × (List Bool)) := do
  let mut a : Int := input.1
  let b : Int := input.2.1
  let k : Int := input.2.2
  let over_m0_2142 : (List (Int × Bool)) := [(Lang.addedOver (-9223372036854775808) 9223372036854775807 64 a b), (Lang.takenOver (-9223372036854775808) 9223372036854775807 64 a b), (Lang.timesOver (-9223372036854775808) 9223372036854775807 64 a b)]
  let mut same_m0_2142 : (List Int) := [(Lang.rotated (-9223372036854775808) 64 a k), (Lang.rotatedRight (-9223372036854775808) 64 a k), (Lang.swappedBytes (-9223372036854775808) 64 a), (Lang.reversedBits (-9223372036854775808) 64 a), (Lang.timesKept (-9223372036854775808) 9223372036854775807 a b), (Lang.powerKept (-9223372036854775808) 9223372036854775807 a k), (Lang.powerTurned (-9223372036854775808) 64 a k), (Lang.shiftedLeft (-9223372036854775808) 64 a k), (Lang.shiftedRight 64 a k), (Lang.minusTurned (-9223372036854775808) 64 a)]
  let v'2 : (List Int) := same_m0_2142
  let v'3 : (List Int) := (Lang.each over_m0_2142 (fun (v'1 : (Int × Bool)) => v'1.1))
  let v'4 : (List Int) := v'2
  same_m0_2142 := (List.append v'4 v'3)
  let held_m0_2142 : (List (Option Int)) := [(Lang.powerHeld (-9223372036854775808) 9223372036854775807 a k), (Lang.shiftedLeftHeld (-9223372036854775808) 64 a k), (Lang.shiftedRightHeld 64 a k), (Lang.dividedHeld (-9223372036854775808) a b), (Lang.leftHeld (-9223372036854775808) a b), (Lang.euclid (-9223372036854775808) a b), (Lang.euclidLeft (-9223372036854775808) a b), (Lang.minusHeld (-9223372036854775808) 9223372036854775807 a)]
  let counts_m0_2142 : (List Int) := [(Lang.onesIn 64 a), (Lang.zerosIn 64 a), (Lang.zerosFirst 64 a), (Lang.zerosLast 64 a), (Lang.onesFirst 64 a), (Lang.onesLast 64 a), 64, (Option.getD (Lang.logTwo a) 999), (Option.getD (Lang.logTen a) 999), (Option.getD (Lang.logIn a b) 999)]
  return (same_m0_2142, held_m0_2142, counts_m0_2142, (Lang.each over_m0_2142 (fun (v'5 : (Int × Bool)) => v'5.2)))

def count_i64.valid (input : Int × Int × Int) : Bool := (i64 input.1).isSome && (i64 input.2.1).isSome && (u32 input.2.2).isSome

def count_i64.inputs : List (Int × Int × Int) := [(0, 0, 0), (1, 1, 1)]

def count_i64_never_stops : Prop := ∀ input : Int × Int × Int, count_i64.valid input = true → (count_i64 input).isSome = true

end CountI64
