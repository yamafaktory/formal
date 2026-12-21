let half (n : int) = n / 2

let classify (n : int) =
  if half n < 60 then "small"
  else string_of_int (abs n) ^ "big"

let widen (n : Int32.t) : Int64.t = Int64.of_int32 n
