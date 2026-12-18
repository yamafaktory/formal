let half (n : int) = n / 2

let classify (n : int) =
  if half n < 60 then "small"
  else string_of_int (abs n) ^ "big"
