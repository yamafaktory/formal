let half n = n / 2

let classify n =
  if half n < 60 then "small"
  else string_of_int (abs n) ^ "big"
