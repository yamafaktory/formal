module Sample where

half :: Integer -> Integer
half n = n `div` 2

classify :: Integer -> String
classify n
  | half n < 60 = "small"
  | otherwise = show (abs n) ++ "big"
