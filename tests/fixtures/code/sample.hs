module Sample where

half :: Int -> Int
half n = n `div` 2

classify :: Int -> String
classify n
  | half n < 60 = "small"
  | otherwise = show (abs n) ++ "big"
