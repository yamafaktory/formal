half <- function(n) {
  n %/% 2
}

classify <- function(n) {
  if (half(n) < 60) {
    return("small")
  }
  paste0(abs(n), "big")
}
