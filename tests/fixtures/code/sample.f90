module sample
contains
  integer function half(n)
    integer, intent(in) :: n
    half = n / 2
  end function half

  character(len=5) function classify(n)
    integer, intent(in) :: n
    if (half(n) < 60) then
      classify = "small"
    else
      classify = "big"
    end if
  end function classify
end module sample
