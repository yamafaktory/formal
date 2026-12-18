defmodule Sample do
  def half(n), do: div(n, 2)

  def classify(n) do
    if half(n) < 60 do
      "small"
    else
      Integer.to_string(abs(n)) <> "big"
    end
  end
end
