(call
  target: (identifier) @keyword
  (arguments
    [(call target: (identifier) @name)
     (identifier) @name
     (binary_operator left: (call target: (identifier) @name))])
  (#any-of? @keyword "def" "defp")) @function
(identifier) @use
[(integer) (float)] @number
(quoted_content) @string
(call) @parameters @wide
