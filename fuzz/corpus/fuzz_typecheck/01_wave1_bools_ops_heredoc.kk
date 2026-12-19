flag = true
neg = -5
sum-val = 10 + 20 - 3
s = "a" ~ "b"
xs = [1, 2] ++ [3, 4]
doc = """
  hello ${= to-string sum-val =}
  world
  """
raw = '''
  line 1
    line 2
  '''
(flag, neg, sum-val, s, xs, doc, raw)
