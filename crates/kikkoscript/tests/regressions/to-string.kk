# action: run
# outcome: success
# expect: "I am 5.5 years old"

to-string = data -> magic "to-string" data

age = 5.5

println ("I am " + age.to-string + " years old")
