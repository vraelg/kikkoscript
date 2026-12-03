# action: desugar
# outcome: syntax

syntax 'macro-one x {
    println "In macro-one!"
}

syntax x 'macro-two {
    println "In macro-two!"
}

macro-one macro-two   # which one do you call?
