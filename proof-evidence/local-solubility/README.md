# Local solubility of Sun’s twelve sextic–quartic forms

For each of [Sun’s twelve coefficient triples](https://github.com/oeis/oeisdata/blob/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349957.seq#L12), every target residue modulo any positive integer has a representative of the specified form with nonnegative coordinates and exact division.

At an odd prime that does not divide the denominator, choose the sixth- and fourth-power coordinates so that the remaining value is nonzero. The two square terms then give a solution in the prime field with a square coordinate that can be lifted. At an odd prime that divides the denominator, the fourth-power coordinate can be set to one and the last square coordinate has a nonzero root from the coefficient table. For the prime two, the table gives seeds modulo eight with an odd last coordinate. Successive lifts give solutions at every prime power. The Chinese remainder theorem combines the coordinates. Applying this to the modulus multiplied by the denominator ensures exact division in the resulting congruence.

`SunTwelve.solubleModExact` is the principal Lean theorem. It was checked by Lean 4.35.0 with trust level zero and warnings as errors, and rechecked with `leanchecker SunTwelveLocal` using the Mathlib revision in the topic’s admitted environment.

Run `python3 scan.py 1000000` to reproduce the independent exact check. Each of the twelve searches covers every input from zero through the supplied limit. The unrestricted exact representation conjecture remains open.
