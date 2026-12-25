# Kernel certificate for the first million inputs

For each of the twelve sextic–quartic forms, Lean proves exact coverage for every input $n t^{12}$ with $0\le n\le 1{,}000{,}000$ and $t\in\mathbb N$.

The verifier computes the bitset for the left terms from the permitted sixth powers and squares. It shifts that bitset by the quotient attached to each supplied $(z,w)$ pair after checking divisibility by the form’s denominator. A soundness theorem recovers a representation from each set bit. The equality of the low $1{,}000{,}001$ bits to the all-ones mask is checked by kernel reduction separately for each form. The Python generator supplies the candidate pairs and can be rerun to reproduce the committed files. The kernel checks each certificate independently of how it was generated.

Scaling $(x,y,z,w)$ by $(t^2,t^6,t^3,t^6)$ multiplies the represented integer by $t^{12}$. This is the weighted-degree scaling used by AlyciaBHZ for [Sun’s companion pair](https://github.com/lean4human/L4H-20261225-094540-1EAF-SunSexticQuarticPair/issues/2). The unrestricted coverage conjecture remains open.

Use Lean 4.35.0 and the topic’s pinned Mathlib revision. Put the certificate directory, its sibling `local-solubility` directory and the pinned dependencies on `LEAN_PATH`. Compile `SunTwelveLocal.lean` from `local-solubility`, then `TwelveFiniteVerifier.lean`, the twelve numbered modules, and `TwelveFiniteCoverage.lean` in that order using `lean -t 0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. Run `leanchecker TwelveFiniteCoverage` from the certificate directory.

To regenerate the twelve numbered source files, run `python3 generate.py 1000000 output` and compare the output files against the committed sources.
