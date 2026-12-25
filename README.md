# Twelve coefficient triples for a sixth power, a fourth power and two squares

## Original statement

Choose any ordered triple $(a,b,m)$ from the following list.

$(1,7,64),(1,11,12),(1,11,60),(2,1,25)$,

$(2,1,65),(2,11,4),(2,11,20),(2,11,60)$,

$(4,2,9),(4,7,64),(5,11,60),(6,1,10)$.

For every nonnegative integer $n$, are there nonnegative integers $x,y,z,w$ satisfying
$$n=ax^6+y^2+\frac{bz^4+w^2}{m}\,?$$

## Source or original work

Zhi-Wei Sun posed these cases in the comments to his sequence on sums of mixed powers. His revision history records the choices of coefficients.

## Definitions and assumptions

Division is exact. All four variables can take any nonnegative integer value. They may depend on the chosen form and on $n$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Sun on representing integers by mixed powers with a common denominator

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349957.seq

Paper 6b2da03ba3bf4a321ae909e4 / 3 / root

SHA-256: faf040acd290b71309d0f9e4c1a2019b0520ec28b40244d9671a1417b87e2d6d

Zhi-Wei Sun, OEIS A349957, revision seventeen, line twelve, Conjecture four, second part.

%C A349957 (ii) If (a,b,m) is among the triples (1,7,64), (1,11,12), (1,11,60), (2,1,25), (2,1,65), (2,11,4), (2,11,20), (2,11,60), (4,2,9), (4,7,64), (5,11,60), (6,1,10), then each n = 0,1,2,... can be written as a*x^6 + y^2 + (b*z^4 + w^2)/m with x,y,z,w nonnegative integers.
