# Barriers and Scope (`GioanSimplexFixity`)

## External Lean Barriers

None. All 8 of 8 compared claims in `Challenge.lean` / `Solution.lean` / `comparator.json` are stated without any cited hypothesis and proved in pure-kernel Lean 4.35 (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, no umbrella import of Mathlib).

## Not Formalized

The public package for the [companion paper](https://mathdiscoveries.org/results/arxiv-1602-01641-gioan-sol-subsol-simplex-fixity) includes the census program and its output. The program enumerates all 5,097 equivalence classes of five-point linear ordering configurations by exact integer arithmetic outside Lean. Of the 36 fixed classes, 19 are formally fixed by expansion and 17 are counterexamples to Conjecture 2. No compared theorem states or uses it.

## Literature Verification Scope

- E. Gioan, K. Sol and G. Subsol, *Orientations of Simplices Determined by Orderings on the Coordinates of their Vertices*, `arXiv:1602.01641v1` (`cs.DM`, `math.CO`, 23 pp., 4 February 2016, Sections 3.2 and 3.3): open-access source read in full.
- E. Gioan, K. Sol and G. Subsol, *Orientations of Simplices Determined by Orderings on the Coordinates of their Vertices*, *Proc. 23rd Canadian Conference on Computational Geometry (CCCG 2011)*, Toronto, ON, paper 74, 6 pp.: open-access proceedings PDF read in full.
- S. Müller, E. Feliu, G. Regensburger, C. Conradi, A. Shiu, and A. Dickenstein, *Sign Conditions for Injectivity of Generalized Polynomial Maps with Applications to Chemical Reaction Networks and Real Algebraic Geometry*, *Found. Comput. Math.* 16(1) (2016), 69–97 (`doi:10.1007/s10208-014-9239-3`; preprint `arXiv:1311.5493`, 25 pp.): Lemma 2.12 and Theorem 2.13 read directly in open-access preprint (paywalled journal version not read); `cutDet_nonneg` and `cutDet_nonpos` adapt the coefficient argument of Lemma 2.12 to consecutive-gap determinant expansions.
- K. Sol, OEIS `A201973` (contributed December 2011, extended to $n = 6$ in May 2012; associated with Gioan, Sol and Subsol's work): entry read directly.
- K. Sol, *Une approche combinatoire novatrice fondée sur les matroïdes orientés pour la caractérisation de la morphologie 3D des structures anatomiques*, Ph.D. dissertation, Université Montpellier 2 / LIRMM (2013, HAL `tel-01375728`): bibliographic metadata checked via the HAL search API only; direct PDF download on the HAL server is disallowed by `robots.txt`, so full text was not read.
