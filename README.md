# Two Conjectures of Gioan, Sol and Subsol on Fixed Simplex Orientations (`GioanSimplexFixity`)

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero umbrella imports, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalization resolving Conjectures 1 and 2 of E. Gioan, K. Sol and G. Subsol, *Orientations of Simplices Determined by Orderings on the Coordinates of their Vertices*, `arXiv:1602.01641v1`, Sections 3.2 and 3.3.

## Result Summary

Take `d + 1` labelled points in dimension `d`, and let `M` be the square matrix whose top row consists of ones and whose other rows list the coordinates of the points. A linear ordering configuration `C` prescribes a strict total order of the points in each coordinate. It is *fixed* if `det M` has the same nonzero sign for all real points satisfying `C`.

- **Conjecture 1 is true in every dimension.** `C` is fixed if and only if `det M` can be written as a sum of signed products of same-coordinate differences whose formal signs under `C` all agree and are definite. The proof expands the determinant in the gaps between consecutive coordinate values, producing an expression with exactly one difference per coordinate in each term. To show fixity forces all nonzero gap coefficients to share a common sign, Lean isolates each coefficient by fixing one chosen gap per coordinate at `1` and letting the remaining gaps tend to zero through positive values; the determinant sign on those realizations constrains the sign of the isolated coefficient.
- **Conjecture 2 is false.** Being fixed is not equivalent to having a definite formal sign after subtracting one column from another and expanding along the column that changed. The counterexample has five points `A, B, C, D, E` in dimension four, with increasing coordinate orders `ABCDE`, `ACEDB`, `ADEBC`, `DACBE`. Lean certifies its positivity by checking all `256` integer determinants that serve as gap coefficients for nonnegativity and checking one for strict positivity, and rules out every column expansion by checking, for each deleted point, a pair of integer realizations with opposite determinant signs for a chosen induced configuration, which supplies an unknown sign in every expansion along the corresponding column.

All 8 compared declarations in `Challenge.lean` / `Solution.lean` / `comparator.json` are proved unconditionally in `GioanSimplexFixity/Basic.lean`:
1. `fixed_exists_onePerCoordinate`: a fixed configuration has a determinant expression with one factor per coordinate in each term and a definite formal sign
2. `fixed_iff_formallyFixed`: Conjecture 1, in every dimension
3. `det_eq_sum_expansion`: the column expansion identity, over any commutative ring
4. `fixed_of_formallyFixedByExpansion`: formally fixed by expansion implies fixed (Observation 2 of the source)
5. `counterexample_isLinear`: the counterexample orders each coordinate strictly and totally
6. `counterexample_alwaysPos`: every realization of the counterexample has positive determinant
7. `counterexample_not_formallyFixedByExpansion`: no column expansion of the counterexample has a definite formal sign
8. `not_conjecture_2`: Conjecture 2 is false

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all 26 definitions and 8 compared theorem statements (intentional Palomar Comparator `sorry` placeholders).
- `GioanSimplexFixity/Defs.lean`: core definitions matching `Challenge.lean` verbatim.
- `GioanSimplexFixity/Basic.lean`: complete proofs of all 8 compared theorems.
- `GioanSimplexFixity/Sanity.lean`: affirmative and negative tests covering all 26 definitions, plus 4 hypothesis-satisfiability witnesses for the four premise-bearing theorems in `Challenge.lean` and 1 realization-nonemptiness witness for `counterexample_alwaysPos`.
- `GioanSimplexFixity/Verify.lean`: `#print axioms` audit over all 8 public proved theorems.
- `Solution.lean` and `comparator.json`: Palomar Comparator entrypoint and comparison manifest.

## Prior Work and References

- E. Gioan, K. Sol and G. Subsol, *Orientations of Simplices Determined by Orderings on the Coordinates of their Vertices*, `arXiv:1602.01641v1` (`cs.DM`, `math.CO`, 23 pp., 4 February 2016, read in full; source of both conjectures and of Observation 2).
- E. Gioan, K. Sol and G. Subsol, *Orientations of Simplices Determined by Orderings on the Coordinates of their Vertices*, *Proc. 23rd Canadian Conference on Computational Geometry (CCCG 2011)*, Toronto, ON, paper 74, 6 pp. (2011, read in full).
- S. Müller, E. Feliu, G. Regensburger, C. Conradi, A. Shiu, and A. Dickenstein, *Sign Conditions for Injectivity of Generalized Polynomial Maps with Applications to Chemical Reaction Networks and Real Algebraic Geometry*, *Found. Comput. Math.* 16(1) (2016), 69–97 (`https://doi.org/10.1007/s10208-014-9239-3`; preprint `arXiv:1311.5493`, 25 pp., Lemma 2.12 and Theorem 2.13 read directly; paywalled journal version not read; background antecedent for positive-orthant sign conditions on multilinear homogeneous polynomials).
- K. Sol, OEIS [A201973](https://oeis.org/A201973), number of equivalence classes of linear ordering configurations (contributed December 2011, extended to $n = 6$ in May 2012; entry read directly; associated with Gioan, Sol and Subsol's work).
- K. Sol, *Une approche combinatoire novatrice fondée sur les matroïdes orientés pour la caractérisation de la morphologie 3D des structures anatomiques*, Ph.D. dissertation, Université Montpellier 2 / LIRMM (2013, HAL `tel-01375728`; bibliographic metadata checked via HAL API only because direct PDF download is disallowed by `robots.txt`).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
