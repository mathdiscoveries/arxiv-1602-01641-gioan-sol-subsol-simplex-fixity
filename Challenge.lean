/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Defs.Unbundled

/-!
# Simplex orientations determined by coordinate orders

Definitions for Conjectures 1 and 2 of E. Gioan, K. Sol and G. Subsol, *Orientations of Simplices
Determined by Orderings on the Coordinates of their Vertices*, arXiv:1602.01641v1, Sections 3.2
and 3.3.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace GioanSimplexFixity

/-- An ordering configuration on `n` labelled points and `d` coordinates. The proposition
`C b e f` says that point `e` comes strictly before point `f` in coordinate `b`. -/
abbrev Config (n d : ℕ) := Fin d → Fin n → Fin n → Prop

/-- Every coordinate carries a strict total order on the points. -/
def IsLinearConfig {n d : ℕ} (C : Config n d) : Prop :=
  ∀ b, IsStrictTotalOrder (Fin n) (C b)

/-- The square matrix attached to `d + 1` points in dimension `d`. Its top row consists of ones,
row `b + 1` lists coordinate `b`, and the columns are the points. -/
def pointMatrix {R : Type*} [CommRing R] {d : ℕ} (x : Fin (d + 1) → Fin d → R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of (Fin.cons (α := fun _ => Fin (d + 1) → R) (fun _ => 1) fun b e => x e b)

/-- The real points `x` realize the configuration `C`. -/
def Satisfies {n d : ℕ} (C : Config n d) (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ b e f, C b e f → x e b < x f b

/-- Every realization of `C` has positive determinant. -/
def AlwaysPos {d : ℕ} (C : Config (d + 1) d) : Prop :=
  ∀ x, Satisfies C x → 0 < (pointMatrix x).det

/-- Every realization of `C` has negative determinant. -/
def AlwaysNeg {d : ℕ} (C : Config (d + 1) d) : Prop :=
  ∀ x, Satisfies C x → (pointMatrix x).det < 0

/-- The configuration is fixed: all its realizations have the same nonzero determinant sign. -/
def Fixed {d : ℕ} (C : Config (d + 1) d) : Prop :=
  AlwaysPos C ∨ AlwaysNeg C

/-- Formal signs. The value `unknown` means that no definite sign is available. -/
inductive FSign
  | plus
  | minus
  | unknown

/-- The formal product of two signs. It is definite exactly when both factors are. -/
def FSign.mul : FSign → FSign → FSign
  | .plus, .plus => .plus
  | .plus, .minus => .minus
  | .minus, .plus => .minus
  | .minus, .minus => .plus
  | _, _ => .unknown

/-- The formal sum of two signs. It is definite exactly when both summands have the same definite
sign. -/
def FSign.add : FSign → FSign → FSign
  | .plus, .plus => .plus
  | .minus, .minus => .minus
  | _, _ => .unknown

/-- The formal sum of a list of signs. The empty sum is zero and has no definite sign. -/
def FSign.sum : List FSign → FSign
  | [] => .unknown
  | [s] => s
  | s :: t :: l => s.add (FSign.sum (t :: l))

/-- A same-coordinate difference of two distinct points: the formal difference of coordinate
`coord` of the point `left` and coordinate `coord` of the point `right`. -/
structure Diff (n d : ℕ) where
  /-- The common coordinate. -/
  coord : Fin d
  /-- The point with positive coefficient. -/
  left : Fin n
  /-- The point with negative coefficient. -/
  right : Fin n
  /-- The two points are distinct. -/
  ne : left ≠ right

open Classical in
/-- The formal sign of a difference, read off from the order of its two points. -/
noncomputable def Diff.sign {n d : ℕ} (C : Config n d) (t : Diff n d) : FSign :=
  if C t.coord t.right t.left then .plus else .minus

/-- The polynomial given by a difference, in one variable per point and coordinate. -/
noncomputable def Diff.poly {n d : ℕ} (t : Diff n d) : MvPolynomial (Fin n × Fin d) ℤ :=
  MvPolynomial.X (t.left, t.coord) - MvPolynomial.X (t.right, t.coord)

/-- A signed product of same-coordinate differences. -/
structure Term (n d : ℕ) where
  /-- Whether the product carries a minus sign. -/
  negated : Bool
  /-- The factors of the product. -/
  factors : List (Diff n d)

/-- The formal sign of a term: the product of its leading sign and the signs of its factors. -/
noncomputable def Term.sign {n d : ℕ} (C : Config n d) (t : Term n d) : FSign :=
  (t.factors.map (Diff.sign C)).foldr FSign.mul (if t.negated then .minus else .plus)

/-- The polynomial given by a term. -/
noncomputable def Term.poly {n d : ℕ} (t : Term n d) : MvPolynomial (Fin n × Fin d) ℤ :=
  (if t.negated then -1 else 1) * (t.factors.map Diff.poly).prod

/-- The term has exactly one factor in each coordinate, listed in the order of the coordinates. -/
def OnePerCoordinate {n d : ℕ} (t : Term n d) : Prop :=
  t.factors.map Diff.coord = List.finRange d

/-- The sum of the terms in `L` equals the determinant of the generic point matrix, as an identity
of polynomials with integer coefficients. -/
def IsDetExpression {d : ℕ} (L : List (Term (d + 1) d)) : Prop :=
  (L.map Term.poly).sum =
    (pointMatrix fun (e : Fin (d + 1)) (b : Fin d) =>
      (MvPolynomial.X (e, b) : MvPolynomial (Fin (d + 1) × Fin d) ℤ)).det

/-- The configuration is formally fixed: some expression of the determinant as a sum of signed
products of same-coordinate differences has a definite formal sign. -/
def FormallyFixed {d : ℕ} (C : Config (d + 1) d) : Prop :=
  ∃ L : List (Term (d + 1) d), IsDetExpression L ∧ FSign.sum (L.map (Term.sign C)) ≠ .unknown

/-- The configuration induced by deleting the point `i` and the coordinate `k`. -/
def induced {d : ℕ} (C : Config (d + 2) (d + 1)) (i : Fin (d + 2)) (k : Fin (d + 1)) :
    Config (d + 1) d :=
  fun b e f => C (k.succAbove b) (i.succAbove e) (i.succAbove f)

open Classical in
/-- Return `plus` if always positive (including vacuous truth), else `minus` if always negative,
else `unknown`. -/
noncomputable def detSign {d : ℕ} (C : Config (d + 1) d) : FSign :=
  if AlwaysPos C then .plus else if AlwaysNeg C then .minus else .unknown

open Classical in
/-- For distinct `i` and `j` in a linear configuration, this is the formal sign obtained by
subtracting column `j` from column `i` and expanding along column `i`. Each term uses the cofactor
parity, the comparison of `j` with `i` in coordinate `k`, and the determinant sign after deleting
point `i` and coordinate `k`. The helper also accepts `i = j`, where the comparison branch does
not represent the sign of the zero difference. -/
noncomputable def expansionSign {d : ℕ} (C : Config (d + 2) (d + 1)) (i j : Fin (d + 2)) : FSign :=
  FSign.sum (List.ofFn fun k : Fin (d + 1) =>
    ((if (i.val + k.val) % 2 = 1 then FSign.plus else FSign.minus).mul
      (if C k j i then FSign.plus else FSign.minus)).mul (detSign (induced C i k)))

/-- The configuration is formally fixed by a column expansion. -/
def FormallyFixedByExpansion {d : ℕ} (C : Config (d + 2) (d + 1)) : Prop :=
  ∃ i j, i ≠ j ∧ expansionSign C i j ≠ .unknown

/-- The rank tables of the four coordinate orders of the counterexample on five points. -/
def counterRank : Fin 4 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 4, 1, 3, 2], ![0, 3, 4, 1, 2], ![1, 3, 2, 0, 4]]

/-- The counterexample configuration: five points in dimension four, ordered by `counterRank`. -/
def counterexample : Config 5 4 :=
  fun b e f => counterRank b e < counterRank b f

/-- C1 (strong form): every fixed linear ordering configuration has an expression of the
determinant in which each term has exactly one factor per coordinate and whose formal sign is
definite. -/
theorem fixed_exists_onePerCoordinate {d : ℕ} (C : Config (d + 1) d) (hC : IsLinearConfig C)
    (h : Fixed C) :
    ∃ L : List (Term (d + 1) d), IsDetExpression L ∧ (∀ t ∈ L, OnePerCoordinate t) ∧
      FSign.sum (L.map (Term.sign C)) ≠ .unknown := by
  sorry

/-- C2 (Conjecture 1 of Gioan, Sol and Subsol): in every dimension, a configuration of linear
orders is fixed if and only if it is formally fixed. -/
theorem fixed_iff_formallyFixed {d : ℕ} (C : Config (d + 1) d) (hC : IsLinearConfig C) :
    Fixed C ↔ FormallyFixed C := by
  sorry

/-- C3: for distinct indices, subtracting column `j` from column `i` and expanding along
column `i` writes the determinant as a signed sum of differences times induced determinants. -/
theorem det_eq_sum_expansion {R : Type*} [CommRing R] {d : ℕ}
    (x : Fin (d + 2) → Fin (d + 1) → R) (i j : Fin (d + 2)) (hij : i ≠ j) :
    (pointMatrix x).det = ∑ k : Fin (d + 1), (-1) ^ (i.val + k.val + 1) * (x i k - x j k) *
      (pointMatrix fun e b => x (i.succAbove e) (k.succAbove b)).det := by
  sorry

/-- C4 (Observation 2 of Gioan, Sol and Subsol): a configuration of linear orders that is formally
fixed by a column expansion is fixed. -/
theorem fixed_of_formallyFixedByExpansion {d : ℕ} (C : Config (d + 2) (d + 1))
    (hC : IsLinearConfig C) (h : FormallyFixedByExpansion C) : Fixed C := by
  sorry

/-- C5: every coordinate of the counterexample carries a strict total order. -/
theorem counterexample_isLinear : IsLinearConfig counterexample := by
  sorry

/-- C6: every realization of the counterexample has positive determinant. -/
theorem counterexample_alwaysPos : AlwaysPos (d := 4) counterexample := by
  sorry

/-- C7: the counterexample is not formally fixed by any column expansion. -/
theorem counterexample_not_formallyFixedByExpansion :
    ¬ FormallyFixedByExpansion (d := 3) counterexample := by
  sorry

/-- C8: Conjecture 2 of Gioan, Sol and Subsol is false. Fixity is not equivalent to being formally
fixed by a column expansion. -/
theorem not_conjecture_2 :
    ¬ ∀ (d : ℕ) (C : Config (d + 2) (d + 1)), IsLinearConfig C →
      (Fixed C ↔ FormallyFixedByExpansion C) := by
  sorry

end GioanSimplexFixity
