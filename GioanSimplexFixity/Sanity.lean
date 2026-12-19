/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sanity tests of the specification

Witnesses for the hypotheses of the compared theorems, and affirmative and negative tests of every
definition. No test uses a theorem stated in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace GioanSimplexFixity.Sanity

open GioanSimplexFixity

/-- Two points on a line, in increasing order. -/
def line : Config 2 1 := fun _ e f => e < f

/-- Two points on a line, in decreasing order. -/
def revLine : Config 2 1 := fun _ e f => f < e

/-- Three points in the plane with the same order in both coordinates. -/
def triple : Config 3 2 := fun _ e f => e < f

/-- The difference of the two points on a line. -/
def lineDiff : Diff 2 1 := ⟨0, 1, 0, by decide⟩

/-! ### Elementary computations -/

private lemma det_line {R : Type*} [CommRing R] (x : Fin 2 → Fin 1 → R) :
    (pointMatrix x).det = 1 * x 1 0 - 1 * x 0 0 :=
  Matrix.det_fin_two (pointMatrix x)

private lemma det_triple (x : Fin 3 → Fin 2 → ℝ) :
    (pointMatrix x).det = 1 * x 1 0 * x 2 1 - 1 * x 2 0 * x 1 1 - 1 * x 0 0 * x 2 1 +
      1 * x 2 0 * x 0 1 + 1 * x 0 0 * x 1 1 - 1 * x 1 0 * x 0 1 :=
  Matrix.det_fin_three (pointMatrix x)

private lemma det_point (x : Fin 1 → Fin 0 → ℝ) : (pointMatrix x).det = 1 :=
  Matrix.det_fin_one (pointMatrix x)

private lemma alwaysPos_point (C : Config 1 0) : AlwaysPos C := by
  intro x _
  rw [det_point]
  exact one_pos

private lemma line_linear : IsLinearConfig line :=
  fun _ => inferInstanceAs (IsStrictTotalOrder (Fin 2) (· < ·))

private lemma line_alwaysPos : AlwaysPos line := by
  intro x hx
  have h : x 0 0 < x 1 0 := hx 0 0 1 (show (0 : Fin 2) < 1 by decide)
  rw [det_line]
  linarith

private lemma lineDiff_sign : Diff.sign line lineDiff = .plus := by
  unfold Diff.sign
  exact if_pos (show (0 : Fin 2) < 1 by decide)

private lemma line_expression : IsDetExpression [(⟨false, [lineDiff]⟩ : Term 2 1)] := by
  unfold IsDetExpression
  rw [det_line]
  simp [Term.poly, Diff.poly, lineDiff]

private lemma line_formallyFixed : FormallyFixed line := by
  refine ⟨[⟨false, [lineDiff]⟩], line_expression, ?_⟩
  have h : Term.sign line ⟨false, [lineDiff]⟩ = .plus := by
    change (Diff.sign line lineDiff).mul .plus = .plus
    rw [lineDiff_sign]
    rfl
  change Term.sign line ⟨false, [lineDiff]⟩ ≠ .unknown
  rw [h]
  exact fun h' => FSign.noConfusion h'

private lemma line_expansionSign : expansionSign line 1 0 = .plus := by
  have h1 : detSign (induced line 1 0) = .plus := by
    unfold detSign
    exact if_pos (alwaysPos_point _)
  have h2 : line 0 0 1 := show (0 : Fin 2) < 1 by decide
  unfold expansionSign
  rw [List.ofFn_succ, List.ofFn_zero]
  change FSign.sum [_] = _
  rw [FSign.sum, h1, if_pos h2]
  rfl

private lemma line_formallyFixedByExpansion : FormallyFixedByExpansion line := by
  refine ⟨1, 0, by decide, ?_⟩
  rw [line_expansionSign]
  exact fun h => FSign.noConfusion h

private lemma triple_posPoint : ∃ x, Satisfies triple x ∧ 0 < (pointMatrix x).det := by
  refine ⟨![![0, 0], ![1, 1], ![2, 3]], ?_, ?_⟩
  · intro b e f h
    have h' : e < f := h
    revert h'
    fin_cases b <;> fin_cases e <;> fin_cases f <;> norm_num
  · rw [det_triple]
    norm_num

private lemma triple_negPoint : ∃ x, Satisfies triple x ∧ (pointMatrix x).det < 0 := by
  refine ⟨![![0, 0], ![1, 2], ![2, 3]], ?_, ?_⟩
  · intro b e f h
    have h' : e < f := h
    revert h'
    fin_cases b <;> fin_cases e <;> fin_cases f <;> norm_num
  · rw [det_triple]
    norm_num

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- The hypotheses of `fixed_exists_onePerCoordinate` are satisfiable. -/
theorem fixed_exists_onePerCoordinate_nonvacuous :
    ∃ (d : ℕ) (C : Config (d + 1) d) (_ : IsLinearConfig C) (_ : Fixed C), True :=
  ⟨1, line, line_linear, Or.inl line_alwaysPos, trivial⟩

/-- The hypothesis of `fixed_iff_formallyFixed` is satisfiable. -/
theorem fixed_iff_formallyFixed_nonvacuous :
    ∃ (d : ℕ) (C : Config (d + 1) d) (_ : IsLinearConfig C), True :=
  ⟨1, line, line_linear, trivial⟩

/-- The hypothesis of `det_eq_sum_expansion` is satisfiable. -/
theorem det_eq_sum_expansion_nonvacuous :
    ∃ (R : Type) (_ : CommRing R) (d : ℕ) (_ : Fin (d + 2) → Fin (d + 1) → R)
      (i : Fin (d + 2)) (j : Fin (d + 2)) (_ : i ≠ j), True :=
  ⟨ℤ, inferInstance, 0, fun e _ => e.val, 1, 0, by decide, trivial⟩

/-- The hypotheses of `fixed_of_formallyFixedByExpansion` are satisfiable. -/
theorem fixed_of_formallyFixedByExpansion_nonvacuous :
    ∃ (d : ℕ) (C : Config (d + 2) (d + 1)) (_ : IsLinearConfig C)
      (_ : FormallyFixedByExpansion C), True :=
  ⟨0, line, line_linear, line_formallyFixedByExpansion, trivial⟩

/-- The counterexample has a realization, so `counterexample_alwaysPos` ranges over a nonempty
set of points. -/
theorem counterexample_alwaysPos_nonvacuous :
    ∃ (x : Fin (4 + 1) → Fin 4 → ℝ) (_ : Satisfies counterexample x), True :=
  ⟨fun e b => (((counterRank b e).val : ℕ) : ℝ), fun _ _ _ h => Nat.cast_lt.2 h, trivial⟩

/-! ### Configurations and realizations -/

theorem sanity_pos_config : ∃ C : Config 2 1, ∀ b e f, C b e f ↔ e < f :=
  ⟨line, fun _ _ _ => Iff.rfl⟩

theorem sanity_neg_config : ¬ ∀ C : Config 2 1, C 0 1 0 :=
  fun h => absurd (show (1 : Fin 2) < 0 from h line) (by decide)

theorem sanity_pos_isLinearConfig : IsLinearConfig line :=
  line_linear

theorem sanity_neg_isLinearConfig : ¬ IsLinearConfig (fun _ _ _ => False : Config 2 1) := by
  intro h
  haveI := h 0
  rcases trichotomous_of (fun _ _ : Fin 2 => False) 0 1 with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (by decide)
  · exact h1

theorem sanity_pos_pointMatrix :
    (pointMatrix fun (e : Fin 2) (_ : Fin 1) => (e.val : ℤ)).det = 1 := by
  rw [det_line]
  rfl

theorem sanity_neg_pointMatrix :
    (pointMatrix fun (e : Fin 2) (_ : Fin 1) => (1 - e.val : ℤ)).det ≠ 1 := by
  rw [det_line]
  decide

theorem sanity_pos_satisfies : Satisfies line fun e _ => ((e.val : ℕ) : ℝ) :=
  fun _ _ _ h => Nat.cast_lt.2 h

theorem sanity_neg_satisfies : ¬ Satisfies line fun _ _ => 0 :=
  fun h => lt_irrefl _ (h 0 0 1 (show (0 : Fin 2) < 1 by decide))

/-! ### Fixity -/

theorem sanity_pos_alwaysPos : AlwaysPos line :=
  line_alwaysPos

theorem sanity_neg_alwaysPos : ¬ AlwaysPos triple := by
  intro h
  obtain ⟨x, hx, hd⟩ := triple_negPoint
  exact absurd (h x hx) hd.asymm

theorem sanity_pos_alwaysNeg : AlwaysNeg revLine := by
  intro x hx
  have h : x 1 0 < x 0 0 := hx 0 1 0 (show (0 : Fin 2) < 1 by decide)
  rw [det_line]
  linarith

theorem sanity_neg_alwaysNeg : ¬ AlwaysNeg line := by
  intro h
  have h1 := h _ sanity_pos_satisfies
  exact absurd (line_alwaysPos _ sanity_pos_satisfies) h1.asymm

theorem sanity_pos_fixed : Fixed line :=
  Or.inl line_alwaysPos

theorem sanity_pos_fixed_dimension_zero (C : Config 1 0) : Fixed C :=
  Or.inl (alwaysPos_point C)

theorem sanity_neg_fixed : ¬ Fixed triple := by
  rintro (h | h)
  · exact sanity_neg_alwaysPos h
  · obtain ⟨x, hx, hd⟩ := triple_posPoint
    exact absurd (h x hx) hd.asymm

/-! ### Formal signs -/

theorem sanity_pos_fsign : FSign.plus ≠ FSign.minus :=
  fun h => FSign.noConfusion h

theorem sanity_neg_fsign : ¬ FSign.unknown = FSign.plus :=
  fun h => FSign.noConfusion h

theorem sanity_pos_mul : FSign.minus.mul .minus = .plus :=
  rfl

theorem sanity_neg_mul : FSign.plus.mul .unknown ≠ .plus :=
  fun h => FSign.noConfusion h

theorem sanity_pos_add : FSign.minus.add .minus = .minus :=
  rfl

theorem sanity_neg_add : FSign.plus.add .minus ≠ .plus :=
  fun h => FSign.noConfusion h

theorem sanity_pos_sum : FSign.sum [.plus, .plus, .plus] = .plus :=
  rfl

theorem sanity_neg_sum : FSign.sum [.plus, .minus, .plus] ≠ .plus :=
  fun h => FSign.noConfusion h

theorem sanity_neg_sum_empty : FSign.sum [] ≠ .plus :=
  fun h => FSign.noConfusion h

/-! ### Formal expressions -/

theorem sanity_pos_diff : ∃ t : Diff 2 1, t.left = 1 ∧ t.right = 0 :=
  ⟨lineDiff, rfl, rfl⟩

theorem sanity_neg_diff : ¬ ∃ t : Diff 2 1, t.left = t.right :=
  fun ⟨t, h⟩ => t.ne h

theorem sanity_pos_diff_sign : Diff.sign line lineDiff = .plus :=
  lineDiff_sign

theorem sanity_neg_diff_sign : Diff.sign revLine lineDiff ≠ .plus := by
  have h : Diff.sign revLine lineDiff = .minus := by
    unfold Diff.sign
    exact if_neg (show ¬ (1 : Fin 2) < 0 by decide)
  rw [h]
  exact fun h' => FSign.noConfusion h'

theorem sanity_pos_diff_poly :
    Diff.poly lineDiff = MvPolynomial.X (1, 0) - MvPolynomial.X (0, 0) :=
  rfl

theorem sanity_neg_diff_poly : Diff.poly lineDiff ≠ 0 := by
  intro h
  have h1 : ((1 : Fin 2), (0 : Fin 1)) = (0, 0) :=
    MvPolynomial.X_injective (R := ℤ) (sub_eq_zero.1 h)
  exact absurd (congrArg Prod.fst h1) (by decide)

theorem sanity_pos_term : (⟨true, [lineDiff]⟩ : Term 2 1).factors.length = 1 :=
  rfl

theorem sanity_neg_term : (⟨true, []⟩ : Term 2 1) ≠ ⟨false, []⟩ :=
  fun h => Bool.noConfusion (congrArg Term.negated h)

theorem sanity_pos_term_sign : Term.sign line ⟨true, [lineDiff]⟩ = .minus := by
  change (Diff.sign line lineDiff).mul .minus = .minus
  rw [lineDiff_sign]
  rfl

theorem sanity_neg_term_sign : Term.sign line ⟨true, [lineDiff]⟩ ≠ .plus := by
  rw [sanity_pos_term_sign]
  exact fun h => FSign.noConfusion h

theorem sanity_pos_term_poly :
    Term.poly (⟨true, [lineDiff]⟩ : Term 2 1) = -Diff.poly lineDiff := by
  simp [Term.poly]

theorem sanity_neg_term_poly : Term.poly (⟨true, [lineDiff]⟩ : Term 2 1) ≠ 0 := by
  rw [sanity_pos_term_poly]
  exact neg_ne_zero.2 sanity_neg_diff_poly

theorem sanity_pos_onePerCoordinate : OnePerCoordinate (⟨false, [lineDiff]⟩ : Term 2 1) := by
  unfold OnePerCoordinate
  decide

theorem sanity_neg_onePerCoordinate : ¬ OnePerCoordinate (⟨false, []⟩ : Term 2 1) := by
  unfold OnePerCoordinate
  decide

theorem sanity_pos_isDetExpression : IsDetExpression [(⟨false, [lineDiff]⟩ : Term 2 1)] :=
  line_expression

theorem sanity_neg_isDetExpression : ¬ IsDetExpression ([] : List (Term 2 1)) := by
  intro h
  apply sanity_neg_diff_poly
  have h1 := h.trans line_expression.symm
  simpa [Term.poly] using h1.symm

theorem sanity_pos_formallyFixed : FormallyFixed line :=
  line_formallyFixed

/-! ### A configuration that is not formally fixed -/

/-- The real number `a` has the sign `s`, with no information when `s` is unknown. -/
private def Holds : FSign → ℝ → Prop
  | .plus, a => 0 < a
  | .minus, a => a < 0
  | .unknown, _ => True

private lemma holds_mul {s t : FSign} {a b : ℝ} (ha : Holds s a) (hb : Holds t b) :
    Holds (s.mul t) (a * b) := by
  cases s <;> cases t
  · exact mul_pos (show 0 < a from ha) (show 0 < b from hb)
  · exact mul_neg_of_pos_of_neg (show 0 < a from ha) (show b < 0 from hb)
  · exact trivial
  · exact mul_neg_of_neg_of_pos (show a < 0 from ha) (show 0 < b from hb)
  · exact mul_pos_of_neg_of_neg (show a < 0 from ha) (show b < 0 from hb)
  all_goals exact trivial

private lemma holds_add {s t : FSign} {a b : ℝ} (ha : Holds s a) (hb : Holds t b) :
    Holds (s.add t) (a + b) := by
  cases s <;> cases t
  · exact add_pos (show 0 < a from ha) (show 0 < b from hb)
  · exact trivial
  · exact trivial
  · exact trivial
  · exact add_neg (show a < 0 from ha) (show b < 0 from hb)
  all_goals exact trivial

private lemma holds_sum {A : Type*} (f : A → FSign) (g : A → ℝ) :
    ∀ l : List A, (∀ a ∈ l, Holds (f a) (g a)) → Holds (FSign.sum (l.map f)) (l.map g).sum
  | [], _ => trivial
  | [a], h => by
    have h1 := h a List.mem_cons_self
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, FSign.sum]
    exact h1
  | a :: b :: l, h => by
    have h1 := holds_add (h a List.mem_cons_self)
      (holds_sum f g (b :: l) fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [List.map_cons (f := g), List.sum_cons]
    exact h1

/-- Evaluation of polynomials at real points. -/
private noncomputable def evalAt (x : Fin 3 → Fin 2 → ℝ) :
    MvPolynomial (Fin 3 × Fin 2) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) fun p => x p.1 p.2

private lemma evalAt_det (x : Fin 3 → Fin 2 → ℝ) :
    evalAt x (pointMatrix fun (e : Fin 3) (b : Fin 2) =>
      (MvPolynomial.X (e, b) : MvPolynomial (Fin 3 × Fin 2) ℤ)).det = (pointMatrix x).det := by
  have hX : ∀ (e : Fin 3) (b : Fin 2), evalAt x (MvPolynomial.X (e, b)) = x e b :=
    fun _ _ => MvPolynomial.eval₂Hom_X' _ _ _
  have h : evalAt x (pointMatrix fun (e : Fin 3) (b : Fin 2) =>
      (MvPolynomial.X (e, b) : MvPolynomial (Fin 3 × Fin 2) ℤ)).det =
      evalAt x (1 * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
        1 * MvPolynomial.X (2, 0) * MvPolynomial.X (1, 1) -
        1 * MvPolynomial.X (0, 0) * MvPolynomial.X (2, 1) +
        1 * MvPolynomial.X (2, 0) * MvPolynomial.X (0, 1) +
        1 * MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        1 * MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1)) :=
    congrArg (evalAt x) (Matrix.det_fin_three _)
  rw [h, det_triple]
  simp only [map_add, map_sub, map_mul, map_one, hX]

private lemma holds_diff {x : Fin 3 → Fin 2 → ℝ} (hx : Satisfies triple x) (t : Diff 3 2) :
    Holds (Diff.sign triple t) (evalAt x t.poly) := by
  have hX : ∀ (e : Fin 3) (b : Fin 2), evalAt x (MvPolynomial.X (e, b)) = x e b :=
    fun _ _ => MvPolynomial.eval₂Hom_X' _ _ _
  rw [Diff.poly, map_sub, hX, hX]
  unfold Diff.sign
  split_ifs with h
  · change 0 < x t.left t.coord - x t.right t.coord
    exact sub_pos.2 (hx _ _ _ h)
  · change x t.left t.coord - x t.right t.coord < 0
    have h1 : t.left < t.right := lt_of_le_of_ne (not_lt.1 h) t.ne
    exact sub_neg.2 (hx t.coord _ _ h1)

private lemma holds_factors {x : Fin 3 → Fin 2 → ℝ} (hx : Satisfies triple x) {s₀ : FSign}
    {a₀ : ℝ} (h₀ : Holds s₀ a₀) : ∀ l : List (Diff 3 2),
      Holds ((l.map (Diff.sign triple)).foldr FSign.mul s₀)
        (a₀ * evalAt x (l.map Diff.poly).prod)
  | [] => by
    rw [List.map_nil, List.map_nil, List.foldr_nil, List.prod_nil, map_one, mul_one]
    exact h₀
  | t :: l => by
    have h1 := holds_mul (holds_diff hx t) (holds_factors hx h₀ l)
    have h2 : a₀ * evalAt x ((t :: l).map Diff.poly).prod =
        evalAt x t.poly * (a₀ * evalAt x (l.map Diff.poly).prod) := by
      rw [List.map_cons, List.prod_cons, map_mul]
      ring
    rw [h2]
    exact h1

private lemma holds_term {x : Fin 3 → Fin 2 → ℝ} (hx : Satisfies triple x) (t : Term 3 2) :
    Holds (Term.sign triple t) (evalAt x t.poly) := by
  unfold Term.sign Term.poly
  rw [map_mul]
  refine holds_factors hx ?_ t.factors
  by_cases h : t.negated = true
  · rw [if_pos h, if_pos h, map_neg, map_one]
    change (-1 : ℝ) < 0
    norm_num
  · rw [if_neg h, if_neg h, map_one]
    change (0 : ℝ) < 1
    norm_num

theorem sanity_neg_formallyFixed : ¬ FormallyFixed triple := by
  rintro ⟨L, hL, hs⟩
  have key : ∀ x, Satisfies triple x →
      Holds (FSign.sum (L.map (Term.sign triple))) (pointMatrix x).det := by
    intro x hx
    have h1 := holds_sum (Term.sign triple) (fun t => evalAt x t.poly) L fun t _ => holds_term hx t
    have h2 : (L.map fun t => evalAt x t.poly).sum = (pointMatrix x).det := by
      rw [← evalAt_det x]
      refine Eq.trans ?_ (congrArg (evalAt x) hL)
      rw [map_list_sum, List.map_map]
      rfl
    rw [h2] at h1
    exact h1
  obtain ⟨x, hx, hxd⟩ := triple_posPoint
  obtain ⟨y, hy, hyd⟩ := triple_negPoint
  have h1 := key x hx
  have h2 := key y hy
  revert hs h1 h2
  cases FSign.sum (L.map (Term.sign triple)) with
  | plus => exact fun _ _ h2 => absurd (show 0 < (pointMatrix y).det from h2) hyd.asymm
  | minus => exact fun _ h1 _ => absurd (show (pointMatrix x).det < 0 from h1) hxd.asymm
  | unknown => exact fun hs _ _ => absurd rfl hs

/-! ### Column expansions -/

theorem sanity_pos_induced : induced triple 0 0 0 0 1 :=
  show (1 : Fin 3) < 2 by decide

theorem sanity_neg_induced : ¬ induced triple 0 0 0 1 0 :=
  show ¬ (2 : Fin 3) < 1 by decide

theorem sanity_pos_detSign : detSign line = .plus := by
  unfold detSign
  exact if_pos line_alwaysPos

theorem sanity_pos_detSign_unknown : detSign triple = .unknown := by
  unfold detSign
  rw [if_neg sanity_neg_alwaysPos, if_neg fun h => sanity_neg_fixed (Or.inr h)]

theorem sanity_neg_detSign : detSign triple ≠ .plus := by
  rw [sanity_pos_detSign_unknown]
  exact fun h => FSign.noConfusion h

theorem sanity_pos_expansionSign : expansionSign line 1 0 = .plus :=
  line_expansionSign

private lemma triple_detSign (i : Fin 3) (k : Fin 2) :
    detSign (induced triple i k) = .plus := by
  unfold detSign
  refine if_pos fun x hx => ?_
  have h : x 0 0 < x 1 0 := hx 0 0 1 (Fin.strictMono_succAbove i (show (0 : Fin 2) < 1 by decide))
  rw [det_line]
  linarith

theorem sanity_pos_expansionSign_unknown (i j : Fin 3) : expansionSign triple i j = .unknown := by
  unfold expansionSign
  simp only [triple_detSign]
  by_cases h : j < i
  · have h' : ∀ k, triple k j i := fun _ => h
    simp only [if_pos (h' _)]
    fin_cases i <;> rfl
  · have h' : ∀ k, ¬ triple k j i := fun _ => h
    simp only [if_neg (h' _)]
    fin_cases i <;> rfl

theorem sanity_neg_expansionSign : expansionSign triple 1 0 ≠ .plus := by
  rw [sanity_pos_expansionSign_unknown]
  exact fun h => FSign.noConfusion h

theorem sanity_pos_formallyFixedByExpansion : FormallyFixedByExpansion line :=
  line_formallyFixedByExpansion

theorem sanity_neg_formallyFixedByExpansion : ¬ FormallyFixedByExpansion triple :=
  fun ⟨i, j, _, h⟩ => h (sanity_pos_expansionSign_unknown i j)

/-! ### The counterexample data -/

theorem sanity_pos_counterRank : counterRank 3 0 = 1 ∧ counterRank 3 3 = 0 := by
  decide

theorem sanity_neg_counterRank : counterRank 1 1 ≠ 1 := by
  decide

theorem sanity_pos_counterexample : counterexample 3 3 0 :=
  show counterRank 3 3 < counterRank 3 0 by decide

theorem sanity_neg_counterexample : ¬ counterexample 3 0 3 :=
  show ¬ counterRank 3 0 < counterRank 3 3 by decide

end GioanSimplexFixity.Sanity
