/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GioanSimplexFixity.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Proofs on simplex orientations determined by coordinate orders

For a configuration with rank functions `r`, the determinant of the point matrix expands by
multilinearity as a sum over cuts `κ` of an integer determinant `cutDet r κ` times a product of
consecutive differences. When the configuration is fixed, letting all gaps but those of `κ` tend to
zero shows that no `cutDet r κ` has the wrong sign, so the expansion is itself a formal expression
with a definite sign. This proves Conjecture 1. The counterexample to Conjecture 2 is checked by
integer determinants in the kernel.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace GioanSimplexFixity

open Filter Topology

/-! ### Entries of point matrices -/

private lemma pointMatrix_zero {R : Type*} [CommRing R] {d : ℕ} (x : Fin (d + 1) → Fin d → R)
    (e : Fin (d + 1)) : pointMatrix x 0 e = 1 := by
  rw [pointMatrix, Matrix.of_apply, Fin.cons_zero]

private lemma pointMatrix_succ {R : Type*} [CommRing R] {d : ℕ} (x : Fin (d + 1) → Fin d → R)
    (b : Fin d) (e : Fin (d + 1)) : pointMatrix x b.succ e = x e b := by
  rw [pointMatrix, Matrix.of_apply, Fin.cons_succ]

private lemma map_pointMatrix_det {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (φ : R →+* S)
    (x : Fin (d + 1) → Fin d → R) :
    φ (pointMatrix x).det = (pointMatrix fun e b => φ (x e b)).det := by
  have h : φ.mapMatrix (pointMatrix x) = pointMatrix fun e b => φ (x e b) := by
    ext a e
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    induction a using Fin.cases with
    | zero => rw [pointMatrix_zero, pointMatrix_zero, map_one]
    | succ b => rw [pointMatrix_succ, pointMatrix_succ]
  rw [RingHom.map_det, h]

/-! ### Rank functions of strict total orders -/

private lemma exists_rank {n : ℕ} (lt : Fin n → Fin n → Prop)
    (hlt : IsStrictTotalOrder (Fin n) lt) :
    ∃ r : Fin n ≃ Fin n, ∀ e f, lt e f ↔ r e < r f := by
  classical
  have hcard : ∀ e, (Finset.univ.filter fun g => lt g e).card < n := by
    intro e
    have h : (Finset.univ.filter fun g => lt g e) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro h
      have he : e ∈ Finset.univ.filter fun g => lt g e := by
        rw [h]
        exact Finset.mem_univ e
      exact irrefl_of lt e (Finset.mem_filter.1 he).2
    have h1 := Finset.card_lt_card h
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  have hmono : ∀ e f, lt e f →
      (Finset.univ.filter fun g => lt g e).card < (Finset.univ.filter fun g => lt g f).card := by
    intro e f hef
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, hef⟩,
        fun h => irrefl_of lt e (Finset.mem_filter.1 h).2⟩
    · intro g hg
      exact Finset.mem_filter.2 ⟨Finset.mem_univ g, trans_of lt (Finset.mem_filter.1 hg).2 hef⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin n → Fin n, ∀ e f, lt e f → ρ e < ρ f :=
    ⟨fun e => ⟨(Finset.univ.filter fun g => lt g e).card, hcard e⟩,
      fun e f h => Fin.lt_def.2 (hmono e f h)⟩
  have hinj : Function.Injective ρ := by
    intro e f hef
    rcases trichotomous_of lt e f with h | h | h
    · exact absurd hef (hρ e f h).ne
    · exact h
    · exact absurd hef (hρ f e h).ne'
  refine ⟨Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hinj), fun e f => ?_⟩
  change lt e f ↔ ρ e < ρ f
  refine ⟨hρ e f, fun h => ?_⟩
  rcases trichotomous_of lt e f with h1 | h1 | h1
  · exact h1
  · exact absurd h (by rw [h1]; exact lt_irrefl _)
  · exact absurd h (hρ f e h1).asymm

private lemma exists_ranks {n d : ℕ} {C : Config n d} (hC : IsLinearConfig C) :
    ∃ r : Fin d → Fin n ≃ Fin n, ∀ b e f, C b e f ↔ r b e < r b f := by
  choose r hr using fun b => exists_rank (C b) (hC b)
  exact ⟨r, hr⟩

/-! ### Expansion along gaps -/

private def gap {R : Type*} [CommRing R] {d : ℕ} (s : Fin (d + 1) → R) : Fin (d + 1) → R :=
  Fin.cons (α := fun _ => R) (s 0) fun k => s k.succ - s k.castSucc

private lemma gap_zero {R : Type*} [CommRing R] {d : ℕ} (s : Fin (d + 1) → R) :
    gap s 0 = s 0 := by
  rw [gap, Fin.cons_zero]

private lemma gap_succ {R : Type*} [CommRing R] {d : ℕ} (s : Fin (d + 1) → R) (k : Fin d) :
    gap s k.succ = s k.succ - s k.castSucc := by
  rw [gap, Fin.cons_succ]

private lemma telescope {R : Type*} [CommRing R] {d : ℕ} (s : Fin (d + 1) → R) (p : Fin (d + 1)) :
    (∑ m, if m ≤ p then gap s m else 0) = s p := by
  induction p using Fin.induction with
  | zero =>
    rw [Finset.sum_eq_single (0 : Fin (d + 1)), if_pos (le_refl _), gap_zero]
    · intro m _ hm
      exact if_neg fun h => hm (le_antisymm h (Fin.zero_le m))
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ j ih =>
    have hstep : ∀ m : Fin (d + 1), (if m ≤ j.succ then gap s m else 0) =
        (if m ≤ j.castSucc then gap s m else 0) + (if m = j.succ then gap s m else 0) := by
      intro m
      rcases lt_trichotomy m j.succ with h | h | h
      · rw [if_pos h.le, if_pos (Fin.le_castSucc_iff.2 h), if_neg h.ne, add_zero]
      · have h1 : ¬ m ≤ j.castSucc := by
          rw [h]
          exact not_le.2 Fin.castSucc_lt_succ
        rw [if_pos h.le, if_neg h1, if_pos h, zero_add]
      · have h1 : ¬ m ≤ j.castSucc := not_le.2 (Fin.castSucc_lt_succ.trans h)
        rw [if_neg (not_le.2 h), if_neg h1, if_neg h.ne', add_zero]
    rw [Finset.sum_congr rfl fun m _ => hstep m, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), gap_succ]
    ring

/-- The integer determinant attached to the cut `κ` of the rank functions `r`. -/
private noncomputable def cutDet {d : ℕ} (r : Fin d → Fin (d + 1) → Fin (d + 1))
    (κ : Fin d → Fin d) : ℤ :=
  (pointMatrix fun e b => if (κ b).succ ≤ r b e then (1 : ℤ) else 0).det

private lemma det_of_gaps {R : Type*} [CommRing R] {d : ℕ} (r : Fin d → Fin (d + 1) → Fin (d + 1))
    (g : Fin d → Fin (d + 1) → R) :
    (pointMatrix fun e b => ∑ m, if m ≤ r b e then g b m else 0).det =
      ∑ κ : Fin d → Fin d, (cutDet r κ : R) * ∏ b, g b (κ b).succ := by
  let F : MultilinearMap R (fun _ : Fin d => Fin (d + 1) → R) R :=
    MultilinearMap.curryLeft (M := fun _ : Fin (d + 1) => Fin (d + 1) → R)
      (Matrix.detRowAlternating (n := Fin (d + 1)) (R := R)).toMultilinearMap (fun _ => 1)
  have hF : ∀ y : Fin (d + 1) → Fin d → R, F (fun b e => y e b) = (pointMatrix y).det :=
    fun y => rfl
  have h1 : (pointMatrix fun e b => ∑ m, if m ≤ r b e then g b m else 0).det =
      F fun b => ∑ m, g b m • fun e => if m ≤ r b e then (1 : R) else 0 := by
    rw [← hF]
    congr 1
    funext b e
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = g b m * (if m ≤ r b e then (1 : R) else 0)
    rw [mul_ite, mul_one, mul_zero]
  have h2 : (F fun b => ∑ m, g b m • fun e => if m ≤ r b e then (1 : R) else 0) =
      ∑ K : Fin d → Fin (d + 1),
        (∏ b, g b (K b)) * F fun b e => if K b ≤ r b e then (1 : R) else 0 :=
    (F.map_sum fun b m => g b m • fun e => if m ≤ r b e then (1 : R) else 0).trans
      (Finset.sum_congr rfl fun K _ =>
        F.map_smul_univ (fun b => g b (K b)) fun b e => if K b ≤ r b e then (1 : R) else 0)
  have h0 : ∀ K : Fin d → Fin (d + 1), (∃ b, K b = 0) →
      (F fun b e => if K b ≤ r b e then (1 : R) else 0) = 0 := by
    rintro K ⟨b, hb⟩
    rw [hF fun e b => if K b ≤ r b e then (1 : R) else 0]
    refine Matrix.det_zero_of_row_eq (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm ?_
    funext e
    rw [pointMatrix_zero, pointMatrix_succ, hb, if_pos (Fin.zero_le _)]
  have hcut : ∀ κ : Fin d → Fin d,
      (F fun b e => if (κ b).succ ≤ r b e then (1 : R) else 0) = (cutDet r κ : R) := by
    intro κ
    have h := map_pointMatrix_det (Int.castRingHom R)
      fun (e : Fin (d + 1)) (b : Fin d) => if (κ b).succ ≤ r b e then (1 : ℤ) else 0
    refine (hF fun e b => if (κ b).succ ≤ r b e then (1 : R) else 0).trans
      (Eq.trans ?_ h.symm)
    congr 2
    funext e b
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  rw [h1, h2]
  symm
  refine Fintype.sum_of_injective (fun (κ : Fin d → Fin d) (b : Fin d) => (κ b).succ)
    ?_ _ _ ?_ ?_
  · intro κ κ' h
    funext b
    have hb : (κ b).succ = (κ' b).succ := congrFun h b
    exact Fin.succ_injective _ hb
  · intro K hK
    have hz : ∃ b, K b = 0 := by
      by_contra hne
      have hne' : ∀ b, K b ≠ 0 := fun b hb => hne ⟨b, hb⟩
      exact hK ⟨fun b => (K b).pred (hne' b), funext fun b => Fin.succ_pred (K b) (hne' b)⟩
    rw [h0 K hz, mul_zero]
  · intro κ
    have h : (cutDet r κ : R) * ∏ b, g b (κ b).succ =
        (∏ b, g b (κ b).succ) * F fun b e => if (κ b).succ ≤ r b e then (1 : R) else 0 := by
      rw [hcut κ, mul_comm]
    exact h

private lemma det_gap_expansion {R : Type*} [CommRing R] {d : ℕ}
    (r q : Fin d → Fin (d + 1) → Fin (d + 1)) (hq : ∀ b e, q b (r b e) = e)
    (x : Fin (d + 1) → Fin d → R) :
    (pointMatrix x).det = ∑ κ : Fin d → Fin d,
      (cutDet r κ : R) * ∏ b, (x (q b (κ b).succ) b - x (q b (κ b).castSucc) b) := by
  have hx : (fun (e : Fin (d + 1)) (b : Fin d) =>
      ∑ m, if m ≤ r b e then gap (fun m => x (q b m) b) m else 0) = x := by
    funext e b
    refine (telescope (fun m => x (q b m) b) (r b e)).trans ?_
    change x (q b (r b e)) b = x e b
    rw [hq]
  have h1 := det_of_gaps r fun b => gap fun m => x (q b m) b
  have h2 : (pointMatrix x).det = (pointMatrix fun (e : Fin (d + 1)) (b : Fin d) =>
      ∑ m, if m ≤ r b e then gap (fun m => x (q b m) b) m else 0).det :=
    congrArg (fun y => (pointMatrix y).det) hx.symm
  refine (h2.trans h1).trans (Finset.sum_congr rfl fun κ _ => ?_)
  exact congrArg _ (Finset.prod_congr rfl fun b _ => gap_succ _ _)

/-! ### Signs of cut determinants of fixed configurations -/

/-- The realization whose gaps are `1` at the cut `κ₀` and `ε` elsewhere. -/
private noncomputable def bump {d : ℕ} (r : Fin d → Fin (d + 1) → Fin (d + 1)) (κ₀ : Fin d → Fin d)
    (ε : ℝ) : Fin (d + 1) → Fin d → ℝ :=
  fun e b => ∑ m, if m ≤ r b e then (if m = (κ₀ b).succ then (1 : ℝ) else ε) else 0

private lemma bump_satisfies {d : ℕ} {C : Config (d + 1) d} {r : Fin d → Fin (d + 1) → Fin (d + 1)}
    (hr : ∀ b e f, C b e f ↔ r b e < r b f) (κ₀ : Fin d → Fin d) {ε : ℝ} (hε : 0 < ε) :
    Satisfies C (bump r κ₀ ε) := by
  intro b e f hef
  have hlt := (hr b e f).1 hef
  have hpos : ∀ m : Fin (d + 1), (0 : ℝ) < if m = (κ₀ b).succ then (1 : ℝ) else ε := by
    intro m
    split_ifs
    · exact one_pos
    · exact hε
  unfold bump
  refine Finset.sum_lt_sum (fun m _ => ?_) ⟨r b f, Finset.mem_univ _, ?_⟩
  · by_cases h : m ≤ r b e
    · rw [if_pos h, if_pos (h.trans hlt.le)]
    · rw [if_neg h]
      by_cases h' : m ≤ r b f
      · rw [if_pos h']
        exact (hpos m).le
      · rw [if_neg h']
  · rw [if_neg (not_le.2 hlt), if_pos (le_refl (r b f))]
    exact hpos _

private lemma bump_tendsto {d : ℕ} (r : Fin d → Fin (d + 1) → Fin (d + 1)) (κ₀ : Fin d → Fin d) :
    Tendsto (fun ε : ℝ => (pointMatrix (bump r κ₀ ε)).det) (𝓝[>] 0) (𝓝 (cutDet r κ₀ : ℝ)) := by
  have hD : ∀ ε : ℝ, (pointMatrix (bump r κ₀ ε)).det = ∑ κ : Fin d → Fin d,
      (cutDet r κ : ℝ) * ∏ b, (if (κ b).succ = (κ₀ b).succ then (1 : ℝ) else ε) :=
    fun ε => det_of_gaps r fun b m => if m = (κ₀ b).succ then (1 : ℝ) else ε
  have hcont : Continuous fun ε : ℝ => ∑ κ : Fin d → Fin d,
      (cutDet r κ : ℝ) * ∏ b, (if (κ b).succ = (κ₀ b).succ then (1 : ℝ) else ε) := by
    refine continuous_finsetSum _ fun κ _ =>
      continuous_const.mul (continuous_finsetProd (f := fun b ε =>
        if (κ b).succ = (κ₀ b).succ then (1 : ℝ) else ε) _ fun b _ => ?_)
    by_cases h : (κ b).succ = (κ₀ b).succ
    · exact (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).congr fun ε => by simp [h]
    · exact (continuous_id : Continuous fun ε : ℝ => ε).congr fun ε => by simp [h]
  have h0 : (∑ κ : Fin d → Fin d,
      (cutDet r κ : ℝ) * ∏ b, (if (κ b).succ = (κ₀ b).succ then (1 : ℝ) else 0)) =
        (cutDet r κ₀ : ℝ) := by
    rw [Finset.sum_eq_single κ₀]
    · rw [Finset.prod_eq_one fun b _ => if_pos rfl, mul_one]
    · intro κ _ hne
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
      rw [Finset.prod_eq_zero (Finset.mem_univ b)
        (if_neg fun h => hb (Fin.succ_injective _ h)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ κ₀) h
  have h1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine Tendsto.congr (fun ε => (hD ε).symm) ?_
  rw [← h0]
  exact h1

private lemma cutDet_nonneg {d : ℕ} {C : Config (d + 1) d}
    {r : Fin d → Fin (d + 1) → Fin (d + 1)} (hr : ∀ b e f, C b e f ↔ r b e < r b f)
    (h : AlwaysPos C) (κ : Fin d → Fin d) : 0 ≤ cutDet r κ := by
  have h1 : (0 : ℝ) ≤ (cutDet r κ : ℝ) :=
    ge_of_tendsto (bump_tendsto r κ) (Filter.eventually_of_mem self_mem_nhdsWithin
      fun ε hε => (h _ (bump_satisfies hr κ hε)).le)
  exact_mod_cast h1

private lemma cutDet_nonpos {d : ℕ} {C : Config (d + 1) d}
    {r : Fin d → Fin (d + 1) → Fin (d + 1)} (hr : ∀ b e f, C b e f ↔ r b e < r b f)
    (h : AlwaysNeg C) (κ : Fin d → Fin d) : cutDet r κ ≤ 0 := by
  have h1 : (cutDet r κ : ℝ) ≤ (0 : ℝ) :=
    le_of_tendsto (bump_tendsto r κ) (Filter.eventually_of_mem self_mem_nhdsWithin
      fun ε hε => (h _ (bump_satisfies hr κ hε)).le)
  exact_mod_cast h1

/-! ### Arithmetic of formal signs -/

private lemma plus_mul (s : FSign) : FSign.plus.mul s = s := by
  cases s <;> rfl

private lemma mul_unknown (s : FSign) : s.mul .unknown = .unknown := by
  cases s <;> rfl

private lemma unknown_add (s : FSign) : FSign.unknown.add s = .unknown := by
  cases s <;> rfl

private lemma add_unknown (s : FSign) : s.add .unknown = .unknown := by
  cases s <;> rfl

private lemma foldr_plus (s₀ : FSign) :
    ∀ l : List FSign, (∀ s ∈ l, s = .plus) → l.foldr FSign.mul s₀ = s₀
  | [], _ => rfl
  | s :: l, h => by
    rw [List.foldr_cons, foldr_plus s₀ l fun t ht => h t (List.mem_cons_of_mem _ ht),
      h s List.mem_cons_self, plus_mul]

private lemma sum_const {s : FSign} (hs : s.add s = s) :
    ∀ l : List FSign, l ≠ [] → (∀ t ∈ l, t = s) → FSign.sum l = s
  | [], h, _ => absurd rfl h
  | [t], _, h => h t List.mem_cons_self
  | t :: u :: l, _, h => by
    rw [FSign.sum, sum_const hs (u :: l) (List.cons_ne_nil _ _)
      fun v hv => h v (List.mem_cons_of_mem _ hv), h t List.mem_cons_self, hs]

private lemma sum_unknown : ∀ l : List FSign, FSign.unknown ∈ l → FSign.sum l = .unknown
  | [], h => by simp at h
  | [_], h => (List.mem_singleton.1 h).symm
  | s :: t :: l, h => by
    rw [FSign.sum]
    rcases List.mem_cons.1 h with h | h
    · rw [← h, unknown_add]
    · rw [sum_unknown (t :: l) h, add_unknown]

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

private lemma fixed_of_holds {d : ℕ} {C : Config (d + 1) d} (s : FSign) (hs : s ≠ .unknown)
    (h : ∀ x, Satisfies C x → Holds s (pointMatrix x).det) : Fixed C := by
  cases s
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd rfl hs

/-! ### Evaluation of formal expressions -/

private noncomputable def evalAt {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    MvPolynomial (Fin n × Fin d) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) fun p => x p.1 p.2

private lemma evalAt_X {n d : ℕ} (x : Fin n → Fin d → ℝ) (e : Fin n) (b : Fin d) :
    evalAt x (MvPolynomial.X (e, b)) = x e b :=
  MvPolynomial.eval₂Hom_X' _ _ _

private lemma evalAt_det {d : ℕ} (x : Fin (d + 1) → Fin d → ℝ) :
    evalAt x (pointMatrix fun (e : Fin (d + 1)) (b : Fin d) =>
      (MvPolynomial.X (e, b) : MvPolynomial (Fin (d + 1) × Fin d) ℤ)).det =
        (pointMatrix x).det := by
  rw [map_pointMatrix_det]
  simp only [evalAt_X]

private lemma evalAt_diff {n d : ℕ} (x : Fin n → Fin d → ℝ) (t : Diff n d) :
    evalAt x t.poly = x t.left t.coord - x t.right t.coord := by
  rw [Diff.poly, map_sub, evalAt_X, evalAt_X]

private lemma holds_diff {n d : ℕ} {C : Config n d} (hC : IsLinearConfig C) {x : Fin n → Fin d → ℝ}
    (hx : Satisfies C x) (t : Diff n d) :
    Holds (Diff.sign C t) (x t.left t.coord - x t.right t.coord) := by
  unfold Diff.sign
  split_ifs with h
  · change 0 < x t.left t.coord - x t.right t.coord
    exact sub_pos.2 (hx _ _ _ h)
  · change x t.left t.coord - x t.right t.coord < 0
    haveI := hC t.coord
    rcases trichotomous_of (C t.coord) t.left t.right with h1 | h1 | h1
    · exact sub_neg.2 (hx _ _ _ h1)
    · exact absurd h1 t.ne
    · exact absurd h1 h

private lemma holds_factors {n d : ℕ} {C : Config n d} (hC : IsLinearConfig C)
    {x : Fin n → Fin d → ℝ} (hx : Satisfies C x) {s₀ : FSign} {a₀ : ℝ} (h₀ : Holds s₀ a₀) :
    ∀ l : List (Diff n d), Holds ((l.map (Diff.sign C)).foldr FSign.mul s₀)
      (a₀ * evalAt x (l.map Diff.poly).prod)
  | [] => by
    rw [List.map_nil, List.map_nil, List.foldr_nil, List.prod_nil, map_one, mul_one]
    exact h₀
  | t :: l => by
    have h1 := holds_mul (holds_diff hC hx t) (holds_factors hC hx h₀ l)
    have h2 : a₀ * evalAt x ((t :: l).map Diff.poly).prod =
        (x t.left t.coord - x t.right t.coord) * (a₀ * evalAt x (l.map Diff.poly).prod) := by
      rw [List.map_cons, List.prod_cons, map_mul, evalAt_diff]
      ring
    rw [h2]
    exact h1

private lemma holds_term {n d : ℕ} {C : Config n d} (hC : IsLinearConfig C)
    {x : Fin n → Fin d → ℝ} (hx : Satisfies C x) (t : Term n d) :
    Holds (Term.sign C t) (evalAt x t.poly) := by
  unfold Term.sign Term.poly
  rw [map_mul]
  refine holds_factors hC hx ?_ t.factors
  by_cases h : t.negated = true
  · rw [if_pos h, if_pos h, map_neg, map_one]
    change (-1 : ℝ) < 0
    norm_num
  · rw [if_neg h, if_neg h, map_one]
    change (0 : ℝ) < 1
    norm_num

private lemma holds_detSign {d : ℕ} (C : Config (d + 1) d) {x : Fin (d + 1) → Fin d → ℝ}
    (hx : Satisfies C x) : Holds (detSign C) (pointMatrix x).det := by
  unfold detSign
  split_ifs with h1 h2
  · exact h1 x hx
  · exact h2 x hx
  · exact trivial

/-! ### The canonical expression of a determinant -/

private def gapDiff {d : ℕ} (r : Fin d → Fin (d + 1) ≃ Fin (d + 1)) (κ : Fin d → Fin d)
    (b : Fin d) : Diff (d + 1) d where
  coord := b
  left := (r b).symm (κ b).succ
  right := (r b).symm (κ b).castSucc
  ne h := (Fin.castSucc_lt_succ (i := κ b)).ne' ((r b).symm.injective h)

private noncomputable def cutTerm {d : ℕ} (r : Fin d → Fin (d + 1) ≃ Fin (d + 1))
    (κ : Fin d → Fin d) : Term (d + 1) d where
  negated := decide (cutDet (fun b => ⇑(r b)) κ < 0)
  factors := (List.finRange d).map (gapDiff r κ)

private noncomputable def cutExpr {d : ℕ} (r : Fin d → Fin (d + 1) ≃ Fin (d + 1)) :
    List (Term (d + 1) d) :=
  (Finset.univ : Finset (Fin d → Fin d)).toList.flatMap fun κ =>
    List.replicate (cutDet (fun b => ⇑(r b)) κ).natAbs (cutTerm r κ)

private lemma sum_map_flatMap {A B M : Type*} [AddCommMonoid M] (f : A → List B) (g : B → M) :
    ∀ l : List A, ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap f g l,
      List.map_cons, List.sum_cons]

private lemma natAbs_smul_sign {R : Type*} [CommRing R] (c : ℤ) (p : R) :
    c.natAbs • ((if decide (c < 0) = true then (-1 : R) else 1) * p) = (c : R) * p := by
  rw [nsmul_eq_mul]
  rcases lt_or_ge c 0 with h | h
  · have h1 : ((c.natAbs : ℕ) : R) = ((-c : ℤ) : R) :=
      (Int.cast_natCast c.natAbs).symm.trans
        (congrArg (Int.cast : ℤ → R) (Int.ofNat_natAbs_of_nonpos h.le))
    rw [if_pos (decide_eq_true h), h1, Int.cast_neg]
    ring
  · have h1 : ((c.natAbs : ℕ) : R) = (c : R) :=
      (Int.cast_natCast c.natAbs).symm.trans
        (congrArg (Int.cast : ℤ → R) (Int.natAbs_of_nonneg h))
    rw [if_neg fun h' => absurd (of_decide_eq_true h') (not_lt.2 h), h1, one_mul]

private lemma cutExpr_isDetExpression {d : ℕ} (r : Fin d → Fin (d + 1) ≃ Fin (d + 1)) :
    IsDetExpression (cutExpr r) := by
  unfold IsDetExpression cutExpr
  refine Eq.trans ?_ (det_gap_expansion (fun b => ⇑(r b)) (fun b => ⇑(r b).symm)
    (fun b e => (r b).symm_apply_apply e) fun (e : Fin (d + 1)) (b : Fin d) =>
      (MvPolynomial.X (e, b) : MvPolynomial (Fin (d + 1) × Fin d) ℤ)).symm
  rw [sum_map_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [List.map_replicate, List.sum_replicate]
  have h1 : (((List.finRange d).map (gapDiff r κ)).map Diff.poly).prod =
      ∏ b, ((MvPolynomial.X ((r b).symm (κ b).succ, b) : MvPolynomial (Fin (d + 1) × Fin d) ℤ) -
        MvPolynomial.X ((r b).symm (κ b).castSucc, b)) := by
    rw [List.map_map, Fin.prod_univ_def]
    rfl
  have h2 := natAbs_smul_sign (cutDet (fun b => ⇑(r b)) κ)
    (((List.finRange d).map (gapDiff r κ)).map Diff.poly).prod
  refine Eq.trans h2 ?_
  rw [h1]

private lemma mem_cutExpr {d : ℕ} {r : Fin d → Fin (d + 1) ≃ Fin (d + 1)} {t : Term (d + 1) d}
    (ht : t ∈ cutExpr r) : ∃ κ, cutDet (fun b => ⇑(r b)) κ ≠ 0 ∧ t = cutTerm r κ := by
  unfold cutExpr at ht
  obtain ⟨κ, _, hκ⟩ := List.mem_flatMap.1 ht
  refine ⟨κ, fun h0 => ?_, List.eq_of_mem_replicate hκ⟩
  rw [h0] at hκ
  simp at hκ

private lemma cutTerm_onePerCoordinate {d : ℕ} (r : Fin d → Fin (d + 1) ≃ Fin (d + 1))
    (κ : Fin d → Fin d) : OnePerCoordinate (cutTerm r κ) := by
  change ((List.finRange d).map (gapDiff r κ)).map Diff.coord = List.finRange d
  rw [List.map_map]
  exact List.map_id (List.finRange d)

private lemma cutExpr_ne_nil {d : ℕ} (r : Fin d → Fin (d + 1) ≃ Fin (d + 1))
    {x : Fin (d + 1) → Fin d → ℝ} (hx : (pointMatrix x).det ≠ 0) : cutExpr r ≠ [] := by
  intro h
  have h1 := cutExpr_isDetExpression r
  unfold IsDetExpression at h1
  rw [h, List.map_nil, List.sum_nil] at h1
  have h2 := congrArg (evalAt x) h1
  rw [evalAt_det, map_zero] at h2
  exact hx h2.symm

private lemma cutTerm_sign {d : ℕ} {C : Config (d + 1) d} {r : Fin d → Fin (d + 1) ≃ Fin (d + 1)}
    (hr : ∀ b e f, C b e f ↔ r b e < r b f) (κ : Fin d → Fin d) :
    Term.sign C (cutTerm r κ) =
      if decide (cutDet (fun b => ⇑(r b)) κ < 0) = true then .minus else .plus := by
  unfold Term.sign
  refine foldr_plus _ _ fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  have ht' : t ∈ (List.finRange d).map (gapDiff r κ) := ht
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ht'
  unfold Diff.sign
  refine if_pos ((hr b _ _).2 ?_)
  change r b ((r b).symm (κ b).castSucc) < r b ((r b).symm (κ b).succ)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Fin.castSucc_lt_succ

/-! ### Conjecture 1 -/

/-- C1 (strong form): every fixed linear ordering configuration has an expression of the
determinant in which each term has exactly one factor per coordinate and whose formal sign is
definite. -/
theorem fixed_exists_onePerCoordinate {d : ℕ} (C : Config (d + 1) d) (hC : IsLinearConfig C)
    (h : Fixed C) :
    ∃ L : List (Term (d + 1) d), IsDetExpression L ∧ (∀ t ∈ L, OnePerCoordinate t) ∧
      FSign.sum (L.map (Term.sign C)) ≠ .unknown := by
  obtain ⟨r, hr⟩ := exists_ranks hC
  have hx : Satisfies C fun e b => ((r b e : ℕ) : ℝ) :=
    fun b e f hef => Nat.cast_lt.2 (Fin.lt_def.1 ((hr b e f).1 hef))
  have hdet : (pointMatrix fun e b => ((r b e : ℕ) : ℝ)).det ≠ 0 := by
    rcases h with h | h
    · exact (h _ hx).ne'
    · exact (h _ hx).ne
  have hne : (cutExpr r).map (Term.sign C) ≠ [] :=
    fun h0 => cutExpr_ne_nil r hdet (List.map_eq_nil_iff.1 h0)
  refine ⟨cutExpr r, cutExpr_isDetExpression r, ?_, ?_⟩
  · intro t ht
    obtain ⟨κ, _, rfl⟩ := mem_cutExpr ht
    exact cutTerm_onePerCoordinate r κ
  · rcases h with h | h
    · have hs : ∀ s ∈ (cutExpr r).map (Term.sign C), s = FSign.plus := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        obtain ⟨κ, _, rfl⟩ := mem_cutExpr ht
        rw [cutTerm_sign hr]
        exact if_neg fun h' => absurd (of_decide_eq_true h') (not_lt.2 (cutDet_nonneg hr h κ))
      rw [sum_const rfl _ hne hs]
      exact fun h' => FSign.noConfusion h'
    · have hs : ∀ s ∈ (cutExpr r).map (Term.sign C), s = FSign.minus := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        obtain ⟨κ, hκ, rfl⟩ := mem_cutExpr ht
        rw [cutTerm_sign hr]
        exact if_pos (decide_eq_true (lt_of_le_of_ne (cutDet_nonpos hr h κ) hκ))
      rw [sum_const rfl _ hne hs]
      exact fun h' => FSign.noConfusion h'

/-- C2 (Conjecture 1 of Gioan, Sol and Subsol): in every dimension, a configuration of linear
orders is fixed if and only if it is formally fixed. -/
theorem fixed_iff_formallyFixed {d : ℕ} (C : Config (d + 1) d) (hC : IsLinearConfig C) :
    Fixed C ↔ FormallyFixed C := by
  constructor
  · intro h
    obtain ⟨L, hL, _, hs⟩ := fixed_exists_onePerCoordinate C hC h
    exact ⟨L, hL, hs⟩
  · rintro ⟨L, hL, hs⟩
    refine fixed_of_holds _ hs fun x hx => ?_
    have h1 := holds_sum (Term.sign C) (fun t => evalAt x t.poly) L
      fun t _ => holds_term hC hx t
    have h2 : (L.map fun t => evalAt x t.poly).sum = (pointMatrix x).det := by
      rw [← evalAt_det x, ← hL, map_list_sum, List.map_map]
      rfl
    rw [h2] at h1
    exact h1

/-! ### The column expansion -/

/-- C3: for distinct indices, subtracting column `j` from column `i` and expanding along
column `i` writes the determinant as a signed sum of differences times induced determinants. -/
theorem det_eq_sum_expansion {R : Type*} [CommRing R] {d : ℕ}
    (x : Fin (d + 2) → Fin (d + 1) → R) (i j : Fin (d + 2)) (hij : i ≠ j) :
    (pointMatrix x).det = ∑ k : Fin (d + 1), (-1) ^ (i.val + k.val + 1) * (x i k - x j k) *
      (pointMatrix fun e b => x (i.succAbove e) (k.succAbove b)).det := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (d + 2)) (Fin (d + 2)) R, B = Matrix.updateCol (pointMatrix x)
      i fun a => pointMatrix x a i + (-1 : R) • pointMatrix x a j := ⟨_, rfl⟩
  have hdet : B.det = (pointMatrix x).det := by
    rw [hB]
    exact Matrix.det_updateCol_add_smul_self (pointMatrix x) hij (-1)
  have hcol : ∀ a, B a i = pointMatrix x a i + (-1 : R) * pointMatrix x a j := by
    intro a
    rw [hB]
    exact Matrix.updateCol_self
  have hoff : ∀ a e, B a (i.succAbove e) = pointMatrix x a (i.succAbove e) := by
    intro a e
    rw [hB]
    exact Matrix.updateCol_ne (Fin.succAbove_ne i e)
  have h0 : B 0 i = 0 := by
    rw [hcol, pointMatrix_zero, pointMatrix_zero]
    ring
  have hk : ∀ k : Fin (d + 1), B k.succ i = x i k - x j k := by
    intro k
    rw [hcol, pointMatrix_succ, pointMatrix_succ]
    ring
  have hsub : ∀ k : Fin (d + 1), B.submatrix k.succ.succAbove i.succAbove =
      pointMatrix fun e b => x (i.succAbove e) (k.succAbove b) := by
    intro k
    ext a e
    rw [Matrix.submatrix_apply, hoff]
    induction a using Fin.cases with
    | zero => rw [Fin.succ_succAbove_zero, pointMatrix_zero, pointMatrix_zero]
    | succ b => rw [Fin.succ_succAbove_succ, pointMatrix_succ, pointMatrix_succ]
  calc (pointMatrix x).det = B.det := hdet.symm
    _ = ∑ a : Fin (d + 2), (-1 : R) ^ (a.val + i.val) * B a i *
          (B.submatrix a.succAbove i.succAbove).det := Matrix.det_succ_column B i
    _ = (-1 : R) ^ ((0 : Fin (d + 2)).val + i.val) * B 0 i *
            (B.submatrix (0 : Fin (d + 2)).succAbove i.succAbove).det +
          ∑ k : Fin (d + 1), (-1 : R) ^ (k.succ.val + i.val) * B k.succ i *
            (B.submatrix k.succ.succAbove i.succAbove).det := Fin.sum_univ_succ _
    _ = _ := by
      rw [h0, mul_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : k.succ.val + i.val = i.val + k.val + 1 := by
        rw [Fin.val_succ]
        omega
      rw [hk, hsub, he]

private lemma holds_unit (m : ℕ) :
    Holds (if m % 2 = 1 then FSign.plus else FSign.minus) ((-1 : ℝ) ^ (m + 1)) := by
  by_cases h : m % 2 = 1
  · rw [if_pos h, Even.neg_one_pow (Nat.even_iff.2 (by omega))]
    change (0 : ℝ) < 1
    norm_num
  · rw [if_neg h, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    change (-1 : ℝ) < 0
    norm_num

/-- C4 (Observation 2 of Gioan, Sol and Subsol): a configuration of linear orders that is formally
fixed by a column expansion is fixed. -/
theorem fixed_of_formallyFixedByExpansion {d : ℕ} (C : Config (d + 2) (d + 1))
    (hC : IsLinearConfig C) (h : FormallyFixedByExpansion C) : Fixed C := by
  obtain ⟨i, j, hij, hs⟩ := h
  refine fixed_of_holds _ hs fun x hx => ?_
  rw [det_eq_sum_expansion x i j hij, Fin.sum_univ_def]
  unfold expansionSign
  rw [List.ofFn_eq_map]
  refine holds_sum _ _ _ fun k _ => ?_
  have h1 := holds_unit (i.val + k.val)
  have h2 := holds_diff hC hx ⟨k, i, j, hij⟩
  have h3 := holds_detSign (induced C i k) (x := fun e b => x (i.succAbove e) (k.succAbove b))
    fun b e f hef => hx _ _ _ hef
  exact holds_mul (holds_mul h1 h2) h3

/-! ### Integer determinants in the kernel -/

private def finSum : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n fun i => f i.succ

private lemma finSum_eq : ∀ (n : ℕ) (f : Fin n → ℤ), finSum n f = ∑ i, f i
  | 0, f => by rw [finSum, Fin.sum_univ_zero]
  | n + 1, f => by rw [finSum, finSum_eq n, Fin.sum_univ_succ]

/-- Laplace expansion along the top row, skipping zero entries. -/
private def lap : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, M => finSum (n + 1) fun j =>
      if M 0 j = 0 then 0
      else (if j.val % 2 = 0 then M 0 j else -M 0 j) * lap n fun a b => M a.succ (j.succAbove b)

private lemma lap_eq_det : ∀ (n : ℕ) (M : Fin n → Fin n → ℤ), lap n M = (Matrix.of M).det
  | 0, M => by rw [lap, Matrix.det_fin_zero]
  | n + 1, M => by
    rw [lap, finSum_eq, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : (Matrix.of M).submatrix Fin.succ j.succAbove =
        Matrix.of fun a b => M a.succ (j.succAbove b) := rfl
    rw [hs, ← lap_eq_det n, Matrix.of_apply]
    by_cases h0 : M 0 j = 0
    · rw [if_pos h0, h0, mul_zero, zero_mul]
    · rw [if_neg h0]
      by_cases h : j.val % 2 = 0
      · rw [if_pos h, Even.neg_one_pow (Nat.even_iff.2 h), one_mul]
      · rw [if_neg h, Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_one_mul]

private def intMat {d : ℕ} (m : Fin (d + 1) → Fin d → ℤ) : Fin (d + 1) → Fin (d + 1) → ℤ :=
  Fin.cons (α := fun _ => Fin (d + 1) → ℤ) (fun _ => 1) fun b e => m e b

private lemma pointMatrix_det_eq_lap {d : ℕ} (m : Fin (d + 1) → Fin d → ℤ) :
    (pointMatrix m).det = lap (d + 1) (intMat m) := by
  rw [lap_eq_det]
  rfl

/-! ### The counterexample to Conjecture 2 -/

private def cutEntry (a b c d : Fin 4) : Fin 5 → Fin 4 → ℤ :=
  fun e k => if ((![a, b, c, d] : Fin 4 → Fin 4) k).succ ≤ counterRank k e then 1 else 0

private lemma counter_table : ∀ a b c d : Fin 4, 0 ≤ lap 5 (intMat (cutEntry a b c d)) := by
  decide +kernel

private lemma counter_table_pos : 0 < lap 5 (intMat (cutEntry 0 1 1 3)) := by
  decide +kernel

private lemma cutDet_counter (a b c d : Fin 4) :
    cutDet (d := 4) counterRank ![a, b, c, d] = lap 5 (intMat (cutEntry a b c d)) :=
  pointMatrix_det_eq_lap (d := 4) (cutEntry a b c d)

private lemma counter_cutDet_nonneg (κ : Fin 4 → Fin 4) : 0 ≤ cutDet (d := 4) counterRank κ := by
  have hκ : κ = ![κ 0, κ 1, κ 2, κ 3] := by
    funext b
    fin_cases b <;> rfl
  rw [hκ, cutDet_counter]
  exact counter_table _ _ _ _

private lemma alwaysPos_of_cutDet {d : ℕ} {C : Config (d + 1) d}
    {r q : Fin d → Fin (d + 1) → Fin (d + 1)} (hr : ∀ b e f, C b e f ↔ r b e < r b f)
    (hq : ∀ b e, q b (r b e) = e) (hq' : ∀ b m, r b (q b m) = m) (h : ∀ κ, 0 ≤ cutDet r κ)
    (κ₀ : Fin d → Fin d) (h₀ : 0 < cutDet r κ₀) : AlwaysPos C := by
  intro x hx
  rw [det_gap_expansion r q hq x]
  have hfac : ∀ κ : Fin d → Fin d,
      0 < ∏ b, (x (q b (κ b).succ) b - x (q b (κ b).castSucc) b) := by
    intro κ
    refine Finset.prod_pos fun b _ => sub_pos.2 (hx b _ _ ((hr _ _ _).2 ?_))
    rw [hq', hq']
    exact Fin.castSucc_lt_succ
  refine Finset.sum_pos' (fun κ _ => mul_nonneg ?_ (hfac κ).le)
    ⟨κ₀, Finset.mem_univ _, mul_pos ?_ (hfac κ₀)⟩
  · exact_mod_cast h κ
  · exact_mod_cast h₀

private def counterPoint : Fin 4 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 2, 4, 3, 1], ![0, 3, 4, 1, 2], ![3, 0, 2, 1, 4]]

private lemma counterPoint_rank : ∀ b e, counterPoint b (counterRank b e) = e := by
  decide +kernel

private lemma counterRank_point : ∀ b m, counterRank b (counterPoint b m) = m := by
  decide +kernel

/-- C5: every coordinate of the counterexample carries a strict total order. -/
theorem counterexample_isLinear : IsLinearConfig counterexample := by
  intro b
  have hinj : Function.Injective (counterRank b) :=
    Function.LeftInverse.injective (counterPoint_rank b)
  exact hinj.isStrictTotalOrder_onFun (· < ·)

/-- C6: every realization of the counterexample has positive determinant. -/
theorem counterexample_alwaysPos : AlwaysPos (d := 4) counterexample := by
  refine alwaysPos_of_cutDet (d := 4) (r := counterRank) (q := counterPoint)
    (fun b e f => Iff.rfl) counterPoint_rank counterRank_point counter_cutDet_nonneg
    ![0, 1, 1, 3] ?_
  rw [cutDet_counter]
  exact counter_table_pos

private def delCoord : Fin 5 → Fin 4 := ![3, 2, 0, 0, 1]

private def minusPoints : Fin 5 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 103, 102], ![101, 0, 103], ![102, 102, 0], ![103, 1, 1]],
    ![![0, 0, 101], ![1, 101, 102], ![102, 103, 0], ![103, 102, 103]],
    ![![0, 0, 1], ![103, 103, 2], ![102, 1, 0], ![101, 102, 103]],
    ![![0, 0, 0], ![103, 102, 102], ![101, 103, 1], ![102, 1, 103]],
    ![![0, 0, 1], ![101, 102, 103], ![102, 103, 2], ![103, 1, 0]]]

private def plusPoints : Fin 5 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 103, 102], ![101, 0, 103], ![102, 102, 0], ![103, 101, 101]],
    ![![0, 0, 101], ![101, 1, 102], ![102, 103, 0], ![103, 102, 103]],
    ![![0, 0, 101], ![103, 103, 102], ![102, 101, 0], ![1, 102, 103]],
    ![![0, 0, 0], ![103, 2, 2], ![101, 103, 1], ![102, 1, 103]],
    ![![0, 0, 101], ![1, 102, 103], ![102, 103, 102], ![103, 101, 0]]]

private lemma points_order : ∀ (i : Fin 5) (b : Fin 3) (e f : Fin 4),
    counterRank ((delCoord i).succAbove b) (i.succAbove e) <
        counterRank ((delCoord i).succAbove b) (i.succAbove f) →
      minusPoints i e b < minusPoints i f b ∧ plusPoints i e b < plusPoints i f b := by
  decide +kernel

private lemma points_det : ∀ i : Fin 5,
    lap 4 (intMat (minusPoints i)) < 0 ∧ 0 < lap 4 (intMat (plusPoints i)) := by
  decide +kernel

private lemma detSign_eq_unknown {d : ℕ} {C : Config (d + 1) d} {m p : Fin (d + 1) → Fin d → ℤ}
    (hm : ∀ b e f, C b e f → m e b < m f b) (hp : ∀ b e f, C b e f → p e b < p f b)
    (hm' : (pointMatrix m).det < 0) (hp' : 0 < (pointMatrix p).det) :
    detSign C = .unknown := by
  have hcast : ∀ y : Fin (d + 1) → Fin d → ℤ,
      (pointMatrix fun e b => ((y e b : ℤ) : ℝ)).det = (((pointMatrix y).det : ℤ) : ℝ) :=
    fun y => (map_pointMatrix_det (Int.castRingHom ℝ) y).symm
  have h1 : ¬ AlwaysPos C := by
    intro h
    have h2 := h (fun e b => ((m e b : ℤ) : ℝ)) fun b e f hef => Int.cast_lt.2 (hm b e f hef)
    rw [hcast] at h2
    have h3 : 0 < (pointMatrix m).det := by exact_mod_cast h2
    exact absurd h3 hm'.asymm
  have h2 : ¬ AlwaysNeg C := by
    intro h
    have h2 := h (fun e b => ((p e b : ℤ) : ℝ)) fun b e f hef => Int.cast_lt.2 (hp b e f hef)
    rw [hcast] at h2
    have h3 : (pointMatrix p).det < 0 := by exact_mod_cast h2
    exact absurd h3 hp'.asymm
  unfold detSign
  rw [if_neg h1, if_neg h2]

private lemma counter_detSign (i : Fin 5) :
    detSign (induced (d := 3) counterexample i (delCoord i)) = .unknown := by
  refine detSign_eq_unknown (d := 3) (m := minusPoints i) (p := plusPoints i)
    (fun b e f h => (points_order i b e f h).1) (fun b e f h => (points_order i b e f h).2) ?_ ?_
  · rw [pointMatrix_det_eq_lap]
    exact (points_det i).1
  · rw [pointMatrix_det_eq_lap]
    exact (points_det i).2

/-- C7: the counterexample is not formally fixed by any column expansion. -/
theorem counterexample_not_formallyFixedByExpansion :
    ¬ FormallyFixedByExpansion (d := 3) counterexample := by
  rintro ⟨i, j, _, h⟩
  apply h
  unfold expansionSign
  refine sum_unknown _ (List.mem_ofFn.2 ⟨delCoord i, ?_⟩)
  exact (congrArg (FSign.mul _) (counter_detSign i)).trans (mul_unknown _)

/-- C8: Conjecture 2 of Gioan, Sol and Subsol is false. Fixity is not equivalent to being formally
fixed by a column expansion. -/
theorem not_conjecture_2 :
    ¬ ∀ (d : ℕ) (C : Config (d + 2) (d + 1)), IsLinearConfig C →
      (Fixed C ↔ FormallyFixedByExpansion C) := by
  intro h
  exact counterexample_not_formallyFixedByExpansion
    ((h 3 counterexample counterexample_isLinear).1 (Or.inl counterexample_alwaysPos))

end GioanSimplexFixity
