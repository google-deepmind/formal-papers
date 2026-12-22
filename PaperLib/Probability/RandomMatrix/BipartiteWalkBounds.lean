module

public import PaperLib.Probability.RandomMatrix.CanonWalkTree

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Aware Bipartite Closed-Walk Counting for Rectangular Gram Traces

This module combines the spanning-tree depth and potential completion bounds of
`PaperLib.Probability.RandomMatrix.CanonWalkTree` with bipartite step parity to establish
sharp high-moment trace-walk enumeration bounds for rectangular `p × n` real matrices (`p ≤ n`):

1. **Bipartite parity polynomial inequality (`bipartite_typeI_poly_le`)**: summing
   `m.choose a * (m - 1).choose b * p ^ (a + 1) * n ^ (b + 1)` over `a + b = d` is bounded by
   `(2 * m - 1).choose d * ((p + n : ℝ) / 2) ^ (d + 2)`.
2. **Exact Gram trace walk expansion (`trace_mul_transpose_pow_eq_sum_rectWalks`)**: expands
   `((W * Wᵀ) ^ m).trace` over closed bipartite walks `(i, j)` of length `2 * m` and bounds the
   vertex and edge counts `(v, e)` of valid walks (`validRectWalk_ve_bounds`).
3. **Valid bipartite `(v, e)` walk cardinality bound (`card_validRectWalks_of_v_e_le`)**: the
   number of valid closed bipartite walks of length `2 * m` (`m ≥ 1`, `p ≤ n`) with `v = m + 1 - k`
   vertices (`0 ≤ k < m`) and `e = m - r` distinct edges (`0 ≤ r ≤ k`) is at most
   `((2 * m - 1).choose (m - 1 - k) : ℝ) * ((p + n : ℝ) / 2) ^ (m + 1 - k) *
   (walkCompletionBound m k r : ℝ)`.

## Main declarations

* `ProbabilityTheory.bipartite_typeI_poly_le`: polynomial domination inequality for parity-split
  first-visit step choices.
* `ProbabilityTheory.rectWalkVertex`, `ProbabilityTheory.rectWalkEdge`,
  `ProbabilityTheory.isValidRectWalk`, `ProbabilityTheory.rectWalkVertSet`: bipartite walk
  vertices, edges, edge-multiplicity `≥ 2` validity predicate, and visited vertex set.
* `ProbabilityTheory.trace_mul_transpose_pow_eq_sum_rectWalks`: trace-walk expansion of
  `((W * Wᵀ) ^ m).trace`.
* `ProbabilityTheory.validRectWalk_ve_bounds`,
  `ProbabilityTheory.card_validRectWalks_of_v_e_le`: vertex/edge range bounds and
  `(v, e)`-stratified valid bipartite walk cardinality bound.

## References

* Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng, *Sampling-Based Methods for Multi-Block
  Optimization Problems over Transport Polytopes*, arXiv:2306.16763 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Bipartite First-Visit Polynomial Inequality -/

section BipartitePolyBound

open Polynomial

private lemma coeff_mul_le_coeff_mul {P₁ P₂ Q₁ Q₂ : ℝ[X]}
    (hP0 : ∀ i, 0 ≤ P₁.coeff i) (hPQ₁ : ∀ i, P₁.coeff i ≤ Q₁.coeff i)
    (hQ0 : ∀ j, 0 ≤ P₂.coeff j) (hPQ₂ : ∀ j, P₂.coeff j ≤ Q₂.coeff j) (d : ℕ) :
    (P₁ * P₂).coeff d ≤ (Q₁ * Q₂).coeff d := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul (hPQ₁ x.1) (hPQ₂ x.2) (hQ0 x.2) ((hP0 x.1).trans (hPQ₁ x.1))

private lemma coeff_one_add_C_mul_X_pow (c : ℝ) :
    ∀ m d : ℕ, ((1 + C c * X) ^ m).coeff d = (m.choose d : ℝ) * c ^ d
  | 0, 0 => by simp
  | 0, d + 1 => by simp [Polynomial.coeff_one]
  | m + 1, 0 => by
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero,
      add_zero, coeff_one_add_C_mul_X_pow c m 0]
    simp
  | m + 1, d + 1 => by
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, coeff_one_add_C_mul_X_pow c m (d + 1),
      ← mul_assoc, Polynomial.coeff_mul_X, mul_comm _ (C c), Polynomial.coeff_C_mul,
      coeff_one_add_C_mul_X_pow c m d, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- **Bipartite first-visit polynomial bound**: for `p ≤ n` and `m ≥ 1`, summing
`m.choose a * (m - 1).choose b * p ^ (a + 1) * n ^ (b + 1)` over `a + b = d` is bounded by
`(2 * m - 1).choose d * ((p + n : ℝ) / 2) ^ (d + 2)`. -/
theorem bipartite_typeI_poly_le {p n m : ℕ} (hm : 1 ≤ m) (hpn : p ≤ n) (d : ℕ) :
    (∑ a ∈ Finset.range (d + 1),
      (m.choose a : ℝ) * ((m - 1).choose (d - a) : ℝ) * (p : ℝ) ^ (a + 1) * (n : ℝ) ^ (d - a + 1)) ≤
      ((2 * m - 1).choose d : ℝ) * (((p + n : ℝ) / 2) ^ (d + 2)) := by
  set pr : ℝ := (p : ℝ)
  set nr : ℝ := (n : ℝ)
  set s : ℝ := (pr + nr) / 2
  have hp0 : 0 ≤ pr := Nat.cast_nonneg p
  have hn0 : 0 ≤ nr := Nat.cast_nonneg n
  have hprn : pr ≤ nr := Nat.cast_le.mpr hpn
  have hlin_nn : ∀ (c : ℝ), 0 ≤ c → ∀ i, 0 ≤ (1 + C c * X).coeff i := fun c hc i ↦ by
    simpa [pow_one] using mul_nonneg (Nat.cast_nonneg (Nat.choose 1 i)) (pow_nonneg hc i)
      |>.trans_eq (coeff_one_add_C_mul_X_pow c 1 i).symm
  have hquad_nn : ∀ i, 0 ≤ ((1 + C pr * X) * (1 + C nr * X)).coeff i := fun i ↦ by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hlin_nn pr hp0 x.1) (hlin_nn nr hn0 x.2)
  have hquad : ∀ i, ((1 + C pr * X) * (1 + C nr * X)).coeff i ≤ ((1 + C s * X) ^ 2).coeff i := by
    intro i
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hc1 : ∀ (c : ℝ) (k : ℕ), (1 + C c * X).coeff k = (Nat.choose 1 k : ℝ) * c ^ k :=
      fun c k ↦ by simpa using coeff_one_add_C_mul_X_pow c 1 k
    simp_rw [hc1, coeff_one_add_C_mul_X_pow]
    rcases i with _ | _ | _ | i
    · simp
    · simp [Finset.sum_range_succ, s]; linarith
    · simp [Finset.sum_range_succ, s]; nlinarith [sq_nonneg (nr - pr)]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 < i + 3), Nat.cast_zero, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun a _ ↦ ?_)
      by_cases ha : 2 ≤ a
      · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < a)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 3 - a)]; simp
  have hpow_le : ∀ k : ℕ,
      (∀ i, 0 ≤ (((1 + C pr * X) * (1 + C nr * X)) ^ k).coeff i) ∧
      (∀ i, (((1 + C pr * X) * (1 + C nr * X)) ^ k).coeff i ≤
        ((1 + C s * X) ^ (2 * k)).coeff i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i ↦ ?_, fun i ↦ by simp⟩
      simpa using (coeff_one_add_C_mul_X_pow 0 0 i).symm ▸ by positivity
    | succ k ih =>
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [pow_succ, Polynomial.coeff_mul]
        exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih.1 x.1) (hquad_nn x.2)
      · rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        exact coeff_mul_le_coeff_mul ih.1 ih.2 hquad_nn hquad i
  have hlin_le : ∀ i, (1 + C pr * X).coeff i ≤ (1 + C s * X).coeff i := fun i ↦ by
    have h1 := coeff_one_add_C_mul_X_pow pr 1 i
    have h2 := coeff_one_add_C_mul_X_pow s 1 i
    rw [pow_one] at h1 h2; rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 (by dsimp only [s]; linarith) i)
      (Nat.cast_nonneg _)
  have hprod_le : (((1 + C pr * X) ^ m) * ((1 + C nr * X) ^ (m - 1))).coeff d ≤
      ((1 + C s * X) ^ (2 * m - 1)).coeff d := by
    have hrewrite : ((1 + C pr * X) ^ m) * ((1 + C nr * X) ^ (m - 1)) =
        (((1 + C pr * X) * (1 + C nr * X)) ^ (m - 1)) * (1 + C pr * X) := by
      have hm_eq : (1 + C pr * X) ^ m = (1 + C pr * X) ^ (m - 1) * (1 + C pr * X) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hm_eq, mul_pow]; ring
    rw [hrewrite, show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ]
    exact coeff_mul_le_coeff_mul (hpow_le (m - 1)).1 (hpow_le (m - 1)).2 (hlin_nn pr hp0) hlin_le d
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hprod_le
  simp_rw [coeff_one_add_C_mul_X_pow] at hprod_le
  have hpn_le : pr * nr ≤ s ^ 2 := by dsimp only [s]; nlinarith [sq_nonneg (nr - pr)]
  have hlhs_eq : (∑ a ∈ Finset.range (d + 1),
      (m.choose a : ℝ) * ((m - 1).choose (d - a) : ℝ) * pr ^ (a + 1) * nr ^ (d - a + 1)) =
      (pr * nr) * ∑ a ∈ Finset.range (d + 1),
        ((m.choose a : ℝ) * pr ^ a) * (((m - 1).choose (d - a) : ℝ) * nr ^ (d - a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_succ, pow_succ]; ring
  rw [hlhs_eq, show s ^ (d + 2) = s ^ 2 * s ^ d by ring]
  refine (mul_le_mul hpn_le hprod_le ?_ (sq_nonneg s)).trans_eq (by ring)
  exact Finset.sum_nonneg fun a _ ↦ by positivity

end BipartitePolyBound

/-! ### Bipartite Closed Walks and Parity-Aware Enumeration -/

section BipartiteWalkCount

/-- The `s`-th vertex (`s ∈ Fin (2 * m + 1)`) of the closed bipartite walk `(i, j)`. -/
@[expose] def rectWalkVertex {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m + 1)) : Fin p ⊕ Fin n :=
  if h : s.val % 2 = 0 then
    Sum.inl (ij.1 ⟨(s.val / 2) % m, Nat.mod_lt _ hm⟩)
  else
    Sum.inr (ij.2 ⟨s.val / 2, by omega⟩)

/-- Unfolding lemma for `rectWalkVertex`. -/
theorem rectWalkVertex_def {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m + 1)) :
    rectWalkVertex hm ij s =
      if h : s.val % 2 = 0 then
        Sum.inl (ij.1 ⟨(s.val / 2) % m, Nat.mod_lt _ hm⟩)
      else
        Sum.inr (ij.2 ⟨s.val / 2, by omega⟩) := rfl

/-- Starting vertex of a closed bipartite walk `(i, j)`. -/
@[simp] theorem rectWalkVertex_zero {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    rectWalkVertex hm ij 0 = Sum.inl (ij.1 ⟨0, hm⟩) := by
  simp [rectWalkVertex_def]

/-- Terminal vertex (`Fin.last (2 * m)`) of a closed bipartite walk `(i, j)`. -/
@[simp] theorem rectWalkVertex_last {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    rectWalkVertex hm ij (Fin.last (2 * m)) = Sum.inl (ij.1 ⟨0, hm⟩) := by
  simp [rectWalkVertex_def, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- The `s`-th undirected bipartite edge (`s ∈ Fin (2 * m)`) of the closed walk `(i, j)`. -/
@[expose] def rectWalkEdge {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) : Fin p × Fin n :=
  if s.val % 2 = 0 then
    (ij.1 ⟨s.val / 2, by omega⟩, ij.2 ⟨s.val / 2, by omega⟩)
  else
    (ij.1 ⟨(s.val / 2 + 1) % m, Nat.mod_lt _ hm⟩, ij.2 ⟨s.val / 2, by omega⟩)

/-- Unfolding lemma for `rectWalkEdge`. -/
theorem rectWalkEdge_def {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) :
    rectWalkEdge hm ij s =
      if s.val % 2 = 0 then
        (ij.1 ⟨s.val / 2, by omega⟩, ij.2 ⟨s.val / 2, by omega⟩)
      else
        (ij.1 ⟨(s.val / 2 + 1) % m, Nat.mod_lt _ hm⟩, ij.2 ⟨s.val / 2, by omega⟩) := rfl

/-- A closed bipartite walk is valid if every traversed edge occurs at least twice. -/
@[expose] def isValidRectWalk {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Prop :=
  ∀ s : Fin (2 * m),
    2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦
      rectWalkEdge hm ij t = rectWalkEdge hm ij s)).card

/-- Unfolding lemma for `isValidRectWalk`. -/
theorem isValidRectWalk_def {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    isValidRectWalk hm ij ↔
      ∀ s : Fin (2 * m),
        2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦
          rectWalkEdge hm ij t = rectWalkEdge hm ij s)).card := Iff.rfl

/-- Characterization of `isValidRectWalk`. -/
theorem isValidRectWalk_iff {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    isValidRectWalk hm ij ↔
      ∀ s : Fin (2 * m),
        2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦
          rectWalkEdge hm ij t = rectWalkEdge hm ij s)).card := Iff.rfl

/-- Decidability of `isValidRectWalk`. -/
instance instDecidableIsValidRectWalk {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Decidable (isValidRectWalk hm ij) :=
  Fintype.decidableForallFintype

private lemma matrix_mul_transpose_pow_apply' {p n : ℕ} (W : Matrix (Fin p) (Fin n) ℝ) :
    ∀ (m : ℕ) (a b : Fin p),
      ((W * Wᵀ) ^ m) a b =
        ∑ f : Fin m → Fin p, ∑ g : Fin m → Fin n,
          if hm : m = 0 then (if a = b then 1 else 0)
          else if f ⟨0, Nat.pos_of_ne_zero hm⟩ = a then
            ∏ t : Fin m, W (f t) (g t) *
              W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else b) (g t)
          else 0 := by
  intro m; induction m with
  | zero => intro a b; simp [Matrix.one_apply]
  | succ m ih =>
    intro a b
    by_cases hm0 : m = 0
    · subst hm0
      rw [Nat.zero_add, pow_one, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Nat.one_ne_zero, ↓reduceDIte]
      have hprod : ∀ (f : Fin 1 → Fin p) (g : Fin 1 → Fin n),
          (∏ t : Fin 1, W (f t) (g t) *
            W (if h : t.val + 1 < 1 then f ⟨t.val + 1, h⟩ else b) (g t)) =
            W (f 0) (g 0) * W b (g 0) := fun f g ↦ by simp
      simp_rw [hprod]; rw [Finset.sum_comm]
      have hsum_f : ∀ g : Fin 1 → Fin n,
          (∑ f : Fin 1 → Fin p, if f 0 = a then W (f 0) (g 0) * W b (g 0) else 0) =
            W a (g 0) * W b (g 0) := fun g ↦ by
        rw [Finset.sum_eq_single (fun _ ↦ a)]
        · simp
        · intro f _ hf
          have hne : f 0 ≠ a := fun h ↦ hf (funext fun x ↦ by rw [Fin.eq_zero x, h])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfin0 : (⟨0, Nat.pos_of_ne_zero Nat.one_ne_zero⟩ : Fin 1) = 0 := rfl
      simp_rw [hfin0, hsum_f]
      simpa using (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
        (fun g : Fin 1 → Fin n ↦ W a (g 0) * W b (g 0))
        (fun j : Fin n ↦ W a j * W b j) fun _ ↦ rfl).symm
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      rw [pow_succ, Matrix.mul_apply]
      simp only [ih, hm0, ↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply]
      have hlhs :
          (∑ x : Fin p,
            (∑ f : Fin m → Fin p, ∑ g : Fin m → Fin n,
              if f ⟨0, hm_pos⟩ = a then
                ∏ t : Fin m, W (f t) (g t) *
                  W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else x) (g t)
              else 0) *
            ∑ j : Fin n, W x j * W b j) =
          ∑ x : Fin p, ∑ f : Fin m → Fin p, ∑ g : Fin m → Fin n, ∑ j : Fin n,
            if f ⟨0, hm_pos⟩ = a then
              (∏ t : Fin m, W (f t) (g t) *
                W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else x) (g t)) *
              (W x j * W b j)
            else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
      rw [hlhs]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      let eP : (Fin m → Fin p) × Fin p ≃ (Fin (m + 1) → Fin p) :=
        { toFun := fun fx ↦ Fin.snoc fx.1 fx.2
          invFun := fun f ↦ (Fin.init f, f (Fin.last m))
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun f ↦ Fin.snoc_init_self f }
      let eN : (Fin m → Fin n) × Fin n ≃ (Fin (m + 1) → Fin n) :=
        { toFun := fun gj ↦ Fin.snoc gj.1 gj.2
          invFun := fun g ↦ (Fin.init g, g (Fin.last m))
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun g ↦ Fin.snoc_init_self g }
      rw [Finset.sum_comm]
      have hcomm :
          (∑ f : Fin m → Fin p, ∑ x : Fin p, ∑ g : Fin m → Fin n, ∑ j : Fin n,
            if f ⟨0, hm_pos⟩ = a then
              (∏ t : Fin m, W (f t) (g t) *
                W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else x) (g t)) *
              (W x j * W b j)
            else 0) =
          ∑ fx : (Fin m → Fin p) × Fin p, ∑ gj : (Fin m → Fin n) × Fin n,
            if fx.1 ⟨0, hm_pos⟩ = a then
              (∏ t : Fin m, W (fx.1 t) (gj.1 t) *
                W (if h : t.val + 1 < m then fx.1 ⟨t.val + 1, h⟩ else fx.2) (gj.1 t)) *
              (W fx.2 gj.2 * W b gj.2)
            else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fintype.sum_prod_type]
      rw [hcomm]
      refine Fintype.sum_equiv eP _ _ fun ⟨f, x⟩ ↦ Fintype.sum_equiv eN _ _ fun ⟨g, j⟩ ↦ ?_
      have h0 : eP (f, x) ⟨0, Nat.succ_pos m⟩ = f ⟨0, hm_pos⟩ := by
        have hcast : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = Fin.castSucc ⟨0, hm_pos⟩ := rfl
        rw [hcast]; simp only [eP, Equiv.coe_fn_mk, Fin.snoc_castSucc]
      rw [h0]; split_ifs with hfa
      · rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          have ht : t.val + 1 < m + 1 := by omega
          have h1 : eP (f, x) t.castSucc = f t := by
            simp only [eP, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          have h2 : eN (g, j) t.castSucc = g t := by
            simp only [eN, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          rw [h1, h2]; congr 1
          simp only [Fin.val_castSucc, ht, ↓reduceDIte]
          by_cases hlt : t.val + 1 < m
          · have hcast : (⟨t.val + 1, ht⟩ : Fin (m + 1)) = Fin.castSucc ⟨t.val + 1, hlt⟩ := rfl
            rw [hcast]; simp only [hlt, ↓reduceDIte, eP, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          · have heq : (⟨t.val + 1, ht⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            rw [heq]; simp only [hlt, ↓reduceDIte, eP, Equiv.coe_fn_mk, Fin.snoc_last]
        · have hnot : ¬ (Fin.last m).val + 1 < m + 1 := by simp
          simp only [eP, eN, Equiv.coe_fn_mk, Fin.snoc_last, hnot, ↓reduceDIte]
      · rfl

/-- Exact walk expansion of `Matrix.trace ((W * Wᵀ) ^ m)` over `rectWalkEdge`. -/
theorem trace_mul_transpose_pow_eq_sum_rectWalks {p n m : ℕ} (hm : 0 < m)
    (W : Matrix (Fin p) (Fin n) ℝ) :
    Matrix.trace ((W * Wᵀ) ^ m) =
      ∑ ij : (Fin m → Fin p) × (Fin m → Fin n),
        ∏ s : Fin (2 * m), W (rectWalkEdge hm ij s).1 (rectWalkEdge hm ij s).2 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, matrix_mul_transpose_pow_apply' W m]
  simp only [hm.ne', ↓reduceDIte]; rw [Finset.sum_comm]
  have hcollapse : ∀ f : Fin m → Fin p,
      (∑ a : Fin p, ∑ g : Fin m → Fin n,
        if f ⟨0, hm⟩ = a then
          ∏ t : Fin m, W (f t) (g t) *
            W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else a) (g t)
        else 0) =
      ∑ g : Fin m → Fin n,
        ∏ t : Fin m, W (f t) (g t) * W (f ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) (g t) := by
    intro f; rw [Finset.sum_eq_single (f ⟨0, hm⟩)]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
      by_cases hlt : t.val + 1 < m
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · have heq : (t.val + 1) % m = 0 := by rw [show t.val + 1 = m by omega]; simp
        simp [hlt, heq]
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  let e : Fin (2 * m) ≃ Fin m × Fin 2 :=
    { toFun := fun s ↦ (⟨s.val / 2, by omega⟩, ⟨s.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      invFun := fun tb ↦ ⟨2 * tb.1.val + tb.2.val, by omega⟩
      left_inv := fun s ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨_, _⟩ ↦
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  symm
  rw [Fintype.prod_equiv e _ (fun tb ↦
    if tb.2.val = 0 then W (f tb.1) (g tb.1)
    else W (f ⟨(tb.1.val + 1) % m, Nat.mod_lt _ hm⟩) (g tb.1))]
  · rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun t _ ↦ ?_; simp [Fin.prod_univ_two]
  · intro s; simp only [e, Equiv.coe_fn_mk, rectWalkEdge]; split_ifs <;> rfl

/-- Set of distinct bipartite vertices visited by `(i, j)`. -/
@[expose] def rectWalkVertSet {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Finset (Fin p ⊕ Fin n) :=
  Finset.image (fun s : Fin (2 * m) ↦ rectWalkVertex hm ij ⟨s.val, by omega⟩) Finset.univ

/-- Unfolding lemma for `rectWalkVertSet`. -/
theorem rectWalkVertSet_def {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    rectWalkVertSet hm ij =
      Finset.image (fun s : Fin (2 * m) ↦ rectWalkVertex hm ij ⟨s.val, by omega⟩) Finset.univ :=
  rfl

private lemma walkVertex_mem_walkVertSet' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m + 1)) :
    rectWalkVertex hm ij s ∈ rectWalkVertSet hm ij := by
  by_cases hs : s.val < 2 * m
  · exact Finset.mem_image.mpr ⟨⟨s.val, hs⟩, Finset.mem_univ _, rfl⟩
  · have hs_eq : s.val = 2 * m := by omega
    have h0 : rectWalkVertex hm ij s = rectWalkVertex hm ij ⟨0, by omega⟩ := by
      simp [rectWalkVertex, hs_eq, Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [h0]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩

private def walkFirstIdx' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    (x : Fin p ⊕ Fin n) (hx : x ∈ rectWalkVertSet hm ij) : ℕ :=
  ((Finset.univ.filter (fun s : Fin (2 * m) ↦ rectWalkVertex hm ij ⟨s.val, by omega⟩ = x)).min'
    (by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)).val

private def walkRank' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    (x : Fin p ⊕ Fin n) (hx : x ∈ rectWalkVertSet hm ij) : Fin (rectWalkVertSet hm ij).card :=
  ⟨((rectWalkVertSet hm ij).attach.filter
      (fun y ↦ walkFirstIdx' hm ij y.val y.property < walkFirstIdx' hm ij x hx)).card, by
    have hss : (rectWalkVertSet hm ij).attach.filter
        (fun y ↦ walkFirstIdx' hm ij y.val y.property < walkFirstIdx' hm ij x hx) ⊂
        (rectWalkVertSet hm ij).attach := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, by simp⟩
    simpa using Finset.card_lt_card hss⟩

private lemma walkFirstIdx_inj' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    {x y : Fin p ⊕ Fin n} (hx : x ∈ rectWalkVertSet hm ij) (hy : y ∈ rectWalkVertSet hm ij)
    (heq : walkFirstIdx' hm ij x hx = walkFirstIdx' hm ij y hy) : x = y := by
  let Sx := Finset.univ.filter (fun s : Fin (2 * m) ↦ rectWalkVertex hm ij ⟨s.val, by omega⟩ = x)
  let Sy := Finset.univ.filter (fun s : Fin (2 * m) ↦ rectWalkVertex hm ij ⟨s.val, by omega⟩ = y)
  have hSx : Sx.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hSy : Sy.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hy
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  rw [← (Finset.mem_filter.mp (Sx.min'_mem hSx)).2,
    show Sx.min' hSx = Sy.min' hSy from Fin.ext heq,
    (Finset.mem_filter.mp (Sy.min'_mem hSy)).2]

private lemma walkRank_inj' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    {x y : Fin p ⊕ Fin n} (hx : x ∈ rectWalkVertSet hm ij) (hy : y ∈ rectWalkVertSet hm ij)
    (heq : walkRank' hm ij x hx = walkRank' hm ij y hy) : x = y := by
  by_contra hne
  have hval := congrArg Fin.val heq
  have hne_f : walkFirstIdx' hm ij x hx ≠ walkFirstIdx' hm ij y hy :=
    fun h ↦ hne (walkFirstIdx_inj' hm ij hx hy h)
  rcases lt_or_gt_of_ne hne_f with hlt | hgt
  · have hss : (rectWalkVertSet hm ij).attach.filter
        (fun z ↦ walkFirstIdx' hm ij z.val z.property < walkFirstIdx' hm ij x hx) ⊂
        (rectWalkVertSet hm ij).attach.filter
        (fun z ↦ walkFirstIdx' hm ij z.val z.property < walkFirstIdx' hm ij y hy) := by
      rw [Finset.ssubset_iff_of_subset (fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hz ⊢; omega)]
      exact ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩, by simp⟩
    have := Finset.card_lt_card hss; simp only [walkRank'] at hval; omega
  · have hss : (rectWalkVertSet hm ij).attach.filter
        (fun z ↦ walkFirstIdx' hm ij z.val z.property < walkFirstIdx' hm ij y hy) ⊂
        (rectWalkVertSet hm ij).attach.filter
        (fun z ↦ walkFirstIdx' hm ij z.val z.property < walkFirstIdx' hm ij x hx) := by
      rw [Finset.ssubset_iff_of_subset (fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hz ⊢; omega)]
      exact ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hgt⟩, by simp⟩
    have := Finset.card_lt_card hss; simp only [walkRank'] at hval; omega

private lemma walkFirstIdx_le' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) :
    walkFirstIdx' hm ij (rectWalkVertex hm ij ⟨s.val, by omega⟩)
      (walkVertex_mem_walkVertSet' hm ij ⟨s.val, by omega⟩) ≤ s.val := by
  let Ss := Finset.univ.filter (fun r : Fin (2 * m) ↦
    rectWalkVertex hm ij ⟨r.val, by omega⟩ = rectWalkVertex hm ij ⟨s.val, by omega⟩)
  exact Ss.min'_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private lemma walkRank_congr' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) {x y : Fin p ⊕ Fin n}
    (hx : x ∈ rectWalkVertSet hm ij) (hy : y ∈ rectWalkVertSet hm ij) (h : x = y) :
    walkRank' hm ij x hx = walkRank' hm ij y hy := by subst h; rfl

private lemma walkVertex_ne_succ' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) :
    rectWalkVertex hm ij ⟨s.val, by omega⟩ ≠ rectWalkVertex hm ij ⟨s.val + 1, by omega⟩ := by
  unfold rectWalkVertex
  by_cases h : s.val % 2 = 0
  · have h1 : (s.val + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (s.val + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma walkEdge_eq_iff_pair' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s t : Fin (2 * m)) :
    rectWalkEdge hm ij s = rectWalkEdge hm ij t ↔
      ({rectWalkVertex hm ij ⟨s.val, by omega⟩, rectWalkVertex hm ij ⟨s.val + 1, by omega⟩} :
        Finset (Fin p ⊕ Fin n)) =
      {rectWalkVertex hm ij ⟨t.val, by omega⟩, rectWalkVertex hm ij ⟨t.val + 1, by omega⟩} := by
  have hpair : ∀ u : Fin (2 * m),
      ({rectWalkVertex hm ij ⟨u.val, by omega⟩, rectWalkVertex hm ij ⟨u.val + 1, by omega⟩} :
        Finset (Fin p ⊕ Fin n)) =
      {Sum.inl (rectWalkEdge hm ij u).1, Sum.inr (rectWalkEdge hm ij u).2} := fun u ↦ by
    unfold rectWalkVertex rectWalkEdge
    by_cases hu : u.val % 2 = 0
    · have hu1 : (u.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (u.val + 1) / 2 = u.val / 2 := by omega
      have hmod : u.val / 2 % m = u.val / 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hu, hu1, hdiv, hmod, ↓reduceIte, ↓reduceDIte]
    · have hu1 : (u.val + 1) % 2 = 0 := by omega
      have hdiv : (u.val + 1) / 2 = u.val / 2 + 1 := by omega
      simp only [hu, hu1, hdiv, ↓reduceIte, ↓reduceDIte]
      exact Finset.pair_comm _ _
  rw [hpair s, hpair t]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hinl : Sum.inl (rectWalkEdge hm ij s).1 ∈
      ({Sum.inl (rectWalkEdge hm ij t).1, Sum.inr (rectWalkEdge hm ij t).2} :
        Finset (Fin p ⊕ Fin n)) := h ▸ Finset.mem_insert_self _ _
  have hinr : Sum.inr (rectWalkEdge hm ij s).2 ∈
      ({Sum.inl (rectWalkEdge hm ij t).1, Sum.inr (rectWalkEdge hm ij t).2} :
        Finset (Fin p ⊕ Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, or_false, false_or] at hinl hinr
  exact Prod.ext hinl hinr

private def toCanonWalk' {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidRectWalk hm ij) :
    CanonWalk m (rectWalkVertSet hm ij).card :=
  { w := fun s ↦ walkRank' hm ij (rectWalkVertex hm ij s) (walkVertex_mem_walkVertSet' hm ij s)
    w_zero := by
      apply Fin.ext
      have hf0 : walkFirstIdx' hm ij (rectWalkVertex hm ij ⟨0, by omega⟩)
          (walkVertex_mem_walkVertSet' hm ij ⟨0, by omega⟩) = 0 :=
        Nat.eq_zero_of_le_zero (walkFirstIdx_le' hm ij ⟨0, by omega⟩)
      simp only [walkRank', hf0, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]
    w_last := by
      have h0 : rectWalkVertex hm ij ⟨2 * m, by omega⟩ = rectWalkVertex hm ij ⟨0, by omega⟩ := by
        simp [rectWalkVertex, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      exact walkRank_congr' hm ij _ _ h0
    ne_succ := fun s heq ↦ walkVertex_ne_succ' hm ij s (walkRank_inj' hm ij _ _ heq)
    surj := fun x ↦ by
      have hbij := (Fintype.bijective_iff_injective_and_card
        (fun a : rectWalkVertSet hm ij ↦ walkRank' hm ij a.val a.property)).mpr
        ⟨fun a b hab ↦ Subtype.ext (walkRank_inj' hm ij a.property b.property hab), by simp⟩
      obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hy
      exact ⟨s, (walkRank_congr' hm ij _ _ hs).trans hyx⟩
    first_order := fun s hnew ↦ by
      have hnot_last : s.val + 1 < 2 * m := by
        by_contra h
        have heq : s.val + 1 = 2 * m := by omega
        have hlast : rectWalkVertex hm ij ⟨s.val + 1, by omega⟩ =
            rectWalkVertex hm ij ⟨0, by omega⟩ := by
          simp [rectWalkVertex, heq, Nat.mul_mod_right,
            Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        exact hnew ⟨0, by omega⟩ (Nat.zero_le _) (walkRank_congr' hm ij _ _ hlast.symm)
      have hfirst_eq : walkFirstIdx' hm ij (rectWalkVertex hm ij ⟨s.val + 1, by omega⟩)
          (walkVertex_mem_walkVertSet' hm ij ⟨s.val + 1, by omega⟩) = s.val + 1 := by
        apply le_antisymm
        · exact walkFirstIdx_le' hm ij ⟨s.val + 1, hnot_last⟩
        · let Sx := Finset.univ.filter (fun r : Fin (2 * m) ↦
            rectWalkVertex hm ij ⟨r.val, by omega⟩ = rectWalkVertex hm ij ⟨s.val + 1, by omega⟩)
          have hSx : Sx.Nonempty :=
            ⟨⟨s.val + 1, hnot_last⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let rmin := Sx.min' hSx
          have hrmin_eq := (Finset.mem_filter.mp (Sx.min'_mem hSx)).2
          by_contra hlt
          have hrlt : rmin.val ≤ s.val := by
            have : rmin.val < s.val + 1 := Nat.lt_of_not_ge hlt
            omega
          exact hnew rmin hrlt (walkRank_congr' hm ij _ _ hrmin_eq)
      simp only [walkRank', hfirst_eq]
      refine Finset.card_bij (fun y _ ↦ walkRank' hm ij y.val y.property) ?_ ?_ ?_
      · intro y hy
        have hlt : walkFirstIdx' hm ij y.val y.property < s.val + 1 := (Finset.mem_filter.mp hy).2
        let Sy := Finset.univ.filter (fun r : Fin (2 * m) ↦
          rectWalkVertex hm ij ⟨r.val, by omega⟩ = y.val)
        have hSy : Sy.Nonempty := by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp y.property
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        let rmin := Sy.min' hSy
        exact Finset.mem_image.mpr ⟨⟨rmin.val, hlt⟩, Finset.mem_univ _,
          walkRank_congr' hm ij _ _ (Finset.mem_filter.mp (Sy.min'_mem hSy)).2⟩
      · intro y₁ _ y₂ _ heq; exact Subtype.ext (walkRank_inj' hm ij y₁.property y₂.property heq)
      · intro b hb; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨⟨rectWalkVertex hm ij ⟨t.val, by omega⟩,
            walkVertex_mem_walkVertSet' hm ij ⟨t.val, by omega⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
            lt_of_le_of_lt (walkFirstIdx_le' hm ij ⟨t.val, by omega⟩) t.isLt⟩, rfl⟩
    edge_mult_ge_two := fun s ↦ (hmult s).trans_eq (congrArg Finset.card (by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [walkEdge_eq_iff_pair', pair_min_max_eq_iff_symm]
      constructor
      · intro hp
        have h1 : rectWalkVertex hm ij ⟨t.val, by omega⟩ ∈
            ({rectWalkVertex hm ij ⟨s.val, by omega⟩, rectWalkVertex hm ij ⟨s.val + 1, by omega⟩} :
              Finset (Fin p ⊕ Fin n)) := hp ▸ Finset.mem_insert_self _ _
        have h2 : rectWalkVertex hm ij ⟨t.val + 1, by omega⟩ ∈
            ({rectWalkVertex hm ij ⟨s.val, by omega⟩, rectWalkVertex hm ij ⟨s.val + 1, by omega⟩} :
              Finset (Fin p ⊕ Fin n)) := hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) (walkVertex_ne_succ' hm ij t)
        · exact Or.inl ⟨walkRank_congr' hm ij _ _ h1a, walkRank_congr' hm ij _ _ h2b⟩
        · exact Or.inr ⟨walkRank_congr' hm ij _ _ h1b, walkRank_congr' hm ij _ _ h2a⟩
        · exact absurd (h1b.trans h2b.symm) (walkVertex_ne_succ' hm ij t)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [walkRank_inj' hm ij _ _ h1, walkRank_inj' hm ij _ _ h2]
        · rw [walkRank_inj' hm ij _ _ h1, walkRank_inj' hm ij _ _ h2, Finset.pair_comm])) }

private lemma toCanonWalk_edgeCard_eq {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidRectWalk hm ij) :
    canonEdgeCard (toCanonWalk' hm ij hmult) =
      (Finset.image (rectWalkEdge hm ij) Finset.univ).card := by
  let cw := toCanonWalk' hm ij hmult
  have heq_iff : ∀ s t : Fin (2 * m), rectWalkEdge hm ij s = rectWalkEdge hm ij t ↔
      canonStepEdge cw s = canonStepEdge cw t := fun s t ↦ by
    rw [walkEdge_eq_iff_pair', canonStepEdge_def, canonStepEdge_def, pair_min_max_eq_iff_symm]
    dsimp only [cw, toCanonWalk']
    constructor
    · intro hp
      have h1 : rectWalkVertex hm ij ⟨s.val, by omega⟩ ∈
          ({rectWalkVertex hm ij ⟨t.val, by omega⟩, rectWalkVertex hm ij ⟨t.val + 1, by omega⟩} :
            Finset (Fin p ⊕ Fin n)) := hp ▸ Finset.mem_insert_self _ _
      have h2 : rectWalkVertex hm ij ⟨s.val + 1, by omega⟩ ∈
          ({rectWalkVertex hm ij ⟨t.val, by omega⟩, rectWalkVertex hm ij ⟨t.val + 1, by omega⟩} :
            Finset (Fin p ⊕ Fin n)) := hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) (walkVertex_ne_succ' hm ij s)
      · exact Or.inl ⟨walkRank_congr' hm ij _ _ h1a, walkRank_congr' hm ij _ _ h2b⟩
      · exact Or.inr ⟨walkRank_congr' hm ij _ _ h1b, walkRank_congr' hm ij _ _ h2a⟩
      · exact absurd (h1b.trans h2b.symm) (walkVertex_ne_succ' hm ij s)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [walkRank_inj' hm ij _ _ h1, walkRank_inj' hm ij _ _ h2]
      · rw [walkRank_inj' hm ij _ _ h1, walkRank_inj' hm ij _ _ h2, Finset.pair_comm]
  rw [canonEdgeCard_def]
  refine Finset.card_bij
    (fun ed hed ↦ rectWalkEdge hm ij (Classical.choose (Finset.mem_image.mp hed)))
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_ ?_
  · intro e₁ he₁ e₂ he₂ heq
    rw [← (Classical.choose_spec (Finset.mem_image.mp he₁)).2,
      ← (Classical.choose_spec (Finset.mem_image.mp he₂)).2, ← heq_iff]; exact heq
  · intro ed hed; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hed
    refine ⟨canonStepEdge cw s, Finset.mem_image_of_mem _ (Finset.mem_univ s), ?_⟩
    rw [heq_iff]
    exact (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image_of_mem (canonStepEdge cw) (Finset.mem_univ s)))).2

/-- Vertex and edge range of any valid bipartite walk (`m ≥ 1`): `2 ≤ v ≤ m + 1` and
`v - 1 ≤ e ≤ m`. -/
theorem validRectWalk_ve_bounds {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidRectWalk hm ij) :
    2 ≤ (rectWalkVertSet hm ij).card ∧
      (rectWalkVertSet hm ij).card ≤ m + 1 ∧
      (rectWalkVertSet hm ij).card - 1 ≤ (Finset.image (rectWalkEdge hm ij) Finset.univ).card ∧
      (Finset.image (rectWalkEdge hm ij) Finset.univ).card ≤ m := by
  let cw := toCanonWalk' hm ij hmult
  have hI0 : isCanonTypeI cw ⟨0, by omega⟩ := fun r hr heq ↦ by
    have hreq : r = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
    rw [hreq] at heq; exact cw.ne_succ ⟨0, by omega⟩ heq
  have hcard : 1 ≤ (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)).card :=
    Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI0⟩⟩
  rw [canonWalk_typeI_card_eq] at hcard
  obtain ⟨he1, he2, hv2⟩ := canonWalk_edge_bounds cw
  rw [toCanonWalk_edgeCard_eq] at he1 he2
  exact ⟨by omega, hv2, he1, he2⟩

/-- Cast a `CanonWalk m v₁` along `hv : v₁ = v₂`, preserving `isCanonTypeI` and `canonEdgeCard`. -/
private def castCanonWalk {m v₁ v₂ : ℕ} (hv : v₁ = v₂) (cw : CanonWalk m v₁) : CanonWalk m v₂ :=
  hv ▸ cw

private lemma castCanonWalk_props {m v₁ v₂ : ℕ} (hv : v₁ = v₂) (cw : CanonWalk m v₁) :
    (∀ t : Fin (2 * m + 1), ((castCanonWalk hv cw).w t).val = (cw.w t).val) ∧
    (Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI (castCanonWalk hv cw) s) =
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)) ∧
    canonEdgeCard (castCanonWalk hv cw) = canonEdgeCard cw := by
  subst hv; exact ⟨fun _ ↦ rfl, rfl, rfl⟩

/-- **Parity-aware and tree-depth bipartite walk counting**: for `1 ≤ m`, `p ≤ n`, `k < m`, and
`r ≤ k`, the number of valid bipartite walks `(i, j)` with `v = m + 1 - k` distinct vertices and
`e = m - r` distinct edges is bounded by
`((2 * m - 1).choose (v - 2) : ℝ) * ((p + n : ℝ) / 2) ^ v * (walkCompletionBound m k r : ℝ)`. -/
theorem card_validRectWalks_of_v_e_le {p n m k r : ℕ} (hm : 1 ≤ m) (hpn : p ≤ n)
    (hk : k < m) (hr : r ≤ k) :
    (((Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
      isValidRectWalk hm ij ∧
      (rectWalkVertSet hm ij).card = m + 1 - k ∧
      (Finset.image (rectWalkEdge hm ij) Finset.univ).card = m - r)).card : ℕ) : ℝ) ≤
      ((2 * m - 1).choose (m - 1 - k) : ℝ) * (((p + n : ℝ) / 2) ^ (m + 1 - k)) *
        (walkCompletionBound m k r : ℝ) := by
  set v := m + 1 - k
  set d := m - 1 - k
  have hv_eq_d : v = d + 2 := by omega
  have hm_pos : 0 < m := hm
  let ValidKR := Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
    isValidRectWalk hm ij ∧ (rectWalkVertSet hm ij).card = v ∧
      (Finset.image (rectWalkEdge hm ij) Finset.univ).card = m - r)
  -- Partition `ValidKR` by the `isCanonTypeI` step set `I` (`0 ∈ I`, `I.card = m - k = d + 1`)
  let OddSteps : Finset (Fin (2 * m)) := Finset.univ.filter (fun s ↦ s.val % 2 = 1)
  let PosEvenSteps : Finset (Fin (2 * m)) := Finset.univ.filter (fun s ↦ 0 < s.val ∧ s.val % 2 = 0)
  have hOdd_card : OddSteps.card = m :=
    (Finset.card_bij (s := OddSteps) (t := (Finset.univ : Finset (Fin m)))
      (fun s _ ↦ (⟨s.val / 2, by omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hs₁).2; have h2 := (Finset.mem_filter.mp hs₂).2
        have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
      (fun t _ ↦ ⟨(⟨2 * t.val + 1, by omega⟩ : Fin (2 * m)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans (by simp)
  have hPosEven_card : PosEvenSteps.card = m - 1 :=
    (Finset.card_bij (s := PosEvenSteps) (t := (Finset.univ : Finset (Fin (m - 1))))
      (fun s hs ↦ (⟨s.val / 2 - 1, by
        have hpos := (Finset.mem_filter.mp hs).2.1
        have hev := (Finset.mem_filter.mp hs).2.2
        have hlt := s.isLt
        omega⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hs₁).2; have h2 := (Finset.mem_filter.mp hs₂).2
        have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
      (fun t _ ↦ ⟨(⟨2 * (t.val + 1), by omega⟩ : Fin (2 * m)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans (by simp)
  -- Valid `TypeI` sets of parity split `(a, d - a)` (`a` odd steps, `d - a` positive even steps,
  -- plus `0`)
  let ValidI (a : ℕ) : Finset (Finset (Fin (2 * m))) :=
    (OddSteps.powersetCard a ×ˢ PosEvenSteps.powersetCard (d - a)).image
      (fun AB ↦ insert (⟨0, by omega⟩ : Fin (2 * m)) (AB.1 ∪ AB.2))
  have hValidI_card_le : ∀ a, (ValidI a).card ≤ m.choose a * (m - 1).choose (d - a) := fun a ↦
    Finset.card_image_le.trans_eq (by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hOdd_card,
        hPosEven_card])
  have hValidI_size : ∀ a ∈ Finset.range (d + 1), ∀ I ∈ ValidI a, I.card = m - k := by
    intro a ha I hI
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦ by
      have h1 := (Finset.mem_filter.mp (hA_sub hsA)).2
      have h2 := (Finset.mem_filter.mp (hB_sub hsB)).2.2
      omega
    have h0_not : (⟨0, by omega⟩ : Fin (2 * m)) ∉ A ∪ B := fun h0 ↦ by
      rcases Finset.mem_union.mp h0 with h0A | h0B
      · have := (Finset.mem_filter.mp (hA_sub h0A)).2; dsimp only at this; omega
      · have := (Finset.mem_filter.mp (hB_sub h0B)).2.1; dsimp only at this; omega
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
    have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    omega
  -- Fiber over a fixed `(a, I)` (`I ∈ ValidI a`):
  let WalkFiber (I : Finset (Fin (2 * m))) : Finset ((Fin m → Fin p) × (Fin m → Fin n)) :=
    ValidKR.filter (fun ij ↦
      if h : isValidRectWalk hm ij then
        Finset.univ.filter (fun s ↦ isCanonTypeI (toCanonWalk' hm ij h) s) = I
      else False)
  have hcover : ValidKR ⊆
      (Finset.range (d + 1)).biUnion (fun a ↦ (ValidI a).biUnion WalkFiber) := by
    intro ij hij
    obtain ⟨hmult, hv_ij, he_ij⟩ := (Finset.mem_filter.mp hij).2
    let cw := toCanonWalk' hm ij hmult
    let I := Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s)
    have hI_card : I.card = m - k := by
      have hcw_card : I.card = (rectWalkVertSet hm ij).card - 1 := canonWalk_typeI_card_eq cw
      rw [hcw_card, hv_ij]; omega
    have h0I : (⟨0, by omega⟩ : Fin (2 * m)) ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr heq ↦ ?_⟩
      have hreq : r = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
      rw [hreq] at heq; exact cw.ne_succ ⟨0, by omega⟩ heq
    let A := I.filter (fun s ↦ s.val % 2 = 1)
    let B := I.filter (fun s ↦ 0 < s.val ∧ s.val % 2 = 0)
    have hI_decomp : I = insert (⟨0, by omega⟩ : Fin (2 * m)) (A ∪ B) := by
      ext s; simp only [A, B, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hsI
        by_cases hs0 : s.val = 0
        · exact Or.inl (Fin.ext hs0)
        · rcases Nat.mod_two_eq_zero_or_one s.val with hev | hodd
          · exact Or.inr (Or.inr ⟨hsI, Nat.pos_of_ne_zero hs0, hev⟩)
          · exact Or.inr (Or.inl ⟨hsI, hodd⟩)
      · rintro (rfl | ⟨hsI, _⟩ | ⟨hsI, _⟩)
        · exact h0I
        · exact hsI
        · exact hsI
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦ by
      have h1 := (Finset.mem_filter.mp hsA).2; have h2 := (Finset.mem_filter.mp hsB).2.2; omega
    have h0AB : (⟨0, by omega⟩ : Fin (2 * m)) ∉ A ∪ B := fun h0 ↦ by
      rcases Finset.mem_union.mp h0 with h0A | h0B
      · have := (Finset.mem_filter.mp h0A).2; dsimp only at this; omega
      · have := (Finset.mem_filter.mp h0B).2.1; dsimp only at this; omega
    have hcardAB : A.card + B.card = d := by
      have hc := congrArg Finset.card hI_decomp
      rw [Finset.card_insert_of_notMem h0AB, Finset.card_union_of_disjoint hdisjAB, hI_card] at hc
      omega
    refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨I, ?_, Finset.mem_filter.mpr ⟨hij, by simp [hmult, I, cw]⟩⟩⟩
    refine Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, hI_decomp.symm⟩
    · exact Finset.mem_powersetCard.mpr ⟨fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩
    · exact Finset.mem_powersetCard.mpr ⟨fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, Nat.eq_sub_of_add_eq' hcardAB⟩
  -- Key fiber bound: for `a ∈ range (d + 1)` and `I ∈ ValidI a`,
  -- `(WalkFiber I).card ≤ p ^ (a + 1) * n ^ (d - a + 1) * walkCompletionBound m k r`.
  have hfiber_le : ∀ a ∈ Finset.range (d + 1), ∀ I ∈ ValidI a,
      (WalkFiber I).card ≤ p ^ (a + 1) * n ^ (d - a + 1) * walkCompletionBound m k r := by
    intro a ha I hI
    have hI_card : I.card = m - k := hValidI_size a ha I hI
    obtain ⟨⟨A, B⟩, hAB, hI_eq_AB⟩ := Finset.mem_image.mp hI
    obtain ⟨hA_mem, hB_mem⟩ := Finset.mem_product.mp hAB
    obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA_mem
    obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB_mem
    have hsB_lt : ∀ s : {s : Fin (2 * m) // s ∈ B}, (s.val.val + 1) / 2 < m := fun s ↦ by
      have hev : s.val.val % 2 = 0 := (Finset.mem_filter.mp (hB_sub s.property)).2.2
      have hlt : s.val.val < 2 * m := s.val.isLt
      omega
    let SubCW := {cw : CanonWalk m v //
      Finset.univ.filter (fun s : Fin (2 * m) ↦ isCanonTypeI cw s) = I ∧
      canonEdgeCard cw = m - r}
    have : Fintype SubCW := Fintype.ofFinite SubCW
    -- Map each `ij ∈ WalkFiber I` to `(cw ∈ SubCW, leftLabels : insert (-1) A → Fin p,
    -- rightLabels : insert 0 B → Fin n)`, i.e. `Fin p × (A → Fin p) × Fin n × (B → Fin n)`!
    let LabelSpace := Fin p × ({s : Fin (2 * m) // s ∈ A} → Fin p) ×
      Fin n × ({s : Fin (2 * m) // s ∈ B} → Fin n)
    let phi : WalkFiber I → SubCW × LabelSpace := fun ⟨ij, hij⟩ ↦
      have hijV : ij ∈ ValidKR := (Finset.mem_filter.mp hij).1
      have hmult : isValidRectWalk hm ij := (Finset.mem_filter.mp hijV).2.1
      have hv_ij : (rectWalkVertSet hm ij).card = v := (Finset.mem_filter.mp hijV).2.2.1
      have he_ij : (Finset.image (rectWalkEdge hm ij) Finset.univ).card = m - r :=
        (Finset.mem_filter.mp hijV).2.2.2
      have hI_ij : Finset.univ.filter (fun s ↦ isCanonTypeI (toCanonWalk' hm ij hmult) s) = I := by
        have h := (Finset.mem_filter.mp hij).2; simpa [hmult] using h
      let cw : CanonWalk m v := castCanonWalk hv_ij (toCanonWalk' hm ij hmult)
      have hcw_props := castCanonWalk_props hv_ij (toCanonWalk' hm ij hmult)
      have hcw_mem : Finset.univ.filter (fun s ↦ isCanonTypeI cw s) = I ∧
          canonEdgeCard cw = m - r :=
        ⟨hcw_props.2.1.trans hI_ij,
          hcw_props.2.2.trans ((toCanonWalk_edgeCard_eq hm ij hmult).trans he_ij)⟩
      let lbl0L : Fin p := ij.1 ⟨0, hm_pos⟩
      let lblA : {s : Fin (2 * m) // s ∈ A} → Fin p := fun s ↦
        ij.1 ⟨(s.val.val / 2 + 1) % m, Nat.mod_lt _ hm_pos⟩
      let lbl0R : Fin n := ij.2 ⟨0, hm_pos⟩
      let lblB : {s : Fin (2 * m) // s ∈ B} → Fin n := fun s ↦
        ij.2 ⟨(s.val.val + 1) / 2, hsB_lt s⟩
      (⟨cw, hcw_mem⟩, (lbl0L, lblA, lbl0R, lblB))
    have hphi_inj : Function.Injective phi := by
      rintro ⟨ij₁, hij₁⟩ ⟨ij₂, hij₂⟩ heq
      have hijV₁ : ij₁ ∈ ValidKR := (Finset.mem_filter.mp hij₁).1
      have hijV₂ : ij₂ ∈ ValidKR := (Finset.mem_filter.mp hij₂).1
      obtain ⟨hmult₁, hv₁, _⟩ := (Finset.mem_filter.mp hijV₁).2
      obtain ⟨hmult₂, hv₂, _⟩ := (Finset.mem_filter.mp hijV₂).2
      have hI₁ : Finset.univ.filter (fun s ↦ isCanonTypeI (toCanonWalk' hm ij₁ hmult₁) s) = I := by
        simpa [hmult₁] using (Finset.mem_filter.mp hij₁).2
      have hcw_eq : (phi ⟨ij₁, hij₁⟩).1.val = (phi ⟨ij₂, hij₂⟩).1.val :=
        congrArg Subtype.val (congrArg Prod.fst heq)
      have hlbl_eq : (phi ⟨ij₁, hij₁⟩).2 = (phi ⟨ij₂, hij₂⟩).2 := congrArg Prod.snd heq
      have h0L_eq : ij₁.1 ⟨0, hm_pos⟩ = ij₂.1 ⟨0, hm_pos⟩ := congrArg Prod.fst hlbl_eq
      have hA_eq : ∀ s : {s : Fin (2 * m) // s ∈ A},
          ij₁.1 ⟨(s.val.val / 2 + 1) % m, Nat.mod_lt _ hm_pos⟩ =
          ij₂.1 ⟨(s.val.val / 2 + 1) % m, Nat.mod_lt _ hm_pos⟩ :=
        congrFun (congrArg (fun z ↦ z.2.1) hlbl_eq)
      have h0R_eq : ij₁.2 ⟨0, hm_pos⟩ = ij₂.2 ⟨0, hm_pos⟩ :=
        congrArg (fun z ↦ z.2.2.1) hlbl_eq
      have hB_eq : ∀ s : {s : Fin (2 * m) // s ∈ B},
          ij₁.2 ⟨(s.val.val + 1) / 2, hsB_lt s⟩ = ij₂.2 ⟨(s.val.val + 1) / 2, hsB_lt s⟩ :=
        congrFun (congrArg (fun z ↦ z.2.2.2) hlbl_eq)
      -- Show `rectWalkVertex hm ij₁ t = rectWalkVertex hm ij₂ t` for every `t : Fin (2 * m + 1)`
      have hrank_val : ∀ t : Fin (2 * m + 1),
          ((toCanonWalk' hm ij₁ hmult₁).w t).val = ((toCanonWalk' hm ij₂ hmult₂).w t).val := by
        intro t
        have p1 := (castCanonWalk_props hv₁ (toCanonWalk' hm ij₁ hmult₁)).1 t
        have p2 := (castCanonWalk_props hv₂ (toCanonWalk' hm ij₂ hmult₂)).1 t
        rw [← p1, ← p2]
        exact congrArg Fin.val (congrFun (congrArg CanonWalk.w hcw_eq) t)
      -- First check `rectWalkVertex` agrees at `0` and at `s + 1` for every `s ∈ I`!
      have hvert_I : rectWalkVertex hm ij₁ ⟨0, by omega⟩ = rectWalkVertex hm ij₂ ⟨0, by omega⟩ ∧
          ∀ s ∈ I, rectWalkVertex hm ij₁ ⟨s.val + 1, by omega⟩ =
            rectWalkVertex hm ij₂ ⟨s.val + 1, by omega⟩ := by
        refine ⟨by simp [rectWalkVertex, h0L_eq], fun s hsI ↦ ?_⟩
        rw [← hI_eq_AB] at hsI
        rcases Finset.mem_insert.mp hsI with rfl | hsAB
        · simp [rectWalkVertex, h0R_eq]
        · rcases Finset.mem_union.mp hsAB with hsA | hsB
          · have hodd : s.val % 2 = 1 := (Finset.mem_filter.mp (hA_sub hsA)).2
            have hev : (s.val + 1) % 2 = 0 := by omega
            have hdiv : (s.val + 1) / 2 = s.val / 2 + 1 := by omega
            unfold rectWalkVertex
            simp only [hev, ↓reduceDIte, hdiv]
            exact congrArg Sum.inl (hA_eq ⟨s, hsA⟩)
          · have hbe := (Finset.mem_filter.mp (hB_sub hsB)).2
            have hodd : (s.val + 1) % 2 ≠ 0 := by omega
            unfold rectWalkVertex
            simp only [hodd, ↓reduceDIte]
            exact congrArg Sum.inr (hB_eq ⟨s, hsB⟩)
      -- Every vertex visited by `ij₁` at step `t` equals the vertex at `0` or at `s₀ + 1` for some
      -- `s₀ ∈ I`, and `hrank_val` transports that equality to `ij₂`!
      have hvert_all : ∀ t : Fin (2 * m + 1),
          rectWalkVertex hm ij₁ t = rectWalkVertex hm ij₂ t := by
        intro t
        let cw₁ := toCanonWalk' hm ij₁ hmult₁
        by_cases ht0 : cw₁.w t = cw₁.w ⟨0, by omega⟩
        · have ht1 : rectWalkVertex hm ij₁ t = rectWalkVertex hm ij₁ ⟨0, by omega⟩ :=
            walkRank_inj' hm ij₁ _ _ ht0
          have ht2 : rectWalkVertex hm ij₂ t = rectWalkVertex hm ij₂ ⟨0, by omega⟩ :=
            walkRank_inj' hm ij₂ _ _
              (Fin.ext ((hrank_val t).symm.trans ((congrArg Fin.val ht0).trans
                (hrank_val ⟨0, by omega⟩))))
          exact ht1.trans (hvert_I.1.trans ht2.symm)
        · -- `cw₁.w t ≠ 0`, so let `smin > 0` be its first visit in `Fin (2 * m)`
          let S := Finset.univ.filter (fun r : Fin (2 * m) ↦ cw₁.w ⟨r.val, by omega⟩ = cw₁.w t)
          have hSne : S.Nonempty := by
            obtain ⟨r, hr⟩ := cw₁.surj (cw₁.w t)
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
          let rmin := S.min' hSne
          have hrmin_lt := rmin.isLt
          have hrmin_eq : cw₁.w ⟨rmin.val, by omega⟩ = cw₁.w t :=
            (Finset.mem_filter.mp (S.min'_mem hSne)).2
          have hrmin_pos : 0 < rmin.val := by
            by_contra h0
            have hr0 : rmin.val = 0 := by omega
            rw [show (⟨rmin.val, by omega⟩ : Fin (2 * m + 1)) = ⟨0, by omega⟩ from Fin.ext hr0]
              at hrmin_eq
            exact ht0 hrmin_eq.symm
          let s₀ : Fin (2 * m) := ⟨rmin.val - 1, by omega⟩
          have hs₀_idx : (⟨s₀.val + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨rmin.val, by omega⟩ :=
            Fin.ext (by dsimp only [s₀]; omega)
          have hs₀_I : s₀ ∈ I := by
            rw [← hI₁]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr heq ↦ ?_⟩
            have hle := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [heq, hs₀_idx, hrmin_eq]⟩)
            have hr' : r.val ≤ rmin.val - 1 := hr; omega
          have hw₁_s₀ : cw₁.w t = cw₁.w ⟨s₀.val + 1, by omega⟩ := by
            rw [hs₀_idx, hrmin_eq]
          have ht1 : rectWalkVertex hm ij₁ t = rectWalkVertex hm ij₁ ⟨s₀.val + 1, by omega⟩ :=
            walkRank_inj' hm ij₁ _ _ hw₁_s₀
          have ht2 : rectWalkVertex hm ij₂ t = rectWalkVertex hm ij₂ ⟨s₀.val + 1, by omega⟩ :=
            walkRank_inj' hm ij₂ _ _
              (Fin.ext ((hrank_val t).symm.trans ((congrArg Fin.val hw₁_s₀).trans
                (hrank_val ⟨s₀.val + 1, by omega⟩))))
          exact ht1.trans ((hvert_I.2 s₀ hs₀_I).trans ht2.symm)
      apply Subtype.ext; apply Prod.ext <;> funext u
      · have h := hvert_all ⟨2 * u.val, by omega⟩
        have hev : (2 * u.val) % 2 = 0 := Nat.mul_mod_right 2 u.val
        have hdv : (2 * u.val) / 2 = u.val := Nat.mul_div_cancel_left u.val (by norm_num)
        unfold rectWalkVertex at h
        simp only [hev, ↓reduceDIte, hdv, Nat.mod_eq_of_lt u.isLt, Sum.inl.injEq] at h
        exact h
      · have h := hvert_all ⟨2 * u.val + 1, by omega⟩
        have hodd : (2 * u.val + 1) % 2 ≠ 0 := by omega
        have hdv : (2 * u.val + 1) / 2 = u.val := by omega
        unfold rectWalkVertex at h
        simp only [hodd, ↓reduceDIte, hdv, Sum.inr.injEq] at h
        exact h
    have hcard_phi : (WalkFiber I).card ≤ Fintype.card (SubCW × LabelSpace) := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective phi hphi_inj
    have hcard_lbl : Fintype.card LabelSpace = p ^ (a + 1) * n ^ (d - a + 1) := by
      dsimp only [LabelSpace]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hA_card, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hB_card]
      ring
    have hcard_sub : Fintype.card SubCW ≤ walkCompletionBound m k r := by
      rw [← Nat.card_eq_fintype_card]
      exact card_canonWalk_of_typeI_set_le hk hr I hI_card
    calc (WalkFiber I).card
        ≤ Fintype.card (SubCW × LabelSpace) := hcard_phi
      _ = Fintype.card SubCW * Fintype.card LabelSpace := Fintype.card_prod _ _
      _ ≤ walkCompletionBound m k r * (p ^ (a + 1) * n ^ (d - a + 1)) := by
          rw [hcard_lbl]; exact Nat.mul_le_mul_right _ hcard_sub
      _ = p ^ (a + 1) * n ^ (d - a + 1) * walkCompletionBound m k r := mul_comm _ _
  -- Sum over `a ∈ range (d + 1)` and `I ∈ ValidI a` and apply `bipartite_typeI_poly_le`!
  have hnat_bound : ValidKR.card ≤
      (∑ a ∈ Finset.range (d + 1),
        m.choose a * (m - 1).choose (d - a) * p ^ (a + 1) * n ^ (d - a + 1)) *
        walkCompletionBound m k r := by
    calc ValidKR.card
        ≤ ∑ a ∈ Finset.range (d + 1), ((ValidI a).biUnion WalkFiber).card :=
          (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.range (d + 1), ∑ I ∈ ValidI a, (WalkFiber I).card :=
          Finset.sum_le_sum fun a _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.range (d + 1),
            ∑ _I ∈ ValidI a, (p ^ (a + 1) * n ^ (d - a + 1) * walkCompletionBound m k r) :=
          Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun I hI ↦ hfiber_le a ha I hI
      _ ≤ ∑ a ∈ Finset.range (d + 1),
            (m.choose a * (m - 1).choose (d - a) * p ^ (a + 1) * n ^ (d - a + 1)) *
              walkCompletionBound m k r := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, ← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (hValidI_card_le a)))
      _ = _ := (Finset.sum_mul _ _ _).symm
  calc ((ValidKR.card : ℕ) : ℝ)
      ≤ ((∑ a ∈ Finset.range (d + 1),
            m.choose a * (m - 1).choose (d - a) * p ^ (a + 1) * n ^ (d - a + 1)) *
            walkCompletionBound m k r : ℕ) := by exact_mod_cast hnat_bound
    _ = (∑ a ∈ Finset.range (d + 1),
          (m.choose a : ℝ) * ((m - 1).choose (d - a) : ℝ) *
            (p : ℝ) ^ (a + 1) * (n : ℝ) ^ (d - a + 1)) * (walkCompletionBound m k r : ℝ) := by
        push_cast; rfl
    _ ≤ ((2 * m - 1).choose d : ℝ) * (((p + n : ℝ) / 2) ^ (d + 2)) *
          (walkCompletionBound m k r : ℝ) :=
        mul_le_mul_of_nonneg_right (bipartite_typeI_poly_le hm hpn d) (Nat.cast_nonneg _)
    _ = ((2 * m - 1).choose (m - 1 - k) : ℝ) * (((p + n : ℝ) / 2) ^ (m + 1 - k)) *
          (walkCompletionBound m k r : ℝ) := by
        rw [← hv_eq_d]

end BipartiteWalkCount

end ProbabilityTheory
