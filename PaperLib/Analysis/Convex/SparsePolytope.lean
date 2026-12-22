/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sparse Representation of $\ell_1$/$\ell_\infty$ Polytopes and Power-Sum Tail Majorization

Cai--Zhang (2013) sparse convex-hull decomposition of $\ell_1/\ell_\infty$ polytopes and
power-sum tail majorization on finite index types:

1. **Polytope and sparse-support sets**: `Convex.l1LinfPolytope`, `Convex.sparsePolytopeSet`, and
   `Convex.sparseSignedPolytopeSet`, together with `_def` and `@[simp, grind =]` `mem_*_iff`
   characterizations, monotonicity, convexity of `l1LinfPolytope`, and subset inclusions.
2. **Sparse polytope representation**:
   `Convex.exists_convexComb_mem_sparseSignedPolytopeSet_of_mem_l1LinfPolytope`,
   `Convex.exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope`,
   `Convex.mem_l1LinfPolytope_iff_mem_convexHull_signed`, and
   `Convex.mem_l1LinfPolytope_iff_mem_convexHull` for arbitrary `[Fintype ι]`, `0 ≤ α`, `s : ℕ`
   (including `s = 0` and `α = 0`), proved by strong induction on `|{i : ι | 0 < |v i| < α}|`.
3. **Power-sum tail majorization**: `Convex.sum_abs_rpow_le_of_mem_l1LinfPolytope`,
   `Convex.sum_rpow_tail_le_of_sum_add_le`, `Convex.sum_rpow_tail_le_of_sum_le`,
   `Convex.sum_rpow_compl_le_of_sum_abs_le`, and `Convex.sum_sq_compl_le_of_sum_abs_le`
   (handling both `Fintype.card ι ≥ k` and `Fintype.card ι < k`).
4. **Concrete witnesses**: `Fin 2`, `Fin 3`, and `Fin 4` non-vacuity, equality attainment, and
   sharpness counterexamples for `1 ≤ p`, `Antitone`, `1 ≤ r`, and `T.card = min k |ι|`.

## Main declarations

* `Convex.l1LinfPolytope`, `Convex.l1LinfPolytope_def`, `Convex.mem_l1LinfPolytope_iff`,
  `Convex.zero_mem_l1LinfPolytope`, `Convex.neg_mem_l1LinfPolytope_iff`,
  `Convex.l1LinfPolytope_mono`, `Convex.convex_l1LinfPolytope`, `Convex.l1Norm_le_l0Card_mul`.
* `Convex.sparsePolytopeSet`, `Convex.sparsePolytopeSet_def`, `Convex.mem_sparsePolytopeSet_iff`,
  `Convex.sparsePolytopeSet_subset_l1LinfPolytope`, `Convex.sparseSignedPolytopeSet`,
  `Convex.sparseSignedPolytopeSet_def`, `Convex.mem_sparseSignedPolytopeSet_iff`,
  `Convex.sparseSignedPolytopeSet_subset_sparsePolytopeSet`,
  `Convex.sparseSignedPolytopeSet_subset_l1LinfPolytope`.
* `Convex.exists_convexComb_mem_sparseSignedPolytopeSet_of_mem_l1LinfPolytope`,
  `Convex.exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope`,
  `Convex.mem_l1LinfPolytope_iff_mem_convexHull_signed`,
  `Convex.mem_l1LinfPolytope_iff_mem_convexHull`.
* `Convex.sum_abs_rpow_le_of_mem_l1LinfPolytope`, `Convex.sum_rpow_tail_le_of_sum_add_le`,
  `Convex.sum_rpow_tail_le_of_sum_le`, `Convex.sum_rpow_compl_le_of_sum_abs_le`,
  `Convex.sum_rpow_compl_le_of_sum_abs_le_of_le`, `Convex.sum_sq_compl_le_of_sum_abs_le`.
* `Convex.half_ones_mem_l1LinfPolytope_fin_two`, `Convex.signed_vec_mem_l1LinfPolytope_fin_three`,
  `Convex.sum_rpow_tail_eq_fin_four`, `Convex.not_sum_rpow_tail_le_of_lt_one_fin_three`,
  `Convex.not_sum_sq_tail_le_of_not_antitone_fin_three`,
  `Convex.not_sum_sq_compl_le_of_card_lt_fin_two`,
  `Convex.not_sum_sq_tail_le_of_zero_head_fin_two`.

## References

* Yan Li, Liping Zhang, *RIP-based Performance Guarantee for Low Rank Matrix Recovery via
  $L_{*-F}$ Minimization*, arXiv:2308.03642 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Convex

/-! ### 1. $\ell_1$/$\ell_\infty$ Polytopes and Sparse Support Sets -/

section PolytopeDefs

/-- The $\ell_1$/$\ell_\infty$ polytope `{v : ι → ℝ | (∀ i, |v i| ≤ α) ∧ l1Norm v ≤ s * α}` on a
finite index type `ι`. -/
def l1LinfPolytope (ι : Type*) [Fintype ι] (α : ℝ) (s : ℕ) : Set (ι → ℝ) :=
  {v | (∀ i, |v i| ≤ α) ∧ l1Norm v ≤ (s : ℝ) * α}

/-- Definitional expansion of `Convex.l1LinfPolytope`. -/
theorem l1LinfPolytope_def (ι : Type*) [Fintype ι] (α : ℝ) (s : ℕ) :
    l1LinfPolytope ι α s = {v | (∀ i, |v i| ≤ α) ∧ l1Norm v ≤ (s : ℝ) * α} := rfl

/-- Membership characterization for `Convex.l1LinfPolytope`. -/
@[simp, grind =]
theorem mem_l1LinfPolytope_iff {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ} :
    v ∈ l1LinfPolytope ι α s ↔ (∀ i, |v i| ≤ α) ∧ l1Norm v ≤ (s : ℝ) * α := Iff.rfl

/-- For `0 ≤ α`, the zero vector belongs to `Convex.l1LinfPolytope`. -/
theorem zero_mem_l1LinfPolytope (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (s : ℕ) :
    (0 : ι → ℝ) ∈ l1LinfPolytope ι α s := by
  refine ⟨fun _ ↦ by simpa using hα, ?_⟩
  rw [l1Norm_zero]
  exact mul_nonneg (Nat.cast_nonneg s) hα

/-- Negation invariance of membership in `Convex.l1LinfPolytope`. -/
theorem neg_mem_l1LinfPolytope_iff {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ} :
    -v ∈ l1LinfPolytope ι α s ↔ v ∈ l1LinfPolytope ι α s := by
  simp [mem_l1LinfPolytope_iff, abs_neg, l1Norm_neg]

/-- Monotonicity of `Convex.l1LinfPolytope` in `α` (`0 ≤ α₁ ≤ α₂`) and `s` (`s₁ ≤ s₂`). -/
theorem l1LinfPolytope_mono {ι : Type*} [Fintype ι] {α₁ α₂ : ℝ} {s₁ s₂ : ℕ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hs : s₁ ≤ s₂) :
    l1LinfPolytope ι α₁ s₁ ⊆ l1LinfPolytope ι α₂ s₂ := by
  intro v ⟨hinf, hl1⟩
  refine ⟨fun i ↦ (hinf i).trans hα, hl1.trans ?_⟩
  exact mul_le_mul (by exact_mod_cast hs) hα hα₁ (Nat.cast_nonneg s₂)

/-- The $\ell_1$/$\ell_\infty$ polytope `Convex.l1LinfPolytope ι α s` is convex. -/
theorem convex_l1LinfPolytope (ι : Type*) [Fintype ι] (α : ℝ) (s : ℕ) :
    Convex ℝ (l1LinfPolytope ι α s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · calc
      |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * α + b * α := add_le_add
          (mul_le_mul_of_nonneg_left (hx.1 i) ha) (mul_le_mul_of_nonneg_left (hy.1 i) hb)
      _ = α := by linear_combination α * hab
  · calc
      l1Norm (a • x + b • y) ≤ l1Norm (a • x) + l1Norm (b • y) := l1Norm_add_le _ _
      _ = a * l1Norm x + b * l1Norm y := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ((s : ℝ) * α) + b * ((s : ℝ) * α) := add_le_add
          (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = (s : ℝ) * α := by linear_combination ((s : ℝ) * α) * hab

/-- Bound on `Convex.l1Norm` by `Convex.l0Card` times any coordinatewise $\ell_\infty$ bound. -/
theorem l1Norm_le_l0Card_mul {ι : Type*} [Fintype ι] {α : ℝ} {u : ι → ℝ}
    (hu : ∀ i, |u i| ≤ α) : l1Norm u ≤ (l0Card u : ℝ) * α := by
  classical
  rw [l1Norm_def, l0Card_eq_card_filter]
  have hsum : ∑ i : ι, |u i| = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u i ≠ 0), |u i| := by
    rw [Finset.sum_filter_of_ne]
    intro i _ hne
    simpa [abs_eq_zero] using hne
  rw [hsum]
  calc
    ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u i ≠ 0), |u i|
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ u i ≠ 0), α :=
          Finset.sum_le_sum fun i _ ↦ hu i
    _ = ((Finset.univ.filter fun i : ι ↦ u i ≠ 0).card : ℝ) * α := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- The sparse support-preserving polytope vertex set at `v : ι → ℝ`: vectors `u` with
`support u ⊆ support v`, `l0Card u ≤ s`, `l1Norm u = l1Norm v`, and `∀ i, |u i| ≤ α`. -/
def sparsePolytopeSet {ι : Type*} [Fintype ι] (α : ℝ) (s : ℕ) (v : ι → ℝ) : Set (ι → ℝ) :=
  {u | Function.support u ⊆ Function.support v ∧ l0Card u ≤ s ∧ l1Norm u = l1Norm v ∧
    ∀ i, |u i| ≤ α}

/-- Definitional expansion of `Convex.sparsePolytopeSet`. -/
theorem sparsePolytopeSet_def {ι : Type*} [Fintype ι] (α : ℝ) (s : ℕ) (v : ι → ℝ) :
    sparsePolytopeSet α s v =
      {u | Function.support u ⊆ Function.support v ∧ l0Card u ≤ s ∧ l1Norm u = l1Norm v ∧
        ∀ i, |u i| ≤ α} := rfl

/-- Membership characterization for `Convex.sparsePolytopeSet`. -/
@[simp, grind =]
theorem mem_sparsePolytopeSet_iff {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v u : ι → ℝ} :
    u ∈ sparsePolytopeSet α s v ↔
      Function.support u ⊆ Function.support v ∧ l0Card u ≤ s ∧ l1Norm u = l1Norm v ∧
        ∀ i, |u i| ≤ α := Iff.rfl

/-- Every vector in `Convex.sparsePolytopeSet α s v` belongs to `Convex.l1LinfPolytope ι α s`
when `0 ≤ α`. -/
theorem sparsePolytopeSet_subset_l1LinfPolytope {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ}
    {v : ι → ℝ} (hα : 0 ≤ α) : sparsePolytopeSet α s v ⊆ l1LinfPolytope ι α s := by
  intro u ⟨_, hl0, _, hinf⟩
  refine ⟨hinf, (l1Norm_le_l0Card_mul hinf).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl0) hα

/-- The sign-preserving sparse polytope vertex set at `v : ι → ℝ`: vectors `u` in
`Convex.sparsePolytopeSet α s v` additionally satisfying `∀ i, 0 ≤ u i * v i`. -/
def sparseSignedPolytopeSet {ι : Type*} [Fintype ι] (α : ℝ) (s : ℕ) (v : ι → ℝ) :
    Set (ι → ℝ) :=
  {u | Function.support u ⊆ Function.support v ∧ l0Card u ≤ s ∧ l1Norm u = l1Norm v ∧
    (∀ i, |u i| ≤ α) ∧ ∀ i, 0 ≤ u i * v i}

/-- Definitional expansion of `Convex.sparseSignedPolytopeSet`. -/
theorem sparseSignedPolytopeSet_def {ι : Type*} [Fintype ι] (α : ℝ) (s : ℕ) (v : ι → ℝ) :
    sparseSignedPolytopeSet α s v =
      {u | Function.support u ⊆ Function.support v ∧ l0Card u ≤ s ∧ l1Norm u = l1Norm v ∧
        (∀ i, |u i| ≤ α) ∧ ∀ i, 0 ≤ u i * v i} := rfl

/-- Membership characterization for `Convex.sparseSignedPolytopeSet`. -/
@[simp, grind =]
theorem mem_sparseSignedPolytopeSet_iff {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v u : ι → ℝ} :
    u ∈ sparseSignedPolytopeSet α s v ↔
      Function.support u ⊆ Function.support v ∧ l0Card u ≤ s ∧ l1Norm u = l1Norm v ∧
        (∀ i, |u i| ≤ α) ∧ ∀ i, 0 ≤ u i * v i := Iff.rfl

/-- Inclusion of `Convex.sparseSignedPolytopeSet` into `Convex.sparsePolytopeSet`. -/
theorem sparseSignedPolytopeSet_subset_sparsePolytopeSet {ι : Type*} [Fintype ι]
    (α : ℝ) (s : ℕ) (v : ι → ℝ) :
    sparseSignedPolytopeSet α s v ⊆ sparsePolytopeSet α s v :=
  fun _ hu ↦ ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1⟩

/-- Every vector in `Convex.sparseSignedPolytopeSet α s v` belongs to `Convex.l1LinfPolytope ι α s`
when `0 ≤ α`. -/
theorem sparseSignedPolytopeSet_subset_l1LinfPolytope {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ}
    {v : ι → ℝ} (hα : 0 ≤ α) : sparseSignedPolytopeSet α s v ⊆ l1LinfPolytope ι α s :=
  (sparseSignedPolytopeSet_subset_sparsePolytopeSet α s v).trans
    (sparsePolytopeSet_subset_l1LinfPolytope hα)

end PolytopeDefs

/-! ### 2. Cai--Zhang Sparse Representation of $\ell_1$/$\ell_\infty$ Polytopes -/

section SparsePolytopeRep

private lemma sparseSignedPolytopeSet_trans {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ}
    {v w : ι → ℝ} (hsupp : Function.support w ⊆ Function.support v)
    (hl1 : l1Norm w = l1Norm v) (hsgn : ∀ i, 0 ≤ w i * v i) :
    sparseSignedPolytopeSet α s w ⊆ sparseSignedPolytopeSet α s v := by
  intro u ⟨hu_supp, hu_l0, hu_l1, hu_inf, hu_sgn⟩
  refine ⟨hu_supp.trans hsupp, hu_l0, hu_l1.trans hl1, hu_inf, fun i ↦ ?_⟩
  by_cases hwi : w i = 0
  · have hui : u i = 0 := by
      by_contra hne
      exact (Function.mem_support.mp (hu_supp (Function.mem_support.mpr hne))) hwi
    simp [hui]
  · have hmul : 0 ≤ (u i * v i) * (w i) ^ 2 := by
      have heq : (u i * v i) * (w i) ^ 2 = (u i * w i) * (w i * v i) := by ring
      rw [heq]
      exact mul_nonneg (hu_sgn i) (hsgn i)
    exact nonneg_of_mul_nonneg_left hmul (sq_pos_of_ne_zero hwi)

private lemma combine_convexComb {ι : Type*} {S : Set (ι → ℝ)} {v w₁ w₂ : ι → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hv : v = (1 - θ) • w₁ + θ • w₂)
    (h1 : ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (ι → ℝ)),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, u j ∈ S) ∧ w₁ = ∑ j, lam j • u j)
    (h2 : ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (ι → ℝ)),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, u j ∈ S) ∧ w₂ = ∑ j, lam j • u j) :
    ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (ι → ℝ)),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, u j ∈ S) ∧ v = ∑ j, lam j • u j := by
  rcases h1 with ⟨N₁, hN₁, lam₁, u₁, hlam₁0, hlam₁1, hu₁, hw₁⟩
  rcases h2 with ⟨N₂, hN₂, lam₂, u₂, hlam₂0, hlam₂1, hu₂, hw₂⟩
  refine ⟨N₁ + N₂, Nat.add_pos_left hN₁ N₂,
    Fin.append (fun j ↦ (1 - θ) * lam₁ j) (fun k ↦ θ * lam₂ k),
    Fin.append u₁ u₂, ?_, ?_, ?_, ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_)
    · simpa [Fin.append_left] using mul_nonneg (sub_nonneg.mpr hθ1) (hlam₁0 j)
    · simpa [Fin.append_right] using mul_nonneg hθ0 (hlam₂0 k)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum, hlam₁1, hlam₂1]
    ring
  · refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_)
    · simpa [Fin.append_left] using hu₁ j
    · simpa [Fin.append_right] using hu₂ k
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← smul_smul, ← Finset.smul_sum, ← hw₁, ← hw₂]
    exact hv

private lemma exists_two_strict_coords {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ}
    (hα_pos : 0 < α) (hv : v ∈ l1LinfPolytope ι α s) (hs : s < l0Card v) :
    ∃ p q : ι, p ≠ q ∧ (0 < |v p| ∧ |v p| < α) ∧ (0 < |v q| ∧ |v q| < α) := by
  classical
  let M : Finset ι := Finset.univ.filter fun i ↦ |v i| = α
  let S : Finset ι := Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α
  have hdisj : Disjoint M S := Finset.disjoint_left.mpr fun i hiM hiS ↦ by
    rw [Finset.mem_filter] at hiM hiS
    linarith
  have hunion : (Finset.univ.filter fun i : ι ↦ v i ≠ 0) = M ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, M, S]
    have hle := hv.1 i
    constructor
    · intro hne
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr ⟨abs_pos.mpr hne, hlt⟩
      · exact Or.inl heq
    · rintro (heq | ⟨hpos, _⟩)
      · exact abs_pos.mp (heq ▸ hα_pos)
      · exact abs_pos.mp hpos
  have hl0_eq : l0Card v = M.card + S.card := by
    rw [l0Card_eq_card_filter, hunion, Finset.card_union_of_disjoint hdisj]
  have hl1_split : l1Norm v = (M.card : ℝ) * α + ∑ i ∈ S, |v i| := by
    rw [l1Norm_def]
    have hsupp : ∑ i : ι, |v i| = ∑ i ∈ M ∪ S, |v i| := by
      rw [← hunion, Finset.sum_filter_of_ne]
      intro i _ hne
      simpa [abs_eq_zero] using hne
    rw [hsupp, Finset.sum_union hdisj]
    have hMsum : ∑ i ∈ M, |v i| = ∑ _i ∈ M, α :=
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [hMsum]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hl0M : l0Card v = M.card := by simp [hl0_eq, hS_empty]
    have hl1M : l1Norm v = (M.card : ℝ) * α := by simp [hl1_split, hS_empty]
    have hle_s : (M.card : ℝ) * α ≤ (s : ℝ) * α := hl1M ▸ hv.2
    have hM_le_s : M.card ≤ s := by
      exact_mod_cast (mul_le_mul_iff_of_pos_right hα_pos).mp hle_s
    omega
  have hS_pos : 0 < ∑ i ∈ S, |v i| :=
    Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hS_ne
  have hM_lt_s : M.card < s := by
    have hlt_mul : (M.card : ℝ) * α < (s : ℝ) * α := by linarith [hv.2]
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hα_pos).mp hlt_mul
  have hS_gt_one : 1 < S.card := by omega
  rcases Finset.one_lt_card.mp hS_gt_one with ⟨p, hpS, q, hqS, hpq⟩
  exact ⟨p, q, hpq, (Finset.mem_filter.mp hpS).2, (Finset.mem_filter.mp hqS).2⟩

private noncomputable def signUnit (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma signUnit_abs (x : ℝ) : |signUnit x| = 1 := by dsimp [signUnit]; split_ifs <;> norm_num

private lemma signUnit_sq (x : ℝ) : signUnit x ^ 2 = 1 := by
  dsimp [signUnit]; split_ifs <;> norm_num

private lemma signUnit_mul_abs (x : ℝ) : signUnit x * |x| = x := by
  dsimp [signUnit]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

private noncomputable def twoCoordPerturb {ι : Type*} [DecidableEq ι] (v : ι → ℝ) (p q : ι)
    (t : ℝ) (i : ι) : ℝ :=
  if i = p then signUnit (v p) * (|v p| + t)
  else if i = q then signUnit (v q) * (|v q| - t) else v i

private lemma twoCoordPerturb_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {s : ℕ} {v : ι → ℝ} (hv : v ∈ l1LinfPolytope ι α s) {p q : ι} (hpq : p ≠ q)
    (hp0 : 0 < |v p|) (hpα : |v p| < α) (hq0 : 0 < |v q|) (hqα : |v q| < α)
    {t : ℝ} (ht_lo : max (-|v p|) (|v q| - α) ≤ t) (ht_hi : t ≤ min (α - |v p|) |v q|) :
    let w := twoCoordPerturb v p q t
    w ∈ l1LinfPolytope ι α s ∧ Function.support w ⊆ Function.support v ∧ l1Norm w = l1Norm v ∧
    (∀ i, 0 ≤ w i * v i) ∧
    (Finset.univ.filter fun i ↦ 0 < |w i| ∧ |w i| < α) ⊆
      (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α) := by
  intro w
  have hp_lo : 0 ≤ |v p| + t := by linarith [(le_max_left (-|v p|) (|v q| - α)).trans ht_lo]
  have hp_hi : |v p| + t ≤ α := by linarith [ht_hi.trans (min_le_left (α - |v p|) |v q|)]
  have hq_lo : 0 ≤ |v q| - t := by linarith [ht_hi.trans (min_le_right (α - |v p|) |v q|)]
  have hq_hi : |v q| - t ≤ α := by linarith [(le_max_right (-|v p|) (|v q| - α)).trans ht_lo]
  have hw_abs_p : |w p| = |v p| + t := by
    simp [w, twoCoordPerturb, abs_mul, signUnit_abs, abs_of_nonneg hp_lo]
  have hw_abs_q : |w q| = |v q| - t := by
    simp [w, twoCoordPerturb, hpq.symm, abs_mul, signUnit_abs, abs_of_nonneg hq_lo]
  have hinf : ∀ i, |w i| ≤ α := fun i ↦ by
    by_cases hip : i = p
    · subst hip; simpa [hw_abs_p] using hp_hi
    · by_cases hiq : i = q
      · subst hiq; simpa [hw_abs_q] using hq_hi
      · simp only [w, twoCoordPerturb, hip, hiq, ↓reduceIte]; exact hv.1 i
  have hl1 : l1Norm w = l1Norm v := by
    have hsub : l1Norm w - l1Norm v = 0 := by
      rw [l1Norm_def, l1Norm_def, ← Finset.sum_sub_distrib]
      have hterm : ∑ i : ι, (|w i| - |v i|) =
          (∑ i : ι, if i = p then t else 0) + ∑ i : ι, if i = q then -t else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hip : i = p
        · subst hip; simp [hw_abs_p, hpq]
        · by_cases hiq : i = q
          · subst hiq; simp [hpq.symm, hw_abs_q]
          · simp [w, twoCoordPerturb, hip, hiq]
      rw [hterm]; simp [Finset.sum_ite_eq']
    linarith
  refine ⟨⟨hinf, hl1.le.trans hv.2⟩, ?_, hl1, ?_, ?_⟩
  · intro i hi
    by_cases hip : i = p
    · subst hip; exact abs_pos.mp hp0
    · by_cases hiq : i = q
      · subst hiq; exact abs_pos.mp hq0
      · simpa [w, twoCoordPerturb, hip, hiq] using hi
  · intro i
    by_cases hip : i = p
    · rw [hip]; simp only [w, twoCoordPerturb, ↓reduceIte]
      conv_rhs => rhs; rw [← signUnit_mul_abs (v p)]
      have heq : signUnit (v p) * (|v p| + t) * (signUnit (v p) * |v p|) =
          signUnit (v p) ^ 2 * ((|v p| + t) * |v p|) := by ring
      rw [heq, signUnit_sq, one_mul]; exact mul_nonneg hp_lo (abs_nonneg _)
    · by_cases hiq : i = q
      · rw [hiq]; simp only [w, twoCoordPerturb, hpq.symm, ↓reduceIte]
        conv_rhs => rhs; rw [← signUnit_mul_abs (v q)]
        have heq : signUnit (v q) * (|v q| - t) * (signUnit (v q) * |v q|) =
            signUnit (v q) ^ 2 * ((|v q| - t) * |v q|) := by ring
        rw [heq, signUnit_sq, one_mul]; exact mul_nonneg hq_lo (abs_nonneg _)
      · simp only [w, twoCoordPerturb, hip, hiq, ↓reduceIte]; exact mul_self_nonneg (v i)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    by_cases hip : i = p
    · subst hip; exact ⟨Finset.mem_univ _, hp0, hpα⟩
    · by_cases hiq : i = q
      · subst hiq; exact ⟨Finset.mem_univ _, hq0, hqα⟩
      · simpa [w, twoCoordPerturb, hip, hiq] using hi.2

private lemma strict_card_lt_of_drop {ι : Type*} [Fintype ι] {α : ℝ} {v w : ι → ℝ} {i₀ : ι}
    (hsub : (Finset.univ.filter fun i ↦ 0 < |w i| ∧ |w i| < α) ⊆
      (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α))
    (hv0 : 0 < |v i₀|) (hvα : |v i₀| < α) (hdrop : |w i₀| = 0 ∨ |w i₀| = α) :
    (Finset.univ.filter fun i ↦ 0 < |w i| ∧ |w i| < α).card <
      (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
  have hmem : i₀ ∈ Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvα⟩
  rw [← heq, Finset.mem_filter] at hmem
  rcases hdrop with h0 | hα <;> linarith [hmem.2.1, hmem.2.2]

private lemma two_coord_split_step {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ}
    (hα_pos : 0 < α) (hv : v ∈ l1LinfPolytope ι α s) (hs : s < l0Card v) :
    ∃ (w₁ w₂ : ι → ℝ) (θ : ℝ),
      0 ≤ θ ∧ θ ≤ 1 ∧ v = (1 - θ) • w₁ + θ • w₂ ∧
      w₁ ∈ l1LinfPolytope ι α s ∧ w₂ ∈ l1LinfPolytope ι α s ∧
      Function.support w₁ ⊆ Function.support v ∧ Function.support w₂ ⊆ Function.support v ∧
      l1Norm w₁ = l1Norm v ∧ l1Norm w₂ = l1Norm v ∧
      (∀ i, 0 ≤ w₁ i * v i) ∧ (∀ i, 0 ≤ w₂ i * v i) ∧
      (by classical exact (Finset.univ.filter fun i ↦ 0 < |w₁ i| ∧ |w₁ i| < α).card <
        (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α).card) ∧
      (by classical exact (Finset.univ.filter fun i ↦ 0 < |w₂ i| ∧ |w₂ i| < α).card <
        (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α).card) := by
  classical
  rcases exists_two_strict_coords hα_pos hv hs with ⟨p, q, hpq, ⟨hp0, hpα⟩, ⟨hq0, hqα⟩⟩
  let tmin : ℝ := max (-|v p|) (|v q| - α)
  let tmax : ℝ := min (α - |v p|) |v q|
  have htmin_neg : tmin < 0 := max_lt (neg_lt_zero.mpr hp0) (sub_neg.mpr hqα)
  have htmax_pos : 0 < tmax := lt_min (sub_pos.mpr hpα) hq0
  have hdiff_pos : 0 < tmax - tmin := sub_pos.mpr (htmin_neg.trans htmax_pos)
  have hw1 := twoCoordPerturb_props hv hpq hp0 hpα hq0 hqα le_rfl (htmin_neg.le.trans htmax_pos.le)
  have hw2 := twoCoordPerturb_props hv hpq hp0 hpα hq0 hqα (htmin_neg.le.trans htmax_pos.le) le_rfl
  let θ : ℝ := (-tmin) / (tmax - tmin)
  have hθ0 : 0 ≤ θ := div_nonneg (neg_nonneg.mpr htmin_neg.le) hdiff_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
  have hcombo_t : (1 - θ) * tmin + θ * tmax = 0 := by
    dsimp [θ]; field_simp [hdiff_pos.ne']; ring
  have hv_eq : v = (1 - θ) • twoCoordPerturb v p q tmin + θ • twoCoordPerturb v p q tmax := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoCoordPerturb]
    by_cases hip : i = p
    · rw [hip]; simp only [↓reduceIte]
      calc v p = (1 - θ + θ) * (signUnit (v p) * |v p|) +
              signUnit (v p) * ((1 - θ) * tmin + θ * tmax) := by
            rw [signUnit_mul_abs, hcombo_t]; ring
        _ = _ := by ring
    · by_cases hiq : i = q
      · rw [hiq]; simp only [hpq.symm, ↓reduceIte]
        calc v q = (1 - θ + θ) * (signUnit (v q) * |v q|) -
                signUnit (v q) * ((1 - θ) * tmin + θ * tmax) := by
              rw [signUnit_mul_abs, hcombo_t]; ring
          _ = _ := by ring
      · simp only [hip, hiq, ↓reduceIte]; ring
  have hcard1 : (Finset.univ.filter fun i ↦ 0 < |twoCoordPerturb v p q tmin i| ∧
      |twoCoordPerturb v p q tmin i| < α).card <
      (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α).card := by
    rcases le_total (-|v p|) (|v q| - α) with hle | hle
    · refine strict_card_lt_of_drop hw1.2.2.2.2 hq0 hqα (Or.inr ?_)
      simp [twoCoordPerturb, hpq.symm, abs_mul, signUnit_abs, tmin, max_eq_right hle,
        abs_of_nonneg hα_pos.le]
    · refine strict_card_lt_of_drop hw1.2.2.2.2 hp0 hpα (Or.inl ?_)
      simp [twoCoordPerturb, tmin, max_eq_left hle]
  have hcard2 : (Finset.univ.filter fun i ↦ 0 < |twoCoordPerturb v p q tmax i| ∧
      |twoCoordPerturb v p q tmax i| < α).card <
      (Finset.univ.filter fun i ↦ 0 < |v i| ∧ |v i| < α).card := by
    rcases le_total (α - |v p|) |v q| with hle | hle
    · refine strict_card_lt_of_drop hw2.2.2.2.2 hp0 hpα (Or.inr ?_)
      simp [twoCoordPerturb, abs_mul, signUnit_abs, tmax, min_eq_left hle, abs_of_nonneg hα_pos.le]
    · refine strict_card_lt_of_drop hw2.2.2.2.2 hq0 hqα (Or.inl ?_)
      simp [twoCoordPerturb, hpq.symm, tmax, min_eq_right hle]
  exact ⟨twoCoordPerturb v p q tmin, twoCoordPerturb v p q tmax, θ, hθ0, hθ1, hv_eq,
    hw1.1, hw2.1, hw1.2.1, hw2.2.1, hw1.2.2.1, hw2.2.2.1, hw1.2.2.2.1, hw2.2.2.2.1,
    hcard1, hcard2⟩

private lemma exists_convexComb_signed_of_card_le {ι : Type*} [Fintype ι] (k : ℕ) :
    ∀ (α : ℝ) (s : ℕ) (v : ι → ℝ),
      0 ≤ α → v ∈ l1LinfPolytope ι α s →
      (by classical exact (Finset.univ.filter fun i : ι ↦ 0 < |v i| ∧ |v i| < α).card) ≤ k →
      ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (ι → ℝ)),
        (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
        (∀ j, u j ∈ sparseSignedPolytopeSet α s v) ∧ v = ∑ j, lam j • u j := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α s v hα hv hk
    by_cases hl0 : l0Card v ≤ s
    · refine ⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ v, fun _ ↦ zero_le_one, by simp, ?_, ?_⟩
      · intro _; exact ⟨Set.Subset.rfl, hl0, rfl, hv.1, fun i ↦ mul_self_nonneg (v i)⟩
      · simp
    · have hs : s < l0Card v := lt_of_not_ge hl0
      have hα_pos : 0 < α := by
        rcases eq_or_lt_of_le hα with rfl | hpos
        · have hv0 : v = 0 := funext fun i ↦ abs_nonpos_iff.mp (hv.1 i)
          rw [hv0, l0Card_zero] at hs
          exact absurd hs (Nat.not_lt_zero s)
        · exact hpos
      rcases two_coord_split_step hα_pos hv hs with
        ⟨w₁, w₂, θ, hθ0, hθ1, hv_eq, hw1_mem, hw2_mem, hw1_supp, hw2_supp,
          hw1_l1, hw2_l1, hw1_sgn, hw2_sgn, hcard1, hcard2⟩
      have hrec1 := ih _ (lt_of_lt_of_le hcard1 hk) α s w₁ hα hw1_mem le_rfl
      have hrec2 := ih _ (lt_of_lt_of_le hcard2 hk) α s w₂ hα hw2_mem le_rfl
      have hsub1 : sparseSignedPolytopeSet α s w₁ ⊆ sparseSignedPolytopeSet α s v :=
        sparseSignedPolytopeSet_trans hw1_supp hw1_l1 hw1_sgn
      have hsub2 : sparseSignedPolytopeSet α s w₂ ⊆ sparseSignedPolytopeSet α s v :=
        sparseSignedPolytopeSet_trans hw2_supp hw2_l1 hw2_sgn
      refine combine_convexComb hθ0 hθ1 hv_eq ?_ ?_
      · rcases hrec1 with ⟨N₁, hN₁, lam₁, u₁, hlam₁0, hlam₁1, hu₁, hw₁⟩
        exact ⟨N₁, hN₁, lam₁, u₁, hlam₁0, hlam₁1, fun j ↦ hsub1 (hu₁ j), hw₁⟩
      · rcases hrec2 with ⟨N₂, hN₂, lam₂, u₂, hlam₂0, hlam₂1, hu₂, hw₂⟩
        exact ⟨N₂, hN₂, lam₂, u₂, hlam₂0, hlam₂1, fun j ↦ hsub2 (hu₂ j), hw₂⟩

/-- **Cai--Zhang sparse polytope representation (sign-preserving explicit combination)**: every
vector `v` in `Convex.l1LinfPolytope ι α s` (`0 ≤ α`) is a finite nonempty convex combination of
vectors in `Convex.sparseSignedPolytopeSet α s v`. -/
theorem exists_convexComb_mem_sparseSignedPolytopeSet_of_mem_l1LinfPolytope
    {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ}
    (hα : 0 ≤ α) (hv : v ∈ l1LinfPolytope ι α s) :
    ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (ι → ℝ)),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
      (∀ j, u j ∈ sparseSignedPolytopeSet α s v) ∧ v = ∑ j, lam j • u j := by
  classical
  exact exists_convexComb_signed_of_card_le _ α s v hα hv le_rfl

/-- **Cai--Zhang sparse polytope representation (explicit combination)**: every vector `v` in
`Convex.l1LinfPolytope ι α s` (`0 ≤ α`) is a finite nonempty convex combination of vectors in
`Convex.sparsePolytopeSet α s v`. -/
theorem exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope
    {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ}
    (hα : 0 ≤ α) (hv : v ∈ l1LinfPolytope ι α s) :
    ∃ N : ℕ, 0 < N ∧ ∃ (lam : Fin N → ℝ) (u : Fin N → (ι → ℝ)),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
      (∀ j, u j ∈ sparsePolytopeSet α s v) ∧ v = ∑ j, lam j • u j := by
  rcases exists_convexComb_mem_sparseSignedPolytopeSet_of_mem_l1LinfPolytope hα hv with
    ⟨N, hN, lam, u, hlam0, hlam1, hu, hv_eq⟩
  exact ⟨N, hN, lam, u, hlam0, hlam1,
    fun j ↦ sparseSignedPolytopeSet_subset_sparsePolytopeSet α s v (hu j), hv_eq⟩

private lemma sum_smul_mem_convexHull {ι : Type*} {N : ℕ}
    {S : Set (ι → ℝ)} {lam : Fin N → ℝ} {u : Fin N → (ι → ℝ)}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1) (hu : ∀ j, u j ∈ S) :
    (∑ j, lam j • u j) ∈ convexHull ℝ S := by
  have hcm := (Finset.univ : Finset (Fin N)).centerMass_mem_convexHull
    (fun j _ ↦ hlam0 j) (by rw [hlam1]; exact zero_lt_one) (fun j _ ↦ hu j)
  simpa only [Finset.centerMass, hlam1, inv_one, one_smul] using hcm

/-- **Cai--Zhang sparse polytope representation (sign-preserving convex hull)**: for `0 ≤ α` and
`s : ℕ`, `v ∈ Convex.l1LinfPolytope ι α s` if and only if
`v ∈ convexHull ℝ (Convex.sparseSignedPolytopeSet α s v)`. -/
theorem mem_l1LinfPolytope_iff_mem_convexHull_signed
    {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ} (hα : 0 ≤ α) :
    v ∈ l1LinfPolytope ι α s ↔ v ∈ convexHull ℝ (sparseSignedPolytopeSet α s v) := by
  refine ⟨fun hv ↦ ?_, fun hconv ↦ ?_⟩
  · rcases exists_convexComb_mem_sparseSignedPolytopeSet_of_mem_l1LinfPolytope hα hv with
      ⟨N, _, lam, u, hlam0, hlam1, hu, hv_eq⟩
    have hmem := sum_smul_mem_convexHull hlam0 hlam1 hu
    rwa [← hv_eq] at hmem
  · exact convexHull_min (sparseSignedPolytopeSet_subset_l1LinfPolytope hα)
      (convex_l1LinfPolytope ι α s) hconv

/-- **Cai--Zhang sparse polytope representation**: for `0 ≤ α` and `s : ℕ`,
`v ∈ Convex.l1LinfPolytope ι α s` if and only if
`v ∈ convexHull ℝ (Convex.sparsePolytopeSet α s v)`. -/
theorem mem_l1LinfPolytope_iff_mem_convexHull
    {ι : Type*} [Fintype ι] {α : ℝ} {s : ℕ} {v : ι → ℝ} (hα : 0 ≤ α) :
    v ∈ l1LinfPolytope ι α s ↔ v ∈ convexHull ℝ (sparsePolytopeSet α s v) := by
  refine ⟨fun hv ↦ ?_, fun hconv ↦ ?_⟩
  · rcases exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope hα hv with
      ⟨N, _, lam, u, hlam0, hlam1, hu, hv_eq⟩
    have hmem := sum_smul_mem_convexHull hlam0 hlam1 hu
    rwa [← hv_eq] at hmem
  · exact convexHull_min (sparsePolytopeSet_subset_l1LinfPolytope hα)
      (convex_l1LinfPolytope ι α s) hconv

end SparsePolytopeRep

/-! ### 3. Cai--Zhang Power-Sum Tail Majorization -/

section PowerSumTail

/-- **Polytope $\ell_p$ power-sum bound**: for `0 ≤ α`, `1 ≤ p`, and
`v ∈ Convex.l1LinfPolytope ι α s`, one has `∑ i, |v i| ^ p ≤ s * α ^ p`. -/
theorem sum_abs_rpow_le_of_mem_l1LinfPolytope {ι : Type*} [Fintype ι]
    {α p : ℝ} {s : ℕ} {v : ι → ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    (hv : v ∈ l1LinfPolytope ι α s) :
    ∑ i : ι, |v i| ^ p ≤ (s : ℝ) * α ^ p := by
  classical
  rcases exists_convexComb_mem_sparsePolytopeSet_of_mem_l1LinfPolytope hα hv with
    ⟨N, _, lam, u, hlam0, hlam1, hu, hv_eq⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcoord : ∀ i : ι, |v i| ^ p ≤ ∑ j : Fin N, lam j * |u j i| ^ p := by
    intro i
    have hvi : |v i| ≤ ∑ j : Fin N, lam j * |u j i| := by
      have hv_eval : v i = ∑ j : Fin N, lam j * u j i := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv_eq i
      rw [hv_eval]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hlam0 j)]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hvi hp_pos.le
    exact hpow.trans (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ lam
      (fun j ↦ |u j i|) (fun j _ ↦ hlam0 j) hlam1 (fun _ _ ↦ abs_nonneg _) hp)
  have hu_bound : ∀ j : Fin N, ∑ i : ι, |u j i| ^ p ≤ (s : ℝ) * α ^ p := by
    intro j
    rcases hu j with ⟨_, hl0, _, hinf⟩
    have hsum : ∑ i : ι, |u j i| ^ p =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u j i ≠ 0), |u j i| ^ p := by
      rw [Finset.sum_filter_of_ne]
      intro i _ hne
      simpa [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), hp_pos.ne'] using hne
    rw [hsum]
    calc
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u j i ≠ 0), |u j i| ^ p
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ u j i ≠ 0), α ^ p :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hinf i) hp_pos.le
      _ = ((Finset.univ.filter fun i : ι ↦ u j i ≠ 0).card : ℝ) * α ^ p := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (l0Card (u j) : ℝ) * α ^ p := by rw [l0Card_eq_card_filter]
      _ ≤ (s : ℝ) * α ^ p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hl0) (Real.rpow_nonneg hα p)
  calc
    ∑ i : ι, |v i| ^ p ≤ ∑ i : ι, ∑ j : Fin N, lam j * |u j i| ^ p :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ∑ j : Fin N, lam j * ∑ i : ι, |u j i| ^ p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ ≤ ∑ j : Fin N, lam j * ((s : ℝ) * α ^ p) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu_bound j) (hlam0 j)
    _ = (s : ℝ) * α ^ p := by rw [← Finset.sum_mul, hlam1, one_mul]

/-- **Cai--Zhang power-sum tail majorization**: for `1 ≤ r ≤ m`, antitone nonnegative
`a : Fin m → ℝ`, `0 ≤ η`, and `1 ≤ p`, if `∑ j with r ≤ j.1, a j ≤ ∑ i with i.1 < r, a i + η`,
then
`∑ j with r ≤ j.1, a j ^ p ≤ (r : ℝ) * (((∑ i with i.1 < r, a i ^ p) / r) ^ (1 / p) + η / r) ^ p`.
-/
theorem sum_rpow_tail_le_of_sum_add_le {m r : ℕ} {a : Fin m → ℝ} {η p : ℝ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hη : 0 ≤ η) (hp : 1 ≤ p)
    (hsum : ∑ j : Fin m with r ≤ j.val, a j ≤ ∑ i : Fin m with i.val < r, a i + η) :
    ∑ j : Fin m with r ≤ j.val, a j ^ p ≤
      (r : ℝ) * (((∑ i : Fin m with i.val < r, a i ^ p) / r) ^ (1 / p) + η / r) ^ p := by
  let S_head : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < r
  let S_tail : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ r ≤ j.val
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hS_head_card : S_head.card = r := by
    rw [show S_head = Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r from rfl,
      Fin.card_filter_val_lt, min_eq_right hrm]
  let α : ℝ := ((∑ i ∈ S_head, a i) + η) / r
  have hα : 0 ≤ α := div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ ha0 i) hη) hr_pos.le
  let Tail := {j : Fin m // r ≤ j.val}
  let v : Tail → ℝ := fun j ↦ a j.val
  have hv_sum_eq : ∀ f : ℝ → ℝ, ∑ j : Tail, f |v j| = ∑ j ∈ S_tail, f (a j) := fun f ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (ha0 j.val)]]
    exact (Finset.sum_subtype S_tail (p := fun j : Fin m ↦ r ≤ j.val)
      (fun j ↦ by simp [S_tail]) (fun j ↦ f (a j))).symm
  have hv_mem : v ∈ l1LinfPolytope Tail α r := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [abs_of_nonneg (ha0 j.val), le_div_iff₀ hr_pos]
      calc a j.val * (r : ℝ) = ∑ _i ∈ S_head, a j.val := by
            simp [Finset.sum_const, nsmul_eq_mul, hS_head_card, mul_comm]
        _ ≤ ∑ i ∈ S_head, a i := Finset.sum_le_sum fun i hi ↦
            ha (Fin.mk_le_mk.mpr ((Finset.mem_filter.mp hi).2.le.trans j.property))
        _ ≤ ∑ i ∈ S_head, a i + η := le_add_of_nonneg_right hη
    · rw [l1Norm_def]; have h1 := hv_sum_eq id; dsimp only [id] at h1; rw [h1]
      calc ∑ j ∈ S_tail, a j ≤ ∑ i ∈ S_head, a i + η := hsum
        _ = (r : ℝ) * α := by dsimp [α]; field_simp [hr_pos.ne']
  have htail_rpow : ∑ j ∈ S_tail, a j ^ p ≤ (r : ℝ) * α ^ p := by
    rw [← hv_sum_eq (· ^ p)]; exact sum_abs_rpow_le_of_mem_l1LinfPolytope hα hp hv_mem
  have hmean : (∑ i ∈ S_head, a i) / r ≤ ((∑ i ∈ S_head, a i ^ p) / r) ^ (1 / p) := by
    have hineq := Real.arith_mean_le_rpow_mean S_head (fun _ ↦ (r : ℝ)⁻¹) a
      (fun _ _ ↦ inv_nonneg.mpr hr_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, hS_head_card, hr_pos.ne'])
      (fun i _ ↦ ha0 i) hp
    rwa [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div] at hineq
  have hα_le : α ≤ ((∑ i ∈ S_head, a i ^ p) / r) ^ (1 / p) + η / r := by
    dsimp [α]; rw [add_div]; linarith [hmean]
  exact htail_rpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hα hα_le (zero_le_one.trans hp)) hr_pos.le)

private lemma cancel_zero_eta_rpow {k : ℕ} {S p : ℝ} (hk : 0 < k) (hS : 0 ≤ S) (hp : 1 ≤ p) :
    (k : ℝ) * ((S / k) ^ (1 / p) + 0 / k) ^ p = S := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [zero_div, add_zero, ← Real.rpow_mul (div_nonneg hS hk_pos.le),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hk_pos.ne']

/-- **Cai--Zhang power-sum tail majorization ($\eta = 0$ case)**: for `1 ≤ r ≤ m`, antitone
nonnegative `a : Fin m → ℝ`, and `1 ≤ p`, if `∑ j with r ≤ j.1, a j ≤ ∑ i with i.1 < r, a i`,
then `∑ j with r ≤ j.1, a j ^ p ≤ ∑ i with i.1 < r, a i ^ p`. -/
theorem sum_rpow_tail_le_of_sum_le {m r : ℕ} {a : Fin m → ℝ} {p : ℝ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (hp : 1 ≤ p)
    (hsum : ∑ j : Fin m with r ≤ j.val, a j ≤ ∑ i : Fin m with i.val < r, a i) :
    ∑ j : Fin m with r ≤ j.val, a j ^ p ≤ ∑ i : Fin m with i.val < r, a i ^ p := by
  have hmain := sum_rpow_tail_le_of_sum_add_le hr hrm ha ha0 le_rfl hp (by simpa using hsum)
  exact hmain.trans_eq (cancel_zero_eta_rpow hr
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha0 i) p) hp)

/-- **Finite-index subset power-sum tail majorization**: on an arbitrary finite index type `ι`, if
`0 < k`, `T.card = min k (Fintype.card ι)`, `|h j| ≤ |h i|` for all `i ∈ T` and `j ∉ T`,
`0 ≤ η`, `1 ≤ p`, and `∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i| + η`, then
`∑ j ∉ T, |h j| ^ p ≤ k * (((∑ i ∈ T, |h i| ^ p) / k) ^ (1 / p) + η / k) ^ p`. -/
theorem sum_rpow_compl_le_of_sum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} {h : ι → ℝ} {k : ℕ} {η p : ℝ}
    (hk : 0 < k) (hT : T.card = min k (Fintype.card ι))
    (hord : ∀ i ∈ T, ∀ j ∉ T, |h j| ≤ |h i|) (hη : 0 ≤ η) (hp : 1 ≤ p)
    (hsum : ∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i| + η) :
    ∑ j ∉ T, |h j| ^ p ≤
      (k : ℝ) * (((∑ i ∈ T, |h i| ^ p) / k) ^ (1 / p) + η / k) ^ p := by
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
  by_cases hcard : Fintype.card ι < k
  · have hT_eq : T = Finset.univ := Finset.eq_univ_of_card T (by simpa [hcard.le] using hT)
    have hcompl_empty : Tᶜ = ∅ := by simp [hT_eq]
    rw [hcompl_empty, Finset.sum_empty]
    positivity
  · have hk_le : k ≤ Fintype.card ι := Nat.le_of_not_lt hcard
    let m : ℕ := Fintype.card ι
    have hT_card : T.card = k := by simpa [hk_le] using hT
    have hTc_card : Tᶜ.card = m - k := by rw [Finset.card_compl, hT_card]
    let eT₀ : T ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hT_card])
    let eT : Fin k ≃ T := (Tuple.sortDesc fun i : Fin k ↦ |h (eT₀.symm i)|).trans eT₀.symm
    have hT_anti : Antitone fun i : Fin k ↦ |h (eT i)| :=
      Tuple.antitone_sortDesc fun i : Fin k ↦ |h (eT₀.symm i)|
    let eTc₀ : (Tᶜ : Finset ι) ≃ Fin (m - k) :=
      Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hTc_card)
    let eTc : Fin (m - k) ≃ (Tᶜ : Finset ι) :=
      (Tuple.sortDesc fun j : Fin (m - k) ↦ |h (eTc₀.symm j)|).trans eTc₀.symm
    have hTc_anti : Antitone fun j : Fin (m - k) ↦ |h (eTc j)| :=
      Tuple.antitone_sortDesc fun j : Fin (m - k) ↦ |h (eTc₀.symm j)|
    let e : Fin m ≃ ι :=
      { toFun := fun idx ↦ if hlt : idx.val < k then (eT ⟨idx.val, hlt⟩).val
          else (eTc ⟨idx.val - k, by omega⟩).val
        invFun := fun x ↦ if hx : x ∈ T then ⟨(eT.symm ⟨x, hx⟩ : ℕ), by omega⟩
          else ⟨k + (eTc.symm ⟨x, Finset.mem_compl.mpr hx⟩ : ℕ), by omega⟩
        left_inv := fun idx ↦ by
          by_cases hlt : idx.val < k
          · have hmem : (eT ⟨idx.val, hlt⟩).val ∈ T := (eT ⟨idx.val, hlt⟩).property
            ext; simp [hlt, hmem]
          · have hmem : (eTc ⟨idx.val - k, by omega⟩).val ∉ T :=
              Finset.mem_compl.mp (eTc ⟨idx.val - k, by omega⟩).property
            ext; simp [hlt, hmem]; omega
        right_inv := fun x ↦ by
          by_cases hx : x ∈ T
          · have hlt : ((eT.symm ⟨x, hx⟩ : Fin k) : ℕ) < k := (eT.symm ⟨x, hx⟩).isLt
            simp [hx, hlt]
          · have hnot : ¬ k + ((eTc.symm ⟨x, Finset.mem_compl.mpr hx⟩ : Fin (m - k)) : ℕ) < k := by
              omega
            simp [hx, hnot] }
    let a : Fin m → ℝ := fun idx ↦ |h (e idx)|
    have ha_anti : Antitone a := by
      intro i j hij
      dsimp [a, e]
      by_cases hi : i.val < k
      · by_cases hj : j.val < k
        · simp only [hi, hj, ↓reduceDIte]
          exact hT_anti (Fin.mk_le_mk.mpr hij)
        · simp only [hi, hj, ↓reduceDIte]
          exact hord _ (eT ⟨i.val, hi⟩).property _ (Finset.mem_compl.mp (eTc ⟨j.val -
              k, by omega⟩).property)
      · have hj : ¬ j.val < k := by omega
        simp only [hi, hj, ↓reduceDIte]
        exact hTc_anti (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij k))
    have ha0 : ∀ i, 0 ≤ a i := fun i ↦ abs_nonneg _
    have hsum_head : ∀ f : ℝ → ℝ, ∑ i : Fin m with i.val < k, f (a i) = ∑ i ∈ T, f |h i| :=
      fun f ↦ Finset.sum_bij (fun i _ ↦ e i)
        (fun i hi ↦ by have hlt : i.val < k := (Finset.mem_filter.mp hi).2; simp [e, hlt])
        (fun _ _ _ _ heq ↦ e.injective heq)
        (fun x hx ↦ ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e, hx]⟩,
          e.apply_symm_apply x⟩) (fun _ _ ↦ rfl)
    have hsum_tail : ∀ f : ℝ → ℝ, ∑ j : Fin m with k ≤ j.val, f (a j) = ∑ j ∉ T, f |h j| :=
      fun f ↦ Finset.sum_bij (fun j _ ↦ e j)
        (fun j hj ↦ by
          have hnot : ¬ j.val < k := not_lt.mpr (Finset.mem_filter.mp hj).2; simp [e, hnot])
        (fun _ _ _ _ heq ↦ e.injective heq)
        (fun x hx ↦ ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [e, Finset.mem_compl.mp hx]⟩, e.apply_symm_apply x⟩) (fun _ _ ↦ rfl)
    have hsum_a : ∑ j : Fin m with k ≤ j.val, a j ≤ ∑ i : Fin m with i.val < k, a i + η := by
      have h1 := hsum_head id; have h2 := hsum_tail id
      dsimp only [id] at h1 h2; rw [h2, h1]; exact hsum
    have hres := sum_rpow_tail_le_of_sum_add_le hk hk_le ha_anti ha0 hη hp hsum_a
    rwa [hsum_tail (· ^ p), hsum_head (· ^ p)] at hres

/-- **Finite-index subset power-sum tail majorization ($\eta = 0$ case)**: on an arbitrary finite
index type `ι`, if `|h j| ≤ |h i|` for all `i ∈ T` and `j ∉ T`, `1 ≤ p`, and
`∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i|`, then `∑ j ∉ T, |h j| ^ p ≤ ∑ i ∈ T, |h i| ^ p`. -/
theorem sum_rpow_compl_le_of_sum_abs_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} {h : ι → ℝ} {p : ℝ}
    (hord : ∀ i ∈ T, ∀ j ∉ T, |h j| ≤ |h i|) (hp : 1 ≤ p)
    (hsum : ∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i|) :
    ∑ j ∉ T, |h j| ^ p ≤ ∑ i ∈ T, |h i| ^ p := by
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp only [Finset.sum_empty] at hsum ⊢
    have hle0 : ∑ j ∈ (∅ : Finset ι)ᶜ, |h j| = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hzero : ∀ j ∈ (∅ : Finset ι)ᶜ, |h j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hle0
    have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    exact (Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, Real.zero_rpow hp_ne]).le
  · have hmain := sum_rpow_compl_le_of_sum_abs_le hT_ne.card_pos
      (by rw [min_eq_left (Finset.card_le_univ T)]) hord le_rfl hp (by simpa using hsum)
    exact hmain.trans_eq (cancel_zero_eta_rpow hT_ne.card_pos
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hp)

/-- **Quadratic ($p = 2$) subset-complement tail bound**: on an arbitrary finite index type `ι`,
if `0 < k`, `T.card = min k (Fintype.card ι)`, `|h j| ≤ |h i|` for all `i ∈ T` and `j ∉ T`,
`0 ≤ η`, and `∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i| + η`, then
`∑ j ∉ T, |h j| ^ 2 ≤ k * (Real.sqrt ((∑ i ∈ T, |h i| ^ 2) / k) + η / k) ^ 2`. -/
theorem sum_sq_compl_le_of_sum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} {h : ι → ℝ} {k : ℕ} {η : ℝ}
    (hk : 0 < k) (hT : T.card = min k (Fintype.card ι))
    (hord : ∀ i ∈ T, ∀ j ∉ T, |h j| ≤ |h i|) (hη : 0 ≤ η)
    (hsum : ∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i| + η) :
    ∑ j ∉ T, |h j| ^ 2 ≤
      (k : ℝ) * (Real.sqrt ((∑ i ∈ T, |h i| ^ 2) / k) + η / k) ^ 2 := by
  have hmain := sum_rpow_compl_le_of_sum_abs_le hk hT hord hη (by norm_num : (1 : ℝ) ≤ 2) hsum
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hmain
  exact hmain

end PowerSumTail

/-! ### 4. Concrete `Fin 2`, `Fin 3`, and `Fin 4` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `Fin 2` non-vacuity witness for `Convex.mem_l1LinfPolytope_iff_mem_convexHull_signed`:
`v = (1/2, 1/2)` lies in `l1LinfPolytope (Fin 2) 1 1` and decomposes as
`(1/2) • ![1, 0] + (1/2) • ![0, 1]`, while `v ∉ sparsePolytopeSet 1 1 v`. -/
theorem half_ones_mem_l1LinfPolytope_fin_two :
    let v : Fin 2 → ℝ := fun _ ↦ 1 / 2
    v ∈ l1LinfPolytope (Fin 2) 1 1 ∧
      v ∉ sparsePolytopeSet 1 1 v ∧
      v ∈ convexHull ℝ (sparseSignedPolytopeSet 1 1 v) := by
  classical
  dsimp only
  let v : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hv_mem : v ∈ l1LinfPolytope (Fin 2) 1 1 :=
    ⟨fun _ ↦ by norm_num, by simp only [l1Norm_def, Fin.sum_univ_two, v]; norm_num⟩
  have hv_not : v ∉ sparsePolytopeSet 1 1 v := fun ⟨_, hl0, _, _⟩ ↦ by
    have : l0Card v = 2 := by rw [l0Card_eq_card_filter]; simp [v]
    omega
  exact ⟨hv_mem, hv_not, (mem_l1LinfPolytope_iff_mem_convexHull_signed zero_le_one).mp hv_mem⟩

/-- `Fin 3` signed, non-tight non-vacuity witness: `v = ![2 / 3, -1 / 2, 1 / 3]` satisfies
`l1Norm v = 3 / 2 < 2`, lies outside `sparsePolytopeSet 1 2 v` (`l0Card v = 3`), and decomposes as
`(2 / 5) • ![2 / 3, 0, 5 / 6] + (3 / 5) • ![2 / 3, -5 / 6, 0]` in
`convexHull ℝ (sparseSignedPolytopeSet 1 2 v)`. -/
theorem signed_vec_mem_l1LinfPolytope_fin_three :
    let v : Fin 3 → ℝ := ![2 / 3, -1 / 2, 1 / 3]
    let u₁ : Fin 3 → ℝ := ![2 / 3, 0, 5 / 6]
    let u₂ : Fin 3 → ℝ := ![2 / 3, -5 / 6, 0]
    v ∈ l1LinfPolytope (Fin 3) 1 2 ∧
      v ∉ sparsePolytopeSet 1 2 v ∧
      u₁ ∈ sparseSignedPolytopeSet 1 2 v ∧
      u₂ ∈ sparseSignedPolytopeSet 1 2 v ∧
      v = (2 / 5 : ℝ) • u₁ + (3 / 5 : ℝ) • u₂ ∧
      v ∈ convexHull ℝ (sparseSignedPolytopeSet 1 2 v) := by
  classical
  dsimp only
  let v : Fin 3 → ℝ := ![2 / 3, -1 / 2, 1 / 3]
  let u₁ : Fin 3 → ℝ := ![2 / 3, 0, 5 / 6]
  let u₂ : Fin 3 → ℝ := ![2 / 3, -5 / 6, 0]
  have hv_mem : v ∈ l1LinfPolytope (Fin 3) 1 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [v],
      by simp only [l1Norm_def, Fin.sum_univ_three, v]; norm_num⟩
  have hv_not : v ∉ sparsePolytopeSet 1 2 v := fun ⟨_, hl0, _, _⟩ ↦ by
    have : l0Card v = 3 := by
      rw [l0Card_eq_card_filter]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ v i ≠ 0) = Finset.univ := by
        ext i; fin_cases i <;> norm_num [v]
      simp [hfilt]
    omega
  have hu₁ : u₁ ∈ sparseSignedPolytopeSet 1 2 v := by
    refine ⟨fun i _ ↦ by fin_cases i <;> norm_num [v], ?_,
      by simp only [l1Norm_def, Fin.sum_univ_three, u₁, v]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [u₁], fun i ↦ by fin_cases i <;> norm_num [u₁, v]⟩
    rw [l0Card_eq_card_filter]
    exact (Finset.card_le_card (fun i hi ↦ by fin_cases i <;> simp_all [u₁] :
      (Finset.univ.filter fun i : Fin 3 ↦ u₁ i ≠ 0) ⊆ ({0, 2} : Finset (Fin 3)))).trans
      (by decide)
  have hu₂ : u₂ ∈ sparseSignedPolytopeSet 1 2 v := by
    refine ⟨fun i _ ↦ by fin_cases i <;> norm_num [v], ?_,
      by simp only [l1Norm_def, Fin.sum_univ_three, u₂, v]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [u₂], fun i ↦ by fin_cases i <;> norm_num [u₂, v]⟩
    rw [l0Card_eq_card_filter]
    exact (Finset.card_le_card (fun i hi ↦ by fin_cases i <;> simp_all [u₂] :
      (Finset.univ.filter fun i : Fin 3 ↦ u₂ i ≠ 0) ⊆ ({0, 1} : Finset (Fin 3)))).trans
      (by decide)
  exact ⟨hv_mem, hv_not, hu₁, hu₂, by ext i; fin_cases i <;> norm_num [v, u₁, u₂],
    (mem_l1LinfPolytope_iff_mem_convexHull_signed zero_le_one).mp hv_mem⟩

/-- Equality attainment witness for `Convex.sum_rpow_tail_le_of_sum_le` on `Fin 4` at `r = 2` for
every `p : ℝ`. -/
theorem sum_rpow_tail_eq_fin_four (p : ℝ) :
    let a : Fin 4 → ℝ := fun _ ↦ 1
    ∑ j : Fin 4 with 2 ≤ j.val, a j = ∑ i : Fin 4 with i.val < 2, a i ∧
      ∑ j : Fin 4 with 2 ≤ j.val, a j ^ p = ∑ i : Fin 4 with i.val < 2, a i ^ p := by
  dsimp only
  have hhead : (Finset.univ.filter fun i : Fin 4 ↦ i.val < 2) = {0, 1} := by decide
  have htail : (Finset.univ.filter fun j : Fin 4 ↦ 2 ≤ j.val) = {2, 3} := by decide
  rw [hhead, htail]; simp

/-- Sharpness of `1 ≤ p` in `Convex.sum_rpow_tail_le_of_sum_le`: on `a = ![1, 1 / 2, 1 / 2]` with
`r = 1` and `p = 1 / 2`, the $\ell_1$ head-tail inequality holds with `η = 0`, yet the `(1/2)`-power
tail sum strictly exceeds the head sum (`√2 > 1`). -/
theorem not_sum_rpow_tail_le_of_lt_one_fin_three :
    let a : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]
    Antitone a ∧ (∀ i, 0 ≤ a i) ∧
      ∑ j : Fin 3 with 1 ≤ j.val, a j ≤ ∑ i : Fin 3 with i.val < 1, a i ∧
      ∑ i : Fin 3 with i.val < 1, a i ^ (1 / 2 : ℝ) <
        ∑ j : Fin 3 with 1 ≤ j.val, a j ^ (1 / 2 : ℝ) := by
  dsimp only
  let a : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]
  have hhead : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 1) = {0} := by decide
  have htail : (Finset.univ.filter fun j : Fin 3 ↦ 1 ≤ j.val) = {1, 2} := by decide
  refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num [a],
    fun i ↦ by fin_cases i <;> norm_num [a], ?_, ?_⟩
  · rw [htail, hhead, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton]
    norm_num [a]
  · rw [hhead, htail, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ← Real.sqrt_eq_rpow, Real.sqrt_one]
    have hsqrt : 1 < 2 * Real.sqrt (1 / 2) := by
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- Sharpness of `Antitone a` in `Convex.sum_rpow_tail_le_of_sum_le`: on `a = ![1, 1, 2]` with
`r = 2`, `∑_{j ≥ 2} a_j = 2 ≤ 1 + 1 = ∑_{i < 2} a_i`, yet `2 ^ 2 = 4 > 2 = 1 ^ 2 + 1 ^ 2`. -/
theorem not_sum_sq_tail_le_of_not_antitone_fin_three :
    let a : Fin 3 → ℝ := ![1, 1, 2]
    (∀ i, 0 ≤ a i) ∧
      ∑ j : Fin 3 with 2 ≤ j.val, a j ≤ ∑ i : Fin 3 with i.val < 2, a i ∧
      ∑ i : Fin 3 with i.val < 2, a i ^ (2 : ℝ) < ∑ j : Fin 3 with 2 ≤ j.val, a j ^ (2 : ℝ) := by
  dsimp only
  let a : Fin 3 → ℝ := ![1, 1, 2]
  have hhead : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 2) = {0, 1} := by decide
  have htail : (Finset.univ.filter fun j : Fin 3 ↦ 2 ≤ j.val) = {2} := by decide
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [a], ?_, ?_⟩
  · rw [htail, hhead, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [a]
  · rw [hhead, htail, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
    norm_num [a]

/-- Sharpness of `T.card = min k (Fintype.card ι)` (versus `T.card ≤ min k (Fintype.card ι)`) in
`Convex.sum_sq_compl_le_of_sum_abs_le`: on `Fin 2` with `h = ![2, 0]`, `T = ∅`, `k = 2`, `η = 2`,
the bound fails (`2 < 4`). -/
theorem not_sum_sq_compl_le_of_card_lt_fin_two :
    let h : Fin 2 → ℝ := ![2, 0]
    let T : Finset (Fin 2) := ∅
    T.card ≤ min 2 (Fintype.card (Fin 2)) ∧
      (∀ i ∈ T, ∀ j ∉ T, |h j| ≤ |h i|) ∧
      ∑ j ∉ T, |h j| ≤ ∑ i ∈ T, |h i| + 2 ∧
      (2 : ℝ) * (Real.sqrt ((∑ i ∈ T, |h i| ^ 2) / 2) + 2 / 2) ^ 2 < ∑ j ∉ T, |h j| ^ 2 := by
  dsimp only
  let h : Fin 2 → ℝ := ![2, 0]
  have hcompl : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
  refine ⟨by simp, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), ?_, ?_⟩
  · simp only [Finset.sum_empty, zero_add]
    rw [hcompl, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num [h]
  · simp only [Finset.sum_empty, zero_div, Real.sqrt_zero, zero_add]
    rw [hcompl, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num [h]

/-- Sharpness of `1 ≤ r` in `Convex.sum_rpow_tail_le_of_sum_add_le`: on `a = ![2, 0]`, `r = 0`,
`η = 2`, `p = 2`, `∑_{j ≥ 0} a_j = 2 ≤ 0 + 2`, yet `∑_{j ≥ 0} a_j ^ 2 = 4 > 0`. -/
theorem not_sum_sq_tail_le_of_zero_head_fin_two :
    let a : Fin 2 → ℝ := ![2, 0]
    Antitone a ∧ (∀ i, 0 ≤ a i) ∧
      ∑ j : Fin 2 with 0 ≤ j.val, a j ≤ ∑ i : Fin 2 with i.val < 0, a i + 2 ∧
      (0 : ℝ) * (((∑ i : Fin 2 with i.val < 0, a i ^ (2 : ℝ)) / (0 : ℕ)) ^ (1 / 2 : ℝ) +
        2 / (0 : ℕ)) ^ (2 : ℝ) < ∑ j : Fin 2 with 0 ≤ j.val, a j ^ (2 : ℝ) := by
  dsimp only
  let a : Fin 2 → ℝ := ![2, 0]
  have hhead : (Finset.univ.filter fun i : Fin 2 ↦ i.val < 0) = ∅ := by decide
  have htail : (Finset.univ.filter fun j : Fin 2 ↦ 0 ≤ j.val) = {0, 1} := by decide
  refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num [a],
    fun i ↦ by fin_cases i <;> norm_num [a], ?_, ?_⟩
  · rw [htail, hhead, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_empty]
    norm_num [a]
  · rw [htail, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num [a]

end Witnesses

end Convex
