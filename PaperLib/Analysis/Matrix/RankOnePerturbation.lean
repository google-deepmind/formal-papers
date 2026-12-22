/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SecularPerturbation

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Additive Rank-One Perturbations, Secular Eigenvalue Monotonicity, and Eigenvector Alignment

Bunch–Nielsen–Sorensen secular perturbation theory for additive symmetric rank-one updates
`diagonal lam + α • vecMulVec b b` (`α > 0`), obtained by sign reflection from
`PaperLib.Analysis.Matrix.SecularPerturbation`, together with exact orthonormal eigenvectors,
Parseval alignment completeness, non-asymptotic spectral-gap alignment bands, the leading
eigenvector alignment shift theorem, and five-dimensional / two-dimensional witnesses.

## Main declarations

* `Matrix.addRationalSecular`, `Matrix.addRationalSecular_eq_rationalSecular_neg`,
  `Matrix.addRationalSecular_strictAntiOn_Ioi`, `Matrix.addRationalSecular_strictAntiOn_Ioo`:
  additive rational secular function `∑ k, w k / (x - lam k)` and interval strict antitonicity.
* `Matrix.det_add_smul_vecMulVec_diagonal`, `Matrix.existsUnique_rankOneAdd_eig`,
  `Matrix.rankOneAddEig`, `Matrix.strictMono_rankOneAddEig_param`:
  secular determinant factorization, strict interlacing
  `μ 0 > lam 0 > μ 1 > ⋯ > μ (n - 1) > lam (n - 1)`, and strict parameter monotonicity in `α > 0`.
* `Matrix.rankOneAddEigenvector`, `Matrix.rankOneAdd_mulVec_eigenvector`,
  `Matrix.dotProduct_rankOneAddEigenvector`, `Matrix.sq_dotProduct_rankOneAddEigenvector_eq`,
  `Matrix.sum_sq_dotProduct_rankOneAddEigenvector_eq_one`,
  `Matrix.abs_dotProduct_lt_of_half_lt_sq`:
  normalized orthonormal eigenvectors, squared target alignment identity, Parseval completeness,
  and half-mass strict maximizer criterion.
* `Matrix.IsSpectralGapBand`, `Matrix.rankOneAdd_eig_interval_and_dominance`,
  `Matrix.rankOneAdd_spectralGapBand_dominance`,
  `Matrix.rankOneAdd_leading_eigenvector_alignment_shift`:
  interval localization, spectral-gap dominance bands, and leading-eigenvector alignment shift.
* `Matrix.rankOneAdd_finFive_alignment_shift_witness`,
  `Matrix.rankOneAdd_finFive_band_shift_witness`,
  `Matrix.rankOneAdd_finTwo_degenerate_sharpness`:
  five-dimensional strict shift (`2 → 1 → 0`) witnesses and two-dimensional degenerate sharpness.

## References

* Marius Saether, Amir Kolic, Tomaso Poggio, Pierfrancesco Beneventano, *Does Weight Decay
  Enhance Training Stability?*, arXiv:2605.16622 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

/-! ### 1. Additive Rational Secular Function, Interlacing, and Parameter Monotonicity -/

section RankOneAdd

variable {n : ℕ}

/-- Additive rational secular function `∑ k, w k / (x - lam k)` with poles `lam` and weights
`w`. -/
noncomputable def addRationalSecular (lam w : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ k, w k / (x - lam k)

theorem addRationalSecular_def (lam w : Fin n → ℝ) (x : ℝ) :
    addRationalSecular lam w x = ∑ k, w k / (x - lam k) := rfl

@[simp, grind =]
theorem addRationalSecular_zero_weights (lam : Fin n → ℝ) (x : ℝ) :
    addRationalSecular lam 0 x = 0 := by
  simp [addRationalSecular_def]

@[simp, grind =]
theorem addRationalSecular_add_weights (lam w₁ w₂ : Fin n → ℝ) (x : ℝ) :
    addRationalSecular lam (w₁ + w₂) x =
      addRationalSecular lam w₁ x + addRationalSecular lam w₂ x := by
  simp [addRationalSecular_def, add_div, Finset.sum_add_distrib]

@[simp, grind =]
theorem addRationalSecular_smul_weights (lam w : Fin n → ℝ) (c x : ℝ) :
    addRationalSecular lam (c • w) x = c * addRationalSecular lam w x := by
  simp [addRationalSecular_def, mul_div_assoc, Finset.mul_sum]

/-- Sign reflection bridge: `addRationalSecular lam w x = rationalSecular (-lam) w (-x)`. -/
theorem addRationalSecular_eq_rationalSecular_neg (lam w : Fin n → ℝ) (x : ℝ) :
    addRationalSecular lam w x = rationalSecular (-lam) w (-x) := by
  simp only [addRationalSecular_def, rationalSecular_def, Pi.neg_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_sub_neg]

/-- On `(lam 0, ∞)`, `addRationalSecular` is strictly decreasing when `StrictAnti lam` and
`w > 0`. -/
theorem addRationalSecular_strictAntiOn_Ioi {lam w : Fin n → ℝ} (hlam : StrictAnti lam)
    (hw : ∀ k, 0 < w k) (hn : 0 < n) :
    StrictAntiOn (addRationalSecular lam w) (Set.Ioi (lam ⟨0, hn⟩)) := by
  have hmono : StrictMonoOn (rationalSecular (-lam) w) (Set.Iio ((-lam) ⟨0, hn⟩)) :=
    rationalSecular_strictMonoOn_Iio hlam.neg hw hn
  intro x hx y hy hxy
  rw [addRationalSecular_eq_rationalSecular_neg, addRationalSecular_eq_rationalSecular_neg]
  exact hmono (Set.mem_Iio.mpr (neg_lt_neg hy)) (Set.mem_Iio.mpr (neg_lt_neg hx))
    (neg_lt_neg hxy)

/-- On `(lam j, lam (j - 1))`, `addRationalSecular` is strictly decreasing when `StrictAnti lam`
and `w > 0`. -/
theorem addRationalSecular_strictAntiOn_Ioo {lam w : Fin n → ℝ} (hlam : StrictAnti lam)
    (hw : ∀ k, 0 < w k) {j : Fin n} (hj : 0 < j.val) :
    StrictAntiOn (addRationalSecular lam w)
      (Set.Ioo (lam j) (lam ⟨j.val - 1, by omega⟩)) := by
  have hmono : StrictMonoOn (rationalSecular (-lam) w)
      (Set.Ioo ((-lam) ⟨j.val - 1, by omega⟩) ((-lam) j)) :=
    rationalSecular_strictMonoOn_Ioo hlam.neg hw hj
  intro x hx y hy hxy
  rw [addRationalSecular_eq_rationalSecular_neg, addRationalSecular_eq_rationalSecular_neg]
  exact hmono ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
    (neg_lt_neg hxy)

/-- Additive secular determinant factorization: away from `lam k`,
`det (diagonal lam + α • vecMulVec b b - x • 1)` equals
`(∏ k, (lam k - x)) * (1 - α * addRationalSecular lam (b ^ 2) x)`. -/
theorem det_add_smul_vecMulVec_diagonal (lam b : Fin n → ℝ) (α x : ℝ)
    (hx : ∀ k, lam k ≠ x) :
    (diagonal lam + α • vecMulVec b b - x • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      (∏ k, (lam k - x)) * (1 - α * addRationalSecular lam (fun k ↦ b k ^ 2) x) := by
  have hmat : diagonal lam + α • vecMulVec b b - x • (1 : Matrix (Fin n) (Fin n) ℝ) =
      -(diagonal (-lam) - α • vecMulVec b b - (-x) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]; ring
  have hx' : ∀ k, (-lam) k ≠ -x := fun k h ↦ hx k (neg_inj.mp h)
  have hsub := det_sub_smul_vecMulVec_diagonal (-lam) b α (-x) hx'
  have hprod : (∏ k : Fin n, ((-lam) k - (-x))) = (-1 : ℝ) ^ n * ∏ k : Fin n, (lam k - x) := by
    rw [show (fun k : Fin n ↦ (-lam) k - (-x)) = fun k ↦ -(lam k - x) from
      funext fun k ↦ by simp only [Pi.neg_apply]; ring,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [hmat, Matrix.det_neg, Fintype.card_fin, hsub, hprod,
    ← addRationalSecular_eq_rationalSecular_neg]
  calc (-1 : ℝ) ^ n * (((-1 : ℝ) ^ n * ∏ k : Fin n, (lam k - x)) *
          (1 - α * addRationalSecular lam (fun k ↦ b k ^ 2) x))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (∏ k : Fin n, (lam k - x)) *
          (1 - α * addRationalSecular lam (fun k ↦ b k ^ 2) x) := by ring
    _ = (∏ k : Fin n, (lam k - x)) *
          (1 - α * addRationalSecular lam (fun k ↦ b k ^ 2) x) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Additive Bunch–Nielsen–Sorensen strict interlacing**: for strictly decreasing `lam`,
everywhere-nonzero `b`, and `α > 0`, there is a unique sequence `μ : Fin n → ℝ` satisfying
`μ 0 > lam 0 > μ 1 > ⋯ > μ (n - 1) > lam (n - 1)` and
`α * addRationalSecular lam (fun k ↦ b k ^ 2) (μ j) = 1` for every `j`. -/
theorem existsUnique_rankOneAdd_eig {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) :
    ∃! μ : Fin n → ℝ,
      (∀ j, lam j < μ j) ∧
      (∀ (j : Fin n) (hj : 0 < j.val), μ j < lam ⟨j.val - 1, by omega⟩) ∧
      (∀ j, α * addRationalSecular lam (fun k ↦ b k ^ 2) (μ j) = 1) := by
  obtain ⟨ξ, ⟨hξ_lt, hξ_gt, hξ_sec⟩, hξ_uniq⟩ :=
    existsUnique_rankOneSub_eig hlam.neg hb hα
  refine ⟨-ξ, ⟨fun j ↦ by simpa using neg_lt_neg (hξ_lt j),
      fun j hj ↦ by simpa using neg_lt_neg (hξ_gt j hj), fun j ↦ ?_⟩,
    fun η ⟨hη_gt, hη_lt, hη_sec⟩ ↦ ?_⟩
  · have h := hξ_sec j
    simp only [addRationalSecular_def, rationalSecular_def, Pi.neg_apply] at h ⊢
    convert h using 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · have hneg : -η = ξ := hξ_uniq (-η)
      ⟨fun j ↦ neg_lt_neg (hη_gt j), fun j hj ↦ neg_lt_neg (hη_lt j hj), fun j ↦ by
        have h := hη_sec j
        simp only [addRationalSecular_def, rationalSecular_def, Pi.neg_apply] at h ⊢
        convert h using 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring⟩
    simpa using congrArg Neg.neg hneg

/-- The unique interlacing eigenvalue sequence `μ(α)` of `diagonal lam + α • vecMulVec b b` for
strictly decreasing `lam`, everywhere-nonzero `b`, and `α > 0`. -/
noncomputable def rankOneAddEig {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) : Fin n → ℝ :=
  (existsUnique_rankOneAdd_eig hlam hb hα).exists.choose

theorem rankOneAddEig_gt {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    lam j < rankOneAddEig hlam hb hα j :=
  (existsUnique_rankOneAdd_eig hlam hb hα).exists.choose_spec.1 j

theorem rankOneAddEig_lt {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) {j : Fin n} (hj : 0 < j.val) :
    rankOneAddEig hlam hb hα j < lam ⟨j.val - 1, by omega⟩ :=
  (existsUnique_rankOneAdd_eig hlam hb hα).exists.choose_spec.2.1 j hj

theorem rankOneAddEig_secular {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    α * addRationalSecular lam (fun k ↦ b k ^ 2) (rankOneAddEig hlam hb hα j) = 1 :=
  (existsUnique_rankOneAdd_eig hlam hb hα).exists.choose_spec.2.2 j

theorem rankOneAddEig_eq_of_spec {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) {η : Fin n → ℝ}
    (h1 : ∀ j, lam j < η j) (h2 : ∀ (j : Fin n) (hj : 0 < j.val), η j < lam ⟨j.val - 1, by omega⟩)
    (h3 : ∀ j, α * addRationalSecular lam (fun k ↦ b k ^ 2) (η j) = 1) :
    η = rankOneAddEig hlam hb hα :=
  (existsUnique_rankOneAdd_eig hlam hb hα).unique ⟨h1, h2, h3⟩
    (existsUnique_rankOneAdd_eig hlam hb hα).exists.choose_spec

/-- Strict interlacing implies strict antitonicity `μ 0 > μ 1 > ⋯ > μ (n - 1)` and pole
avoidance. -/
theorem rankOneAddEig_strictAnti {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α : ℝ} (hα : 0 < α) :
    StrictAnti (rankOneAddEig hlam hb hα) ∧
      ∀ j k, lam k ≠ rankOneAddEig hlam hb hα j := by
  set μ := rankOneAddEig hlam hb hα
  have hsub := strictMono_of_rankOneSub_interlacing (a := -lam) (ξ := -μ) hlam.neg
    (fun j ↦ neg_lt_neg (rankOneAddEig_gt hlam hb hα j))
    (fun j hj ↦ neg_lt_neg (rankOneAddEig_lt hlam hb hα hj))
  refine ⟨fun i j hij ↦ by simpa using neg_lt.mp (hsub.1 hij), fun j k hEq ↦ ?_⟩
  exact hsub.2 j k (by simp [hEq])

/-- **Strict parameter monotonicity**: for each fixed index `j : Fin n`, `α ↦ rankOneAddEig ... j`
is strictly increasing on `(0, ∞)`. -/
theorem strictMono_rankOneAddEig_param {lam b : Fin n → ℝ} (hlam : StrictAnti lam)
    (hb : ∀ k, b k ≠ 0) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) (j : Fin n) :
    rankOneAddEig hlam hb hα₁ j < rankOneAddEig hlam hb (hα₁.trans hα₁₂) j := by
  set μ₁ := rankOneAddEig hlam hb hα₁ j
  set μ₂ := rankOneAddEig hlam hb (hα₁.trans hα₁₂) j
  let w : Fin n → ℝ := fun k ↦ b k ^ 2
  have hw : ∀ k, 0 < w k := fun k ↦ sq_pos_of_ne_zero (hb k)
  have hsec₁ : addRationalSecular lam w μ₁ = α₁⁻¹ :=
    eq_inv_of_mul_eq_one_right (rankOneAddEig_secular hlam hb hα₁ j)
  have hsec₂ : addRationalSecular lam w μ₂ = α₂⁻¹ :=
    eq_inv_of_mul_eq_one_right (rankOneAddEig_secular hlam hb (hα₁.trans hα₁₂) j)
  have hinv_lt : addRationalSecular lam w μ₂ < addRationalSecular lam w μ₁ := by
    rw [hsec₁, hsec₂]
    exact inv_strictAnti₀ hα₁ hα₁₂
  by_cases hj : j.val = 0
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
    have hanti := addRationalSecular_strictAntiOn_Ioi hlam hw hn
    have hm₁ : μ₁ ∈ Set.Ioi (lam ⟨0, hn⟩) := by
      rw [← hj0]; exact rankOneAddEig_gt hlam hb hα₁ j
    have hm₂ : μ₂ ∈ Set.Ioi (lam ⟨0, hn⟩) := by
      rw [← hj0]; exact rankOneAddEig_gt hlam hb (hα₁.trans hα₁₂) j
    by_contra! hle
    change μ₂ ≤ μ₁ at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hinv_lt
      exact lt_irrefl _ hinv_lt
    · exact absurd (hanti hm₂ hm₁ hlt) (not_lt_of_gt hinv_lt)
  · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
    have hanti := addRationalSecular_strictAntiOn_Ioo hlam hw hj_pos
    have hm₁ : μ₁ ∈ Set.Ioo (lam j) (lam ⟨j.val - 1, by omega⟩) :=
      ⟨rankOneAddEig_gt hlam hb hα₁ j, rankOneAddEig_lt hlam hb hα₁ hj_pos⟩
    have hm₂ : μ₂ ∈ Set.Ioo (lam j) (lam ⟨j.val - 1, by omega⟩) :=
      ⟨rankOneAddEig_gt hlam hb (hα₁.trans hα₁₂) j,
        rankOneAddEig_lt hlam hb (hα₁.trans hα₁₂) hj_pos⟩
    by_contra! hle
    change μ₂ ≤ μ₁ at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hinv_lt
      exact lt_irrefl _ hinv_lt
    · exact absurd (hanti hm₂ hm₁ hlt) (not_lt_of_gt hinv_lt)

end RankOneAdd

/-! ### 2. Orthonormal Eigenvectors and Parseval Alignment Completeness -/

section RankOneAddEigenvectors

variable {n : ℕ}

/-- Normalized eigenvector of `diagonal lam + α • vecMulVec b b` at secular root `μ`:
`k ↦ (b k / (μ - lam k)) / √(∑ l, b l ^ 2 / (μ - lam l) ^ 2)`. -/
noncomputable def rankOneAddEigenvector (lam b : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  fun k ↦ (b k / (μ - lam k)) / Real.sqrt (∑ l, b l ^ 2 / (μ - lam l) ^ 2)

theorem rankOneAddEigenvector_def (lam b : Fin n → ℝ) (μ : ℝ) (k : Fin n) :
    rankOneAddEigenvector lam b μ k =
      (b k / (μ - lam k)) / Real.sqrt (∑ l, b l ^ 2 / (μ - lam l) ^ 2) := rfl

/-- Sign-reflection identification with `rankOneSubEigenvector (-lam) b (-μ)`. -/
theorem rankOneAddEigenvector_eq_sub (lam b : Fin n → ℝ) (μ : ℝ) :
    rankOneAddEigenvector lam b μ = rankOneSubEigenvector (-lam) b (-μ) := by
  ext k
  simp only [rankOneAddEigenvector_def, rankOneSubEigenvector_def, Pi.neg_apply, neg_sub_neg]

/-- Every secular root `μ` avoiding all `lam k` yields an exact eigenvector
`rankOneAddEigenvector lam b μ` of `diagonal lam + α • vecMulVec b b`. -/
theorem rankOneAdd_mulVec_eigenvector {lam b : Fin n → ℝ} {α μ : ℝ}
    (hμ : ∀ k, lam k ≠ μ) (hsec : α * addRationalSecular lam (fun k ↦ b k ^ 2) μ = 1) :
    (diagonal lam + α • vecMulVec b b) *ᵥ rankOneAddEigenvector lam b μ =
      μ • rankOneAddEigenvector lam b μ := by
  rw [rankOneAddEigenvector_eq_sub]
  have hμ' : ∀ k, (-lam) k ≠ -μ := fun k h ↦ hμ k (neg_inj.mp h)
  have hsec' : α * rationalSecular (-lam) (fun k ↦ b k ^ 2) (-μ) = 1 := by
    simpa [addRationalSecular_eq_rationalSecular_neg] using hsec
  have hsub := rankOneSub_mulVec_eigenvector hμ' hsec'
  have hneg : diagonal lam + α • vecMulVec b b = -(diagonal (-lam) - α • vecMulVec b b) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]; ring
  rw [hneg, neg_mulVec, hsub, neg_smul, neg_neg]

/-- Orthonormality of the normalized eigenvectors associated with distinct secular roots `μ`. -/
theorem dotProduct_rankOneAddEigenvector {lam b : Fin n → ℝ} {α : ℝ} {μ : Fin n → ℝ}
    (hb : ∃ k, b k ≠ 0) (hinj : Function.Injective μ) (hμ : ∀ j k, lam k ≠ μ j)
    (hsec : ∀ j, α * addRationalSecular lam (fun k ↦ b k ^ 2) (μ j) = 1) (i j : Fin n) :
    rankOneAddEigenvector lam b (μ i) ⬝ᵥ rankOneAddEigenvector lam b (μ j) =
      if i = j then 1 else 0 := by
  simp_rw [rankOneAddEigenvector_eq_sub]
  refine dotProduct_rankOneSubEigenvector (c := α) hb (neg_injective.comp hinj)
    (fun r k h ↦ hμ r k (neg_inj.mp h)) (fun r ↦ ?_) i j
  have h := hsec r
  simp only [addRationalSecular_def, rationalSecular_def, Function.comp_apply] at h ⊢
  convert h using 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact squared alignment `(b ⬝ᵥ w) ^ 2 = (α ^ 2 * ∑ l, b l ^ 2 / (μ - lam l) ^ 2)⁻¹`. -/
theorem sq_dotProduct_rankOneAddEigenvector_eq {lam b : Fin n → ℝ} {α μ : ℝ}
    (hsec : α * addRationalSecular lam (fun k ↦ b k ^ 2) μ = 1) :
    (b ⬝ᵥ rankOneAddEigenvector lam b μ) ^ 2 =
      (α ^ 2 * ∑ l, b l ^ 2 / (μ - lam l) ^ 2)⁻¹ := by
  rw [rankOneAddEigenvector_eq_sub]
  have hsub := sq_dotProduct_rankOneSubEigenvector_eq (a := -lam) (v := b) (c := α) (ξ := -μ)
    (by simpa [addRationalSecular_eq_rationalSecular_neg] using hsec)
  refine hsub.trans ?_
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Finite-dimensional Parseval completeness: for any orthonormal family `w : Fin n → Fin n → ℝ`,
`∑ j, (w j ⬝ᵥ b) ^ 2 = ∑ k, b k ^ 2`. -/
theorem sum_sq_dotProduct_orthonormal_eq_sum_sq {w : Fin n → (Fin n → ℝ)}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (b : Fin n → ℝ) :
    ∑ j, (w j ⬝ᵥ b) ^ 2 = ∑ k, b k ^ 2 := by
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of w
  have hWWt : W * Wᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [W, Matrix.transpose_apply, dotProduct] using hw i j
  have hWtW : Wᵀ * W = 1 := mul_eq_one_comm.mp hWWt
  have h1 : (W *ᵥ b) ⬝ᵥ (W *ᵥ b) = ∑ j, (w j ⬝ᵥ b) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, W, Matrix.of_apply, sq]
  have h2 : (W *ᵥ b) ⬝ᵥ (W *ᵥ b) = b ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hWtW,
      Matrix.one_mulVec]
  rw [← h1, h2]
  simp only [dotProduct, sq]

/-- Parseval completeness for `rankOneAddEigenvector` when `∑ k, b k ^ 2 = 1`. -/
theorem sum_sq_dotProduct_rankOneAddEigenvector_eq_one {lam b : Fin n → ℝ}
    (hlam : StrictAnti lam) (hb : ∀ k, b k ≠ 0) (hb_unit : ∑ k, b k ^ 2 = 1)
    {α : ℝ} (hα : 0 < α) :
    ∑ j, (rankOneAddEigenvector lam b (rankOneAddEig hlam hb hα j) ⬝ᵥ b) ^ 2 = 1 := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp at hb_unit
  have hb_ex : ∃ k, b k ≠ 0 := ⟨⟨0, hn⟩, hb ⟨0, hn⟩⟩
  obtain ⟨hanti, hpole⟩ := rankOneAddEig_strictAnti hlam hb hα
  rw [sum_sq_dotProduct_orthonormal_eq_sum_sq
    (dotProduct_rankOneAddEigenvector hb_ex hanti.injective hpole
      (rankOneAddEig_secular hlam hb hα)) b, hb_unit]

/-- **Half-mass strict maximizer criterion**: if `∑ j, (u j ⬝ᵥ yHat) ^ 2 = 1` and
`1 / 2 < (u j ⬝ᵥ yHat) ^ 2`, then `|u i ⬝ᵥ yHat| < |u j ⬝ᵥ yHat|` for every `i ≠ j`. -/
theorem abs_dotProduct_lt_of_half_lt_sq {u : Fin n → (Fin n → ℝ)} {yHat : Fin n → ℝ}
    (hparseval : ∑ m, (u m ⬝ᵥ yHat) ^ 2 = 1) {j : Fin n}
    (hj : 1 / 2 < (u j ⬝ᵥ yHat) ^ 2) {i : Fin n} (hij : i ≠ j) :
    |u i ⬝ᵥ yHat| < |u j ⬝ᵥ yHat| := by
  have himem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hi_le : (u i ⬝ᵥ yHat) ^ 2 ≤ ∑ m ∈ Finset.univ.erase j, (u m ⬝ᵥ yHat) ^ 2 :=
    Finset.single_le_sum (f := fun m ↦ (u m ⬝ᵥ yHat) ^ 2) (fun m _ ↦ sq_nonneg _) himem
  have hsum_split :
      (u j ⬝ᵥ yHat) ^ 2 + ∑ m ∈ Finset.univ.erase j, (u m ⬝ᵥ yHat) ^ 2 = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun m ↦ (u m ⬝ᵥ yHat) ^ 2) (Finset.mem_univ j),
      hparseval]
  have hsq_lt : (u i ⬝ᵥ yHat) ^ 2 < (u j ⬝ᵥ yHat) ^ 2 := by linarith
  exact sq_lt_sq.mp hsq_lt

end RankOneAddEigenvectors

/-! ### 3. Spectral-Gap Alignment Bands and Leading-Eigenvector Shift -/

section AlignmentBands

variable {n : ℕ}

/-- Spectral-gap coupling band for index `j < k`:
`(lam j - lam k) / (1 - ε₁) < α` and (when `0 < j`) `α < (lam (j - 1) - lam k) / (1 + ε₂)`. -/
def IsSpectralGapBand (lam : Fin n → ℝ) (k : ℕ) (hk : k < n) (j : Fin n)
    (ε₁ ε₂ α : ℝ) : Prop :=
  (lam j - lam ⟨k, hk⟩) / (1 - ε₁) < α ∧
    ∀ hj : 0 < j.val, α < (lam ⟨j.val - 1, by omega⟩ - lam ⟨k, hk⟩) / (1 + ε₂)

theorem isSpectralGapBand_def (lam : Fin n → ℝ) (k : ℕ) (hk : k < n) (j : Fin n)
    (ε₁ ε₂ α : ℝ) :
    IsSpectralGapBand lam k hk j ε₁ ε₂ α =
      ((lam j - lam ⟨k, hk⟩) / (1 - ε₁) < α ∧
        ∀ hj : 0 < j.val, α < (lam ⟨j.val - 1, by omega⟩ - lam ⟨k, hk⟩) / (1 + ε₂)) := rfl

@[simp, grind =]
theorem isSpectralGapBand_iff (lam : Fin n → ℝ) (k : ℕ) (hk : k < n) (j : Fin n)
    (ε₁ ε₂ α : ℝ) :
    IsSpectralGapBand lam k hk j ε₁ ε₂ α ↔
      (lam j - lam ⟨k, hk⟩) / (1 - ε₁) < α ∧
        ∀ hj : 0 < j.val, α < (lam ⟨j.val - 1, by omega⟩ - lam ⟨k, hk⟩) / (1 + ε₂) :=
  Iff.rfl

private lemma rotated_dotProduct_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (w b : Fin n → ℝ) :
    (Q *ᵥ w) ⬝ᵥ (Q *ᵥ b) = w ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

private lemma sum_split_lt_gt (f : Fin n → ℝ) (j : Fin n) :
    ∑ l, f l =
      (∑ l ∈ Finset.univ.filter (· < j), f l) + f j +
        (∑ l ∈ Finset.univ.filter (j < ·), f l) := by
  have hpart : Finset.univ.erase j =
      Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    rcases lt_trichotomy l j with h | h | h
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ ne_of_lt h⟩
    · exact ⟨fun hne ↦ absurd h hne, fun hor ↦ hor.elim
        (fun h1 ↦ absurd h (ne_of_lt h1)) (fun h2 ↦ absurd h (ne_of_gt h2))⟩
    · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ ne_of_gt h⟩
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact lt_asymm h1 h2
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j), hpart,
    Finset.sum_union hdisj]
  ring

/-- **Interval localization and half-mass target dominance**: if `x_ < x_hi` brackets the secular
equation `addRationalSecular lam (b ^ 2) x_hi < α⁻¹ < addRationalSecular lam (b ^ 2) x_` inside the
`j`-th interlacing gap and the endpoint denominator sum is `< 2`, then `x_ < μ j < x_hi` and
`qTilde j` is the unique strict maximizer of `i ↦ |qTilde i ⬝ᵥ yHat|`. -/
theorem rankOneAdd_eig_interval_and_dominance
    {lam b : Fin n → ℝ} (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0)
    (hb_unit : ∑ l, b l ^ 2 = 1) {α : ℝ} (hα : 0 < α)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (j : Fin n) {x_ x_hi : ℝ} (hxx : x_ < x_hi)
    (hx_lo : lam j < x_)
    (hx_hi : ∀ hj : 0 < j.val, x_hi < lam ⟨j.val - 1, by omega⟩)
    (hsec_hi : addRationalSecular lam (fun l ↦ b l ^ 2) x_hi < α⁻¹)
    (hsec_lo : α⁻¹ < addRationalSecular lam (fun l ↦ b l ^ 2) x_)
    (hden : α ^ 2 * ((∑ l ∈ Finset.univ.filter (· < j), b l ^ 2 / (lam l - x_hi) ^ 2) +
      b j ^ 2 / (x_ - lam j) ^ 2 +
      (∑ l ∈ Finset.univ.filter (j < ·), b l ^ 2 / (x_ - lam l) ^ 2)) < 2) :
    let μ := rankOneAddEig hlam hb hα
    let yHat := Q *ᵥ b
    let qTilde := fun i ↦ Q *ᵥ rankOneAddEigenvector lam b (μ i)
    (x_ < μ j ∧ μ j < x_hi) ∧
      (1 / 2 < (qTilde j ⬝ᵥ yHat) ^ 2) ∧
      ∀ i ≠ j, |qTilde i ⬝ᵥ yHat| < |qTilde j ⬝ᵥ yHat| := by
  dsimp only
  set μ := rankOneAddEig hlam hb hα
  let w : Fin n → ℝ := fun l ↦ b l ^ 2
  have hw : ∀ l, 0 < w l := fun l ↦ sq_pos_of_ne_zero (hb l)
  have hμ_sec : addRationalSecular lam w (μ j) = α⁻¹ :=
    eq_inv_of_mul_eq_one_right (rankOneAddEig_secular hlam hb hα j)
  have hbr : x_ < μ j ∧ μ j < x_hi := by
    by_cases hj : j.val = 0
    · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      have hanti := addRationalSecular_strictAntiOn_Ioi hlam hw hn
      have hx_mem : x_ ∈ Set.Ioi (lam ⟨0, hn⟩) := by simpa [hj0] using hx_lo
      have hxhi_mem : x_hi ∈ Set.Ioi (lam ⟨0, hn⟩) := by
        simpa [hj0] using hx_lo.trans hxx
      have hm_mem : μ j ∈ Set.Ioi (lam ⟨0, hn⟩) := by
        simpa [hj0] using rankOneAddEig_gt hlam hb hα j
      refine ⟨?_, ?_⟩
      · by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq] at hsec_lo; rw [hμ_sec] at hsec_lo; exact lt_irrefl _ hsec_lo
        · exact absurd (hanti hm_mem hx_mem hlt) (not_lt_of_gt (hμ_sec ▸ hsec_lo))
      · by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hsec_hi; rw [hμ_sec] at hsec_hi; exact lt_irrefl _ hsec_hi
        · exact absurd (hanti hxhi_mem hm_mem hlt) (not_lt_of_gt (hμ_sec ▸ hsec_hi))
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
      have hanti := addRationalSecular_strictAntiOn_Ioo hlam hw hj_pos
      have hx_mem : x_ ∈ Set.Ioo (lam j) (lam ⟨j.val - 1, by omega⟩) :=
        ⟨hx_lo, hxx.trans (hx_hi hj_pos)⟩
      have hxhi_mem : x_hi ∈ Set.Ioo (lam j) (lam ⟨j.val - 1, by omega⟩) :=
        ⟨hx_lo.trans hxx, hx_hi hj_pos⟩
      have hm_mem : μ j ∈ Set.Ioo (lam j) (lam ⟨j.val - 1, by omega⟩) :=
        ⟨rankOneAddEig_gt hlam hb hα j, rankOneAddEig_lt hlam hb hα hj_pos⟩
      refine ⟨?_, ?_⟩
      · by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq] at hsec_lo; rw [hμ_sec] at hsec_lo; exact lt_irrefl _ hsec_lo
        · exact absurd (hanti hm_mem hx_mem hlt) (not_lt_of_gt (hμ_sec ▸ hsec_lo))
      · by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hsec_hi; rw [hμ_sec] at hsec_hi; exact lt_irrefl _ hsec_hi
        · exact absurd (hanti hxhi_mem hm_mem hlt) (not_lt_of_gt (hμ_sec ▸ hsec_hi))
  have hsum_le :
      (∑ l, b l ^ 2 / (μ j - lam l) ^ 2) ≤
        (∑ l ∈ Finset.univ.filter (· < j), b l ^ 2 / (lam l - x_hi) ^ 2) +
          b j ^ 2 / (x_ - lam j) ^ 2 +
          (∑ l ∈ Finset.univ.filter (j < ·), b l ^ 2 / (x_ - lam l) ^ 2) := by
    rw [sum_split_lt_gt (fun l ↦ b l ^ 2 / (μ j - lam l) ^ 2) j]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlj : l < j := (Finset.mem_filter.mp hl).2
      have hj_pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlj
      have hlam_le : lam ⟨j.val - 1, by omega⟩ ≤ lam l :=
        hlam.antitone (Fin.mk_le_mk.mpr (by omega))
      have hpos : 0 < lam l - x_hi := by linarith [hx_hi hj_pos]
      have hsq_le : (lam l - x_hi) ^ 2 ≤ (μ j - lam l) ^ 2 := by
        rw [show (μ j - lam l) ^ 2 = (lam l - μ j) ^ 2 by ring]
        exact pow_le_pow_left₀ hpos.le (by linarith [hbr.2]) 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos) hsq_le
    · have hpos : 0 < x_ - lam j := sub_pos.mpr hx_lo
      have hsq_le : (x_ - lam j) ^ 2 ≤ (μ j - lam j) ^ 2 :=
        pow_le_pow_left₀ hpos.le (by linarith [hbr.1]) 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos) hsq_le
    · refine Finset.sum_le_sum fun l hl ↦ ?_
      have hjl : j < l := (Finset.mem_filter.mp hl).2
      have hlam_lt : lam l < lam j := hlam hjl
      have hpos : 0 < x_ - lam l := by linarith
      have hsq_le : (x_ - lam l) ^ 2 ≤ (μ j - lam l) ^ 2 :=
        pow_le_pow_left₀ hpos.le (by linarith [hbr.1]) 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos) hsq_le
  have hprod_pos : 0 < α ^ 2 * ∑ l, b l ^ 2 / (μ j - lam l) ^ 2 := by
    refine mul_pos (sq_pos_of_pos hα) ?_
    refine Finset.sum_pos' (fun l _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨j, Finset.mem_univ j, div_pos (sq_pos_of_ne_zero (hb j))
        (sq_pos_of_pos (sub_pos.mpr (rankOneAddEig_gt hlam hb hα j)))⟩
  have hprod_lt : α ^ 2 * ∑ l, b l ^ 2 / (μ j - lam l) ^ 2 < 2 :=
    (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg α)).trans_lt hden
  have hsq_half : 1 / 2 < ((Q *ᵥ rankOneAddEigenvector lam b (μ j)) ⬝ᵥ (Q *ᵥ b)) ^ 2 := by
    rw [rotated_dotProduct_eq hQ, dotProduct_comm,
      sq_dotProduct_rankOneAddEigenvector_eq (rankOneAddEig_secular hlam hb hα j)]
    rw [one_div, inv_lt_inv₀ (by positivity) hprod_pos]
    exact hprod_lt
  have hparseval :
      ∑ m, ((Q *ᵥ rankOneAddEigenvector lam b (μ m)) ⬝ᵥ (Q *ᵥ b)) ^ 2 = 1 := by
    simp_rw [rotated_dotProduct_eq hQ]
    exact sum_sq_dotProduct_rankOneAddEigenvector_eq_one hlam hb hb_unit hα
  exact ⟨hbr, hsq_half, fun i hij ↦ abs_dotProduct_lt_of_half_lt_sq hparseval hsq_half hij⟩

/-- **Spectral-gap band dominance**: if `α` lies in `IsSpectralGapBand lam k hk j ε₁ ε₂ α`
and the interior anchors `x_ < x_hi` witness the secular and denominator bounds, then `qTilde j`
is the unique strict maximizer of `i ↦ |qTilde i ⬝ᵥ yHat|`. -/
theorem rankOneAdd_spectralGapBand_dominance
    {lam b : Fin n → ℝ} (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0)
    (hb_unit : ∑ l, b l ^ 2 = 1) {k : ℕ} (hk : k < n) {j : Fin n} (hjk : j.val < k)
    {ε₁ ε₂ α : ℝ} (hε₁ : ε₁ ∈ Set.Ioo 0 1) (hε₂ : 0 < ε₂) (hα : 0 < α)
    (hband : IsSpectralGapBand lam k hk j ε₁ ε₂ α)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {x_ x_hi : ℝ} (hxx : x_ < x_hi)
    (hx_lo : lam j < x_)
    (hx_hi : ∀ hj : 0 < j.val, x_hi < lam ⟨j.val - 1, by omega⟩)
    (hsec_lo : (1 - ε₁) / (lam j - lam ⟨k, hk⟩) ≤
      addRationalSecular lam (fun l ↦ b l ^ 2) x_)
    (hsec_hi : if hj : 0 < j.val then
        addRationalSecular lam (fun l ↦ b l ^ 2) x_hi ≤
          (1 + ε₂) / (lam ⟨j.val - 1, by omega⟩ - lam ⟨k, hk⟩)
      else addRationalSecular lam (fun l ↦ b l ^ 2) x_hi < α⁻¹)
    (hden : α ^ 2 * ((∑ l ∈ Finset.univ.filter (· < j), b l ^ 2 / (lam l - x_hi) ^ 2) +
      b j ^ 2 / (x_ - lam j) ^ 2 +
      (∑ l ∈ Finset.univ.filter (j < ·), b l ^ 2 / (x_ - lam l) ^ 2)) < 2) :
    let μ := rankOneAddEig hlam hb hα
    let yHat := Q *ᵥ b
    let qTilde := fun i ↦ Q *ᵥ rankOneAddEigenvector lam b (μ i)
    (1 / 2 < (qTilde j ⬝ᵥ yHat) ^ 2) ∧
      ∀ i ≠ j, |qTilde i ⬝ᵥ yHat| < |qTilde j ⬝ᵥ yHat| := by
  have h1mε : 0 < 1 - ε₁ := sub_pos.mpr hε₁.2
  have hΔj : 0 < lam j - lam ⟨k, hk⟩ :=
    sub_pos.mpr (hlam (Fin.mk_lt_mk.mpr hjk))
  have hinv_lo : α⁻¹ < addRationalSecular lam (fun l ↦ b l ^ 2) x_ := by
    have h1 : α⁻¹ < ((lam j - lam ⟨k, hk⟩) / (1 - ε₁))⁻¹ :=
      inv_strictAnti₀ (div_pos hΔj h1mε) hband.1
    rw [inv_div] at h1
    exact h1.trans_le hsec_lo
  have hinv_hi : addRationalSecular lam (fun l ↦ b l ^ 2) x_hi < α⁻¹ := by
    split_ifs at hsec_hi with hj
    · have h1pε : 0 < 1 + ε₂ := by linarith
      have hΔprev : 0 < lam ⟨j.val - 1, by omega⟩ - lam ⟨k, hk⟩ :=
        sub_pos.mpr (hlam (Fin.mk_lt_mk.mpr (by omega)))
      have h1 : ((lam ⟨j.val - 1, by omega⟩ - lam ⟨k, hk⟩) / (1 + ε₂))⁻¹ < α⁻¹ :=
        inv_strictAnti₀ hα (hband.2 hj)
      rw [inv_div] at h1
      exact hsec_hi.trans_lt h1
    · exact hsec_hi
  exact (rankOneAdd_eig_interval_and_dominance hlam hb hb_unit hα hQ j hxx hx_lo hx_hi
    hinv_hi hinv_lo hden).2

/-- **Leading-eigenvector alignment shift**: if `j₁ < j₂ < k`, `α₁` lies in the `j₂`-band and
`α₂` lies in the `j₁`-band (with `ε₁, ε₂ ∈ (0, 1)`), then `α₁ < α₂` and the unique target-aligned
eigenvector shifts strictly from `j₂` at `α₁` to the more leading index `j₁ < j₂` at `α₂`. -/
theorem rankOneAdd_leading_eigenvector_alignment_shift
    {lam b : Fin n → ℝ} (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0)
    (hb_unit : ∑ l, b l ^ 2 = 1) {k : ℕ} (hk : k < n)
    {j₁ j₂ : Fin n} (hj₁₂ : j₁ < j₂) (hj₂k : j₂.val < k)
    {ε₁ ε₂ α₁ α₂ : ℝ} (hε₁ : ε₁ ∈ Set.Ioo 0 1) (hε₂ : ε₂ ∈ Set.Ioo 0 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hband₁ : IsSpectralGapBand lam k hk j₂ ε₁ ε₂ α₁)
    (hband₂ : IsSpectralGapBand lam k hk j₁ ε₁ ε₂ α₂)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {x₁_ x₁_hi : ℝ} (hx₁ : x₁_ < x₁_hi) (hx₁_lo : lam j₂ < x₁_)
    (hx₁_hi : ∀ hj : 0 < j₂.val, x₁_hi < lam ⟨j₂.val - 1, by omega⟩)
    (hsec₁_lo : (1 - ε₁) / (lam j₂ - lam ⟨k, hk⟩) ≤
      addRationalSecular lam (fun l ↦ b l ^ 2) x₁_)
    (hsec₁_hi : addRationalSecular lam (fun l ↦ b l ^ 2) x₁_hi ≤
      (1 + ε₂) / (lam ⟨j₂.val - 1, by omega⟩ - lam ⟨k, hk⟩))
    (hden₁ : α₁ ^ 2 * ((∑ l ∈ Finset.univ.filter (· < j₂), b l ^ 2 / (lam l - x₁_hi) ^ 2) +
      b j₂ ^ 2 / (x₁_ - lam j₂) ^ 2 +
      (∑ l ∈ Finset.univ.filter (j₂ < ·), b l ^ 2 / (x₁_ - lam l) ^ 2)) < 2)
    {x₂_ x₂_hi : ℝ} (hx₂ : x₂_ < x₂_hi) (hx₂_lo : lam j₁ < x₂_)
    (hx₂_hi : ∀ hj : 0 < j₁.val, x₂_hi < lam ⟨j₁.val - 1, by omega⟩)
    (hsec₂_lo : (1 - ε₁) / (lam j₁ - lam ⟨k, hk⟩) ≤
      addRationalSecular lam (fun l ↦ b l ^ 2) x₂_)
    (hsec₂_hi : if hj : 0 < j₁.val then
        addRationalSecular lam (fun l ↦ b l ^ 2) x₂_hi ≤
          (1 + ε₂) / (lam ⟨j₁.val - 1, by omega⟩ - lam ⟨k, hk⟩)
      else addRationalSecular lam (fun l ↦ b l ^ 2) x₂_hi < α₂⁻¹)
    (hden₂ : α₂ ^ 2 * ((∑ l ∈ Finset.univ.filter (· < j₁), b l ^ 2 / (lam l - x₂_hi) ^ 2) +
      b j₁ ^ 2 / (x₂_ - lam j₁) ^ 2 +
      (∑ l ∈ Finset.univ.filter (j₁ < ·), b l ^ 2 / (x₂_ - lam l) ^ 2)) < 2) :
    let μ₁ := rankOneAddEig hlam hb hα₁
    let μ₂ := rankOneAddEig hlam hb hα₂
    let yHat := Q *ᵥ b
    let qTilde₁ := fun i ↦ Q *ᵥ rankOneAddEigenvector lam b (μ₁ i)
    let qTilde₂ := fun i ↦ Q *ᵥ rankOneAddEigenvector lam b (μ₂ i)
    α₁ < α₂ ∧
      (∀ i ≠ j₂, |qTilde₁ i ⬝ᵥ yHat| < |qTilde₁ j₂ ⬝ᵥ yHat|) ∧
      (∀ i ≠ j₁, |qTilde₂ i ⬝ᵥ yHat| < |qTilde₂ j₁ ⬝ᵥ yHat|) := by
  have hj₂_pos : 0 < j₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hj₁₂
  have hj₁k : j₁.val < k := Nat.lt_trans hj₁₂ hj₂k
  have hj₁_le_prev : j₁ ≤ ⟨j₂.val - 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (by omega)
  have hnum_le : lam ⟨j₂.val - 1, by omega⟩ - lam ⟨k, hk⟩ ≤ lam j₁ - lam ⟨k, hk⟩ :=
    sub_le_sub_right (hlam.antitone hj₁_le_prev) _
  have h1mε : 0 < 1 - ε₁ := sub_pos.mpr hε₁.2
  have h1pε : 0 < 1 + ε₂ := by linarith [hε₂.1]
  have hden_le : 1 - ε₁ ≤ 1 + ε₂ := by linarith [hε₁.1, hε₂.1]
  have hnum_pos : 0 ≤ lam j₁ - lam ⟨k, hk⟩ :=
    sub_nonneg.mpr (hlam.antitone (Fin.mk_le_mk.mpr hj₁k.le))
  have hchain : (lam ⟨j₂.val - 1, by omega⟩ - lam ⟨k, hk⟩) / (1 + ε₂) ≤
      (lam j₁ - lam ⟨k, hk⟩) / (1 - ε₁) :=
    (div_le_div_of_nonneg_right hnum_le h1pε.le).trans
      (div_le_div_of_nonneg_left hnum_pos h1mε hden_le)
  have hα₁₂ : α₁ < α₂ :=
    ((hband₁.2 hj₂_pos).trans_le hchain).trans hband₂.1
  have hdom₁ := (rankOneAdd_spectralGapBand_dominance hlam hb hb_unit hk hj₂k hε₁ hε₂.1 hα₁
    hband₁ hQ hx₁ hx₁_lo hx₁_hi hsec₁_lo
    (by simp only [hj₂_pos, ↓reduceDIte]; exact hsec₁_hi) hden₁).2
  have hdom₂ := (rankOneAdd_spectralGapBand_dominance hlam hb hb_unit hk hj₁k
    hε₁ hε₂.1 hα₂ hband₂ hQ hx₂ hx₂_lo hx₂_hi hsec₂_lo hsec₂_hi hden₂).2
  exact ⟨hα₁₂, hdom₁, hdom₂⟩

end AlignmentBands

/-! ### 4. Five-Dimensional Alignment Shift Witnesses and Two-Dimensional Sharpness -/

section Witnesses

/-- **Five-dimensional non-vacuity and alignment shift witness**: for `n = 5`, `k = 3`,
`lam = ![100, 20, 4, 1, 1 / 2]`, and unit vector
`b = ![1 / 10, 1 / 10, 1 / 10, √(97 / 200), √(97 / 200)]`, increasing `α` across
`10 → 40 → 220` triggers the `j = 2 → j = 1 → j = 0` alignment shift with explicit eigenvalue
brackets `(10, 12)`, `(38, 45)`, and `(210, 230)`. -/
theorem rankOneAdd_finFive_alignment_shift_witness :
    let lam : Fin 5 → ℝ := ![100, 20, 4, 1, 1 / 2]
    let b : Fin 5 → ℝ :=
      ![1 / 10, 1 / 10, 1 / 10, Real.sqrt (97 / 200), Real.sqrt (97 / 200)]
    ∃ (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0),
      ∑ l, b l ^ 2 = 1 ∧
      let μ₁ := rankOneAddEig hlam hb (by norm_num : (0 : ℝ) < 10)
      let μ₂ := rankOneAddEig hlam hb (by norm_num : (0 : ℝ) < 40)
      let μ₃ := rankOneAddEig hlam hb (by norm_num : (0 : ℝ) < 220)
      (10 < μ₁ 2 ∧ μ₁ 2 < 12) ∧ (38 < μ₂ 1 ∧ μ₂ 1 < 45) ∧ (210 < μ₃ 0 ∧ μ₃ 0 < 230) ∧
      (∀ i : Fin 5, i ≠ 2 →
        |rankOneAddEigenvector lam b (μ₁ i) ⬝ᵥ b| <
          |rankOneAddEigenvector lam b (μ₁ 2) ⬝ᵥ b|) ∧
      (∀ i : Fin 5, i ≠ 1 →
        |rankOneAddEigenvector lam b (μ₂ i) ⬝ᵥ b| <
          |rankOneAddEigenvector lam b (μ₂ 1) ⬝ᵥ b|) ∧
      (∀ i : Fin 5, i ≠ 0 →
        |rankOneAddEigenvector lam b (μ₃ i) ⬝ᵥ b| <
          |rankOneAddEigenvector lam b (μ₃ 0) ⬝ᵥ b|) := by
  let lam : Fin 5 → ℝ := ![100, 20, 4, 1, 1 / 2]
  let b : Fin 5 → ℝ :=
    ![1 / 10, 1 / 10, 1 / 10, Real.sqrt (97 / 200), Real.sqrt (97 / 200)]
  have hlam : StrictAnti lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hb : ∀ l : Fin 5, b l ≠ 0 := by
    intro l
    fin_cases l
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · exact Real.sqrt_ne_zero'.mpr (by norm_num)
    · exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hb_sq : ∀ l : Fin 5, b l ^ 2 = (![1 / 100, 1 / 100, 1 / 100, 97 / 200, 97 / 200] l) := by
    intro l
    fin_cases l
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · simp [b, div_pow]
    · simp [b, div_pow]
  have hb_unit : ∑ l : Fin 5, b l ^ 2 = 1 := by
    simp only [Fin.sum_univ_five, hb_sq]
    norm_num
  have hsec_eval : ∀ x : ℝ,
      addRationalSecular lam (fun l ↦ b l ^ 2) x =
        (1 / 100) / (x - 100) + (1 / 100) / (x - 20) + (1 / 100) / (x - 4) +
          (97 / 200) / (x - 1) + (97 / 200) / (x - 1 / 2) := by
    intro x
    simp only [addRationalSecular_def, Fin.sum_univ_five, hb_sq]
    norm_num [lam]
  have hQ : (1 : Matrix (Fin 5) (Fin 5) ℝ)ᵀ * 1 = 1 := by simp
  have hden2 : (10 : ℝ) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < (2 : Fin 5)), b l ^ 2 / (lam l - 12) ^ 2) +
        b 2 ^ 2 / (10 - lam 2) ^ 2 +
        (∑ l ∈ Finset.univ.filter ((2 : Fin 5) < ·), b l ^ 2 / (10 - lam l) ^ 2)) < 2 := by
    have hf1 : (Finset.univ.filter (· < (2 : Fin 5))) = {0, 1} := by decide
    have hf2 : (Finset.univ.filter ((2 : Fin 5) < ·)) = {3, 4} := by decide
    rw [hf1, hf2]
    norm_num [hb_sq, lam]
  have hden1 : (40 : ℝ) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < (1 : Fin 5)), b l ^ 2 / (lam l - 45) ^ 2) +
        b 1 ^ 2 / (38 - lam 1) ^ 2 +
        (∑ l ∈ Finset.univ.filter ((1 : Fin 5) < ·), b l ^ 2 / (38 - lam l) ^ 2)) < 2 := by
    have hf1 : (Finset.univ.filter (· < (1 : Fin 5))) = {0} := by decide
    have hf2 : (Finset.univ.filter ((1 : Fin 5) < ·)) = {2, 3, 4} := by decide
    rw [hf1, hf2]
    norm_num [hb_sq, lam]
  have hden0 : (220 : ℝ) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < (0 : Fin 5)), b l ^ 2 / (lam l - 230) ^ 2) +
        b 0 ^ 2 / (210 - lam 0) ^ 2 +
        (∑ l ∈ Finset.univ.filter ((0 : Fin 5) < ·), b l ^ 2 / (210 - lam l) ^ 2)) < 2 := by
    have hf1 : (Finset.univ.filter (· < (0 : Fin 5))) = ∅ := by decide
    have hf2 : (Finset.univ.filter ((0 : Fin 5) < ·)) = {1, 2, 3, 4} := by decide
    rw [hf1, hf2]
    norm_num [hb_sq, lam]
  have hw2 := rankOneAdd_eig_interval_and_dominance hlam hb hb_unit
    (by norm_num : (0 : ℝ) < 10) hQ (2 : Fin 5) (by norm_num)
    (by norm_num [lam]) (fun _ ↦ by norm_num [lam])
    (by rw [hsec_eval]; norm_num) (by rw [hsec_eval]; norm_num) hden2
  have hw1 := rankOneAdd_eig_interval_and_dominance hlam hb hb_unit
    (by norm_num : (0 : ℝ) < 40) hQ (1 : Fin 5) (by norm_num)
    (by norm_num [lam]) (fun _ ↦ by norm_num [lam])
    (by rw [hsec_eval]; norm_num) (by rw [hsec_eval]; norm_num) hden1
  have hw0 := rankOneAdd_eig_interval_and_dominance hlam hb hb_unit
    (by norm_num : (0 : ℝ) < 220) hQ (0 : Fin 5) (by norm_num)
    (by norm_num [lam]) (fun hj ↦ absurd hj (by decide))
    (by rw [hsec_eval]; norm_num) (by rw [hsec_eval]; norm_num) hden0
  refine ⟨hlam, hb, hb_unit, hw2.1, hw1.1, hw0.1, ?_, ?_, ?_⟩
  · simpa only [Matrix.one_mulVec] using hw2.2.2
  · simpa only [Matrix.one_mulVec] using hw1.2.2
  · simpa only [Matrix.one_mulVec] using hw0.2.2

/-- **Five-dimensional spectral-gap band shift witness**: on `lam = ![100, 20, 4, 1, 1 / 2]` and
unit `b = ![1 / 10, 1 / 10, 1 / 10, √(97 / 200), √(97 / 200)]`, `Matrix.IsSpectralGapBand` with
`ε₁ = 2 / 3`, `ε₂ = 1 / 2` fires across `α₁ = 10 → α₂ = 60 → α₃ = 310`, shifting the strict
maximizer `2 → 1 → 0` via `Matrix.rankOneAdd_leading_eigenvector_alignment_shift`. -/
theorem rankOneAdd_finFive_band_shift_witness :
    let lam : Fin 5 → ℝ := ![100, 20, 4, 1, 1 / 2]
    let b : Fin 5 → ℝ :=
      ![1 / 10, 1 / 10, 1 / 10, Real.sqrt (97 / 200), Real.sqrt (97 / 200)]
    ∃ (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0),
      let μ₁ := rankOneAddEig hlam hb (by norm_num : (0 : ℝ) < 10)
      let μ₂ := rankOneAddEig hlam hb (by norm_num : (0 : ℝ) < 60)
      let μ₃ := rankOneAddEig hlam hb (by norm_num : (0 : ℝ) < 310)
      (∀ i : Fin 5, i ≠ 2 →
        |rankOneAddEigenvector lam b (μ₁ i) ⬝ᵥ b| <
          |rankOneAddEigenvector lam b (μ₁ 2) ⬝ᵥ b|) ∧
      (∀ i : Fin 5, i ≠ 1 →
        |rankOneAddEigenvector lam b (μ₂ i) ⬝ᵥ b| <
          |rankOneAddEigenvector lam b (μ₂ 1) ⬝ᵥ b|) ∧
      (∀ i : Fin 5, i ≠ 0 →
        |rankOneAddEigenvector lam b (μ₃ i) ⬝ᵥ b| <
          |rankOneAddEigenvector lam b (μ₃ 0) ⬝ᵥ b|) := by
  let lam : Fin 5 → ℝ := ![100, 20, 4, 1, 1 / 2]
  let b : Fin 5 → ℝ :=
    ![1 / 10, 1 / 10, 1 / 10, Real.sqrt (97 / 200), Real.sqrt (97 / 200)]
  have hlam : StrictAnti lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hb : ∀ l : Fin 5, b l ≠ 0 := by
    intro l
    fin_cases l
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · exact Real.sqrt_ne_zero'.mpr (by norm_num)
    · exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hb_sq : ∀ l : Fin 5, b l ^ 2 = (![1 / 100, 1 / 100, 1 / 100, 97 / 200, 97 / 200] l) := by
    intro l
    fin_cases l
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · simp [b, div_pow]
    · simp [b, div_pow]
  have hb_unit : ∑ l : Fin 5, b l ^ 2 = 1 := by
    simp only [Fin.sum_univ_five, hb_sq]
    norm_num
  have hsec_eval : ∀ x : ℝ,
      addRationalSecular lam (fun l ↦ b l ^ 2) x =
        (1 / 100) / (x - 100) + (1 / 100) / (x - 20) + (1 / 100) / (x - 4) +
          (97 / 200) / (x - 1) + (97 / 200) / (x - 1 / 2) := by
    intro x
    simp only [addRationalSecular_def, Fin.sum_univ_five, hb_sq]
    norm_num [lam]
  have hε₁ : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hε₂ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hQ : (1 : Matrix (Fin 5) (Fin 5) ℝ)ᵀ * 1 = 1 := by simp
  have hband2 : IsSpectralGapBand lam 3 (by norm_num) (2 : Fin 5) (2 / 3) (1 / 2) 10 := by
    rw [isSpectralGapBand_iff]
    refine ⟨by norm_num [lam], fun _ ↦ by norm_num [lam]⟩
  have hband1 : IsSpectralGapBand lam 3 (by norm_num) (1 : Fin 5) (2 / 3) (1 / 2) 60 := by
    rw [isSpectralGapBand_iff]
    refine ⟨by norm_num [lam], fun _ ↦ by norm_num [lam]⟩
  have hband0 : IsSpectralGapBand lam 3 (by norm_num) (0 : Fin 5) (2 / 3) (1 / 2) 310 := by
    rw [isSpectralGapBand_iff]
    refine ⟨by norm_num [lam], fun hj ↦ absurd hj (by decide)⟩
  have hden2 : (10 : ℝ) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < (2 : Fin 5)), b l ^ 2 / (lam l - 14) ^ 2) +
        b 2 ^ 2 / (19 / 2 - lam 2) ^ 2 +
        (∑ l ∈ Finset.univ.filter ((2 : Fin 5) < ·), b l ^ 2 / (19 / 2 - lam l) ^ 2)) < 2 := by
    have hf1 : (Finset.univ.filter (· < (2 : Fin 5))) = {0, 1} := by decide
    have hf2 : (Finset.univ.filter ((2 : Fin 5) < ·)) = {3, 4} := by decide
    rw [hf1, hf2]
    norm_num [hb_sq, lam]
  have hden1 : (60 : ℝ) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < (1 : Fin 5)), b l ^ 2 / (lam l - 66) ^ 2) +
        b 1 ^ 2 / (55 - lam 1) ^ 2 +
        (∑ l ∈ Finset.univ.filter ((1 : Fin 5) < ·), b l ^ 2 / (55 - lam l) ^ 2)) < 2 := by
    have hf1 : (Finset.univ.filter (· < (1 : Fin 5))) = {0} := by decide
    have hf2 : (Finset.univ.filter ((1 : Fin 5) < ·)) = {2, 3, 4} := by decide
    rw [hf1, hf2]
    norm_num [hb_sq, lam]
  have hden0 : (310 : ℝ) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < (0 : Fin 5)), b l ^ 2 / (lam l - 320) ^ 2) +
        b 0 ^ 2 / (290 - lam 0) ^ 2 +
        (∑ l ∈ Finset.univ.filter ((0 : Fin 5) < ·), b l ^ 2 / (290 - lam l) ^ 2)) < 2 := by
    have hf1 : (Finset.univ.filter (· < (0 : Fin 5))) = ∅ := by decide
    have hf2 : (Finset.univ.filter ((0 : Fin 5) < ·)) = {1, 2, 3, 4} := by decide
    rw [hf1, hf2]
    norm_num [hb_sq, lam]
  have hj1_pos : 0 < (1 : Fin 5).val := by decide
  have hj0_not_pos : ¬ 0 < (0 : Fin 5).val := by decide
  have hshift21 := rankOneAdd_leading_eigenvector_alignment_shift hlam hb hb_unit
    (k := 3) (by decide) (j₁ := 1) (j₂ := 2) (by decide) (by decide)
    hε₁ hε₂ (by norm_num) (by norm_num) hband2 hband1 hQ
    (by norm_num) (by norm_num [lam]) (fun _ ↦ by norm_num [lam])
    (by rw [hsec_eval]; norm_num [lam]) (by rw [hsec_eval]; norm_num [lam]) hden2
    (by norm_num) (by norm_num [lam]) (fun _ ↦ by norm_num [lam])
    (by rw [hsec_eval]; norm_num [lam])
    (by split_ifs; rw [hsec_eval]; norm_num [lam])
    hden1
  have hshift10 := rankOneAdd_leading_eigenvector_alignment_shift hlam hb hb_unit
    (k := 3) (by decide) (j₁ := 0) (j₂ := 1) (by decide) (by decide)
    hε₁ hε₂ (by norm_num) (by norm_num) hband1 hband0 hQ
    (by norm_num) (by norm_num [lam]) (fun _ ↦ by norm_num [lam])
    (by rw [hsec_eval]; norm_num [lam]) (by rw [hsec_eval]; norm_num [lam]) hden1
    (by norm_num) (by norm_num [lam]) (fun hj ↦ absurd hj hj0_not_pos)
    (by rw [hsec_eval]; norm_num [lam])
    (by split_ifs; rw [hsec_eval]; norm_num)
    hden0
  refine ⟨hlam, hb, ?_, ?_, ?_⟩
  · simpa only [Matrix.one_mulVec] using hshift21.2.1
  · simpa only [Matrix.one_mulVec] using hshift21.2.2
  · simpa only [Matrix.one_mulVec] using hshift10.2.2

/-- **Two-dimensional degenerate gap sharpness**: for `lam = ![2, 0]`, `b = ![1, 0]` (`b 1 = 0`),
and `α = 1`, no secular root lies in the open gap `(0, 2)`. -/
theorem rankOneAdd_finTwo_degenerate_sharpness :
    let lam : Fin 2 → ℝ := ![2, 0]
    let b : Fin 2 → ℝ := ![1, 0]
    ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      (1 : ℝ) * addRationalSecular lam (fun l ↦ b l ^ 2) x ≠ 1 := by
  intro lam b x hx
  have hsec : (1 : ℝ) * addRationalSecular lam (fun l ↦ b l ^ 2) x = 1 / (x - 2) := by
    simp [addRationalSecular_def, Fin.sum_univ_two, lam, b]
  rw [hsec]
  have hlt : (1 : ℝ) / (x - 2) < 1 := by
    linarith [div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hx.2)]
  exact hlt.ne

end Witnesses

end Matrix
