/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAlgebra
import Mathlib.Analysis.Matrix.Normed

/-!
# Finite Hermitian Cone Decomposition for Evans–Krylov

This module establishes the finite positive rank-1 cone decomposition for uniformly elliptic
Hermitian matrices (`exists_finite_hermitian_cone_decomp`): for `n ≥ 1` and `0 < lam ≤ Lam`,
there exist finitely many unit vectors `γ : Fin K → (Fin n → ℂ)` and constants `0 < c_lo ≤ c_hi`
such that every Hermitian matrix `A` with `lam I ≤ A ≤ Lam I` writes as
`A = ∑ m : Fin K, c m • (γ m)(γ m)ᴴ` with `c_lo ≤ c m ≤ c_hi`.
-/

noncomputable section

public section

open Filter Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology

namespace TauCeti.MongeAmpere

section HermitianCone

/-- Rank-1 Hermitian matrix `v vᴴ` with entries `v i * star (v j)`. -/
def rankOneMat {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

@[simp]
theorem rankOneMat_apply {n : ℕ} (v : Fin n → ℂ) (i j : Fin n) :
    rankOneMat v i j = v i * star (v j) := by rfl

theorem isHermitian_rankOneMat {n : ℕ} (v : Fin n → ℂ) : (rankOneMat v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rankOneMat_apply, RCLike.star_def, map_mul,
    Complex.conj_conj, mul_comm]

/-- Trace pairing of a rank-1 Hermitian matrix `v vᴴ` with any matrix `B`:
`tr((v vᴴ) B) = vᴴ B v`. -/
theorem trace_rankOneMat_mul {n : ℕ} (v : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (rankOneMat v * B).trace = star v ⬝ᵥ (B *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic form of a rank-1 matrix `v vᴴ` satisfies `0 ≤ Re(wᴴ (v vᴴ) w) ≤ ‖v‖₂² ‖w‖₂²`. -/
theorem quadForm_rankOneMat_bounds {n : ℕ} (v w : Fin n → ℂ) :
    0 ≤ (star w ⬝ᵥ (rankOneMat v *ᵥ w)).re ∧
      (star w ⬝ᵥ (rankOneMat v *ᵥ w)).re ≤ (star v ⬝ᵥ v).re * (star w ⬝ᵥ w).re := by
  set z : ℂ := star v ⬝ᵥ w
  have hquad : star w ⬝ᵥ (rankOneMat v *ᵥ w) = star z * z := by
    simp only [z, dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply, RCLike.star_def,
      map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  have hz_re : (star z * z).re = ‖z‖ ^ 2 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hz_re]
  refine ⟨sq_nonneg _, ?_⟩
  have hcs : ‖z‖ ^ 2 ≤ (∑ i : Fin n, ‖v i‖ ^ 2) * (∑ i : Fin n, ‖w i‖ ^ 2) := by
    have htri : ‖z‖ ≤ ∑ i : Fin n, ‖v i‖ * ‖w i‖ := by
      calc ‖∑ i : Fin n, star (v i) * w i‖
          ≤ ∑ i : Fin n, ‖star (v i) * w i‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖v i‖ * ‖w i‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]
    calc ‖z‖ ^ 2 ≤ (∑ i : Fin n, ‖v i‖ * ‖w i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i : Fin n, ‖v i‖ ^ 2) * (∑ i : Fin n, ‖w i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ ‖w i‖)
  have hsum_eq (u : Fin n → ℂ) : (star u ⬝ᵥ u).re = ∑ i : Fin n, ‖u i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsum_eq v, hsum_eq w]
  exact hcs

/-- Explicit finite family of unit vectors whose rank-1 matrices span all Hermitian `n × n`
matrices with explicit real coefficient bounds. -/
private theorem exists_hermitian_rankOne_spanning {n : ℕ} (hn : 1 ≤ n) :
    ∃ (L : ℕ) (w : Fin L → (Fin n → ℂ)) (C_sp : ℝ),
      1 ≤ L ∧ 0 < C_sp ∧ (∀ r, (star (w r) ⬝ᵥ w r).re = 1) ∧
      ∀ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian →
        ∃ α : Fin L → ℝ,
          (∀ r, |α r| ≤ C_sp * ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖) ∧
          H = ∑ r : Fin L, (α r : ℂ) • rankOneMat (w r) := by
  let ι₀ := Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)
  let e : ι₀ ≃ Fin (Fintype.card ι₀) := Fintype.equivFin ι₀
  let L := Fintype.card ι₀
  have hL : 1 ≤ L := by
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Fintype.card_pos
  let eVec (i : Fin n) : Fin n → ℂ := Pi.single i (1 : ℂ)
  let uVec : ι₀ → (Fin n → ℂ) := fun idx ↦
    match idx with
    | Sum.inl i => eVec i
    | Sum.inr (Sum.inl (i, j)) =>
        if i = j then eVec i
        else ((Real.sqrt 2)⁻¹ : ℂ) • (eVec i + eVec j)
    | Sum.inr (Sum.inr (i, j)) =>
        if i = j then eVec i
        else ((Real.sqrt 2)⁻¹ : ℂ) • (eVec i - Complex.I • eVec j)
  have hunit (idx : ι₀) : (star (uVec idx) ⬝ᵥ uVec idx).re = 1 := by
    have hnorm_single (i : Fin n) : (star (eVec i) ⬝ᵥ eVec i).re = 1 := by
      have h : star (eVec i) ⬝ᵥ eVec i = 1 := by
        simp [eVec, dotProduct, Pi.single_apply]
      rw [h, Complex.one_re]
    rcases idx with i | ⟨⟨i, j⟩ | ⟨i, j⟩⟩
    · exact hnorm_single i
    · dsimp only [uVec]
      split_ifs with hij
      · exact hnorm_single i
      · have hdot : star (((Real.sqrt 2)⁻¹ : ℂ) • (eVec i + eVec j)) ⬝ᵥ
            (((Real.sqrt 2)⁻¹ : ℂ) • (eVec i + eVec j)) = 1 := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            RCLike.star_def, map_mul, map_add, map_inv₀, Complex.conj_ofReal]
          have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
            norm_num
          have hsum : ∑ k : Fin n,
              (((Real.sqrt 2 : ℂ))⁻¹ *
                (starRingEnd ℂ (eVec i k) + starRingEnd ℂ (eVec j k))) *
              (((Real.sqrt 2 : ℂ))⁻¹ * (eVec i k + eVec j k)) =
              (2 : ℂ)⁻¹ * ∑ k : Fin n,
                (starRingEnd ℂ (eVec i k) + starRingEnd ℂ (eVec j k)) *
                (eVec i k + eVec j k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc (((Real.sqrt 2 : ℂ))⁻¹ *
                  (starRingEnd ℂ (eVec i k) + starRingEnd ℂ (eVec j k))) *
                (((Real.sqrt 2 : ℂ))⁻¹ * (eVec i k + eVec j k))
                = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) *
                  ((starRingEnd ℂ (eVec i k) + starRingEnd ℂ (eVec j k)) *
                    (eVec i k + eVec j k)) := by ring
              _ = _ := by rw [hsq]
          rw [hsum]
          have h2 : ∑ k : Fin n,
              (starRingEnd ℂ (eVec i k) + starRingEnd ℂ (eVec j k)) *
              (eVec i k + eVec j k) = 2 := by
            simp only [eVec, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib]
            have hcross1 : ∑ k : Fin n,
                starRingEnd ℂ (if k = i then (1 : ℂ) else 0) *
                  (if k = j then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                by_cases hk : k = i
                · subst hk; simp [hij]
                · simp [hk]
            have hcross2 : ∑ k : Fin n,
                starRingEnd ℂ (if k = j then (1 : ℂ) else 0) *
                  (if k = i then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                by_cases hk : k = j
                · subst hk; simp [Ne.symm hij]
                · simp [hk]
            have hd1 : ∑ k : Fin n,
                starRingEnd ℂ (if k = i then (1 : ℂ) else 0) *
                  (if k = i then (1 : ℂ) else 0) = 1 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            have hd2 : ∑ k : Fin n,
                starRingEnd ℂ (if k = j then (1 : ℂ) else 0) *
                  (if k = j then (1 : ℂ) else 0) = 1 := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [hkj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [hd1, hd2, hcross1, hcross2]; ring
          rw [h2]; norm_num
        rw [hdot, Complex.one_re]
    · dsimp only [uVec]
      split_ifs with hij
      · exact hnorm_single i
      · have hdot : star (((Real.sqrt 2)⁻¹ : ℂ) • (eVec i - Complex.I • eVec j)) ⬝ᵥ
            (((Real.sqrt 2)⁻¹ : ℂ) • (eVec i - Complex.I • eVec j)) = 1 := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            RCLike.star_def, map_mul, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
          have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
            norm_num
          have hsum : ∑ k : Fin n,
              (((Real.sqrt 2 : ℂ))⁻¹ *
                (starRingEnd ℂ (eVec i k) - -Complex.I * starRingEnd ℂ (eVec j k))) *
              (((Real.sqrt 2 : ℂ))⁻¹ * (eVec i k - Complex.I * eVec j k)) =
              (2 : ℂ)⁻¹ * ∑ k : Fin n,
                (starRingEnd ℂ (eVec i k) + Complex.I * starRingEnd ℂ (eVec j k)) *
                (eVec i k - Complex.I * eVec j k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc (((Real.sqrt 2 : ℂ))⁻¹ *
                  (starRingEnd ℂ (eVec i k) - -Complex.I * starRingEnd ℂ (eVec j k))) *
                (((Real.sqrt 2 : ℂ))⁻¹ * (eVec i k - Complex.I * eVec j k))
                = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) *
                  ((starRingEnd ℂ (eVec i k) + Complex.I * starRingEnd ℂ (eVec j k)) *
                    (eVec i k - Complex.I * eVec j k)) := by ring
              _ = _ := by rw [hsq]
          rw [hsum]
          have h2 : ∑ k : Fin n,
              (starRingEnd ℂ (eVec i k) + Complex.I * starRingEnd ℂ (eVec j k)) *
              (eVec i k - Complex.I * eVec j k) = 2 := by
            have hterm (k : Fin n) :
                (starRingEnd ℂ (eVec i k) + Complex.I * starRingEnd ℂ (eVec j k)) *
                (eVec i k - Complex.I * eVec j k) =
                (if k = i then (1 : ℂ) else 0) + (if k = j then (1 : ℂ) else 0) := by
              by_cases hki : k = i
              · subst hki; simp [eVec, hij]
              · by_cases hkj : k = j
                · subst hkj; simp [eVec, Ne.symm hij]
                · simp [eVec, hki, hkj]
            simp_rw [hterm]
            rw [Finset.sum_add_distrib]
            simp; norm_num
          rw [h2]; norm_num
        rw [hdot, Complex.one_re]
  refine ⟨L, fun r ↦ uVec (e.symm r), 4, hL, by norm_num, fun r ↦ hunit (e.symm r),
    fun H hH ↦ ?_⟩
  let α₀ : ι₀ → ℝ := fun idx ↦
    match idx with
    | Sum.inl i =>
        (H i i).re -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ((H i j).re + (H i j).im)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), ((H j i).re + (H j i).im))
    | Sum.inr (Sum.inl (i, j)) => if i < j then 2 * (H i j).re else 0
    | Sum.inr (Sum.inr (i, j)) => if i < j then 2 * (H i j).im else 0
  refine ⟨fun r ↦ α₀ (e.symm r), ?_, ?_⟩
  · intro r
    set N : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖
    have hN_term (a b : Fin n) : ‖H a b‖ ≤ N := by
      have h1 : ‖H a b‖ ≤ ∑ j : Fin n, ‖H a j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (H a j)) (Finset.mem_univ b)
      have h2 : ∑ j : Fin n, ‖H a j‖ ≤ N :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (H i j))
          (Finset.mem_univ a)
      exact h1.trans h2
    have hN_nn : 0 ≤ N :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    dsimp only
    rcases e.symm r with i | ⟨⟨i, j⟩ | ⟨i, j⟩⟩
    · dsimp only [α₀]
      have h3 : |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), ((H j i).re + (H j i).im)| ≤
          2 * N := by
        calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
              |(H j i).re + (H j i).im| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), (2 * ‖H j i‖) :=
              Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans (by
                linarith [Complex.abs_re_le_norm (H j i), Complex.abs_im_le_norm (H j i)])
          _ ≤ ∑ j : Fin n, (2 * ‖H j i‖) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun j _ _ ↦ by positivity
          _ = 2 * ∑ j : Fin n, ‖H j i‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * N := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact Finset.sum_le_sum fun j _ ↦
                Finset.single_le_sum (fun b _ ↦ norm_nonneg (H j b)) (Finset.mem_univ i)
      have h12 : |(H i i).re| +
          |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ((H i j).re + (H i j).im)| ≤
            2 * N := by
        have hsum_le : ‖H i i‖ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖H i j‖ ≤
            ∑ j : Fin n, ‖H i j‖ := by
          have hi_not : i ∉ Finset.univ.filter (fun j : Fin n ↦ i < j) := by simp
          rw [← Finset.sum_insert (f := fun j ↦ ‖H i j‖) hi_not]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ norm_nonneg _
        have h2' :
            |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ((H i j).re + (H i j).im)| ≤
              2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖H i j‖ := by
          calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
                |(H i j).re + (H i j).im| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (2 * ‖H i j‖) :=
                Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans (by
                  linarith [Complex.abs_re_le_norm (H i j), Complex.abs_im_le_norm (H i j)])
            _ = _ := (Finset.mul_sum _ _ _).symm
        have hrow : ∑ j : Fin n, ‖H i j‖ ≤ N :=
          Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (H a b))
            (Finset.mem_univ i)
        linarith [Complex.abs_re_le_norm (H i i), norm_nonneg (H i i)]
      have htri : |(H i i).re -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ((H i j).re + (H i j).im)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), ((H j i).re + (H j i).im))| ≤
          |(H i i).re| +
            |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ((H i j).re + (H i j).im)| +
            |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), ((H j i).re + (H j i).im)| := by
        have ha := abs_sub
          ((H i i).re - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
            ((H i j).re + (H i j).im))
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), ((H j i).re + (H j i).im))
        have hb := abs_sub (H i i).re
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ((H i j).re + (H i j).im))
        linarith
      linarith
    · dsimp only [α₀]
      split_ifs
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [(Complex.abs_re_le_norm (H i j)).trans (hN_term i j), hN_nn]
      · rw [abs_zero]; positivity
    · dsimp only [α₀]
      split_ifs
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [(Complex.abs_im_le_norm (H i j)).trans (hN_term i j), hN_nn]
      · rw [abs_zero]; positivity
  · rw [Equiv.sum_comp e.symm (fun idx ↦ (α₀ idx : ℂ) • rankOneMat (uVec idx))]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    change H a b =
      ∑ idx : Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n),
        (α₀ idx : ℂ) * rankOneMat (uVec idx) a b
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hsum1 : ∑ i : Fin n, (α₀ (Sum.inl i) : ℂ) * rankOneMat (uVec (Sum.inl i)) a b =
        if a = b then (α₀ (Sum.inl a) : ℂ) else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp [uVec, eVec, rankOneMat_apply]
        · intro i _ hia; simp [uVec, eVec, rankOneMat_apply, Ne.symm hia]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ ↦ by
          by_cases hia : a = i
          · subst hia; simp [uVec, eVec, rankOneMat_apply, Ne.symm hab]
          · simp [uVec, eVec, rankOneMat_apply, hia]
    have hsum2_term (i j : Fin n) :
        (α₀ (Sum.inr (Sum.inl (i, j))) : ℂ) * rankOneMat (uVec (Sum.inr (Sum.inl (i, j)))) a b =
          if i < j then ((H i j).re : ℂ) *
            ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0)) *
            ((if b = i then (1 : ℂ) else 0) + (if b = j then (1 : ℂ) else 0))
          else 0 := by
      dsimp only [α₀, uVec]
      by_cases hij : i < j
      · have hne : i ≠ j := ne_of_lt hij
        simp only [hij, hne, ↓reduceIte]
        simp only [eVec, rankOneMat_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          RCLike.star_def, map_mul, map_add, map_inv₀, Complex.conj_ofReal, Pi.single_apply,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hconj1 (x : Fin n) (y : Fin n) :
            starRingEnd ℂ (if x = y then (1 : ℂ) else 0) = if x = y then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hconj1 b i, hconj1 b j]
        calc (2 : ℂ) * ((H i j).re : ℂ) *
              (((Real.sqrt 2 : ℂ))⁻¹ * ((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
                (((Real.sqrt 2 : ℂ))⁻¹ * ((if b = i then 1 else 0) + (if b = j then 1 else 0))))
            = (2 * (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹)) *
                (((H i j).re : ℂ) * ((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
                  ((if b = i then 1 else 0) + (if b = j then 1 else 0))) := by ring
          _ = _ := by rw [hsq]; norm_num
      · simp only [hij, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    have hsum3_term (i j : Fin n) :
        (α₀ (Sum.inr (Sum.inr (i, j))) : ℂ) * rankOneMat (uVec (Sum.inr (Sum.inr (i, j)))) a b =
          if i < j then ((H i j).im : ℂ) *
            ((if a = i then (1 : ℂ) else 0) - Complex.I * (if a = j then (1 : ℂ) else 0)) *
            ((if b = i then (1 : ℂ) else 0) + Complex.I * (if b = j then (1 : ℂ) else 0))
          else 0 := by
      dsimp only [α₀, uVec]
      by_cases hij : i < j
      · have hne : i ≠ j := ne_of_lt hij
        simp only [hij, hne, ↓reduceIte]
        simp only [eVec, rankOneMat_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          RCLike.star_def, map_mul, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I,
          Pi.single_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hconj1 (x : Fin n) (y : Fin n) :
            starRingEnd ℂ (if x = y then (1 : ℂ) else 0) = if x = y then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hconj1 b i, hconj1 b j]
        calc (2 : ℂ) * ((H i j).im : ℂ) *
              (((Real.sqrt 2 : ℂ))⁻¹ *
                  ((if a = i then 1 else 0) - Complex.I * (if a = j then 1 else 0)) *
                (((Real.sqrt 2 : ℂ))⁻¹ *
                  ((if b = i then 1 else 0) - -Complex.I * (if b = j then 1 else 0))))
            = (2 * (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹)) *
                (((H i j).im : ℂ) *
                  ((if a = i then 1 else 0) - Complex.I * (if a = j then 1 else 0)) *
                  ((if b = i then 1 else 0) + Complex.I * (if b = j then 1 else 0))) := by ring
          _ = _ := by rw [hsq]; norm_num
      · simp only [hij, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    rw [hsum1]
    simp_rw [hsum2_term, hsum3_term]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [ne_of_lt hab, ↓reduceIte, zero_add]
      have hs2 : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then ((H i j).re : ℂ) *
            ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0)) *
            ((if b = i then (1 : ℂ) else 0) + (if b = j then (1 : ℂ) else 0))
          else 0) = ((H a b).re : ℂ) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [hab, ne_of_lt hab, ne_of_gt hab]
          · intro j _ hjb
            by_cases haj : a < j
            · simp only [haj, ↓reduceIte, ne_of_gt hab, hjb.symm, add_zero, mul_zero]
            · simp only [haj, ↓reduceIte]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            by_cases haj : a = j
            · subst j
              have hbi : b ≠ i := ne_of_gt (hij.trans hab)
              have hba' : b ≠ a := ne_of_gt hab
              simp [hbi, hba']
            · simp [Ne.symm hia, haj]
          · simp only [hij, ↓reduceIte]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hs3 : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then ((H i j).im : ℂ) *
            ((if a = i then (1 : ℂ) else 0) - Complex.I * (if a = j then (1 : ℂ) else 0)) *
            ((if b = i then (1 : ℂ) else 0) + Complex.I * (if b = j then (1 : ℂ) else 0))
          else 0) = ((H a b).im : ℂ) * Complex.I := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [hab, ne_of_lt hab, ne_of_gt hab]
          · intro j _ hjb
            by_cases haj : a < j
            · simp only [haj, ↓reduceIte, ne_of_gt hab, hjb.symm, mul_zero, add_zero]
            · simp only [haj, ↓reduceIte]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            by_cases haj : a = j
            · subst j
              have hbi : b ≠ i := ne_of_gt (hij.trans hab)
              have hba' : b ≠ a := ne_of_gt hab
              simp [hbi, hba']
            · simp [Ne.symm hia, haj]
          · simp only [hij, ↓reduceIte]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hs2, hs3, Complex.re_add_im]
    · simp only [↓reduceIte]
      have hdiag_im : (H a a).im = 0 := by
        have h1 := congrFun (congrFun hH.eq a) a
        simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h1
        exact Complex.conj_eq_iff_im.mp h1
      have hHaa : H a a = ((H a a).re : ℂ) :=
        Complex.ext (by simp) (by simp [hdiag_im])
      have hcomb : ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then ((H i j).re : ℂ) *
                ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0)) *
                ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0))
              else 0) +
             (if i < j then ((H i j).im : ℂ) *
                ((if a = i then (1 : ℂ) else 0) - Complex.I * (if a = j then (1 : ℂ) else 0)) *
                ((if a = i then (1 : ℂ) else 0) + Complex.I * (if a = j then (1 : ℂ) else 0))
              else 0)) =
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a < j),
              ((H a j).re + (H a j).im) : ℝ) : ℂ) +
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < a),
              ((H j a).re + (H j a).im) : ℝ) : ℂ) := by
        have hterm (i j : Fin n) :
            (if i < j then ((H i j).re : ℂ) *
                ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0)) *
                ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0))
              else 0) +
            (if i < j then ((H i j).im : ℂ) *
                ((if a = i then (1 : ℂ) else 0) - Complex.I * (if a = j then (1 : ℂ) else 0)) *
                ((if a = i then (1 : ℂ) else 0) + Complex.I * (if a = j then (1 : ℂ) else 0))
              else 0) =
            (if i = a ∧ a < j then (((H a j).re + (H a j).im : ℝ) : ℂ) else 0) +
            (if j = a ∧ i < a then (((H i a).re + (H i a).im : ℝ) : ℂ) else 0) := by
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            by_cases hia : i = a
            · subst i
              have hne : a ≠ j := ne_of_lt hij
              simp [hij, hne]
            · by_cases hja : j = a
              · subst j
                have hne : a ≠ i := ne_of_gt hij
                simp only [hij, hia, hne, ↓reduceIte, mul_one, lt_self_iff_false, and_false,
                  true_and, Complex.ofReal_add, zero_add]
                rw [zero_sub, mul_assoc, neg_mul, Complex.I_mul_I]; ring
              · simp [hia, hja, Ne.symm hia, Ne.symm hja]
          · have h1 : ¬ (i = a ∧ a < j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm ▸ h2)
            have h2 : ¬ (j = a ∧ i < a) := fun ⟨h1, h2⟩ ↦ hij (h1.symm ▸ h2)
            simp only [hij, h1, h2, ↓reduceIte, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single a]
          · rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum,
              ← Finset.sum_add_distrib]
            simp only [true_and, Finset.sum_filter, Complex.ofReal_add]
          · intro i _ hia; simp [hia]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · rw [Finset.sum_comm, Finset.sum_eq_single a]
          · rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum,
              ← Finset.sum_add_distrib]
            simp only [true_and, Finset.sum_filter, Complex.ofReal_add]
          · intro j _ hja; simp [hja]
          · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [← add_assoc, add_assoc (α₀ (Sum.inl a) : ℂ)]
      have hjoin :
          (∑ i : Fin n, ∑ j : Fin n,
              if i < j then ((H i j).re : ℂ) *
                ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0)) *
                ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0))
              else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
              if i < j then ((H i j).im : ℂ) *
                ((if a = i then (1 : ℂ) else 0) - Complex.I * (if a = j then (1 : ℂ) else 0)) *
                ((if a = i then (1 : ℂ) else 0) + Complex.I * (if a = j then (1 : ℂ) else 0))
              else 0) =
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a < j),
              ((H a j).re + (H a j).im) : ℝ) : ℂ) +
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < a),
              ((H j a).re + (H j a).im) : ℝ) : ℂ) := by
        simpa only [Finset.sum_add_distrib] using hcomb
      rw [hjoin]
      dsimp only [α₀]
      conv_lhs => rw [hHaa]
      push_cast; ring
    · simp only [ne_of_gt hba, ↓reduceIte, zero_add]
      have hs2 : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then ((H i j).re : ℂ) *
            ((if a = i then (1 : ℂ) else 0) + (if a = j then (1 : ℂ) else 0)) *
            ((if b = i then (1 : ℂ) else 0) + (if b = j then (1 : ℂ) else 0))
          else 0) = ((H b a).re : ℂ) := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [hba, ne_of_lt hba, ne_of_gt hba]
          · intro j _ hja
            by_cases hbj : b < j
            · simp only [hbj, ↓reduceIte, ne_of_gt hba, hja.symm, add_zero, mul_zero, zero_mul]
            · simp only [hbj, ↓reduceIte]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro i _ hib
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            by_cases hbj : b = j
            · subst j
              have hai : a ≠ i := ne_of_gt (hij.trans hba)
              have hab' : a ≠ b := ne_of_gt hba
              simp [hai, hab']
            · simp [Ne.symm hib, hbj]
          · simp only [hij, ↓reduceIte]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have hs3 : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then ((H i j).im : ℂ) *
            ((if a = i then (1 : ℂ) else 0) - Complex.I * (if a = j then (1 : ℂ) else 0)) *
            ((if b = i then (1 : ℂ) else 0) + Complex.I * (if b = j then (1 : ℂ) else 0))
          else 0) = -(((H b a).im : ℂ) * Complex.I) := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [hba, ne_of_lt hba, ne_of_gt hba]
          · intro j _ hja
            by_cases hbj : b < j
            · simp only [hbj, ↓reduceIte, ne_of_gt hba, hja.symm, mul_zero, sub_zero, zero_mul]
            · simp only [hbj, ↓reduceIte]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro i _ hib
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            by_cases hbj : b = j
            · subst j
              have hai : a ≠ i := ne_of_gt (hij.trans hba)
              have hab' : a ≠ b := ne_of_gt hba
              simp [hai, hab']
            · simp [Ne.symm hib, hbj]
          · simp only [hij, ↓reduceIte]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hs2, hs3]
      have hconj : H a b = starRingEnd ℂ (H b a) := by
        have h1 := congrFun (congrFun hH.eq a) b
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using h1.symm
      rw [hconj]
      conv_lhs => rw [← Complex.re_add_im (H b a)]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring

/-- **Finite Hermitian cone decomposition.** For every dimension `n ≥ 1` and ellipticity bounds
`0 < lam ≤ Lam`, there exist a finite family of unit vectors `γ : Fin K → (Fin n → ℂ)` (`K ≥ 1`)
and constants `0 < c_lo ≤ c_hi` such that every Hermitian `n × n` matrix `A` satisfying
`lam ‖v‖² ≤ Re(vᴴ A v) ≤ Lam ‖v‖²` writes as
`A = ∑ m : Fin K, c m • (γ m)(γ m)ᴴ` with `c_lo ≤ c m ≤ c_hi` for every `m`. -/
theorem exists_finite_hermitian_cone_decomp {n : ℕ} (hn : 1 ≤ n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (K : ℕ) (γ : Fin K → (Fin n → ℂ)) (c_lo c_hi : ℝ),
      1 ≤ K ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧
      (∀ m, (star (γ m) ⬝ᵥ γ m).re = 1) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian →
        (∀ v : Fin n → ℂ,
          lam * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧
            (star v ⬝ᵥ (A *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re) →
        ∃ c : Fin K → ℝ,
          (∀ m, c_lo ≤ c m ∧ c m ≤ c_hi) ∧
          A = ∑ m : Fin K, (c m : ℂ) • rankOneMat (γ m) := by
  obtain ⟨L, w, C_sp, hL, hCsp, hw_unit, hw_span⟩ := exists_hermitian_rankOne_spanning hn
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  set S_half : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {B | B.IsHermitian ∧ ∀ v : Fin n → ℂ,
      (lam / 2) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re ∧
        (star v ⬝ᵥ (B *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re}
  have hS_closed : IsClosed S_half := by
    have hentry (i j : Fin n) : Continuous (fun B : Matrix (Fin n) (Fin n) ℂ ↦ B i j) :=
      ((continuous_apply j).comp (continuous_apply i) :
        Continuous fun B : Fin n → Fin n → ℂ ↦ B i j)
    have h1 : IsClosed {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian} := by
      have heq : {B : Matrix (Fin n) (Fin n) ℂ | B.IsHermitian} =
          ⋂ i : Fin n, ⋂ j : Fin n, {B | star (B j i) = B i j} := by
        ext B
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro h i j; exact congrFun (congrFun h.eq i) j
        · intro h; ext i j; exact h i j
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
      exact isClosed_eq (continuous_star.comp (hentry j i)) (hentry i j)
    have h2 : IsClosed {B : Matrix (Fin n) (Fin n) ℂ | ∀ v : Fin n → ℂ,
        (lam / 2) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re ∧
          (star v ⬝ᵥ (B *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re} := by
      have heq : {B : Matrix (Fin n) (Fin n) ℂ | ∀ v : Fin n → ℂ,
          (lam / 2) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re ∧
            (star v ⬝ᵥ (B *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re} =
          ⋂ v : Fin n → ℂ,
            ({B | (lam / 2) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re} ∩
              {B | (star v ⬝ᵥ (B *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re}) := by
        ext B; simp
      rw [heq]
      refine isClosed_iInter fun v ↦ ?_
      have hq_cont : Continuous fun B : Matrix (Fin n) (Fin n) ℂ ↦
          (star v ⬝ᵥ (B *ᵥ v)).re := by
        have hfun : (fun B : Matrix (Fin n) (Fin n) ℂ ↦ (star v ⬝ᵥ (B *ᵥ v)).re) =
            fun B ↦ ∑ i : Fin n, ∑ j : Fin n, (star (v i) * B i j * v j).re := by
          funext B
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            congr 1; ring
        rw [hfun]
        refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
        exact Complex.continuous_re.comp
          ((continuous_const.mul (hentry i j)).mul continuous_const)
      exact (isClosed_le continuous_const hq_cont).inter (isClosed_le hq_cont continuous_const)
    exact h1.inter h2
  have hS_bdd : Bornology.IsBounded S_half := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin n) (Fin n) ℂ)]
    refine ⟨4 * Lam, fun B hB ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right]
    rw [Matrix.norm_le_iff (by linarith)]
    intro i j
    have hquad_le (v : Fin n → ℂ) : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re ∧
        (star v ⬝ᵥ (B *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re := by
      have hvv : 0 ≤ (star v ⬝ᵥ v).re := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        exact Finset.sum_nonneg fun k _ ↦ by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          positivity
      exact ⟨le_trans (mul_nonneg (by linarith) hvv) (hB.2 v).1, (hB.2 v).2⟩
    have hpol (c : ℂ) (hc : ‖c‖ = 1) :
        |(c * B i j).re| ≤ 2 * Lam := by
      let eVec (a : Fin n) : Fin n → ℂ := Pi.single a (1 : ℂ)
      let v : Fin n → ℂ := eVec i + c • eVec j
      let vm : Fin n → ℂ := eVec i - c • eVec j
      have hnorm_v (s : ℂ) (hs : ‖s‖ = 1) :
          (star (eVec i + s • eVec j) ⬝ᵥ (eVec i + s • eVec j)).re ≤ 4 := by
        have hsum : (star (eVec i + s • eVec j) ⬝ᵥ (eVec i + s • eVec j)).re =
            ∑ k : Fin n, ‖(eVec i + s • eVec j) k‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hsum]
        have hle_k (k : Fin n) :
            ‖(eVec i + s • eVec j) k‖ ^ 2 ≤ 2 * (‖eVec i k‖ ^ 2 + ‖eVec j k‖ ^ 2) := by
          have htri : ‖(eVec i + s • eVec j) k‖ ≤ ‖eVec i k‖ + ‖eVec j k‖ := by
            simpa [Pi.add_apply, Pi.smul_apply, norm_mul, hs] using
              norm_add_le (eVec i k) (s • eVec j k)
          nlinarith [sq_nonneg (‖eVec i k‖ - ‖eVec j k‖), norm_nonneg ((eVec i + s • eVec j) k)]
        calc _ ≤ ∑ k : Fin n, 2 * (‖eVec i k‖ ^ 2 + ‖eVec j k‖ ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ hle_k k
          _ = 2 * ((∑ k : Fin n, ‖eVec i k‖ ^ 2) + (∑ k : Fin n, ‖eVec j k‖ ^ 2)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = 4 := by
              have hs1 (a : Fin n) : ∑ k : Fin n, ‖eVec a k‖ ^ 2 = 1 := by
                rw [Finset.sum_eq_single a]
                · simp [eVec]
                · intro k _ hka; simp [eVec, hka]
                · intro ha; exact absurd (Finset.mem_univ a) ha
              rw [hs1 i, hs1 j]; norm_num
      have hdiff_id :
          (star v ⬝ᵥ (B *ᵥ v)).re - (star vm ⬝ᵥ (B *ᵥ vm)).re = 4 * (c * B i j).re := by
        have hBji : B j i = starRingEnd ℂ (B i j) := by
          have h := congrFun (congrFun hB.1.eq j) i
          simpa [Matrix.conjTranspose_apply, RCLike.star_def] using h.symm
        have hcalc (s : ℂ) :
            star (eVec i + s • eVec j) ⬝ᵥ (B *ᵥ (eVec i + s • eVec j)) =
              B i i + s * B i j + starRingEnd ℂ s * B j i + (starRingEnd ℂ s * s) * B j j := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, RCLike.star_def, map_add, map_mul, eVec, Pi.single_apply]
          have hterm (k : Fin n) :
              (starRingEnd ℂ (if k = i then (1 : ℂ) else 0) +
                starRingEnd ℂ s * starRingEnd ℂ (if k = j then (1 : ℂ) else 0)) *
              ∑ l : Fin n, B k l * ((if l = i then (1 : ℂ) else 0) +
                s * (if l = j then (1 : ℂ) else 0)) =
              (if k = i then (1 : ℂ) else 0) * (B k i + s * B k j) +
              (if k = j then (1 : ℂ) else 0) * (starRingEnd ℂ s * B k i +
                starRingEnd ℂ s * s * B k j) := by
            have hinner : ∑ l : Fin n, B k l *
                ((if l = i then (1 : ℂ) else 0) + s * (if l = j then (1 : ℂ) else 0)) =
                B k i + s * B k j := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_eq_single i]
                · simp
                · intro l _ hli; simp [hli]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · rw [Finset.sum_eq_single j]
                · simp; ring
                · intro l _ hlj; simp [hlj]
                · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [hinner]
            have hci : starRingEnd ℂ (if k = i then (1 : ℂ) else 0) = if k = i then 1 else 0 := by
              split_ifs <;> simp
            have hcj : starRingEnd ℂ (if k = j then (1 : ℂ) else 0) = if k = j then 1 else 0 := by
              split_ifs <;> simp
            rw [hci, hcj]; ring
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        have hvm : vm = eVec i + (-c) • eVec j := by
          ext k; simp [vm, sub_eq_add_neg]
        rw [show v = eVec i + c • eVec j from rfl, hvm, hcalc c, hcalc (-c)]
        simp only [map_neg, neg_mul, mul_neg, neg_neg, Complex.add_re, Complex.neg_re, hBji]
        have hconj_re : (starRingEnd ℂ c * starRingEnd ℂ (B i j)).re = (c * B i j).re := by
          rw [← map_mul, Complex.conj_re]
        linarith
      have hv_hi : (star v ⬝ᵥ (B *ᵥ v)).re ≤ 4 * Lam :=
        (hquad_le v).2.trans (by nlinarith [hnorm_v c hc, hlam, hlamLam])
      have hvm_hi : (star vm ⬝ᵥ (B *ᵥ vm)).re ≤ 4 * Lam := by
        have hvm : vm = eVec i + (-c) • eVec j := by
          ext k; simp [vm, sub_eq_add_neg]
        exact (hquad_le vm).2.trans (by
          rw [hvm]; nlinarith [hnorm_v (-c) (by simpa using hc), hlam, hlamLam])
      rw [abs_le]
      constructor <;> linarith [(hquad_le v).1, (hquad_le vm).1]
    have hre := hpol 1 (by simp)
    have him := hpol (-Complex.I) (by simp)
    simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at hre him
    calc ‖B i j‖ ≤ |(B i j).re| + |(B i j).im| := Complex.norm_le_abs_re_add_abs_im (B i j)
      _ ≤ 4 * Lam := by linarith
  have hS_compact : IsCompact S_half :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  set δ₀ : ℝ := lam / (4 * (L : ℝ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  set η : ℝ := δ₀ / (2 * C_sp * ((n : ℝ) ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  have hloc (B₀ : Matrix (Fin n) (Fin n) ℂ) (hB₀ : B₀ ∈ S_half) :
      ∃ u : Fin n → (Fin n → ℂ),
        (∀ k, (star (u k) ⬝ᵥ u k).re = 1) ∧
        ∀ B ∈ S_half, B ∈ ball B₀ η →
          ∃ (μ : Fin n → ℝ) (β : Fin L → ℝ),
            (∀ k, 0 ≤ μ k ∧ μ k ≤ Lam) ∧
            (∀ r, 0 ≤ β r ∧ β r ≤ 2 * δ₀) ∧
            B = (∑ k : Fin n, (μ k : ℂ) • rankOneMat (u k)) +
              ∑ r : Fin L, (β r : ℂ) • rankOneMat (w r) := by
    let P_sum : Matrix (Fin n) (Fin n) ℂ := ∑ r : Fin L, (δ₀ : ℂ) • rankOneMat (w r)
    let D₀ : Matrix (Fin n) (Fin n) ℂ := B₀ - P_sum
    have hP_herm : P_sum.IsHermitian := by
      ext i j
      simp only [P_sum, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      exact congrFun (congrFun (isHermitian_rankOneMat (w r)).eq i) j
    have hD_herm : D₀.IsHermitian := hB₀.1.sub hP_herm
    have hD_quad (v : Fin n → ℂ) :
        (lam / 4) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (D₀ *ᵥ v)).re ∧
          (star v ⬝ᵥ (D₀ *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re := by
      have hP_q : (star v ⬝ᵥ (P_sum *ᵥ v)).re =
          ∑ r : Fin L, δ₀ * (star v ⬝ᵥ (rankOneMat (w r) *ᵥ v)).re := by
        simp only [P_sum, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hP_lo : 0 ≤ (star v ⬝ᵥ (P_sum *ᵥ v)).re := by
        rw [hP_q]
        exact Finset.sum_nonneg fun r _ ↦
          mul_nonneg hδ₀_pos.le (quadForm_rankOneMat_bounds (w r) v).1
      have hP_hi : (star v ⬝ᵥ (P_sum *ᵥ v)).re ≤ (lam / 4) * (star v ⬝ᵥ v).re := by
        rw [hP_q]
        calc _ ≤ ∑ _r : Fin L, δ₀ * (star v ⬝ᵥ v).re := by
              refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ hδ₀_pos.le
              have hb := (quadForm_rankOneMat_bounds (w r) v).2
              rw [hw_unit r, one_mul] at hb; exact hb
          _ = (L : ℝ) * (δ₀ * (star v ⬝ᵥ v).re) := by simp
          _ = (lam / 4) * (star v ⬝ᵥ v).re := by dsimp only [δ₀]; field_simp [hL_pos.ne']
      have hsub_q : (star v ⬝ᵥ (D₀ *ᵥ v)).re =
          (star v ⬝ᵥ (B₀ *ᵥ v)).re - (star v ⬝ᵥ (P_sum *ᵥ v)).re := by
        simp [D₀, Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub_q]
      exact ⟨by linarith [(hB₀.2 v).1], by linarith [(hB₀.2 v).2]⟩
    let U : Matrix (Fin n) (Fin n) ℂ := (hD_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let u : Fin n → (Fin n → ℂ) := fun k i ↦ U i k
    have hU_unit : Uᴴ * U = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp hD_herm.eigenvectorUnitary.prop)
    have hu_unit (k : Fin n) : (star (u k) ⬝ᵥ u k).re = 1 := by
      have h1 := congrFun (congrFun hU_unit k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have h2 : star (u k) ⬝ᵥ u k = 1 := by simpa [dotProduct, u] using h1
      rw [h2, Complex.one_re]
    have hspec : D₀ = ∑ k : Fin n, ((hD_herm.eigenvalues k : ℝ) : ℂ) • rankOneMat (u k) := by
      have hs := hD_herm.spectral_theorem
      ext i j
      have hij := congrFun (congrFun hs i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.smul_apply, rankOneMat_apply, smul_eq_mul, u] at hij ⊢
      rw [hij]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [Matrix.diagonal_apply_eq, Function.comp_apply, U]
        change (hD_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
            (hD_herm.eigenvalues k : ℂ) *
            star ((hD_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) j k) = _
        ring
      · intro m _ hmk
        simp [Matrix.diagonal_apply_ne _ hmk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have heig_bounds (k : Fin n) : 0 ≤ hD_herm.eigenvalues k ∧ hD_herm.eigenvalues k ≤ Lam := by
      have hq := hD_quad (u k)
      rw [hu_unit k, mul_one, mul_one] at hq
      have hev : (star (u k) ⬝ᵥ (D₀ *ᵥ u k)).re = hD_herm.eigenvalues k := by
        have hUk : Uᴴ * D₀ * U = Matrix.diagonal (fun m ↦ (hD_herm.eigenvalues m : ℂ)) := by
          have hs := hD_herm.spectral_theorem
          have hU1 : Uᴴ * U = 1 := hU_unit
          calc Uᴴ * D₀ * U
              = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hD_herm.eigenvalues) * Uᴴ) * U := by
                simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
                  congrArg (fun X ↦ Uᴴ * X * U) hs
            _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hD_herm.eigenvalues) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun m ↦ (hD_herm.eigenvalues m : ℂ)) := by
                rw [hU1, Matrix.one_mul, Matrix.mul_one]; rfl
        have hdot : star (u k) ⬝ᵥ (D₀ *ᵥ u k) = (Uᴴ * D₀ * U) k k := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, u, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hdot, hUk, Matrix.diagonal_apply_eq, Complex.ofReal_re]
      rw [hev] at hq
      exact ⟨by linarith, hq.2⟩
    refine ⟨u, hu_unit, fun B hB hB_ball ↦ ?_⟩
    obtain ⟨α, hα_le, hα_eq⟩ := hw_span (B - B₀) (hB.1.sub hB₀.1)
    have hdist_lt : dist B B₀ < η := mem_ball.mp hB_ball
    have hsum_norm : ∑ i : Fin n, ∑ j : Fin n, ‖(B - B₀) i j‖ ≤ (n : ℝ) ^ 2 * η := by
      have hentry (i j : Fin n) : ‖(B - B₀) i j‖ ≤ η := by
        have h1 : ‖(B - B₀) i j‖ ≤ ‖B - B₀‖ := Matrix.norm_apply_le_norm (B - B₀)
        rw [dist_eq_norm] at hdist_lt
        exact h1.trans hdist_lt.le
      calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, η :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
        _ = (n : ℝ) ^ 2 * η := by simp; ring
    have hα_half (r : Fin L) : |α r| ≤ δ₀ := by
      calc |α r| ≤ C_sp * ∑ i : Fin n, ∑ j : Fin n, ‖(B - B₀) i j‖ := hα_le r
        _ ≤ C_sp * ((n : ℝ) ^ 2 * η) := mul_le_mul_of_nonneg_left hsum_norm hCsp.le
        _ ≤ δ₀ := by
            dsimp only [η]
            have hden : (0 : ℝ) < 2 * C_sp * ((n : ℝ) ^ 2 + 1) := by positivity
            rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hden]
            nlinarith [hδ₀_pos, hCsp]
    refine ⟨hD_herm.eigenvalues, fun r ↦ δ₀ + α r, heig_bounds, fun r ↦ ?_, ?_⟩
    · have ha := abs_le.mp (hα_half r)
      exact ⟨by linarith, by linarith⟩
    · have hB_eq : B = D₀ + P_sum + (B - B₀) := by simp [D₀]
      have hB_eq2 : B =
          (∑ k : Fin n, ((hD_herm.eigenvalues k : ℝ) : ℂ) • rankOneMat (u k)) + P_sum +
          ∑ r : Fin L, (α r : ℂ) • rankOneMat (w r) := by
        rw [hB_eq]
        exact congrArg₂ (· + ·) (congrArg (· + P_sum) hspec) hα_eq
      rw [hB_eq2, add_assoc]
      congr 1
      simp only [P_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← add_smul, Complex.ofReal_add]
  choose u_loc hu_unit hu_rep using hloc
  have hcov : S_half ⊆ ⋃ B₀ : S_half, ball (B₀ : Matrix (Fin n) (Fin n) ℂ) η :=
    fun B hB ↦ mem_iUnion.mpr ⟨⟨B, hB⟩, mem_ball_self hη_pos⟩
  obtain ⟨F, hF_cov⟩ := hS_compact.elim_finite_subcover
    (fun B₀ : S_half ↦ ball (B₀ : Matrix (Fin n) (Fin n) ℂ) η)
    (fun _ ↦ isOpen_ball) hcov
  let ι_all := (F × Fin n) ⊕ Fin L
  let eAll : ι_all ≃ Fin (Fintype.card ι_all) := Fintype.equivFin ι_all
  let K : ℕ := Fintype.card ι_all
  have hK : 1 ≤ K := by
    let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    exact Fintype.card_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let γ_raw : ι_all → (Fin n → ℂ) := fun idx ↦
    match idx with
    | Sum.inl (j, k) => u_loc j.val.val j.val.property k
    | Sum.inr r => w r
  let γ : Fin K → (Fin n → ℂ) := fun m ↦ γ_raw (eAll.symm m)
  have hγ_unit (m : Fin K) : (star (γ m) ⬝ᵥ γ m).re = 1 := by
    dsimp only [γ, γ_raw]
    rcases eAll.symm m with ⟨j, k⟩ | r
    · exact hu_unit j.val.val j.val.property k
    · exact hw_unit r
  set τ : ℝ := lam / (2 * (K : ℝ))
  have hτ_pos : 0 < τ := by positivity
  set C_max : ℝ := max Lam (2 * δ₀)
  refine ⟨K, γ, τ, C_max + τ, hK, hτ_pos,
    by linarith [le_max_left Lam (2 * δ₀), hlam, hlamLam], hγ_unit, ?_⟩
  intro A hA_herm hA_quad
  let Q_all : Matrix (Fin n) (Fin n) ℂ := ∑ m : Fin K, (τ : ℂ) • rankOneMat (γ m)
  let B : Matrix (Fin n) (Fin n) ℂ := A - Q_all
  have hQ_herm : Q_all.IsHermitian := by
    ext i j
    simp only [Q_all, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    exact congrFun (congrFun (isHermitian_rankOneMat (γ m)).eq i) j
  have hB_mem : B ∈ S_half := by
    refine ⟨hA_herm.sub hQ_herm, fun v ↦ ?_⟩
    have hQ_q : (star v ⬝ᵥ (Q_all *ᵥ v)).re =
        ∑ m : Fin K, τ * (star v ⬝ᵥ (rankOneMat (γ m) *ᵥ v)).re := by
      simp only [Q_all, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hQ_lo : 0 ≤ (star v ⬝ᵥ (Q_all *ᵥ v)).re := by
      rw [hQ_q]
      exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg hτ_pos.le (quadForm_rankOneMat_bounds (γ m) v).1
    have hQ_hi : (star v ⬝ᵥ (Q_all *ᵥ v)).re ≤ (lam / 2) * (star v ⬝ᵥ v).re := by
      rw [hQ_q]
      calc _ ≤ ∑ _m : Fin K, τ * (star v ⬝ᵥ v).re := by
            refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ hτ_pos.le
            have hb := (quadForm_rankOneMat_bounds (γ m) v).2
            rw [hγ_unit m, one_mul] at hb; exact hb
        _ = (K : ℝ) * (τ * (star v ⬝ᵥ v).re) := by simp
        _ = (lam / 2) * (star v ⬝ᵥ v).re := by dsimp only [τ]; field_simp [hK_pos.ne']
    have hsub_q : (star v ⬝ᵥ (B *ᵥ v)).re =
        (star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (Q_all *ᵥ v)).re := by
      simp [B, Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub_q]
    exact ⟨by linarith [(hA_quad v).1], by linarith [(hA_quad v).2]⟩
  have hB_cov := hF_cov hB_mem
  rw [mem_iUnion₂] at hB_cov
  obtain ⟨j₀, hj₀F, hB_ball⟩ := hB_cov
  obtain ⟨μ, β, hμ, hβ, hB_rep⟩ := hu_rep j₀.val j₀.property B hB_mem hB_ball
  let b_raw : ι_all → ℝ := fun idx ↦
    match idx with
    | Sum.inl (j, k) => if j = ⟨j₀, hj₀F⟩ then μ k else 0
    | Sum.inr r => β r
  refine ⟨fun m ↦ b_raw (eAll.symm m) + τ, fun m ↦ ?_, ?_⟩
  · have hb_bounds : 0 ≤ b_raw (eAll.symm m) ∧ b_raw (eAll.symm m) ≤ C_max := by
      rcases eAll.symm m with ⟨j, k⟩ | r
      · dsimp only [b_raw]
        split_ifs
        · exact ⟨(hμ k).1, (hμ k).2.trans (le_max_left _ _)⟩
        · exact ⟨le_rfl, le_trans (by linarith) (le_max_left _ _)⟩
      · dsimp only [b_raw]
        exact ⟨(hβ r).1, (hβ r).2.trans (le_max_right _ _)⟩
    exact ⟨by linarith, by linarith⟩
  · have hB_sum : B = ∑ m : Fin K, (b_raw (eAll.symm m) : ℂ) • rankOneMat (γ m) := by
      rw [show (∑ m : Fin K, (b_raw (eAll.symm m) : ℂ) • rankOneMat (γ m)) =
          ∑ idx : ι_all, (b_raw idx : ℂ) • rankOneMat (γ_raw idx) from
        Equiv.sum_comp eAll.symm (fun idx ↦ (b_raw idx : ℂ) • rankOneMat (γ_raw idx))]
      change B = ∑ idx : (F × Fin n) ⊕ Fin L, (b_raw idx : ℂ) • rankOneMat (γ_raw idx)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      rw [hB_rep]
      congr 1
      symm
      rw [Finset.sum_eq_single (⟨j₀, hj₀F⟩ : F)]
      · refine Finset.sum_congr rfl fun k _ ↦ by simp [b_raw, γ_raw]
      · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [b_raw, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA_eq : A = B + Q_all := by simp [B]
    rw [hA_eq, hB_sum]
    simp only [Q_all, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← add_smul, Complex.ofReal_add]

/-- Real-part trace expansion along a Hermitian cone decomposition
`A = ∑ m, c m • rankOneMat (γ m)`. -/
theorem trace_mul_of_cone_decomp {n K : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {γ : Fin K → (Fin n → ℂ)} {c : Fin K → ℝ}
    (hA : A = ∑ m : Fin K, (c m : ℂ) • rankOneMat (γ m)) :
    ((A * B).trace).re =
      ∑ m : Fin K, c m * (star (γ m) ⬝ᵥ (B *ᵥ γ m)).re := by
  rw [hA, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rankOneMat_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end HermitianCone

end TauCeti.MongeAmpere

end
