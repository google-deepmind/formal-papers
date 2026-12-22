/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords

/-!
# Positive Hermitian Matrices, Log-Det Concavity, and Finite Hermitian Frames

This file establishes finite-dimensional complex Hermitian matrix tools used in the complex
Evans–Krylov `C^{2,α}` a priori estimate for complex Monge–Ampère equations:

* `TauCeti.SmoothTwoForm.IsKahler.star_dotProduct_mulVec_im_zero`: Hermitian quadratic forms are
  purely real.
* `TauCeti.SmoothTwoForm.IsKahler.norm_entry_le_of_herm_quad_bounds`: entrywise bound from
  positive-semidefinite quadratic bounds.
* `TauCeti.SmoothTwoForm.IsKahler.exists_unitary_firstCol`: explicit Householder unitary matrix
  with prescribed first column.
* `TauCeti.SmoothTwoForm.IsKahler.log_det_sub_log_det_le_trace_inv_mul_sub`: concavity of
  `log det` on positive-definite Hermitian matrices.
* `TauCeti.SmoothTwoForm.IsKahler.exists_finite_pos_herm_decomp`: finite positive rank-1 frame
  decomposition for bounded positive-definite Hermitian matrices, together with entrywise
  polarization recovery.
-/

public section
noncomputable section

open Metric Set Topology Matrix
open scoped NNReal Matrix ComplexConjugate ComplexOrder

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Hermitian Quadratic Forms, Householder Unitaries, and `log det` Concavity -/

section HermLinAlg

private lemma norm_sq_eq_star_mul_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma star_inv_sqrt2 : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

private lemma inv_sqrt2_mul :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

/-- A Hermitian quadratic form `vᴴ H v` has zero imaginary part. -/
theorem star_dotProduct_mulVec_im_zero {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ H *ᵥ v).im = 0 := by
  have hst : star (star v ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ v := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (H j i) = H i j := congrFun (congrFun hH i) j
    rw [hij]; ring
  exact Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using hst)

/-- Every entry of a Hermitian matrix with `0 ≤ H ≤ Lam · I` has norm at most `Lam`. -/
theorem norm_entry_le_of_herm_quad_bounds {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {Lam : ℝ}
    (hbd : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ H *ᵥ v).re ∧
      (star v ⬝ᵥ H *ᵥ v).re ≤ Lam * ∑ r, ‖v r‖ ^ 2) (i j : ι) :
    ‖H i j‖ ≤ Lam := by
  classical
  by_cases hij : i = j
  · subst hij
    let e : ι → ℂ := Pi.single i 1
    have he_norm : ∑ r : ι, ‖e r‖ ^ 2 = 1 := by
      have h1 : ∀ r : ι, ‖e r‖ ^ 2 = if r = i then (1 : ℝ) else 0 := fun r ↦ by
        by_cases hr : r = i <;> simp [e, hr]
      simp [h1]
    have hq : star e ⬝ᵥ H *ᵥ e = H i i := by
      simp [e, dotProduct, mulVec, Pi.single_apply]
    have hre := hbd e
    rw [hq, he_norm, mul_one] at hre
    have him : (H i i).im = 0 := by
      have h1 : star (H i i) = H i i := congrFun (congrFun hH i) i
      exact Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using h1)
    have hnorm : ‖H i i‖ = |(H i i).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonneg hre.1]
    exact hre.2
  · have hji : H j i = star (H i j) := by
      have h1 : Hᴴ j i = H j i := congrFun (congrFun hH j) i
      simpa [conjTranspose_apply] using h1.symm
    have hnorm_sum (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
        ∑ r : ι, ‖(Pi.single i (1 : ℂ) + ζ • Pi.single j (1 : ℂ) : ι → ℂ) r‖ ^ 2 = 2 := by
      have hsplit : ∑ r : ι, ‖(Pi.single i (1 : ℂ) + ζ • Pi.single j (1 : ℂ) : ι → ℂ) r‖ ^ 2 =
          ∑ r : ι, ((if r = i then (1 : ℝ) else 0) + (if r = j then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hri : r = i
        · subst hri; simp [hij]
        · by_cases hrj : r = j
          · subst hrj; simp [Ne.symm hij, hζ]
          · simp [hri, hrj]
      rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have hq_form (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
        (star (Pi.single i (1 : ℂ) + ζ • Pi.single j (1 : ℂ) : ι → ℂ) ⬝ᵥ
          H *ᵥ (Pi.single i (1 : ℂ) + ζ • Pi.single j (1 : ℂ) : ι → ℂ)).re =
        (H i i).re + (H j j).re + 2 * (ζ * H i j).re := by
      have hcalc : star (Pi.single i (1 : ℂ) + ζ • Pi.single j (1 : ℂ) : ι → ℂ) ⬝ᵥ
          H *ᵥ (Pi.single i (1 : ℂ) + ζ • Pi.single j (1 : ℂ) : ι → ℂ) =
          H i i + ζ * H i j + star ζ * H j i + (star ζ * ζ) * H j j := by
        simp only [dotProduct, mulVec, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          star_add, Pi.single_apply, apply_ite star, star_one, star_zero,
          add_mul, mul_add, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hzz : star ζ * ζ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
      rw [hcalc, hzz, one_mul, hji]
      have hconj : (star ζ * star (H i j)).re = (ζ * H i j).re := by
        rw [← star_mul', Complex.star_def, Complex.conj_re]
      simp only [Complex.add_re, hconj]; ring
    have h1 := hbd (Pi.single i 1 + (1 : ℂ) • Pi.single j 1)
    have h2 := hbd (Pi.single i 1 + (-1 : ℂ) • Pi.single j 1)
    have h3 := hbd (Pi.single i 1 + Complex.I • Pi.single j 1)
    have h4 := hbd (Pi.single i 1 + (-Complex.I) • Pi.single j 1)
    rw [hnorm_sum 1 (by simp), hq_form 1 (by simp)] at h1
    rw [hnorm_sum (-1) (by simp), hq_form (-1) (by simp)] at h2
    rw [hnorm_sum Complex.I (by simp), hq_form Complex.I (by simp)] at h3
    rw [hnorm_sum (-Complex.I) (by simp), hq_form (-Complex.I) (by simp)] at h4
    simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re] at h1 h2 h3 h4
    have hre_bd : |(H i j).re| ≤ Lam / 2 := by rw [abs_le]; constructor <;> linarith
    have him_bd : |(H i j).im| ≤ Lam / 2 := by rw [abs_le]; constructor <;> linarith
    have hnorm_le : ‖H i j‖ ≤ |(H i j).re| + |(H i j).im| := by
      have h1' : H i j = ((H i j).re : ℂ) + ((H i j).im : ℂ) * Complex.I :=
        (Complex.re_add_im (H i j)).symm
      calc ‖H i j‖ = ‖((H i j).re : ℂ) + ((H i j).im : ℂ) * Complex.I‖ := by rw [← h1']
        _ ≤ ‖((H i j).re : ℂ)‖ + ‖((H i j).im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(H i j).re| + |(H i j).im| := by simp
    linarith

/-- Explicit Householder unitary matrix `U` whose `0`-th column is a prescribed unit vector `u`. -/
theorem exists_unitary_firstCol {m : ℕ} (u : Fin (m + 1) → ℂ)
    (hu : ∑ r : Fin (m + 1), ‖u r‖ ^ 2 = 1) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ IsUnit U ∧ (∀ r, U r 0 = u r) ∧ (∀ r q, ‖U r q‖ ≤ 1) := by
  let ζ : ℂ := if u 0 = 0 then 1 else -(u 0 / (‖u 0‖ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    by_cases h0 : u 0 = 0
    · simp [ζ, h0]
    · simp only [ζ, h0, ite_false, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.2 h0)
  have hζ_mul : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; simp
  have hζ_mul' : star ζ * ζ = 1 := by rw [mul_comm, hζ_mul]
  have hu0_eq : u 0 = -(‖u 0‖ : ℂ) * ζ := by
    by_cases h0 : u 0 = 0
    · simp [h0]
    · simp only [ζ, h0, ite_false]
      have hne : (‖u 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      field_simp [hne]
  let e₀ : Fin (m + 1) → ℂ := Pi.single 0 1
  let w : Fin (m + 1) → ℂ := fun r ↦ u r - ζ * e₀ r
  let s : ℝ := 2 * (1 + ‖u 0‖)
  have hs_pos : 0 < s := by positivity
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs_pos.ne'
  have hw0 : w 0 = -((1 + ‖u 0‖ : ℝ) : ℂ) * ζ := by
    simp only [w, e₀, Pi.single_eq_same, mul_one]
    conv_lhs => rw [hu0_eq]
    push_cast; ring
  have hw_dot : ∑ r : Fin (m + 1), star (w r) * w r = (s : ℂ) := by
    have he₀_star (r : Fin (m + 1)) : star (e₀ r) = e₀ r := by
      by_cases hr : r = 0 <;> simp [e₀, hr]
    have hsplit : ∑ r : Fin (m + 1), star (w r) * w r =
        (∑ r : Fin (m + 1), star (u r) * u r) - ζ * star (u 0) - star ζ * u 0 + star ζ * ζ := by
      have hterm (r : Fin (m + 1)) : star (w r) * w r =
          star (u r) * u r - ζ * (star (u r) * e₀ r) - star ζ * (e₀ r * u r) +
          (star ζ * ζ) * (e₀ r * e₀ r) := by
        simp only [w, star_sub, star_mul', he₀_star]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [e₀, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hu_sum : ∑ r : Fin (m + 1), star (u r) * u r = (1 : ℂ) := by
      have h1 : ∀ r, star (u r) * u r = ((‖u r‖ ^ 2 : ℝ) : ℂ) := fun r ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum, hu]; norm_cast
    have hzu0 : star ζ * u 0 = -(‖u 0‖ : ℂ) := by
      conv_lhs => rw [hu0_eq]
      linear_combination -(‖u 0‖ : ℂ) * hζ_mul'
    have hzu0' : ζ * star (u 0) = -(‖u 0‖ : ℂ) := by
      have hst := congrArg star hzu0
      have hcnj : star (‖u 0‖ : ℂ) = (‖u 0‖ : ℂ) := Complex.conj_ofReal _
      rw [star_mul', star_star, star_neg, hcnj] at hst
      exact hst
    rw [hsplit, hu_sum, hzu0, hzu0', hζ_mul']
    simp only [s]; push_cast; ring
  let Hw : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun p q ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p q -
      (((2 / s : ℝ) : ℂ) * w p * star (w q))
  have hHw_apply (p q : Fin (m + 1)) : Hw p q =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p q - (((2 / s : ℝ) : ℂ) * w p * star (w q)) :=
    rfl
  have hHw_herm : Hwᴴ = Hw := by
    ext p q
    rw [conjTranspose_apply, hHw_apply, hHw_apply]
    simp only [star_sub, star_mul', star_star]
    have h1 : star ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) q p) =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p q := by
      simp [Matrix.one_apply, eq_comm]
    have h2 : star (((2 / s : ℝ) : ℂ)) = ((2 / s : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [h1, h2]; ring
  have hHw_sq : Hw * Hw = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    simp_rw [hHw_apply]
    have hterm (r : Fin (m + 1)) :
        ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p r - ((2 / s : ℝ) : ℂ) * w p * star (w r)) *
        ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r q - ((2 / s : ℝ) : ℂ) * w r * star (w q)) =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p r *
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r q -
        ((2 / s : ℝ) : ℂ) * w p * ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r q * star (w r)) -
        ((2 / s : ℝ) : ℂ) * star (w q) *
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p r * w r) +
        (((2 / s : ℝ) : ℂ) ^ 2 * w p * star (w q)) * (star (w r) * w r) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ r : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p r *
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r q =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p q := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.one_mul (1 : Matrix _ _ ℂ)) p) q
    have h2 : ∑ r : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r q * star (w r) =
        star (w q) := by simp [Matrix.one_apply]
    have h3 : ∑ r : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) p r * w r =
        w p := by simp [Matrix.one_apply]
    rw [h1, h2, h3, hw_dot]
    push_cast
    field_simp [hs_ne]; ring
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := ζ • Hw
  have hU_herm : Uᴴ = star ζ • Hw := by
    ext p q
    simp only [U, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    have := congrFun (congrFun hHw_herm p) q
    simp only [conjTranspose_apply] at this
    rw [this]
  have hU1 : Uᴴ * U = 1 := by
    rw [hU_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hζ_mul', one_smul, hHw_sq]
  have hU2 : U * Uᴴ = 1 := by
    rw [hU_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hζ_mul, one_smul, hHw_sq]
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU2, hU1⟩, rfl⟩
  have hU_col0 (r : Fin (m + 1)) : U r 0 = u r := by
    change ζ * Hw r 0 = u r
    rw [hHw_apply]
    have he0 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r 0 = e₀ r := by
      simp [e₀, Matrix.one_apply, Pi.single_apply]
    have hcnj : star ((1 + ‖u 0‖ : ℝ) : ℂ) = ((1 + ‖u 0‖ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [he0, hw0, star_mul', star_neg, hcnj]
    have hs_half : ((2 / s : ℝ) : ℂ) * (-((1 + ‖u 0‖ : ℝ) : ℂ)) = -1 := by
      simp only [s]; push_cast
      have hne : ((1 + ‖u 0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      field_simp [hne]
    have hstep : ζ * (e₀ r - ((2 / s : ℝ) : ℂ) * w r * (-((1 + ‖u 0‖ : ℝ) : ℂ) * star ζ)) =
        ζ * e₀ r + w r * (ζ * star ζ) := by
      linear_combination -(ζ * w r * star ζ) * hs_half
    rw [hstep, hζ_mul, mul_one]
    simp only [w]; ring
  have hU_bd (r q : Fin (m + 1)) : ‖U r q‖ ≤ 1 := by
    have hcol : ∑ p : Fin (m + 1), ‖U p q‖ ^ 2 = 1 := by
      have h1 := congrFun (congrFun hU1 q) q
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.one_re] at hre
      have hterm (p : Fin (m + 1)) : (star (U p q) * U p q).re = ‖U p q‖ ^ 2 :=
        (norm_sq_eq_star_mul_re (U p q)).symm
      simpa only [hterm] using hre
    have hsq : ‖U r q‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖U p q‖) (Finset.mem_univ r)
    nlinarith [norm_nonneg (U r q)]
  exact ⟨U, hU1, hU2, hU_unit, hU_col0, hU_bd⟩

/-- **Concavity of `log det` on positive definite Hermitian matrices**:
`log (det B).re - log (det A).re ≤ (tr (A⁻¹ (B - A))).re`. -/
theorem log_det_sub_log_det_le_trace_inv_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det.re - Real.log A.det.re ≤ ((A⁻¹ * (B - A)).trace).re := by
  obtain ⟨P, μ, hP, h1, h2⟩ := exists_simultaneous_diag hA hB.isHermitian
  let Q : Matrix ι ι ℂ := P.map star
  have hP_det_u : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hP_det_ne : P.det ≠ 0 := hP_det_u.ne_zero
  have hQ_det : Q.det = star P.det := by
    change (P.map (starRingEnd ℂ)).det = starRingEnd ℂ P.det
    exact (RingHom.map_det (starRingEnd ℂ) P).symm
  have hQ_det_u : IsUnit Q.det :=
    isUnit_iff_ne_zero.2 (by rw [hQ_det]; exact star_ne_zero.2 hP_det_ne)
  have hQ_u : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).2 hQ_det_u
  have hA_inv : A⁻¹ = Q * Pᵀ := by
    have hQP : (Q * Pᵀ) * A = 1 := by
      have hmul : Pᵀ * A * Q = 1 := h1
      have hleft : A * Q = (Pᵀ)⁻¹ := by
        have hPT_u : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP_det_u
        calc A * Q = (Pᵀ)⁻¹ * (Pᵀ * A * Q) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPT_u,
                Matrix.one_mul]
          _ = (Pᵀ)⁻¹ := by rw [hmul, Matrix.mul_one]
      have hQ_inv_eq : Q⁻¹ = Pᵀ * A := by
        calc Q⁻¹ = (Pᵀ * A * Q) * Q⁻¹ := by rw [hmul, Matrix.one_mul]
          _ = Pᵀ * A * (Q * Q⁻¹) := by rw [Matrix.mul_assoc]
          _ = Pᵀ * A := by rw [Matrix.mul_nonsing_inv Q hQ_det_u, Matrix.mul_one]
      rw [Matrix.mul_assoc, ← hQ_inv_eq, Matrix.mul_nonsing_inv Q hQ_det_u]
    exact Matrix.inv_eq_left_inv hQP
  have hAB_sim : A⁻¹ * B = Q * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Q⁻¹ := by
    calc A⁻¹ * B = A⁻¹ * B * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * B * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQ_det_u]
      _ = Q * (Pᵀ * B * Q) * Q⁻¹ := by rw [hA_inv]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Q⁻¹ := by rw [h2]
  have hμ_pos (i : ι) : 0 < μ i := by
    let v : ι → ℂ := Q *ᵥ Pi.single i 1
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1' : Q⁻¹ *ᵥ v = 0 := by rw [hv0, Matrix.mulVec_zero]
      change Q⁻¹ *ᵥ (Q *ᵥ Pi.single i 1) = 0 at h1'
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ_det_u, Matrix.one_mulVec] at h1'
      have := congrFun h1' i
      simp at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hB).2 hv_ne
    have hq : star v ⬝ᵥ B *ᵥ v = (μ i : ℂ) := by
      have hQH : Qᴴ = Pᵀ := by ext r s; simp [Q, conjTranspose_apply, transpose_apply]
      calc star v ⬝ᵥ B *ᵥ v = star (Pi.single i 1) ⬝ᵥ (Qᴴ * B * Q) *ᵥ Pi.single i 1 := by
            simp only [v, Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.star_mulVec,
              Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = star (Pi.single i 1) ⬝ᵥ Matrix.diagonal (fun j ↦ (μ j : ℂ)) *ᵥ Pi.single i 1 := by
            rw [hQH, h2]
        _ = (μ i : ℂ) := by simp [dotProduct, mulVec, Matrix.diagonal_apply, Pi.single_apply]
    rw [hq] at hpos
    simpa [Complex.pos_iff] using hpos
  have hA_det_pos : 0 < A.det.re ∧ A.det.im = 0 := by
    have hdet1 : (Pᵀ * A * Q).det = 1 := by rw [h1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det] at hdet1
    have hnorm : P.det * star P.det = ((‖P.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hAe : A.det = (((‖P.det‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      have hprod : ((‖P.det‖ ^ 2 : ℝ) : ℂ) * A.det = 1 := by
        calc ((‖P.det‖ ^ 2 : ℝ) : ℂ) * A.det = P.det * A.det * star P.det := by
              rw [← hnorm]; ring
          _ = 1 := hdet1
      rw [Complex.ofReal_inv]
      exact eq_inv_of_mul_eq_one_right hprod
    rw [hAe, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨inv_pos.2 (pow_pos (norm_pos_iff.2 hP_det_ne) 2), rfl⟩
  have hB_det_eq : B.det.re = A.det.re * ∏ i : ι, μ i := by
    have hdetB : (A⁻¹ * B).det = ∏ i : ι, (μ i : ℂ) := by
      rw [hAB_sim, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        Matrix.det_diagonal]
      have hQne : Q.det ≠ 0 := hQ_det_u.ne_zero
      field_simp [hQne]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdetB
    have hA_det_c : A.det = (A.det.re : ℂ) := Complex.ext rfl (by simpa using hA_det_pos.2)
    have hAne : A.det ≠ 0 := by rw [hA_det_c]; exact Complex.ofReal_ne_zero.2 hA_det_pos.1.ne'
    have hBc : B.det = A.det * ∏ i : ι, (μ i : ℂ) := by
      rw [← hdetB, ← mul_assoc, mul_inv_cancel₀ hAne, one_mul]
    rw [hBc, hA_det_c, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re]
  have hlog : Real.log B.det.re - Real.log A.det.re = ∑ i : ι, Real.log (μ i) := by
    have hprod_pos : 0 < ∏ i : ι, μ i := Finset.prod_pos fun i _ ↦ hμ_pos i
    rw [hB_det_eq, Real.log_mul hA_det_pos.1.ne' hprod_pos.ne', add_sub_cancel_left,
      Real.log_prod fun i _ ↦ (hμ_pos i).ne']
  have htr : ((A⁻¹ * (B - A)).trace).re = ∑ i : ι, (μ i - 1) := by
    have hA_det_u : IsUnit A.det := isUnit_iff_ne_zero.2 (by
      intro h0; rw [h0] at hA_det_pos; simp at hA_det_pos)
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A hA_det_u, Matrix.trace_sub, Matrix.trace_one,
      hAB_sim, Matrix.trace_mul_comm (Q * Matrix.diagonal (fun i ↦ (μ i : ℂ))) Q⁻¹,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_det_u, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, Complex.natCast_re,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hlog, htr]
  exact Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hμ_pos i)

/-- Index type for the polarization frame attached to a unitary matrix on `ℂ^{m+1}`. -/
private abbrev FrameIdx (m : ℕ) :=
  Fin (m + 1) ⊕ ({p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} × Fin 4)

/-- Rank-1 Hermitian matrix `v vᴴ`. -/
private def rankOne {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ v i * star (v j)

/-- Unit vector frame associated to a unitary matrix `U` (columns plus 4 polarization vectors per
ordered pair `i < j`). -/
private def frameVec {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    FrameIdx m → Fin (m + 1) → ℂ
  | Sum.inl i => fun r ↦ U r i
  | Sum.inr (⟨(i, j), _⟩, k) =>
    let ζ : ℂ := match k with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
      | ⟨2, _⟩ => Complex.I
      | ⟨3, _⟩ => -Complex.I
    fun r ↦ ((Real.sqrt 2)⁻¹ : ℂ) * (U r i + ζ * U r j)

private lemma frameVec_norm_sq {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hU : Uᴴ * U = 1) (idx : FrameIdx m) :
    ∑ r : Fin (m + 1), ‖frameVec U idx r‖ ^ 2 = 1 := by
  have hcol (a b : Fin (m + 1)) : ∑ r : Fin (m + 1), star (U r a) * U r b =
      if a = b then 1 else 0 := by
    have h1 := congrFun (congrFun hU a) b
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h1
  cases idx with
  | inl i =>
    have h1 := congrArg Complex.re (hcol i i)
    simp only [ite_true, Complex.one_re, Complex.re_sum] at h1
    simpa only [frameVec, norm_sq_eq_star_mul_re] using h1
  | inr p =>
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, k⟩
    let ζ : ℂ := match k with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => Complex.I | ⟨3, _⟩ => -Complex.I
    have hζ_norm : star ζ * ζ = 1 := by
      fin_cases k <;> simp [ζ]
    have hsum : ∑ r : Fin (m + 1), star (frameVec U (Sum.inr (⟨(i, j), hij⟩, k)) r) *
        frameVec U (Sum.inr (⟨(i, j), hij⟩, k)) r = 1 := by
      have hterm (r : Fin (m + 1)) :
          star (frameVec U (Sum.inr (⟨(i, j), hij⟩, k)) r) *
            frameVec U (Sum.inr (⟨(i, j), hij⟩, k)) r =
          (2 : ℂ)⁻¹ * (star (U r i) * U r i + (star ζ * ζ) * (star (U r j) * U r j) +
            ζ * (star (U r i) * U r j) + star ζ * (star (U r j) * U r i)) := by
        have hfr : frameVec U (Sum.inr (⟨(i, j), hij⟩, k)) r =
            ((Real.sqrt 2 : ℂ)⁻¹) * (U r i + ζ * U r j) := rfl
        rw [hfr, star_mul', star_add, star_mul', star_inv_sqrt2]
        linear_combination (star (U r i) * U r i + (star ζ * ζ) * (star (U r j) * U r j) +
          ζ * (star (U r i) * U r j) + star ζ * (star (U r j) * U r i)) * inv_sqrt2_mul
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hcol i i, hcol j j, hcol i j, hcol j i, hζ_norm]
      simp [hij.ne, hij.ne']
      ring
    have hre := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.one_re] at hre
    simpa only [norm_sq_eq_star_mul_re] using hre

private lemma rankOne_trace_mul {n : ℕ} (v : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (rankOne v * B).trace = star v ⬝ᵥ B *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOne, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma unitary_frame_decomp {m : ℕ} {U D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hD : D.IsHermitian) {c₀ : ℝ} :
    let γ : FrameIdx m → ℝ := fun
      | Sum.inl i => (D i i).re - (m : ℝ) * c₀
      | Sum.inr (⟨(i, j), _⟩, k) => match k with
          | ⟨0, _⟩ => c₀ / 2 + (D i j).re
          | ⟨1, _⟩ => c₀ / 2 - (D i j).re
          | ⟨2, _⟩ => c₀ / 2 - (D i j).im
          | ⟨3, _⟩ => c₀ / 2 + (D i j).im
    U * D * Uᴴ = ∑ idx : FrameIdx m, ((γ idx : ℝ) : ℂ) • rankOne (frameVec U idx) := by
  intro γ
  ext p q
  have hpair (i j : Fin (m + 1)) (hij : i < j) :
      ∑ k : Fin 4, ((γ (Sum.inr (⟨(i, j), hij⟩, k)) : ℝ) : ℂ) *
        rankOne (frameVec U (Sum.inr (⟨(i, j), hij⟩, k))) p q =
      (c₀ : ℂ) * (U p i * star (U q i) + U p j * star (U q j)) +
        D i j * (U p i * star (U q j)) + D j i * (U p j * star (U q i)) := by
    rw [Fin.sum_univ_four]
    have hji : D j i = star (D i j) := by
      have := congrFun (congrFun hD j) i
      simpa [conjTranspose_apply] using this.symm
    have hDij : D i j = ((D i j).re : ℂ) + ((D i j).im : ℂ) * Complex.I :=
      (Complex.re_add_im (D i j)).symm
    have hDji : D j i = ((D i j).re : ℂ) - ((D i j).im : ℂ) * Complex.I := by
      calc D j i = star (D i j) := hji
        _ = star (((D i j).re : ℂ) + ((D i j).im : ℂ) * Complex.I) := by rw [← hDij]
        _ = ((D i j).re : ℂ) - ((D i j).im : ℂ) * Complex.I := by
            rw [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
              Complex.conj_I]
            ring
    have hr_gen (k : Fin 4) (ζ : ℂ)
        (hfr : ∀ r, frameVec U (Sum.inr (⟨(i, j), hij⟩, k)) r =
          ((Real.sqrt 2 : ℂ)⁻¹) * (U r i + ζ * U r j)) :
        rankOne (frameVec U (Sum.inr (⟨(i, j), hij⟩, k))) p q =
        (2 : ℂ)⁻¹ * ((U p i + ζ * U p j) * (star (U q i) + star ζ * star (U q j))) := by
      rw [rankOne, hfr p, hfr q, star_mul', star_add, star_mul', star_inv_sqrt2]
      linear_combination ((U p i + ζ * U p j) * (star (U q i) + star ζ * star (U q j))) *
        inv_sqrt2_mul
    have hr0 := hr_gen 0 1 (fun _ ↦ rfl)
    have hr1 := hr_gen 1 (-1) (fun _ ↦ rfl)
    have hr2 := hr_gen 2 Complex.I (fun _ ↦ rfl)
    have hr3 := hr_gen 3 (-Complex.I) (fun _ ↦ rfl)
    have hstar1 : star (1 : ℂ) = 1 := star_one ℂ
    have hstar_n1 : star (-1 : ℂ) = -1 := by simp
    have hstarI : star Complex.I = -Complex.I := Complex.conj_I
    have hstar_nI : star (-Complex.I) = Complex.I := by rw [star_neg, hstarI, neg_neg]
    rw [hr0, hr1, hr2, hr3, hDij, hDji, hstar1, hstar_n1, hstarI, hstar_nI]
    simp only [γ]; push_cast
    linear_combination (-(U p j * star (U q j) * (c₀ : ℂ)) / 2) * Complex.I_sq
  have hrhs : (∑ idx : FrameIdx m, ((γ idx : ℝ) : ℂ) • rankOne (frameVec U idx)) p q =
      (∑ i : Fin (m + 1), (((D i i).re - (m : ℝ) * c₀ : ℝ) : ℂ) * (U p i * star (U q i))) +
      ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
        ((c₀ : ℂ) * (U p pair.val.1 * star (U q pair.val.1) +
            U p pair.val.2 * star (U q pair.val.2)) +
          D pair.val.1 pair.val.2 * (U p pair.val.1 * star (U q pair.val.2)) +
          D pair.val.2 pair.val.1 * (U p pair.val.2 * star (U q pair.val.1))) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ hpair i j hij
  rw [hrhs]
  have hc₀_sum :
      ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
        (c₀ : ℂ) * (U p pair.val.1 * star (U q pair.val.1) +
            U p pair.val.2 * star (U q pair.val.2)) =
      ∑ i : Fin (m + 1), ((m : ℝ) * c₀ : ℂ) * (U p i * star (U q i)) := by
    have hcount (f : Fin (m + 1) → ℂ) :
        ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2}, (f pair.val.1 + f pair.val.2) =
        ∑ i : Fin (m + 1), (m : ℂ) * f i := by
      have hhalf : 2 * ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
          (f pair.val.1 + f pair.val.2) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i ≠ j then f i + f j else 0 := by
        have hlt_gt : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i ≠ j then f i + f j else 0) =
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then f i + f j else 0) +
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if j < i then f i + f j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, h.ne, not_lt.2 h.le]
          · simp
          · simp [h, h.ne', not_lt.2 h.le]
        have hswap : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if j < i then f i + f j else 0) =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then f i + f j else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            split_ifs <;> ring
        have hsub_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then f i + f j else 0) =
            ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2}, (f pair.val.1 +
                f pair.val.2) := by
          rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
          exact Finset.sum_subtype
            (p := fun x : Fin (m + 1) × Fin (m + 1) ↦ x.1 < x.2)
            (Finset.univ.filter fun x : Fin (m + 1) × Fin (m + 1) ↦ x.1 < x.2)
            (fun _ ↦ by simp) (fun x : Fin (m + 1) × Fin (m + 1) ↦ f x.1 + f x.2)
        rw [hlt_gt, hswap, hsub_eq, two_mul]
      have hne_sum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i ≠ j then f i + f j else 0) =
          2 * ∑ i : Fin (m + 1), (m : ℂ) * f i := by
        have h1 : ∀ i : Fin (m + 1),
            ∑ j : Fin (m + 1), (if i ≠ j then f i else 0) = (m : ℂ) * f i := fun i ↦ by
          rw [← Finset.sum_filter, Finset.sum_const]
          have hcard : (Finset.filter (fun j : Fin (m + 1) ↦ i ≠ j) Finset.univ).card = m := by
            have : Finset.filter (fun j : Fin (m + 1) ↦ i ≠ j) Finset.univ =
                Finset.univ.erase i := by ext j; simp [eq_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            omega
          rw [hcard, nsmul_eq_mul]
        have h2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i ≠ j then f j else 0) =
            ∑ i : Fin (m + 1), (m : ℂ) * f i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simpa only [ne_comm] using h1 j
        have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i ≠ j then f i + f j else 0) =
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i ≠ j then f i else 0) +
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i ≠ j then f j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        rw [hsplit, h2, Finset.sum_congr rfl fun i _ ↦ h1 i, two_mul]
      have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h2ne (hhalf.trans hne_sum)
    have := congrArg ((c₀ : ℂ) * ·) (hcount (fun i ↦ U p i * star (U q i)))
    simp only [Finset.mul_sum] at this
    refine this.trans (Finset.sum_congr rfl fun i _ ↦ by push_cast; ring)
  have hoff_sum :
      ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
        (D pair.val.1 pair.val.2 * (U p pair.val.1 * star (U q pair.val.2)) +
          D pair.val.2 pair.val.1 * (U p pair.val.2 * star (U q pair.val.1))) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i ≠ j then D i j * (U p i * star (U q j)) else 0 := by
    let g : Fin (m + 1) → Fin (m + 1) → ℂ := fun i j ↦ D i j * (U p i * star (U q j))
    have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i ≠ j then g i j else 0) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then g i j else 0) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if j < i then g i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp
      · simp [h, h.ne', not_lt.2 h.le]
    have hswap : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if j < i then g i j else 0) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then g j i else 0 := by
      rw [Finset.sum_comm]
    have hcomb : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then g i j else 0) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then g j i else 0) =
        ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2}, (g pair.val.1 pair.val.2 +
          g pair.val.2 pair.val.1) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin (m + 1),
          (∑ j : Fin (m + 1), if i < j then g i j else 0) +
          (∑ j : Fin (m + 1), if i < j then g j i else 0) =
          ∑ j : Fin (m + 1), if i < j then g i j + g j i else 0 := fun i ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      simp_rw [this, ← Fintype.sum_prod_type', ← Finset.sum_filter]
      exact Finset.sum_subtype
        (p := fun x : Fin (m + 1) × Fin (m + 1) ↦ x.1 < x.2)
        (Finset.univ.filter fun x : Fin (m + 1) × Fin (m + 1) ↦ x.1 < x.2)
        (fun _ ↦ by simp) (fun x : Fin (m + 1) × Fin (m + 1) ↦ g x.1 x.2 + g x.2 x.1)
    exact (hcomb.symm.trans (by rw [hsplit, hswap]))
  have hDii (i : Fin (m + 1)) : ((D i i).re : ℂ) = D i i := by
    have h1 : star (D i i) = D i i := congrFun (congrFun hD i) i
    have him : (D i i).im = 0 := Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using h1)
    exact Complex.ext rfl (by simpa using him.symm)
  have hsum_split :
      (∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
        ((c₀ : ℂ) * (U p pair.val.1 * star (U q pair.val.1) +
            U p pair.val.2 * star (U q pair.val.2)) +
          D pair.val.1 pair.val.2 * (U p pair.val.1 * star (U q pair.val.2)) +
          D pair.val.2 pair.val.1 * (U p pair.val.2 * star (U q pair.val.1)))) =
      (∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
        (c₀ : ℂ) * (U p pair.val.1 * star (U q pair.val.1) +
            U p pair.val.2 * star (U q pair.val.2))) +
      ∑ pair : {x : Fin (m + 1) × Fin (m + 1) // x.1 < x.2},
        (D pair.val.1 pair.val.2 * (U p pair.val.1 * star (U q pair.val.2)) +
          D pair.val.2 pair.val.1 * (U p pair.val.2 * star (U q pair.val.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_split, hc₀_sum, hoff_sum, ← add_assoc, ← Finset.sum_add_distrib]
  have hdiag_clean : ∑ i : Fin (m + 1),
      ((((D i i).re - (m : ℝ) * c₀ : ℝ) : ℂ) * (U p i * star (U q i)) +
        ((m : ℝ) * c₀ : ℂ) * (U p i * star (U q i))) =
      ∑ i : Fin (m + 1), D i i * (U p i * star (U q i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; rw [hDii i]; ring
  rw [hdiag_clean]
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit_j : (∑ j : Fin (m + 1), U p i * D i j * star (U q j)) =
      D i i * (U p i * star (U q i)) +
      ∑ j : Fin (m + 1), if i ≠ j then D i j * (U p i * star (U q j)) else 0 := by
    have : ∀ j : Fin (m + 1), U p i * D i j * star (U q j) =
        (if i = j then D i j * (U p i * star (U q j)) else 0) +
        (if i ≠ j then D i j * (U p i * star (U q j)) else 0) := fun j ↦ by
      by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hsplit_j

private lemma norm_sub_entry_le_of_frameVec_one {m : ℕ}
    {H₁ H₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {C : ℝ} (hbd : ∀ idx : FrameIdx m,
      |(star (frameVec 1 idx) ⬝ᵥ H₁ *ᵥ frameVec 1 idx).re -
        (star (frameVec 1 idx) ⬝ᵥ H₂ *ᵥ frameVec 1 idx).re| ≤ C)
    (i j : Fin (m + 1)) : ‖H₁ i j - H₂ i j‖ ≤ 2 * C := by
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := H₁ - H₂
  have hH : H.IsHermitian := hH₁.sub hH₂
  have hq_sub (idx : FrameIdx m) :
      |(star (frameVec 1 idx) ⬝ᵥ H *ᵥ frameVec 1 idx).re| ≤ C := by
    have heq : (star (frameVec 1 idx) ⬝ᵥ H *ᵥ frameVec 1 idx).re =
        (star (frameVec 1 idx) ⬝ᵥ H₁ *ᵥ frameVec 1 idx).re -
        (star (frameVec 1 idx) ⬝ᵥ H₂ *ᵥ frameVec 1 idx).re := by
      simp only [H, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [heq]; exact hbd idx
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hq_sub (Sum.inl 0))
  have hpair_re_im (a b : Fin (m + 1)) (hab : a < b) :
      |(H a b).re| ≤ C ∧ |(H a b).im| ≤ C := by
    have hba : H b a = star (H a b) := by
      have := congrFun (congrFun hH b) a
      simpa [conjTranspose_apply] using this.symm
    have hquad (k : Fin 4) (ζ : ℂ)
        (hζ : ζ = match k with
          | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => Complex.I | ⟨3, _⟩ => -Complex.I)
        (hζ_sq : star ζ * ζ = 1) :
        (star (frameVec 1 (Sum.inr (⟨(a, b), hab⟩, k))) ⬝ᵥ
          H *ᵥ frameVec 1 (Sum.inr (⟨(a, b), hab⟩, k))).re =
        ((H a a).re + (H b b).re) / 2 + (ζ * H a b).re := by
      have hv (r : Fin (m + 1)) : frameVec 1 (Sum.inr (⟨(a, b), hab⟩, k)) r =
          ((Real.sqrt 2 : ℂ)⁻¹) * ((1 : Matrix _ _ ℂ) r a + ζ * (1 : Matrix _ _ ℂ) r b) := by
        simp [frameVec, hζ]
      have hcalc : star (frameVec 1 (Sum.inr (⟨(a, b), hab⟩, k))) ⬝ᵥ
          H *ᵥ frameVec 1 (Sum.inr (⟨(a, b), hab⟩, k)) =
          (2 : ℂ)⁻¹ * (H a a + (star ζ * ζ) * H b b + ζ * H a b + star ζ * H b a) := by
        simp only [dotProduct, mulVec, Pi.star_apply, hv, Matrix.one_apply, star_mul', star_add,
          star_inv_sqrt2, apply_ite star, star_zero, add_mul, mul_add, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        linear_combination (H a a + star ζ * ζ * H b b + ζ * H a b + star ζ * H b a) *
          inv_sqrt2_mul
      rw [hcalc, hζ_sq, one_mul, hba]
      have hconj : (star ζ * star (H a b)).re = (ζ * H a b).re := by
        rw [← star_mul', Complex.star_def, Complex.conj_re]
      have hhalf : ((2 : ℂ)⁻¹ * (H a a + H b b + ζ * H a b + star ζ * star (H a b))).re =
          ((H a a).re + (H b b).re + (ζ * H a b).re + (star ζ * star (H a b)).re) / 2 := by
        rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        simp only [Complex.add_re]; ring
      rw [hhalf, hconj]; ring
    have h0 := hq_sub (Sum.inr (⟨(a, b), hab⟩, 0))
    have h1 := hq_sub (Sum.inr (⟨(a, b), hab⟩, 1))
    have h2 := hq_sub (Sum.inr (⟨(a, b), hab⟩, 2))
    have h3 := hq_sub (Sum.inr (⟨(a, b), hab⟩, 3))
    rw [hquad 0 1 rfl (by simp), one_mul] at h0
    rw [hquad 1 (-1) rfl (by simp), neg_mul, one_mul, Complex.neg_re] at h1
    rw [hquad 2 Complex.I rfl (by simp), Complex.I_mul_re] at h2
    rw [hquad 3 (-Complex.I) rfl (by simp), neg_mul, Complex.neg_re, Complex.I_mul_re,
      neg_neg] at h3
    rw [abs_le] at h0 h1 h2 h3 ⊢
    exact ⟨⟨by linarith, by linarith⟩, by rw [abs_le]; exact ⟨by linarith, by linarith⟩⟩
  have hre_im : |(H i j).re| ≤ C ∧ |(H i j).im| ≤ C := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair_re_im i j hij
    · have hq : (star (frameVec 1 (Sum.inl i)) ⬝ᵥ H *ᵥ frameVec 1 (Sum.inl i)).re = (H i i).re := by
        have : star (frameVec 1 (Sum.inl i)) ⬝ᵥ H *ᵥ frameVec 1 (Sum.inl i) = H i i := by
          simp [frameVec, dotProduct, mulVec, Matrix.one_apply]
        rw [this]
      have him : (H i i).im = 0 := by
        have h1 : star (H i i) = H i i := congrFun (congrFun hH i) i
        exact Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using h1)
      refine ⟨?_, by rw [him, abs_zero]; exact hC_nn⟩
      rw [← hq]; exact hq_sub (Sum.inl i)
    · have hij_eq : H i j = star (H j i) := by
        have := congrFun (congrFun hH i) j
        simpa [conjTranspose_apply] using this.symm
      rw [hij_eq, Complex.star_def, Complex.conj_re, Complex.conj_im, abs_neg]
      exact hpair_re_im j i hji
  have hnorm_le : ‖H i j‖ ≤ |(H i j).re| + |(H i j).im| := by
    have h1' : H i j = ((H i j).re : ℂ) + ((H i j).im : ℂ) * Complex.I :=
      (Complex.re_add_im (H i j)).symm
    calc ‖H i j‖ = ‖((H i j).re : ℂ) + ((H i j).im : ℂ) * Complex.I‖ := by rw [← h1']
      _ ≤ ‖((H i j).re : ℂ)‖ + ‖((H i j).im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(H i j).re| + |(H i j).im| := by simp
  change ‖H i j‖ ≤ 2 * C
  linarith [hre_im.1, hre_im.2, hnorm_le]

/-- **Finite positive Hermitian frame theorem**: for any `0 < lam_A ≤ Lam_A`, there exists a
finite family of unit vectors `e : Fin (N₀ + 1) → Fin (m + 1) → ℂ` and positive bounds
`0 < c_* ≤ C_*` such that:
1. Entrywise differences of any two Hermitian matrices are controlled by `2 * C` whenever all
   frame directional quadratic forms differ by at most `C`;
2. Every Hermitian matrix `A` with `lam_A I ≤ A ≤ Lam_A I` decomposes as
   `A = ∑ s, β_s • rankOne (e s)` with `c_* ≤ β_s ≤ C_*`. -/
theorem exists_finite_pos_herm_decomp {m : ℕ} {lam_A Lam_A : ℝ}
    (hlam : 0 < lam_A) (hle : lam_A ≤ Lam_A) :
    ∃ (N₀ : ℕ) (e : Fin (N₀ + 1) → Fin (m + 1) → ℂ) (c_star C_star : ℝ),
      0 < c_star ∧ c_star ≤ C_star ∧
      (∀ s, ∑ r : Fin (m + 1), ‖e s r‖ ^ 2 = 1) ∧
      (∀ (H₁ H₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        H₁.IsHermitian → H₂.IsHermitian → ∀ C : ℝ,
        (∀ s, |(star (e s) ⬝ᵥ H₁ *ᵥ e s).re - (star (e s) ⬝ᵥ H₂ *ᵥ e s).re| ≤ C) →
        ∀ i j, ‖H₁ i j - H₂ i j‖ ≤ 2 * C) ∧
      ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
        A.IsHermitian →
        (∀ v : Fin (m + 1) → ℂ,
          lam_A * ∑ r, ‖v r‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re ∧
          (star v ⬝ᵥ A *ᵥ v).re ≤ Lam_A * ∑ r, ‖v r‖ ^ 2) →
        ∃ β : Fin (N₀ + 1) → ℝ,
          (∀ s, c_star ≤ β s ∧ β s ≤ C_star) ∧
          ∀ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
            ((A * B).trace).re = ∑ s : Fin (N₀ + 1), β s * (star (e s) ⬝ᵥ B *ᵥ e s).re := by
  let n : ℕ := m + 1
  have hLam_pos : 0 < Lam_A := hlam.trans_le hle
  let c₀ : ℝ := lam_A / (8 * (n : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let K : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {A | A.IsHermitian ∧ ∀ v : Fin n → ℂ,
      (lam_A / 2) * ∑ r, ‖v r‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re ∧
      (star v ⬝ᵥ A *ᵥ v).re ≤ Lam_A * ∑ r, ‖v r‖ ^ 2}
  have hK_closed : IsClosed K := by
    have hHerm_cl : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.IsHermitian} := by
      have : {A : Matrix (Fin n) (Fin n) ℂ | A.IsHermitian} =
          ⋂ i : Fin n, ⋂ j : Fin n, {A | star (A j i) = A i j} := by
        ext A
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩
      rw [this]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
      · exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      · exact (continuous_apply j).comp (continuous_apply i)
    have hquad_cont (v : Fin n → ℂ) :
        Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ (star v ⬝ᵥ A *ᵥ v).re) := by
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, mulVec]
      fun_prop
    have hbd_cl : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | ∀ v : Fin n → ℂ,
        (lam_A / 2) * ∑ r, ‖v r‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re ∧
        (star v ⬝ᵥ A *ᵥ v).re ≤ Lam_A * ∑ r, ‖v r‖ ^ 2} := by
      have : {A : Matrix (Fin n) (Fin n) ℂ | ∀ v : Fin n → ℂ,
          (lam_A / 2) * ∑ r, ‖v r‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re ∧
          (star v ⬝ᵥ A *ᵥ v).re ≤ Lam_A * ∑ r, ‖v r‖ ^ 2} =
          ⋂ v : Fin n → ℂ, ({A | (lam_A / 2) * ∑ r, ‖v r‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re} ∩
            {A | (star v ⬝ᵥ A *ᵥ v).re ≤ Lam_A * ∑ r, ‖v r‖ ^ 2}) := by
        ext A; simp
      rw [this]
      exact isClosed_iInter fun v ↦
        (isClosed_le continuous_const (hquad_cont v)).inter
          (isClosed_le (hquad_cont v) continuous_const)
    exact hHerm_cl.inter hbd_cl
  have hK_compact : IsCompact K := by
    let box : Set (Matrix (Fin n) (Fin n) ℂ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ closedBall (0 : ℂ) Lam_A
    have hbox_cpt : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) Lam_A
    refine hbox_cpt.of_isClosed_subset hK_closed fun A hA i _ j _ ↦ ?_
    rw [mem_closedBall_zero_iff]
    exact norm_entry_le_of_herm_quad_bounds hA.1 (fun v ↦
      ⟨(by positivity : (0 : ℝ) ≤ (lam_A / 2) * ∑ r, ‖v r‖ ^ 2).trans (hA.2 v).1,
        (hA.2 v).2⟩) i j
  have hdiag (A₀ : K) : ∃ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i j : Fin n, i ≠ j → ‖(Uᴴ * A₀.val * U) i j‖ < c₀ / 4 := by
    obtain ⟨P, μ, _, h1, h2⟩ := exists_simultaneous_diag (Matrix.PosDef.one (n :=
        Fin n)) A₀.property.1
    let U : Matrix (Fin n) (Fin n) ℂ := P.map star
    have hUH : Uᴴ = Pᵀ := by ext r s; simp [U, conjTranspose_apply, transpose_apply]
    have hU1 : Uᴴ * U = 1 := by rw [hUH]; simpa [U] using h1
    have hU_det : IsUnit U.det := isUnit_iff_ne_zero.2 fun h0 ↦ by
      have := congrArg Matrix.det hU1
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact one_ne_zero this.symm
    have hU2 : U * Uᴴ = 1 := by
      rw [← Matrix.inv_eq_left_inv hU1, Matrix.mul_nonsing_inv U hU_det]
    refine ⟨U, hU1, hU2, fun i j hij ↦ ?_⟩
    rw [hUH, h2, Matrix.diagonal_apply_ne _ hij, norm_zero]
    positivity
  choose U_of hU1_of hU2_of hU_off using hdiag
  let W (A₀ : K) : Set (Matrix (Fin n) (Fin n) ℂ) :=
    ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {A | ‖((U_of A₀)ᴴ * A * U_of A₀) i j‖ < c₀ / 4}
  have hW_open (A₀ : K) : IsOpen (W A₀) := by
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦
        ‖((U_of A₀)ᴴ * A * U_of A₀) i j‖) := by
      refine continuous_norm.comp ?_
      simp only [Matrix.mul_apply, Finset.sum_mul]
      fun_prop
    exact isOpen_lt hcont continuous_const
  have hK_cov : K ⊆ ⋃ A₀ : K, W A₀ := fun A hA ↦ by
    refine mem_iUnion.2 ⟨⟨A, hA⟩, ?_⟩
    simp only [W, mem_iInter, mem_ofPred_eq]
    exact fun i j hij ↦ hU_off ⟨A, hA⟩ i j hij
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover W hW_open hK_cov
  let S := Option {x : K // x ∈ t} × FrameIdx m
  have hS_ne : Nonempty S := ⟨(none, Sum.inl 0)⟩
  let N_tot : ℕ := Fintype.card S
  have hN_pos : 0 < N_tot := Fintype.card_pos
  let N₀ : ℕ := N_tot - 1
  have hN_eq : N₀ + 1 = N_tot := Nat.sub_add_cancel hN_pos
  let equivS : Fin (N₀ + 1) ≃ S := (Fintype.equivFinOfCardEq hN_eq.symm).symm
  let U_idx : Option {x : K // x ∈ t} → Matrix (Fin n) (Fin n) ℂ
    | none => 1
    | some a => U_of a.val
  have hU_idx1 (o : Option {x : K // x ∈ t}) : (U_idx o)ᴴ * U_idx o = 1 := by
    cases o with
    | none => simp [U_idx]
    | some a => exact hU1_of a.val
  let eS : S → Fin n → ℂ := fun p ↦ frameVec (U_idx p.1) p.2
  let e : Fin (N₀ + 1) → Fin n → ℂ := fun s ↦ eS (equivS s)
  let ε_shift : ℝ := lam_A / (2 * (N_tot : ℝ))
  have hε_pos : 0 < ε_shift := by positivity
  let c_star : ℝ := ε_shift
  let C_star : ℝ := Lam_A + c₀ + ε_shift
  refine ⟨N₀, e, c_star, C_star, hε_pos, by linarith [hLam_pos, hc₀_pos], ?_, ?_, ?_⟩
  · intro s
    exact frameVec_norm_sq (hU_idx1 (equivS s).1) (equivS s).2
  · intro H₁ H₂ hH₁ hH₂ C hbd i j
    refine norm_sub_entry_le_of_frameVec_one hH₁ hH₂ (fun idx ↦ ?_) i j
    have hs := hbd (equivS.symm (none, idx))
    simpa [e, eS, U_idx] using hs
  · intro A hA hA_bd
    let E_mat : Matrix (Fin n) (Fin n) ℂ := ∑ s : S, ((ε_shift : ℝ) : ℂ) • rankOne (eS s)
    let A' : Matrix (Fin n) (Fin n) ℂ := A - E_mat
    have hE_herm : E_mat.IsHermitian := by
      ext i j
      simp only [E_mat, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        rankOne, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Complex.star_def, Complex.conj_ofReal]
      ring
    have hA'_herm : A'.IsHermitian := hA.sub hE_herm
    have hE_quad (v : Fin n → ℂ) :
        0 ≤ (star v ⬝ᵥ E_mat *ᵥ v).re ∧
        (star v ⬝ᵥ E_mat *ᵥ v).re ≤ (lam_A / 2) * ∑ r, ‖v r‖ ^ 2 := by
      have hterm (s : S) :
          (star v ⬝ᵥ (rankOne (eS s)) *ᵥ v).re = ‖star v ⬝ᵥ eS s‖ ^ 2 := by
        have h1 : star v ⬝ᵥ (rankOne (eS s)) *ᵥ v = (star v ⬝ᵥ eS s) * star (star v ⬝ᵥ eS s) := by
          simp only [dotProduct, mulVec, rankOne, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hcs (s : S) : ‖star v ⬝ᵥ eS s‖ ^ 2 ≤ ∑ r, ‖v r‖ ^ 2 := by
        have h1 : ‖star v ⬝ᵥ eS s‖ ≤ ∑ r, ‖v r‖ * ‖eS s r‖ := by
          calc ‖∑ r, star (v r) * eS s r‖ ≤ ∑ r, ‖star (v r) * eS s r‖ := norm_sum_le _ _
            _ = ∑ r, ‖v r‖ * ‖eS s r‖ := Finset.sum_congr rfl fun r _ ↦ by simp
        have h2 : (∑ r, ‖v r‖ * ‖eS s r‖) ^ 2 ≤
            (∑ r, ‖v r‖ ^ 2) * (∑ r, ‖eS s r‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖v r‖) (fun r ↦ ‖eS s r‖)
        have h3 : ∑ r, ‖eS s r‖ ^ 2 = 1 := frameVec_norm_sq (hU_idx1 s.1) s.2
        rw [h3, mul_one] at h2
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      have hsum_eq : (star v ⬝ᵥ E_mat *ᵥ v).re = ∑ s : S, ε_shift * ‖star v ⬝ᵥ eS s‖ ^ 2 := by
        simp only [E_mat, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [hterm s]
      rw [hsum_eq]
      refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg hε_pos.le (sq_nonneg _), ?_⟩
      calc ∑ s : S, ε_shift * ‖star v ⬝ᵥ eS s‖ ^ 2
          ≤ ∑ _s : S, ε_shift * ∑ r, ‖v r‖ ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hcs s) hε_pos.le
        _ = (N_tot : ℝ) * (ε_shift * ∑ r, ‖v r‖ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_tot]
        _ = (lam_A / 2) * ∑ r, ‖v r‖ ^ 2 := by
            simp only [ε_shift]; field_simp [(Nat.cast_pos.2 hN_pos).ne']
    have hA'_mem : A' ∈ K := by
      refine ⟨hA'_herm, fun v ↦ ?_⟩
      have hsub_re : (star v ⬝ᵥ A' *ᵥ v).re =
          (star v ⬝ᵥ A *ᵥ v).re - (star v ⬝ᵥ E_mat *ᵥ v).re := by
        simp only [A', Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      rw [hsub_re]
      exact ⟨by linarith [(hA_bd v).1, (hE_quad v).2], by linarith [(hA_bd v).2, (hE_quad v).1]⟩
    have hA'_cov := ht hA'_mem
    simp only [mem_iUnion] at hA'_cov
    obtain ⟨A₀, hA₀_t, hA'_W⟩ := hA'_cov
    let o₀ : Option {x : K // x ∈ t} := some ⟨A₀, hA₀_t⟩
    let U := U_of A₀
    let D := Uᴴ * A' * U
    have hD_herm : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hA'_herm.eq, ← Matrix.mul_assoc]
    have hU_A' : A' = U * D * Uᴴ := by
      simp only [D]
      calc A' = 1 * A' * 1 := by simp
        _ = (U * Uᴴ) * A' * (U * Uᴴ) := by rw [hU2_of A₀]
        _ = U * (Uᴴ * A' * U) * Uᴴ := by simp only [← Matrix.mul_assoc]
    let γ : FrameIdx m → ℝ := fun
      | Sum.inl i => (D i i).re - (m : ℝ) * c₀
      | Sum.inr (⟨(i, j), _⟩, k) => match k with
          | ⟨0, _⟩ => c₀ / 2 + (D i j).re
          | ⟨1, _⟩ => c₀ / 2 - (D i j).re
          | ⟨2, _⟩ => c₀ / 2 - (D i j).im
          | ⟨3, _⟩ => c₀ / 2 + (D i j).im
    have hγ_bd (idx : FrameIdx m) : 0 ≤ γ idx ∧ γ idx ≤ Lam_A + c₀ := by
      cases idx with
      | inl i =>
        let u_i : Fin n → ℂ := fun r ↦ U r i
        have hu_norm : ∑ r, ‖u_i r‖ ^ 2 = 1 := frameVec_norm_sq (hU1_of A₀) (Sum.inl i)
        have hDii : (D i i).re = (star u_i ⬝ᵥ A' *ᵥ u_i).re := by
          have : D i i = star u_i ⬝ᵥ A' *ᵥ u_i := by
            simp only [D, U, u_i, Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec,
              Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          rw [this]
        have hbd_i := hA'_mem.2 u_i
        rw [hu_norm, mul_one, mul_one, ← hDii] at hbd_i
        have hmc : (m : ℝ) * c₀ ≤ lam_A / 8 := by
          simp only [c₀, n]
          have hmle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
          have h1 : (m : ℝ) * (lam_A / (8 * ((m + 1 : ℕ) : ℝ))) =
              ((m : ℝ) / ((m : ℝ) + 1)) * (lam_A / 8) := by
            push_cast; field_simp
          rw [h1]
          have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hmle
          nlinarith
        simp only [γ]
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ (m : ℝ) * c₀ by positivity]⟩
      | inr p =>
        rcases p with ⟨⟨⟨i, j⟩, hij⟩, k⟩
        have hoff : ‖D i j‖ < c₀ / 4 := by
          simp only [W, mem_iInter, mem_ofPred_eq] at hA'_W
          exact hA'_W i j hij.ne
        have hre : |(D i j).re| ≤ c₀ / 4 := (Complex.abs_re_le_norm _).trans hoff.le
        have him : |(D i j).im| ≤ c₀ / 4 := (Complex.abs_im_le_norm _).trans hoff.le
        rw [abs_le] at hre him
        fin_cases k <;> simp only [γ] <;> constructor <;> linarith
    let βS : S → ℝ := fun p ↦ ε_shift + if p.1 = o₀ then γ p.2 else 0
    let β : Fin (N₀ + 1) → ℝ := fun s ↦ βS (equivS s)
    refine ⟨β, fun s ↦ ?_, fun B ↦ ?_⟩
    · simp only [β, βS, c_star, C_star]
      split_ifs with ho
      · exact ⟨by linarith [(hγ_bd (equivS s).2).1], by linarith [(hγ_bd (equivS s).2).2]⟩
      · exact ⟨by linarith, by linarith [hLam_pos, hc₀_pos]⟩
    · have hA_eq : A = ∑ p : S, ((βS p : ℝ) : ℂ) • rankOne (eS p) := by
        have hdecomp : A' = ∑ idx : FrameIdx m, ((γ idx : ℝ) : ℂ) • rankOne (frameVec U idx) :=
          hU_A'.trans (unitary_frame_decomp hD_herm)
        have hA_add : A = E_mat + A' := by simp [A']
        rw [hA_add, hdecomp]
        simp only [E_mat, βS, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
        congr 1
        have hsum_o : ∑ p : S, ((if p.1 = o₀ then γ p.2 else 0 : ℝ) : ℂ) • rankOne (eS p) =
            ∑ idx : FrameIdx m, ((γ idx : ℝ) : ℂ) • rankOne (frameVec U idx) := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ o : Option {x : K // x ∈ t},
              ∑ idx : FrameIdx m, ((if o = o₀ then γ idx else 0 : ℝ) : ℂ) •
                rankOne (eS (o, idx)) =
              if o = o₀ then ∑ idx : FrameIdx m, ((γ idx : ℝ) : ℂ) • rankOne (eS (o, idx))
              else 0 := fun o ↦ by
            by_cases ho : o = o₀ <;> simp [ho]
          simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rfl
        exact hsum_o.symm
      rw [hA_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine (Equiv.sum_comp equivS _).symm.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      simp only [β, e, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, rankOne_trace_mul,
        Complex.re_ofReal_mul]

end HermLinAlg

end TauCeti.SmoothTwoForm.IsKahler
