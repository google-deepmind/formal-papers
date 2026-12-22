module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.ExteriorExclusion
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Intermediate Spectral Exterior Exclusion

This module establishes the intermediate spectral exclusion (`intermediate_spectral_exclusion_pi`)
for independent real symmetric generalized Wigner ensembles on `Measure.pi ν`, combining
`weak_event_at_neg_two_thirds`, exterior Schur self-improvement
(`norm_resolvent_diag_sub_m_sc_le_exterior_of_schur`), `selfConsistent_interior_stability`, and
1D grid fluctuation averaging (`FluctuationMoment`) at height `η = N^{-2/3}` to eliminate all
eigenvalues in `[-M_1, -5] ∪ [5, M_1]`.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Intermediate spectral exclusion (`5 ≤ |λ_k| ≤ M_1`) -/

section IntermediateExclusion

/-- Polynomial upper bound on `fluctMomentBadBound N p K z` for general bounded `|z.re| ≤ R_re`. -/
theorem fluctMomentBadBound_le_of_re {N p : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {R_re η_max : ℝ}
    (hK : (K : ℝ) ≤ 1) (hR : 0 ≤ R_re) (hηmax : 0 ≤ η_max)
    {z : ℂ} (hre : |z.re| ≤ R_re) (him_lo : (N : ℝ)⁻¹ ≤ z.im) (him_hi : z.im ≤ η_max) :
    fluctMomentBadBound N p K z ≤
      ((16 * (p : ℝ) + 4) ^ (2 * p + 1) * (2 + R_re + η_max) ^ (8 * p + 1) *
        (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1)) *
        (N : ℝ) ^ (24 * p + 4) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
  have hz_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) him_lo
  have hinv_le : z.im⁻¹ ≤ (N : ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hN_pos) him_lo
  have hNinv_le : (N : ℝ) * z.im⁻¹ ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hinv_le hN_pos.le
  have hz_norm : ‖z‖ ≤ R_re + η_max := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz_pos] at h1; linarith
  have hmax_le : max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹) ≤
      (2 + R_re + η_max) * (N : ℝ) ^ 2 := by
    refine max_le ?_ ?_
    · calc z.im⁻¹ ≤ (N : ℝ) := hinv_le
        _ ≤ (N : ℝ) ^ 2 := by nlinarith
        _ ≤ (2 + R_re + η_max) * (N : ℝ) ^ 2 := by nlinarith
    · calc 1 + ‖z‖ + (N : ℝ) * z.im⁻¹
          ≤ (1 + R_re + η_max) + (N : ℝ) ^ 2 := by linarith
        _ ≤ (1 + R_re + η_max) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 := by nlinarith
        _ = (2 + R_re + η_max) * (N : ℝ) ^ 2 := by ring
  have hfac2 : 2 * ((N : ℝ) ^ 2 + 1) *
      (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1)) ≤
      (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) * (N : ℝ) ^ 2 := by
    have hN2p : 2 * ((N : ℝ) ^ 2 + 1) ≤ 4 * (N : ℝ) ^ 2 := by linarith
    have hK2 : (K : ℝ) + 1 ≤ 2 := by linarith
    have hc : 0 ≤ 8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 := by positivity
    calc 2 * ((N : ℝ) ^ 2 + 1) *
          (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))
        ≤ (4 * (N : ℝ) ^ 2) *
            (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * 2) :=
          mul_le_mul hN2p (mul_le_mul_of_nonneg_left hK2 hc) (by positivity) (by positivity)
      _ = (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) * (N : ℝ) ^ 2 := by ring
  rw [fluctMomentBadBound_def]
  have hp1 : (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1) ≤
      (2 + R_re + η_max) ^ (8 * p + 1) * ((N : ℝ) ^ 2) ^ (8 * p + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (le_trans (by positivity) (le_max_left _ _)) hmax_le _
  have hp2 : (2 * ((N : ℝ) ^ 2 + 1) *
      (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ (4 * p + 1) ≤
      (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1) *
        ((N : ℝ) ^ 2) ^ (4 * p + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hfac2 _
  have hNpow : ((N : ℝ) ^ 2) ^ (8 * p + 1) * ((N : ℝ) ^ 2) ^ (4 * p + 1) =
      (N : ℝ) ^ (24 * p + 4) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  calc (16 * (p : ℝ) + 4) ^ (2 * p + 1) *
        (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1) *
        (2 * ((N : ℝ) ^ 2 + 1) *
          (8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 * ((K : ℝ) + 1))) ^ (4 * p + 1)
      ≤ (16 * (p : ℝ) + 4) ^ (2 * p + 1) *
          ((2 + R_re + η_max) ^ (8 * p + 1) * ((N : ℝ) ^ 2) ^ (8 * p + 1)) *
          ((64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1) *
            ((N : ℝ) ^ 2) ^ (4 * p + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2 (by positivity)
          (by positivity)
    _ = ((16 * (p : ℝ) + 4) ^ (2 * p + 1) * (2 + R_re + η_max) ^ (8 * p + 1) *
          (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1)) *
          (((N : ℝ) ^ 2) ^ (8 * p + 1) * ((N : ℝ) ^ 2) ^ (4 * p + 1)) := by ring
    _ = _ := by rw [hNpow]

/-- The bottom imaginary grid point equals `η_min` whenever `0 < η_min` and `1 ≤ N`. -/
private lemma localLawGridIm_last_eq {N : ℕ} (hN : 1 ≤ N) {η_max η_min : ℝ} (hη : 0 < η_min) :
    localLawGridIm N η_max η_min (Fin.last _) = η_min := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [localLawGridIm_def]
  refine max_eq_left ?_
  have hceil : η_max * (N : ℝ) ^ 5 ≤ (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have hdiv : η_max ≤ (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) / (N : ℝ) ^ 5 :=
    (le_div_iff₀ (by positivity)).mpr hceil
  simp only [Fin.val_last]; linarith only [hdiv, hη]

/-- Minor-shift bound in terms of `Im m_N(z)` from Schur off-diagonal row bounds. -/
private lemma norm_wignerMinorShift_le_of_schur {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ : ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ)) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (hoff : ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im)) :
    ‖wignerMinorShift A S z i‖ ≤
      4 * c₂ * (((N : ℝ) * B) / ((N : ℝ) * z.im)) *
        ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ := by
    have h1 := (hS_nn i i).trans (hS_le i i)
    rwa [le_div_iff₀ hN_pos, zero_mul] at h1
  have hms := norm_wignerMinorShift_le_of_offDiag_le hA hR S hz i (hS_nn i) (hS_le i) hoff
  have htr := im_minorResolvent_trace_le_two_mul hN hA hR hz hB hBη i hGii hoff
  have htr_nn : 0 ≤
      ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_nonneg fun j _ ↦
      ((hA.submatrix (↑)).im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le
  have htr_div :
      ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im / z.im ≤
        2 * (N : ℝ) * ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im / z.im :=
    div_le_div_of_nonneg_right htr hz.le
  calc ‖wignerMinorShift A S z i‖
      ≤ ‖(A - z • 1)⁻¹ i i‖ * (c₂ / (N : ℝ)) * (Real.sqrt B) ^ 2 *
          ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im /
            z.im) := hms
    _ ≤ 2 * (c₂ / (N : ℝ)) * B *
          (2 * (N : ℝ) * ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im / z.im) := by
        rw [Real.sq_sqrt hB]
        refine mul_le_mul ?_ htr_div (div_nonneg htr_nn hz.le) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGii (by positivity)) hB
    _ = 4 * c₂ * (((N : ℝ) * B) / ((N : ℝ) * z.im)) *
          ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im := by
        field_simp [hN_pos.ne', hz.ne']; ring

/-- Deterministic exterior resolvent and Schur error bounds on the weak local-law event at
height `η = N^{-2/3}` for grid points with `4 ≤ |Re z| ≤ M_1 + 1`. -/
private lemma spectralExclusion_on_weak {c₁ c₂ c₃ M_1 : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hM1 : 5 ≤ M_1)
    {N : ℕ} (hN1 : 1 ≤ N) (hM1_leN : M_1 + 1 ≤ (N : ℝ)) (h202c3 : 202 * c₃ ≤ (N : ℝ))
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (K' : ℝ≥0)
    (hS_le : ∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N,
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hNB_le : (N : ℝ) * ((N : ℝ) ^ (1 / 80 : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (1 / 40 : ℝ))
    (hBη : 4 * ((N : ℝ) ^ (1 / 80 : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)))
    (hBη_ext : 12800 * c₂ * ((N : ℝ) ^ (1 / 80 : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)))
    (hNext : 1600 * (c₃ + 1 + 2 * c₂ + 20 + 400 * c₂) + 2560000 ≤ (N : ℝ) ^ (1 / 40 : ℝ))
    (hNoff : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ))
    (hΦ_le_cm : (N : ℝ) ^ (-(31 / 120 : ℝ)) ≤ 1 / (2 * (M_1 + 3)))
    (hΩw_diag : ∀ x ∈ weakLocalLawEvent N ν K' (localLawEtaMax c₁ c₂)
        ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (1 / 80 : ℝ)),
      ∀ z : ℂ, |z.re| ≤ 2 * (N : ℝ) → z.im = (N : ℝ) ^ (-(2 / 3 : ℝ)) →
      ∀ i : Fin N,
        ‖(symMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          1 / 1000)
    (a : Fin (4 * N ^ 6 + 1)) (ha_lo : 4 ≤ |localLawGridRe N a|)
    (ha_hi : |localLawGridRe N a| ≤ M_1 + 1)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    (hx : x ∈ weakLocalLawEvent N ν K' (localLawEtaMax c₁ c₂)
      ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (1 / 80 : ℝ))) :
    let A := symMatrixOfUpper x
    let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
    let z := localLawGridPt N (localLawEtaMax c₁ c₂) ((N : ℝ) ^ (-(2 / 3 : ℝ))) a (Fin.last _)
    (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ (-(31 / 120 : ℝ))) ∧
    (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ (-(31 / 120 : ℝ))) ∧
    (∀ i : Fin N, 1 / (2 * (M_1 + 3)) ≤ ‖(A - z • 1)⁻¹ i i‖) ∧
    (∀ i : Fin N, ‖wignerQuadFluct A S z i‖ ≤ (N : ℝ) ^ (-(31 / 120 : ℝ))) ∧
    (∀ i : Fin N, ‖wignerSchurError A S z i‖ ≤
      (1 + 10 * c₂) * (N : ℝ) ^ (-(31 / 120 : ℝ))) := by
  intro A S z
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set η_max : ℝ := localLawEtaMax c₁ c₂
  set L : ℝ := (N : ℝ) ^ (1 / 80 : ℝ)
  set η_min : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))
  set B : ℝ := L * (K' : ℝ)
  set c_m : ℝ := 1 / (2 * (M_1 + 3))
  set Φ : ℝ := (N : ℝ) ^ (-(31 / 120 : ℝ))
  set C_ext : ℝ := 1600 * (c₃ + 1 + 2 * c₂ + 20 + 400 * c₂) + 2560000
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η_min ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  have hB_nn : 0 ≤ B := by positivity
  have hNη_eq : (N : ℝ) * η_min = (N : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [η_min]; rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
  have hS_sym : ∀ i j, S i j = S j i := fun i j ↦ by simp [S, upperIdx_comm i j]
  have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun r ↦ sq_nonneg r
  have hz_im : z.im = η_min := by
    dsimp only [z]; rw [localLawGridPt_im, localLawGridIm_last_eq hN1 hη_pos]
  have hz_re : z.re = localLawGridRe N a := by dsimp only [z]; exact localLawGridPt_re ..
  have hA : A.IsHermitian := isHermitian_symMatrixOfUpper x
  have hR : ∀ u v, (A u v).im = 0 := fun u v ↦ by simp [A]
  have hre_z : |z.re| ≤ 2 * (N : ℝ) := by rw [hz_re]; linarith only [ha_hi, hM1_leN, hN_pos]
  have hre_ge21 : (21 / 10 : ℝ) ≤ |z.re| := by rw [hz_re]; linarith only [ha_lo]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hη_pos
  have hsmall : ∀ j : Fin N,
      ‖(A - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 1000 :=
    hΩw_diag x hx z hre_z hz_im
  rw [weakLocalLawEvent_def] at hx
  obtain ⟨hx_diag, hx_grid⟩ := hx
  have hdiag_i (i : Fin N) : ‖A i i‖ ≤ Real.sqrt B := by
    rw [show A i i = (x (upperIdx i i) : ℂ) from symMatrixOfUpper_apply_eq_upperIdx x i i,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := (hx_diag i).le
    rwa [← Real.sqrt_mul (by positivity)] at h1
  have hoff_i (i : Fin N) (j : {u : Fin N // u ≠ i}) :
      ‖∑ u : {u // u ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) j u *
            A u.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im) := by
    have h1 := ((hx_grid a (Fin.last _)).1 i j).le
    have h2 : Real.sqrt L * Real.sqrt ((K' : ℝ) * minorImDiag x z i j) =
        Real.sqrt B * Real.sqrt (minorImDiag x z i j) := by
      rw [← Real.sqrt_mul (by positivity), ← mul_assoc, Real.sqrt_mul hB_nn]
    rw [h2, minorImDiag_def] at h1
    exact h1
  have hquad_i (i : Fin N) :
      ‖star (fun u : {u // u ≠ i} ↦ A u.val i) ⬝ᵥ
            ((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
              fun u : {u // u ≠ i} ↦ A u.val i) -
          ∑ j : {u // u ≠ i}, (S i j.val : ℂ) *
            (((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
        B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹).trace).im /
            z.im) := by
    have h1 := ((hx_grid a (Fin.last _)).2 i).le
    rw [minorImTrace_def] at h1
    exact h1
  have hext := norm_resolvent_diag_sub_m_sc_le_exterior_of_schur hN1 hA hR S hc₃ h202c3 hS_sym
    hS_nn hS_le hrow hz_pos hre_ge21 hB_nn (by rw [hz_im]; exact hBη)
    (by rw [hz_im]; exact hBη_ext) hsmall hdiag_i hoff_i hquad_i
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : m.im ≤ 100 * η_min := by
    have := im_resolventTransform_le_of_abs_re_ge hz_pos hre_ge21
    rwa [hz_im] at this
  have hm_im_nn : 0 ≤ m.im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
  have hNB2_div : ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) ≤ (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
    rw [hz_im, hNη_eq]
    have hsq : ((N : ℝ) * B) ^ 2 ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
      calc ((N : ℝ) * B) ^ 2 ≤ ((N : ℝ) ^ (1 / 40 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hNB_le 2
        _ = (N : ℝ) ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 40 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
            congr 1; norm_num
    rw [show (-(17 / 60 : ℝ)) = 1 / 20 - 1 / 3 by norm_num, Real.rpow_sub hN_pos]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hsqrtB_39 : Real.sqrt B ≤ (N : ℝ) ^ (-(39 / 80 : ℝ)) := by
    have h1 : B ≤ (N : ℝ) ^ (-(39 / 40 : ℝ)) := by
      rw [show (-(39 / 40 : ℝ)) = 1 / 40 - 1 by norm_num, Real.rpow_sub hN_pos, Real.rpow_one,
        le_div_iff₀' hN_pos]; exact hNB_le
    calc Real.sqrt B ≤ Real.sqrt ((N : ℝ) ^ (-(39 / 40 : ℝ))) := Real.sqrt_le_sqrt h1
      _ = (N : ℝ) ^ (-(39 / 80 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
  have hdiag_Φ (i : Fin N) : ‖(A - z • 1)⁻¹ i i - m‖ ≤ Φ := by
    have hNinv : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hsqrtB : Real.sqrt B ≤ (N : ℝ) ^ (-(17 / 60 : ℝ)) :=
      hsqrtB_39.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    have hterm4 : ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) ≤
        20 * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
      have hrt : Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) ≤ 20 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hq : 2 * m.im / ((N : ℝ) * z.im) ≤ 400 * (N : ℝ)⁻¹ := by
          rw [hz_im]
          calc 2 * m.im / ((N : ℝ) * η_min) ≤ 2 * (100 * η_min) / ((N : ℝ) * η_min) := by gcongr
            _ = 200 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne', hη_pos.ne']; ring
            _ ≤ 400 * (N : ℝ)⁻¹ := by nlinarith [inv_nonneg.mpr hN_pos.le]
        calc Real.sqrt (2 * m.im / ((N : ℝ) * z.im))
            ≤ Real.sqrt (400 * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hq
          _ = 20 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), show (400 : ℝ) = 20 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
                ← Real.rpow_mul hN_pos.le]
              congr 2; norm_num
      calc ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im))
          ≤ (N : ℝ) ^ (1 / 40 : ℝ) * (20 * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hNB_le hrt (Real.sqrt_nonneg _) (by positivity)
        _ = 20 * (N : ℝ) ^ (-(19 / 40 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hN_pos]; congr 2; norm_num
        _ ≤ 20 * (N : ℝ) ^ (-(17 / 60 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
    have hterm5 : 4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im) ≤
        400 * c₂ * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
      have hq : m.im / ((N : ℝ) * z.im) ≤ 100 * (N : ℝ)⁻¹ := by
        rw [hz_im]
        calc m.im / ((N : ℝ) * η_min) ≤ (100 * η_min) / ((N : ℝ) * η_min) := by gcongr
          _ = 100 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne', hη_pos.ne']
      have hrew : 4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im) =
          4 * c₂ * ((N : ℝ) * B) * (m.im / ((N : ℝ) * z.im)) := by ring
      rw [hrew]
      calc 4 * c₂ * ((N : ℝ) * B) * (m.im / ((N : ℝ) * z.im))
          ≤ 4 * c₂ * (N : ℝ) ^ (1 / 40 : ℝ) * (100 * (N : ℝ)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNB_le (by positivity)) hq
              (div_nonneg hm_im_nn (by positivity)) (by positivity)
        _ = 400 * c₂ * (N : ℝ) ^ (-(39 / 40 : ℝ)) := by
            rw [show 4 * c₂ * (N : ℝ) ^ (1 / 40 : ℝ) * (100 * (N : ℝ)⁻¹) =
              400 * c₂ * ((N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (-(1 : ℝ))) by
                rw [Real.rpow_neg_one]; ring, ← Real.rpow_add hN_pos]
            congr 2; norm_num
        _ ≤ 400 * c₂ * (N : ℝ) ^ (-(17 / 60 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by positivity)
    have hterm6 : 2560000 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) ≤
        2560000 * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hNB2_div (by norm_num)
    have htot : ‖(A - z • 1)⁻¹ i i - m‖ ≤ C_ext * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
      have h1 := hext i
      have hc3 : c₃ / (N : ℝ) ≤ c₃ * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hNinv hc₃
      have hc2 : 2 * c₂ / (N : ℝ) ≤ 2 * c₂ * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hNinv (by positivity)
      have hrew : 1600 * (c₃ * (N : ℝ) ^ (-(17 / 60 : ℝ)) + (N : ℝ) ^ (-(17 / 60 : ℝ)) +
            2 * c₂ * (N : ℝ) ^ (-(17 / 60 : ℝ)) + 20 * (N : ℝ) ^ (-(17 / 60 : ℝ)) +
            400 * c₂ * (N : ℝ) ^ (-(17 / 60 : ℝ))) +
          2560000 * (N : ℝ) ^ (-(17 / 60 : ℝ)) = C_ext * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
        dsimp only [C_ext]; ring
      linarith only [h1, hc3, hsqrtB, hc2, hterm4, hterm5, hterm6, hrew]
    calc ‖(A - z • 1)⁻¹ i i - m‖ ≤ C_ext * (N : ℝ) ^ (-(17 / 60 : ℝ)) := htot
      _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (-(17 / 60 : ℝ)) :=
          mul_le_mul_of_nonneg_right hNext (by positivity)
      _ = Φ := by rw [← Real.rpow_add hN_pos]; dsimp only [Φ]; congr 1; norm_num
  have hGii_im (i : Fin N) : ((A - z • 1)⁻¹ i i).im ≤ 100 * η_min + Φ := by
    have h1 : ((A - z • 1)⁻¹ i i).im - m.im ≤ ‖(A - z • 1)⁻¹ i i - m‖ := by
      simpa only [Complex.sub_im] using
        (le_abs_self _).trans (Complex.abs_im_le_norm ((A - z • 1)⁻¹ i i - m))
    linarith only [h1, hdiag_Φ i, hm_im]
  have hGii_im_le (i : Fin N) : ((A - z • 1)⁻¹ i i).im ≤ 2 * Φ := by
    have h1 : 100 * η_min ≤ Φ := by
      calc 100 * η_min ≤ (N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hNoff hη_pos.le
        _ = (N : ℝ) ^ (-(157 / 240 : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        _ ≤ Φ := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    linarith only [hGii_im i, h1]
  have hmN_im_le : ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i).im ≤ 2 * Φ := by
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, ((A - z • 1)⁻¹ i i).im
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * Φ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hGii_im_le i) (by positivity)
      _ = 2 * Φ := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  have hsqrt_im : Real.sqrt (2 * Φ / ((N : ℝ) * z.im)) ≤
      2 * (N : ℝ) ^ (-(71 / 240 : ℝ)) := by
    rw [hz_im, hNη_eq]
    have hq : 2 * Φ / (N : ℝ) ^ (1 / 3 : ℝ) = 2 * (N : ℝ) ^ (-(71 / 120 : ℝ)) := by
      dsimp only [Φ]; rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; norm_num
    rw [hq, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((N : ℝ) ^ _),
      ← Real.rpow_mul hN_pos.le]
    have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have hexp : -(71 / 120 : ℝ) * (1 / 2) = -(71 / 240) := by norm_num
    rw [hexp]; exact mul_le_mul_of_nonneg_right hrt2 (by positivity)
  have hoff_Φ (i j : Fin N) (hij : i ≠ j) : ‖(A - z • 1)⁻¹ i j‖ ≤ Φ := by
    have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
    have hGjj : ‖(A - z • 1)⁻¹ j j‖ ≤ 2 := by
      have := norm_sub_norm_le ((A - z • 1)⁻¹ j j) m; linarith only [this, hm1, hsmall j]
    have h1 := norm_resolvent_offDiag_le_of_schur hN1 hA hR hz_pos hB_nn
      (by rw [hz_im]; exact hBη) hij hGjj (hoff_i j ⟨i, hij⟩)
    have hrt : Real.sqrt (((A - z • 1)⁻¹ i i).im / ((N : ℝ) * z.im)) ≤
        2 * (N : ℝ) ^ (-(71 / 240 : ℝ)) :=
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hGii_im_le i) (by positivity))).trans
        hsqrt_im
    have hsqrtNB : Real.sqrt ((N : ℝ) * B) ≤ (N : ℝ) ^ (1 / 80 : ℝ) := by
      calc Real.sqrt ((N : ℝ) * B)
          ≤ Real.sqrt ((N : ℝ) ^ (1 / 40 : ℝ)) := Real.sqrt_le_sqrt hNB_le
        _ = (N : ℝ) ^ (1 / 80 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    calc ‖(A - z • 1)⁻¹ i j‖
        ≤ 3 * (N : ℝ) ^ (1 / 80 : ℝ) * (2 * (N : ℝ) ^ (-(71 / 240 : ℝ))) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtNB (by norm_num)) hrt
            (Real.sqrt_nonneg _) (by positivity))
      _ = 6 * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
          rw [show 3 * (N : ℝ) ^ (1 / 80 : ℝ) * (2 * (N : ℝ) ^ (-(71 / 240 : ℝ))) =
            6 * ((N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (-(71 / 240 : ℝ))) by ring,
            ← Real.rpow_add hN_pos]; congr 2; norm_num
      _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (-(17 / 60 : ℝ)) := by
          have h6 : (6 : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) :=
            (show (6 : ℝ) ≤ C_ext by dsimp only [C_ext]; linarith only [hc₃, hc₂_pos]).trans hNext
          exact mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = Φ := by rw [← Real.rpow_add hN_pos]; dsimp only [Φ]; congr 1; norm_num
  have hdiag_lo (i : Fin N) : c_m ≤ ‖(A - z • 1)⁻¹ i i‖ := by
    have hz_norm : ‖z‖ ≤ M_1 + 2 := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      rw [hz_re, hz_im, abs_of_pos hη_pos] at h1; linarith only [h1, ha_hi, hη_le1]
    have hm_ge : 2 * c_m ≤ ‖m‖ := by
      have h1 := bgg_norm_resTrans_semi_ge hz_pos
      have h2 : 2 * c_m ≤ (1 + ‖z‖)⁻¹ := by
        have : 2 * c_m = (M_1 + 3)⁻¹ := by
          dsimp only [c_m]; field_simp [(by linarith only [hM1] : M_1 + 3 ≠ 0)]
        rw [this]; exact inv_anti₀ (by positivity) (by linarith only [hz_norm])
      exact h2.trans h1
    have htri := norm_sub_norm_le m ((A - z • 1)⁻¹ i i)
    rw [norm_sub_rev] at htri
    linarith only [htri, hm_ge, hdiag_Φ i, hΦ_le_cm]
  have hfluct_Φ (i : Fin N) : ‖wignerQuadFluct A S z i‖ ≤ Φ := by
    have htr := im_minorResolvent_trace_le_two_mul hN1 hA hR hz_pos hB_nn
      (by rw [hz_im]; exact hBη) i
      (show ‖(A - z • 1)⁻¹ i i‖ ≤ 2 by
        have := norm_sub_norm_le ((A - z • 1)⁻¹ i i) m
        linarith only [this, hsmall i,
          norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos])
      (hoff_i i)
    have hrt : B * Real.sqrt ((((A.submatrix (↑) (↑) :
          Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹).trace.im / z.im) ≤
        ((N : ℝ) * B) * Real.sqrt (2 * (2 * Φ) / ((N : ℝ) * z.im)) := by
      have hrew : B * Real.sqrt (2 * (N : ℝ) * (2 * Φ) / z.im) =
          ((N : ℝ) * B) * Real.sqrt (2 * (2 * Φ) / ((N : ℝ) * z.im)) := by
        have hq : 2 * (N : ℝ) * (2 * Φ) / z.im =
            (N : ℝ) ^ 2 * (2 * (2 * Φ) / ((N : ℝ) * z.im)) := by
          field_simp [hN_pos.ne', hz_pos.ne']
        rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]; ring
      rw [← hrew]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hB_nn
      exact div_le_div_of_nonneg_right
        (htr.trans (mul_le_mul_of_nonneg_left hmN_im_le (by positivity))) hz_pos.le
    have hrt2 : Real.sqrt (2 * (2 * Φ) / ((N : ℝ) * z.im)) ≤
        4 * (N : ℝ) ^ (-(71 / 240 : ℝ)) := by
      have hq : 2 * (2 * Φ) / ((N : ℝ) * z.im) = 2 * (2 * Φ / ((N : ℝ) * z.im)) := by ring
      rw [hq, Real.sqrt_mul zero_le_two]
      have hrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      calc Real.sqrt 2 * Real.sqrt (2 * Φ / ((N : ℝ) * z.im))
          ≤ 2 * (2 * (N : ℝ) ^ (-(71 / 240 : ℝ))) :=
            mul_le_mul hrt2_le hsqrt_im (Real.sqrt_nonneg _) zero_le_two
        _ = 4 * (N : ℝ) ^ (-(71 / 240 : ℝ)) := by ring
    have hquad_bd : ‖star (fun u : {u // u ≠ i} ↦ A u.val i) ⬝ᵥ
          ((((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
            fun u : {u // u ≠ i} ↦ A u.val i) -
        ∑ j : {u // u ≠ i}, (S i j.val : ℂ) *
          (((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
        4 * (N : ℝ) ^ (-(65 / 240 : ℝ)) := by
      calc _ ≤ ((N : ℝ) * B) * Real.sqrt (2 * (2 * Φ) / ((N : ℝ) * z.im)) :=
            (hquad_i i).trans hrt
        _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * (4 * (N : ℝ) ^ (-(71 / 240 : ℝ))) :=
            mul_le_mul hNB_le hrt2 (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * (N : ℝ) ^ (-(65 / 240 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hN_pos]; congr 2; norm_num
    have hAii_bd : ‖A i i‖ ≤ (N : ℝ) ^ (-(65 / 240 : ℝ)) :=
      (hdiag_i i).trans (hsqrtB_39.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)))
    have h5 : (5 : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ) := (by norm_num : (5 : ℝ) ≤ 100).trans hNoff
    rw [wignerQuadFluct_def]
    calc ‖A i i - _‖ ≤ ‖A i i‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (N : ℝ) ^ (-(65 / 240 : ℝ)) + 4 * (N : ℝ) ^ (-(65 / 240 : ℝ)) :=
          add_le_add hAii_bd hquad_bd
      _ = 5 * (N : ℝ) ^ (-(65 / 240 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (-(65 / 240 : ℝ)) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = Φ := by rw [← Real.rpow_add hN_pos]; dsimp only [Φ]; congr 1; norm_num
  have hschur_le (i : Fin N) : ‖wignerSchurError A S z i‖ ≤ (1 + 10 * c₂) * Φ := by
    have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
    have hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
      have := norm_sub_norm_le ((A - z • 1)⁻¹ i i) m; linarith only [this, hm1, hsmall i]
    have hms := norm_wignerMinorShift_le_of_schur hN1 hA hR S hS_nn hS_le hz_pos hB_nn
      (by rw [hz_im]; exact hBη) i hGii (hoff_i i)
    have hms_le : ‖wignerMinorShift A S z i‖ ≤ 8 * c₂ * Φ := by
      have hnb_div : ((N : ℝ) * B) / ((N : ℝ) * z.im) ≤ 1 := by
        rw [hz_im, hNη_eq, div_le_one (by positivity)]
        exact hNB_le.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
      have hnn : 0 ≤ ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im := by
        have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
        rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
          (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz_pos) j).le)
      calc ‖wignerMinorShift A S z i‖
          ≤ 4 * c₂ * (((N : ℝ) * B) / ((N : ℝ) * z.im)) *
              ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im := hms
        _ ≤ 4 * c₂ * 1 * (2 * Φ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnb_div (by positivity)) hmN_im_le
              hnn (by positivity)
        _ = 8 * c₂ * Φ := by ring
    have hSii : ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ ≤ 2 * c₂ * Φ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS_nn i i)]
      have hNinv : (N : ℝ)⁻¹ ≤ Φ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      calc S i i * ‖(A - z • 1)⁻¹ i i‖ ≤ (c₂ / (N : ℝ)) * 2 :=
            mul_le_mul (hS_le i i) hGii (norm_nonneg _) (by positivity)
        _ = 2 * c₂ * (N : ℝ)⁻¹ := by ring
        _ ≤ 2 * c₂ * Φ := mul_le_mul_of_nonneg_left hNinv (by positivity)
    rw [wignerSchurError_def]
    calc ‖wignerQuadFluct A S z i + wignerMinorShift A S z i + (S i i : ℂ) * (A - z • 1)⁻¹ i i‖
        ≤ ‖wignerQuadFluct A S z i + wignerMinorShift A S z i‖ +
            ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ := norm_add_le _ _
      _ ≤ (‖wignerQuadFluct A S z i‖ + ‖wignerMinorShift A S z i‖) +
            ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (Φ + 8 * c₂ * Φ) + 2 * c₂ * Φ :=
          add_le_add (add_le_add (hfluct_Φ i) hms_le) hSii
      _ = (1 + 10 * c₂) * Φ := by ring
  exact ⟨hdiag_Φ, hoff_Φ, hdiag_lo, hfluct_Φ, hschur_le⟩

/-- Deterministic contradiction eliminating any eigenvalue `5 < |λ_k| ≤ M_1` on the intersection
of the weak local-law and exterior fluctuation-averaging events. -/
private lemma spectralExclusion_contra {c₁ c₂ c₃ M_1 : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hM1 : 5 ≤ M_1)
    {N : ℕ} (hN1 : 1 ≤ N) (hN_ge3 : (3 : ℝ) ≤ N)
    (hM1_leN : M_1 + 1 ≤ (N : ℝ)) (h202c3 : 202 * c₃ ≤ (N : ℝ))
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (K' : ℝ≥0)
    (hS_lo : ∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j)))
    (hS_le : ∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N,
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hNB_le : (N : ℝ) * ((N : ℝ) ^ (1 / 80 : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (1 / 40 : ℝ))
    (hBη : 4 * ((N : ℝ) ^ (1 / 80 : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)))
    (hBη_ext : 12800 * c₂ * ((N : ℝ) ^ (1 / 80 : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)))
    (hNext : 1600 * (c₃ + 1 + 2 * c₂ + 20 + 400 * c₂) + 2560000 ≤ (N : ℝ) ^ (1 / 40 : ℝ))
    (hNoff : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ))
    (hΦ_le_cm : (N : ℝ) ^ (-(31 / 120 : ℝ)) ≤ 1 / (2 * (M_1 + 3)))
    (hΦ_le_int : (N : ℝ) ^ (-(31 / 120 : ℝ)) ≤ (28 * (1 + 4 * c₂ / c₁))⁻¹)
    (hNres : 100 * (20 * c₂ +
      (1 + 10 * c₂) * (20 * (1 + 4 * c₂ / c₁) * c₃ + 8 * (1 + 4 * c₂ / c₁) * (1 + 10 * c₂)) +
      6 * c₃ +
      2 * (20 * (1 + 4 * c₂ / c₁) * c₃ + 8 * (1 + 4 * c₂ / c₁) * (1 + 10 * c₂)) ^ 2 + 400) ≤
      (N : ℝ) ^ (1 / 10 : ℝ))
    (hΩw_diag : ∀ x ∈ weakLocalLawEvent N ν K' (localLawEtaMax c₁ c₂)
        ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (1 / 80 : ℝ)),
      ∀ z : ℂ, |z.re| ≤ 2 * (N : ℝ) → z.im = (N : ℝ) ^ (-(2 / 3 : ℝ)) →
      ∀ i : Fin N,
        ‖(symMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          1 / 1000)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    (hxw : x ∈ weakLocalLawEvent N ν K' (localLawEtaMax c₁ c₂)
      ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (1 / 80 : ℝ)))
    (hxfl : ∀ a : Fin (4 * N ^ 6 + 1),
      4 ≤ |localLawGridRe N a| → |localLawGridRe N a| ≤ M_1 + 1 →
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        wignerQuadFluct (symMatrixOfUpper x) (fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j)))
          (localLawGridPt N (localLawEtaMax c₁ c₂) ((N : ℝ) ^ (-(2 / 3 : ℝ))) a (Fin.last _))
          i‖ < (N : ℝ) ^ (-(1 / 3 : ℝ)) / 100)
    (hbd : ∀ k : Fin (Fintype.card (Fin N)),
      |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤ M_1)
    (k : Fin (Fintype.card (Fin N))) :
    |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤ 5 := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set η_max : ℝ := localLawEtaMax c₁ c₂
  have hηmax_ge : 4000 ≤ η_max := le_max_left _ _
  set Cperp : ℝ := 1 + 4 * c₂ / c₁
  set L : ℝ := (N : ℝ) ^ (1 / 80 : ℝ)
  set η_min : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))
  set B : ℝ := L * (K' : ℝ)
  set Φ : ℝ := (N : ℝ) ^ (-(31 / 120 : ℝ))
  set t_fl : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ)) / 100
  set C_U : ℝ := 20 * Cperp * c₃ + 8 * Cperp * (1 + 10 * c₂)
  set C_res : ℝ := 20 * c₂ + (1 + 10 * c₂) * C_U + 6 * c₃ + 2 * C_U ^ 2 + 400
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η_min ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  have hB_nn : 0 ≤ B := by positivity
  have hNη_eq : (N : ℝ) * η_min = (N : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [η_min]; rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
  let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
  have hS_sym : ∀ i j, S i j = S j i := fun i j ↦ by simp [S, upperIdx_comm i j]
  have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun r ↦ sq_nonneg r
  set A := symMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_symMatrixOfUpper x
  set lam := hA.eigenvalues₀ k
  by_contra hgt
  push Not at hgt
  have hlam_hi : |lam| ≤ M_1 := hbd k
  have hlam_le2N : |lam| ≤ 2 * (N : ℝ) := by linarith only [hlam_hi, hM1_leN, hN_pos]
  obtain ⟨a, b, hdist_a, _⟩ := exists_localLawGridPt_close hN1 hη_pos
    (η_max := η_max) (z := (lam : ℂ) + (η_min : ℂ) * I) (by simpa using hlam_le2N) (by simp)
    (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        exact hη_le1.trans (by linarith only [hηmax_ge]))
  have ha_diff : |lam - localLawGridRe N a| ≤ 2 / (N : ℝ) ^ 5 := by
    have h1 : |((lam : ℂ) + (η_min : ℂ) * I -
        localLawGridPt N η_max η_min a b).re| ≤
        ‖(lam : ℂ) + (η_min : ℂ) * I - localLawGridPt N η_max η_min a b‖ :=
      Complex.abs_re_le_norm _
    simpa [localLawGridPt_re] using h1.trans hdist_a
  have h2N5 : 2 / (N : ℝ) ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h35 : (3 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hN_ge3 5
    linarith only [h35]
  have ha_lo : 4 ≤ |localLawGridRe N a| := by
    have h1 := abs_sub_abs_le_abs_sub lam (localLawGridRe N a)
    linarith only [h1, hgt, ha_diff, h2N5]
  have ha_hi : |localLawGridRe N a| ≤ M_1 + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (localLawGridRe N a) lam
    rw [abs_sub_comm] at h1
    linarith only [h1, hlam_hi, ha_diff, h2N5]
  set z : ℂ := localLawGridPt N η_max η_min a (Fin.last _)
  have hz_im : z.im = η_min := by
    dsimp only [z]; rw [localLawGridPt_im, localLawGridIm_last_eq hN1 hη_pos]
  have hz_re : z.re = localLawGridRe N a := by dsimp only [z]; exact localLawGridPt_re ..
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hη_pos
  obtain ⟨hdiag_Φ, _, _, _, hschur_le⟩ := spectralExclusion_on_weak hc₁ hc₂ hc₃ hM1 hN1 hM1_leN
    h202c3 ν K' hS_le hrow hNB_le hBη hBη_ext hNext hNoff hΦ_le_cm hΩw_diag a ha_lo ha_hi x hxw
  rw [weakLocalLawEvent_def] at hxw
  obtain ⟨_, hxw_grid⟩ := hxw
  have havg_fl : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S z i‖ ≤ t_fl :=
    (hxfl a ha_lo ha_hi).le
  have havg_r : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S z i‖ ≤
      t_fl + 10 * c₂ * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
    have hR : ∀ u v, (A u v).im = 0 := fun u v ↦ by simp [A]
    have hm1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
      norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
    have hms_avg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerMinorShift A S z i‖ ≤
        8 * c₂ * (N : ℝ) ^ (-(17 / 30 : ℝ)) := by
      have hle (i : Fin N) :
          ‖wignerMinorShift A S z i‖ ≤ 8 * c₂ * (N : ℝ) ^ (-(17 / 30 : ℝ)) := by
        have hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
          have := norm_sub_norm_le ((A - z • 1)⁻¹ i i) (resolventTransform (semicircleReal 0 1) z)
          have hΦ1 : Φ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
          linarith only [this, hdiag_Φ i, hΦ1, hm1]
        have hoff_i (j : {u : Fin N // u ≠ i}) :
            ‖∑ u : {u // u ≠ i},
                (((A.submatrix (↑) (↑) : Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) j u *
                  A u.val i‖ ≤
              Real.sqrt B * Real.sqrt
                (((((A.submatrix (↑) (↑) :
                  Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - z • 1)⁻¹) j j).im / z.im) := by
          have h1 := ((hxw_grid a (Fin.last _)).1 i j).le
          have h2 : Real.sqrt L * Real.sqrt ((K' : ℝ) * minorImDiag x z i j) =
              Real.sqrt B * Real.sqrt (minorImDiag x z i j) := by
            rw [← Real.sqrt_mul (by positivity), ← mul_assoc, Real.sqrt_mul hB_nn]
          rw [h2, minorImDiag_def] at h1; exact h1
        have hms := norm_wignerMinorShift_le_of_schur hN1 hA hR S hS_nn hS_le hz_pos hB_nn
          (by rw [hz_im]; exact hBη) i hGii hoff_i
        have hnb_div : ((N : ℝ) * B) / ((N : ℝ) * z.im) ≤ (N : ℝ) ^ (-(37 / 120 : ℝ)) := by
          rw [hz_im, hNη_eq, show (-(37 / 120 : ℝ)) = 1 / 40 - 1 / 3 by norm_num,
            Real.rpow_sub hN_pos]
          exact div_le_div_of_nonneg_right hNB_le (by positivity)
        have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 100 * η_min := by
          have hge21 : (21 / 10 : ℝ) ≤ |z.re| := by rw [hz_re]; linarith only [ha_lo]
          have := im_resolventTransform_le_of_abs_re_ge hz_pos hge21
          rwa [hz_im] at this
        have h100 : 100 * η_min ≤ Φ := by
          calc 100 * η_min ≤ (N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hNoff hη_pos.le
            _ = (N : ℝ) ^ (-(157 / 240 : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
            _ ≤ Φ := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        have hmN_im : ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im ≤ 2 * Φ := by
          have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
          rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
          calc (N : ℝ)⁻¹ * ∑ j : Fin N, ((A - z • 1)⁻¹ j j).im
              ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (2 * Φ) := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ by
                  have h1 : ((A - z • 1)⁻¹ j j).im -
                      (resolventTransform (semicircleReal 0 1) z).im ≤
                      ‖(A - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ := by
                    simpa only [Complex.sub_im] using (le_abs_self _).trans
                      (Complex.abs_im_le_norm
                        ((A - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z))
                  linarith only [h1, hdiag_Φ j, hm_im, h100]) (by positivity)
            _ = 2 * Φ := by simp [inv_mul_cancel_left₀ hN_pos.ne']
        have hnn : 0 ≤ ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im := by
          have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
          rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
            (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz_pos) j).le)
        calc ‖wignerMinorShift A S z i‖
            ≤ 4 * c₂ * (((N : ℝ) * B) / ((N : ℝ) * z.im)) *
                ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im := hms
          _ ≤ 4 * c₂ * (N : ℝ) ^ (-(37 / 120 : ℝ)) * (2 * Φ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hnb_div (by positivity)) hmN_im hnn
                (by positivity)
          _ = 8 * c₂ * (N : ℝ) ^ (-(17 / 30 : ℝ)) := by
              dsimp only [Φ]
              rw [show 4 * c₂ * (N : ℝ) ^ (-(37 / 120 : ℝ)) * (2 * (N : ℝ) ^ (-(31 / 120 : ℝ))) =
                8 * c₂ * ((N : ℝ) ^ (-(37 / 120 : ℝ)) * (N : ℝ) ^ (-(31 / 120 : ℝ))) by ring,
                ← Real.rpow_add hN_pos]
              congr 2; norm_num
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, wignerMinorShift A S z i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖wignerMinorShift A S z i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (8 * c₂ * (N : ℝ) ^ (-(17 / 30 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
        _ = 8 * c₂ * (N : ℝ) ^ (-(17 / 30 : ℝ)) := by simp [inv_mul_cancel_left₀ hN_pos.ne']
    have hSii_avg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - z • 1)⁻¹ i i‖ ≤
        2 * c₂ * (N : ℝ)⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (S i i : ℂ) * (A - z • 1)⁻¹ i i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * c₂ * (N : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS_nn i i)]
            have hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
              have := norm_sub_norm_le ((A - z • 1)⁻¹ i i)
                (resolventTransform (semicircleReal 0 1) z)
              have hΦ1 : Φ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
              linarith only [this, hdiag_Φ i, hΦ1, hm1]
            calc S i i * ‖(A - z • 1)⁻¹ i i‖ ≤ (c₂ / (N : ℝ)) * 2 :=
                  mul_le_mul (hS_le i i) hGii (norm_nonneg _) (by positivity)
              _ = 2 * c₂ * (N : ℝ)⁻¹ := by ring
        _ = 2 * c₂ * (N : ℝ)⁻¹ := by simp [inv_mul_cancel_left₀ hN_pos.ne']
    have hsplit : (N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S z i =
        ((N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S z i) +
        ((N : ℂ)⁻¹ * ∑ i : Fin N, wignerMinorShift A S z i) +
        ((N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - z • 1)⁻¹ i i) := by
      simp only [wignerSchurError_def, Finset.sum_add_distrib]; ring
    have h17_le : (N : ℝ) ^ (-(17 / 30 : ℝ)) ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hNinv_le : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    rw [hsplit]
    calc ‖((N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S z i) +
            ((N : ℂ)⁻¹ * ∑ i : Fin N, wignerMinorShift A S z i) +
            ((N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - z • 1)⁻¹ i i)‖
        ≤ ‖((N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S z i) +
              ((N : ℂ)⁻¹ * ∑ i : Fin N, wignerMinorShift A S z i)‖ +
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - z • 1)⁻¹ i i‖ := norm_add_le _ _
      _ ≤ (‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S z i‖ +
              ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerMinorShift A S z i‖) +
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - z • 1)⁻¹ i i‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (t_fl + 8 * c₂ * (N : ℝ) ^ (-(17 / 30 : ℝ))) + 2 * c₂ * (N : ℝ)⁻¹ :=
          add_le_add (add_le_add havg_fl hms_avg) hSii_avg
      _ ≤ (t_fl + 8 * c₂ * (N : ℝ) ^ (-(13 / 30 : ℝ))) +
            2 * c₂ * (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
          add_le_add
            (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left h17_le (by positivity : (0 : ℝ) ≤ 8 * c₂)))
            (mul_le_mul_of_nonneg_left hNinv_le (by positivity : (0 : ℝ) ≤ 2 * c₂))
      _ = t_fl + 10 * c₂ * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by ring
  have hint := selfConsistent_interior_stability hN1 hc₁ hc₂ hc₃ hN_ge hc₃_le hz_pos S hS_sym hS_nn
    hS_lo hS_le hrow (fun i ↦ (A - z • 1)⁻¹ i i) (wignerSchurError A S z)
    (fun i ↦ resolvent_diag_mul_selfConsistent_eq_neg_one hA S hz_pos i)
    (by positivity : 0 ≤ (1 + 10 * c₂) * Φ)
    (fun i ↦ (hdiag_Φ i).trans hΦ_le_int) hschur_le
  set mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
  set m := resolventTransform (semicircleReal 0 1) z
  have hCres_le : C_res * (N : ℝ) ^ (-(13 / 30 : ℝ)) ≤ t_fl := by
    calc C_res * (N : ℝ) ^ (-(13 / 30 : ℝ))
        ≤ ((N : ℝ) ^ (1 / 10 : ℝ) / 100) * (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hNres]) (by positivity)
      _ = t_fl := by
          dsimp only [t_fl]; rw [div_mul_eq_mul_div, ← Real.rpow_add hN_pos]
          congr 2; norm_num
  have hres_le : ‖semicircleResidual 0 1 z mN‖ ≤ 3 * t_fl := by
    have hNinv_Φ : (N : ℝ)⁻¹ ≤ Φ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hU_le : 20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ((1 + 10 * c₂) * Φ) ≤ C_U * Φ := by
      have hc3 : c₃ / (N : ℝ) ≤ c₃ * Φ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hNinv_Φ hc₃
      have h1 : 20 * Cperp * (c₃ / (N : ℝ)) ≤ 20 * Cperp * (c₃ * Φ) :=
        mul_le_mul_of_nonneg_left hc3 (by positivity)
      have hrew : 20 * Cperp * (c₃ * Φ) + 8 * Cperp * ((1 + 10 * c₂) * Φ) = C_U * Φ := by
        dsimp only [C_U]; ring
      linarith only [h1, hrew]
    have hΦ2_le : Φ ^ 2 ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      dsimp only [Φ]
      rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hNinv_le : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hU_nn : 0 ≤ 20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ((1 + 10 * c₂) * Φ) := by positivity
    have hU_sq : (20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ((1 + 10 * c₂) * Φ)) ^ 2 ≤
        C_U ^ 2 * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      calc (20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ((1 + 10 * c₂) * Φ)) ^ 2
          ≤ (C_U * Φ) ^ 2 := pow_le_pow_left₀ hU_nn hU_le 2
        _ = C_U ^ 2 * Φ ^ 2 := by ring
        _ ≤ C_U ^ 2 * (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
            mul_le_mul_of_nonneg_left hΦ2_le (by positivity)
    have hρU : ((1 + 10 * c₂) * Φ) *
        (20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ((1 + 10 * c₂) * Φ)) ≤
        (1 + 10 * c₂) * C_U * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      calc ((1 + 10 * c₂) * Φ) *
            (20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ((1 + 10 * c₂) * Φ))
          ≤ ((1 + 10 * c₂) * Φ) * (C_U * Φ) :=
            mul_le_mul_of_nonneg_left hU_le (by positivity)
        _ = (1 + 10 * c₂) * C_U * Φ ^ 2 := by ring
        _ ≤ (1 + 10 * c₂) * C_U * (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
            mul_le_mul_of_nonneg_left hΦ2_le (by positivity)
    have h6c3 : 6 * (c₃ / (N : ℝ)) ≤ 6 * c₃ * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      rw [div_eq_mul_inv, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hNinv_le (by positivity)
    have h400_nn : (0 : ℝ) ≤ 400 * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by positivity
    have hres_sum : ‖semicircleResidual 0 1 z mN‖ ≤
        2 * t_fl + C_res * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      have h2 := hint.2
      have hrew : 2 * (t_fl + 10 * c₂ * (N : ℝ) ^ (-(13 / 30 : ℝ))) +
            (1 + 10 * c₂) * C_U * (N : ℝ) ^ (-(13 / 30 : ℝ)) +
            6 * c₃ * (N : ℝ) ^ (-(13 / 30 : ℝ)) +
            2 * (C_U ^ 2 * (N : ℝ) ^ (-(13 / 30 : ℝ))) +
            400 * (N : ℝ) ^ (-(13 / 30 : ℝ)) =
          2 * t_fl + C_res * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
        dsimp only [C_res]; ring
      linarith only [h2, havg_r, hρU, h6c3, hU_sq, h400_nn, hrew]
    linarith only [hres_sum, hCres_le]
  have hmN_sub : ‖mN - m‖ ≤ 3 * t_fl := by
    have hm_res := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz_pos
    have hfac : semicircleResidual 0 1 z mN = (mN - m) * (mN + m + z) := by
      have h1 : semicircleResidual 0 1 z mN = semicircleResidual 0 1 z mN -
          semicircleResidual 0 1 z m := by rw [hm_res, sub_zero]
      rw [h1, semicircleResidual_def, semicircleResidual_def]
      simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul]; ring
    have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
    have hmN_le2 : ‖mN‖ ≤ 2 := by
      have h1 : ‖mN - m‖ ≤ Φ := by
        have hrew : mN - m = (N : ℂ)⁻¹ * ∑ i : Fin N, ((A - z • 1)⁻¹ i i - m) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀
              (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN1))]
        rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - z • 1)⁻¹ i i - m)‖
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - z • 1)⁻¹ i i - m‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Φ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag_Φ i) (by positivity)
          _ = Φ := by simp [inv_mul_cancel_left₀ hN_pos.ne']
      have hΦ1 : Φ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      have h2 := norm_sub_norm_le mN m
      linarith only [h1, hΦ1, h2, hm_le1]
    have hdenom : 1 ≤ ‖mN + m + z‖ := by
      have hz_re4 : (4 : ℝ) ≤ |z.re| := by rw [hz_re]; exact ha_lo
      have hz4 : 4 ≤ ‖z‖ := hz_re4.trans (Complex.abs_re_le_norm z)
      have h1 : ‖z‖ - ‖mN + m‖ ≤ ‖z + (mN + m)‖ := by
        have h := norm_sub_norm_le z (-(mN + m))
        rw [norm_neg, sub_neg_eq_add] at h; exact h
      rw [add_comm z (mN + m)] at h1
      have h2 := norm_add_le mN m
      linarith only [hz4, h1, h2, hmN_le2, hm_le1]
    have hprod : ‖mN - m‖ * 1 ≤ ‖semicircleResidual 0 1 z mN‖ := by
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)
    linarith only [hprod, hres_le]
  set z_lam : ℂ := (lam : ℂ) + (η_min : ℂ) * I
  set mN_lam : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z_lam • 1)⁻¹ i i
  have hlip : ‖mN_lam - mN‖ ≤ 2 * (N : ℝ) ^ (-(11 / 3 : ℝ)) := by
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN1
    have hz_lam_im : z_lam.im = η_min := by simp [z_lam]
    have hm1 : mN_lam = resolventTransform (A.spectralMeasure hA : Measure ℝ) z_lam := by
      rw [Matrix.resolventTransform_spectralMeasure A hA
        (hA.notMem_spectrum_of_im_ne_zero (by simpa [hz_lam_im] using hη_pos.ne'))]
      simp [mN_lam, Matrix.normalizedResolventTrace_def, Matrix.trace]
    have hm2 : mN = resolventTransform (A.spectralMeasure hA : Measure ℝ) z := by
      rw [Matrix.resolventTransform_spectralMeasure A hA
        (hA.notMem_spectrum_of_im_ne_zero (by simpa [hz_im] using hη_pos.ne'))]
      simp [mN, Matrix.normalizedResolventTrace_def, Matrix.trace]
    have hsub := norm_resolventTransform_sub_le (μ := (A.spectralMeasure hA : Measure ℝ))
      (z := z_lam) (w := z) (by rw [hz_lam_im]; exact hη_pos.ne')
      (by rw [hz_im]; exact hη_pos.ne')
    have hprob : (A.spectralMeasure hA : Measure ℝ).real Set.univ = 1 := by
      simp [Measure.real]
    have hz_diff : ‖z_lam - z‖ ≤ 2 / (N : ℝ) ^ 5 := by
      have hsub_eq : z_lam - z = ((lam - localLawGridRe N a : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [z_lam, hz_re]
        · simp [z_lam, hz_im]
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs]; exact ha_diff
    rw [hm1, hm2]
    calc ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) z_lam -
            resolventTransform (A.spectralMeasure hA : Measure ℝ) z‖
        ≤ ‖z_lam - z‖ / (|z_lam.im| * |z.im|) * (A.spectralMeasure hA : Measure ℝ).real Set.univ :=
          hsub
      _ = ‖z_lam - z‖ / η_min ^ 2 := by
          rw [hprob, mul_one, hz_lam_im, hz_im, abs_of_pos hη_pos, sq]
      _ ≤ (2 / (N : ℝ) ^ 5) / η_min ^ 2 :=
          div_le_div_of_nonneg_right hz_diff (sq_nonneg _)
      _ = 2 * (N : ℝ) ^ (-(11 / 3 : ℝ)) := by
          dsimp only [η_min]
          rw [← Real.rpow_natCast ((N : ℝ) ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hN_pos.le,
            div_div, ← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_add hN_pos, div_eq_mul_inv,
            ← Real.rpow_neg hN_pos.le]
          congr 2; norm_num
  have hge := im_avg_resolvent_ge_of_eigenvalue hN1 hA k hη_pos
  have hm_im : m.im ≤ 100 * η_min := by
    have hge21 : (21 / 10 : ℝ) ≤ |z.re| := by rw [hz_re]; linarith only [ha_lo]
    have := im_resolventTransform_le_of_abs_re_ge hz_pos hge21
    rwa [hz_im] at this
  have h102 : 100 * η_min + 2 * (N : ℝ) ^ (-(11 / 3 : ℝ)) ≤ t_fl := by
    have h1 : η_min ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h2 : (N : ℝ) ^ (-(11 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h400 : 400 * (N : ℝ) ^ (-(13 / 30 : ℝ)) ≤ C_res * (N : ℝ) ^ (-(13 / 30 : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hnn : 0 ≤ 20 * c₂ + (1 + 10 * c₂) * C_U + 6 * c₃ + 2 * C_U ^ 2 := by positivity
      dsimp only [C_res]; linarith only [hnn]
    have hpow_nn : 0 ≤ (N : ℝ) ^ (-(13 / 30 : ℝ)) := Real.rpow_nonneg hN_pos.le _
    linarith only [h1, h2, h400, hCres_le, hpow_nn]
  have hmN_lam_im : mN_lam.im ≤ 4 * t_fl := by
    have h1 : mN_lam.im - mN.im ≤ ‖mN_lam - mN‖ := by
      simpa only [Complex.sub_im] using (le_abs_self _).trans (Complex.abs_im_le_norm (mN_lam - mN))
    have h2 : mN.im - m.im ≤ ‖mN - m‖ := by
      simpa only [Complex.sub_im] using (le_abs_self _).trans (Complex.abs_im_le_norm (mN - m))
    linarith only [h1, h2, hlip, hmN_sub, hm_im, h102]
  have hinv_eq : 1 / ((N : ℝ) * η_min) = 100 * t_fl := by
    rw [one_div, hNη_eq, ← Real.rpow_neg hN_pos.le]; dsimp only [t_fl]; ring
  have hge' : 100 * t_fl ≤ mN_lam.im := by rw [← hinv_eq]; exact hge
  have ht_pos : 0 < t_fl := by positivity
  linarith only [hmN_lam_im, hge', ht_pos]

/-- **Intermediate spectral exclusion (`5 ≤ |λ_k| ≤ M_1`)**: for any fixed `M_1 ≥ 5` and ensemble
with `N * K ≤ C_K * N ^ σ` (`σ < 1 / 100`), there exists a measurable event `Ω_mid` with
`(Measure.pi ν).real Ω_midᶜ ≤ N^{-D}` on which every matrix with spectral radius `≤ M_1` actually
has spectral radius `≤ 5`. -/
theorem intermediate_spectral_exclusion_pi {c₁ c₂ c₃ M_1 C_K σ D : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hM1 : 5 ≤ M_1) (hσ : σ < 1 / 100) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K : ℝ) ≤ C_K * (N : ℝ) ^ σ →
        ∃ Ω_mid : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_mid ∧
          (Measure.pi ν).real Ω_midᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ x ∈ Ω_mid,
            (∀ k : Fin (Fintype.card (Fin N)),
              |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤ M_1) →
            ∀ k : Fin (Fintype.card (Fin N)),
              |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤ 5 := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set η_max : ℝ := localLawEtaMax c₁ c₂
  have hηmax_ge : 4000 ≤ η_max := le_max_left _ _
  have hηmax_pos : 0 < η_max := by linarith
  set Cperp : ℝ := 1 + 4 * c₂ / c₁
  set c_m : ℝ := 1 / (2 * (M_1 + 3))
  have hcm_pos : 0 < c_m := by positivity
  have hcm_le2 : c_m ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * (M_1 + 3))]; linarith
  let p : ℕ := ⌈(D + 8) / (11 / 30 : ℝ)⌉₊ + 1
  have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_exp : D + 8 ≤ (11 / 30 : ℝ) * (p : ℝ) := by
    have h1 : (D + 8) / (11 / 30 : ℝ) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 30)).mp h1]
  set D_w : ℝ := max (D + 2) (104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 2)
  obtain ⟨N_w, hN_w⟩ := weak_event_at_neg_two_thirds D_w hc₁ hc₂ hc₃
  obtain ⟨N_K, hN_K⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 80 - σ) (by linarith) C_K
  set C_ext : ℝ := 1600 * (c₃ + 1 + 2 * c₂ + 20 + 400 * c₂) + 2560000
  obtain ⟨N_ext, hN_ext⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 40) (by norm_num)
    C_ext
  obtain ⟨N_off, hN_off⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 80) (by norm_num)
    (100 : ℝ)
  obtain ⟨N_sm, hN_sm⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 31 / 120) (by norm_num)
    (max (8 * ((2 * (p : ℝ)) + 1) / c_m) (max (1 / c_m) (28 * Cperp)))
  set C_bad : ℝ := (16 * (p : ℝ) + 4) ^ (2 * p + 1) * (2 + (M_1 + 1) + η_max) ^ (8 * p + 1) *
    (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1)
  obtain ⟨N_bad, hN_bad⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1) zero_lt_one
    (C_bad ^ (2 * p))
  set C_fl : ℝ := 5 * bggFluctMom p c_m 1 * (100 : ℝ) ^ (2 * p)
  obtain ⟨N_fl, hN_fl⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1) zero_lt_one (2 * C_fl)
  set C_U : ℝ := 20 * Cperp * c₃ + 8 * Cperp * (1 + 10 * c₂)
  set C_res : ℝ := 20 * c₂ + (1 + 10 * c₂) * C_U + 6 * c₃ + 2 * C_U ^ 2 + 400
  obtain ⟨N_res, hN_res⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 10) (by norm_num)
    (100 * C_res)
  let N_alg : ℕ := max 3 (max (⌈M_1 + 1⌉₊ + 1)
    (max (⌈202 * c₃⌉₊ + 1) (max (⌈2 * c₃ / c₁ + 4⌉₊ + 1) (⌈c₃⌉₊ + 1))))
  let N_a : ℕ := max N_w (max N_K (max N_ext N_off))
  let N_b : ℕ := max N_sm (max N_bad (max N_fl N_res))
  refine ⟨max N_alg (max N_a N_b), fun N hN ↦ ?_⟩
  have hN_alg : N_alg ≤ N := (le_max_left _ _).trans hN
  have hN_a : N_a ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_b : N_b ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1 : 1 ≤ N := by
    have : 3 ≤ N := (le_max_left _ _).trans hN_alg; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_ge3 : (3 : ℝ) ≤ N := by
    have : 3 ≤ N := (le_max_left _ _).trans hN_alg; exact_mod_cast this
  have hM1_leN : M_1 + 1 ≤ (N : ℝ) := by
    have hle : ⌈M_1 + 1⌉₊ ≤ N := by
      have : ⌈M_1 + 1⌉₊ + 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_alg
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have h202c3 : 202 * c₃ ≤ (N : ℝ) := by
    have hle : ⌈202 * c₃⌉₊ ≤ N := by
      have : ⌈202 * c₃⌉₊ + 1 ≤ N :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_alg
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ) := by
    have hle : ⌈2 * c₃ / c₁ + 4⌉₊ ≤ N := by
      have : ⌈2 * c₃ / c₁ + 4⌉₊ + 1 ≤ N :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hN_alg
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hc₃_le : c₃ ≤ (N : ℝ) := by
    have hle : ⌈c₃⌉₊ ≤ N := by
      have : ⌈c₃⌉₊ + 1 ≤ N :=
        ((((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hN_alg
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hNw_le : N_w ≤ N := (le_max_left _ _).trans hN_a
  have hNK_le : N_K ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_a
  have hNext_le : N_ext ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_a
  have hNoff_le : N_off ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_a
  have hNsm_le : N_sm ≤ N := (le_max_left _ _).trans hN_b
  have hNbad_le : N_bad ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_b
  have hNfl_le : N_fl ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_b
  have hNres_le : N_res ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_b
  intro ν _ K hν hmean hS_lo hS_le hrow hNK
  have hNK_80 : (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ) := by
    calc (N : ℝ) * (K : ℝ) ≤ C_K * (N : ℝ) ^ σ := hNK
      _ ≤ (N : ℝ) ^ (1 / 80 - σ) * (N : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right (hN_K N hNK_le) (by positivity)
      _ = (N : ℝ) ^ (1 / 80 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  set K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
  set L : ℝ := (N : ℝ) ^ (1 / 80 : ℝ)
  set η_min : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))
  set Ω_weak := weakLocalLawEvent N ν K' η_max η_min L
  obtain ⟨hΩw_meas, hΩw_prob, _, hNB_le, hBη, hBη_ext, hΩw_diag⟩ :=
    hN_w N hNw_le ν hν hmean hS_lo hS_le hrow hNK_80
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η_min ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  have hK'_le1 : (K' : ℝ) ≤ 1 := by
    have hNK'_le : (N : ℝ) * (K' : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ) := by
      have h1 : (K' : ℝ) = max (K : ℝ) (N : ℝ)⁻¹ := rfl
      rw [h1, mul_max_of_nonneg _ _ hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
      exact max_le hNK_80 (Real.one_le_rpow hN_ge1 (by norm_num))
    have h1 : (N : ℝ) ^ (1 / 80 : ℝ) ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num :
        (1 / 80 : ℝ) ≤ 1)
    nlinarith only [hNK'_le, h1, hN_pos]
  have hν' : ∀ e, HasSubgaussianMGF id K' (ν e) :=
    fun e ↦ (hν e).mono (le_max_left _ _)
  let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
  let z_pt (a : Fin (4 * N ^ 6 + 1)) : ℂ := localLawGridPt N η_max η_min a (Fin.last _)
  have hz_im (a : Fin (4 * N ^ 6 + 1)) : (z_pt a).im = η_min := by
    dsimp only [z_pt]; rw [localLawGridPt_im, localLawGridIm_last_eq hN1 hη_pos]
  have hz_re (a : Fin (4 * N ^ 6 + 1)) : (z_pt a).re = localLawGridRe N a := by
    dsimp only [z_pt]; exact localLawGridPt_re ..
  set Φ : ℝ := (N : ℝ) ^ (-(31 / 120 : ℝ))
  have hΦ_pos : 0 < Φ := Real.rpow_pos_of_pos hN_pos _
  set t_fl : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ)) / 100
  have ht_pos : 0 < t_fl := by positivity
  have hΦ_small_all :
      max (8 * ((2 * (p : ℝ)) + 1) / c_m) (max (1 / c_m) (28 * Cperp)) * Φ ≤ 1 := by
    dsimp only [Φ]
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos _)]
    exact hN_sm N hNsm_le
  have hΦ_small_p : 8 * ((2 * (p : ℝ)) + 1) * Φ ≤ c_m := by
    have h1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ_pos.le).trans hΦ_small_all
    rw [div_mul_eq_mul_div, div_le_one hcm_pos] at h1; exact h1
  have hΦ_le_cm : Φ ≤ c_m := by
    have h1 := (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hΦ_pos.le).trans hΦ_small_all
    rw [one_div_mul_eq_div, div_le_one hcm_pos] at h1; exact h1
  have hΦ_le_int : Φ ≤ (28 * Cperp)⁻¹ := by
    have h1 := (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hΦ_pos.le).trans hΦ_small_all
    rw [← one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 28 * Cperp)]
    linarith only [h1]
  let A_idx : Finset (Fin (4 * N ^ 6 + 1)) :=
    Finset.univ.filter fun a ↦ 4 ≤ |localLawGridRe N a| ∧ |localLawGridRe N a| ≤ M_1 + 1
  let Ω_fluct : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    ⋂ a ∈ A_idx,
      {x | ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i‖ < t_fl}
  let Ω_mid := Ω_weak ∩ Ω_fluct
  have hΩfl_meas : MeasurableSet Ω_fluct := by
    refine MeasurableSet.biInter A_idx.countable_toSet fun a _ ↦ ?_
    have hpg : BggPolyGrowth (fun x ↦ (N : ℂ)⁻¹ *
        ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i) := by
      refine (hasPolyGrowth_sum Finset.univ
        (fun i x ↦ wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i) fun i _ ↦ ?_).const_mul _
      have heq : (fun x ↦ wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i) =
          fluctProjSet ν {i} (fun y ↦ (bggMinRes (symMatrixOfUpper y) (z_pt a) ∅ i i)⁻¹) :=
        funext fun x ↦ wignerQuadFluct_eq_fluctProjSet_invDiag ν hν hmean S
          (fun _ _ _ ↦ rfl) (by rw [hz_im]; exact hη_pos) i x
      rw [heq]
      exact (hasPolyGrowth_inv_minorRes (by rw [hz_im]; exact hη_pos) ∅
        (Finset.notMem_empty i)).fluctProjSet ν hν {i}
    exact isOpen_lt hpg.1.norm continuous_const |>.measurableSet
  have hΩfl_prob : (Measure.pi ν).real Ω_fluctᶜ ≤ (N : ℝ) ^ (-D) / 2 := by
    have hcompl : Ω_fluctᶜ = ⋃ a ∈ A_idx,
        {x | t_fl ≤ ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i‖} := by
      ext x; simp [Ω_fluct, not_lt]
    rw [hcompl]
    have hsingle (a : Fin (4 * N ^ 6 + 1)) (ha : a ∈ A_idx) :
        (Measure.pi ν).real
          {x | t_fl ≤ ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
            wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i‖} ≤
          bggFluctMom p c_m 1 * (Φ ^ 2 / t_fl) ^ (2 * p) := by
      have ha_mem := (Finset.mem_filter.mp ha).2
      have hgood := fun x hx ↦ spectralExclusion_on_weak hc₁ hc₂ hc₃ hM1 hN1 hM1_leN h202c3 ν K'
        hS_le hrow hNB_le hBη hBη_ext (hN_ext N hNext_le) (hN_off N hNoff_le) hΦ_le_cm hΩw_diag
        a ha_mem.1 ha_mem.2 x hx
      have hΦ_lo : (N : ℝ)⁻¹ ≤ (1 : ℝ) ^ 2 * Φ ^ 2 := by
        rw [one_pow, one_mul, ← Real.rpow_neg_one]
        calc (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(31 / 60 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
          _ = Φ ^ 2 := by
              dsimp only [Φ]; rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]
              congr 1; norm_num
      have hbad : Real.sqrt ((Measure.pi ν).real Ω_weakᶜ) *
          (fluctMomentBadBound N p K' (z_pt a)) ^ (2 * p) ≤ Φ ^ (2 * p * (2 * p + 1)) := by
        have hfb := fluctMomentBadBound_le_of_re hN1 (p := p) hK'_le1 (by linarith : 0 ≤ M_1 + 1)
          hηmax_pos.le (by rw [hz_re]; exact ha_mem.2)
          (by
            rw [hz_im, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
          (by rw [hz_im]; exact hη_le1.trans (by linarith only [hηmax_ge]))
        have hfb_nn : 0 ≤ fluctMomentBadBound N p K' (z_pt a) := by
          have him_inv : 0 ≤ (z_pt a).im⁻¹ := by rw [hz_im]; positivity
          rw [fluctMomentBadBound_def]
          exact mul_nonneg (mul_nonneg (by positivity)
            (pow_nonneg (him_inv.trans (le_max_left _ _)) _)) (by positivity)
        have hsqrt_p : Real.sqrt ((Measure.pi ν).real Ω_weakᶜ) ≤ (N : ℝ) ^ (-(D_w / 2)) := by
          calc Real.sqrt ((Measure.pi ν).real Ω_weakᶜ)
              ≤ Real.sqrt ((N : ℝ) ^ (-D_w)) := Real.sqrt_le_sqrt hΩw_prob
            _ = (N : ℝ) ^ (-(D_w / 2)) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        have hfb_pow : (fluctMomentBadBound N p K' (z_pt a)) ^ (2 * p) ≤
            (N : ℝ) ^ ((48 * (p : ℝ) ^ 2 + 8 * (p : ℝ) + 1 : ℝ)) := by
          have h1 : (fluctMomentBadBound N p K' (z_pt a)) ^ (2 * p) ≤
              C_bad ^ (2 * p) * ((N : ℝ) ^ (24 * p + 4)) ^ (2 * p) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ hfb_nn hfb _
          have hC : C_bad ^ (2 * p) ≤ (N : ℝ) ^ (1 : ℝ) := hN_bad N hNbad_le
          have hpow_eq : ((N : ℝ) ^ (24 * p + 4)) ^ (2 * p) =
              (N : ℝ) ^ (((24 * p + 4) * (2 * p) : ℕ) : ℝ) := by
            rw [← pow_mul, Real.rpow_natCast]
          calc (fluctMomentBadBound N p K' (z_pt a)) ^ (2 * p)
              ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (((24 * p + 4) * (2 * p) : ℕ) : ℝ) := by
                rw [hpow_eq] at h1
                exact h1.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hN_pos.le _))
            _ = (N : ℝ) ^ ((48 * (p : ℝ) ^ 2 + 8 * (p : ℝ) + 1 : ℝ)) := by
                rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
        have hΦ_pow : Φ ^ (2 * p * (2 * p + 1)) =
            (N : ℝ) ^ (-(31 / 120 : ℝ) * ((2 * p * (2 * p + 1) : ℕ) : ℝ)) := by
          dsimp only [Φ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        rw [hΦ_pow]
        have hDw2 : 104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 2 ≤ D_w := le_max_right _ _
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have hexp_ord : -(D_w / 2) + (48 * (p : ℝ) ^ 2 + 8 * (p : ℝ) + 1) ≤
            -(31 / 120 : ℝ) * ((2 * p * (2 * p + 1) : ℕ) : ℝ) := by
          push_cast; nlinarith only [hDw2, hp_nn]
        calc Real.sqrt ((Measure.pi ν).real Ω_weakᶜ) *
              (fluctMomentBadBound N p K' (z_pt a)) ^ (2 * p)
            ≤ (N : ℝ) ^ (-(D_w / 2)) * (N : ℝ) ^ ((48 * (p : ℝ) ^ 2 + 8 * (p : ℝ) + 1 : ℝ)) :=
              mul_le_mul hsqrt_p hfb_pow (pow_nonneg hfb_nn _) (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (-(D_w / 2) + (48 * (p : ℝ) ^ 2 + 8 * (p : ℝ) + 1)) :=
              (Real.rpow_add hN_pos _ _).symm
          _ ≤ (N : ℝ) ^ (-(31 / 120 : ℝ) * ((2 * p * (2 * p + 1) : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ord
      exact measureReal_norm_avg_wignerQuadFluct_ge_le hN1 hp1 ν hν' hmean S (fun _ _ _ ↦ rfl)
        (by rw [hz_im]; exact hη_pos) hΦ_pos hcm_pos hcm_le2 le_rfl ht_pos hΦ_small_p hΦ_lo
        hΩw_meas (fun x hx ↦ (hgood x hx).2.1) (fun x hx ↦ (hgood x hx).2.2.1)
        (fun x hx ↦ (hgood x hx).2.2.2.1) hbad
    have hrat : (Φ ^ 2 / t_fl) ^ (2 * p) = (100 : ℝ) ^ (2 * p) *
        (N : ℝ) ^ (-(11 / 30 : ℝ) * (p : ℝ)) := by
      have h1 : Φ ^ 2 / t_fl = 100 * (N : ℝ) ^ (-(11 / 60 : ℝ)) := by
        dsimp only [Φ, t_fl]
        rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le,
          div_div_eq_mul_div, mul_comm _ 100, mul_div_assoc, ← Real.rpow_sub hN_pos]
        congr 2; norm_num
      rw [h1, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) (2 * p), ← Real.rpow_mul hN_pos.le]
      congr 2; push_cast; ring
    have hcard : (A_idx.card : ℝ) ≤ 5 * (N : ℝ) ^ 6 := by
      have h1 : A_idx.card ≤ 4 * N ^ 6 + 1 :=
        (Finset.card_le_univ _).trans (by simp)
      have h2 : (A_idx.card : ℝ) ≤ 4 * (N : ℝ) ^ 6 + 1 := by exact_mod_cast h1
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hN_ge1
      linarith only [h2, h3]
    have hfl_nn : 0 ≤ bggFluctMom p c_m 1 := by
      rw [bggFluctMom_def]; positivity
    calc (Measure.pi ν).real (⋃ a ∈ A_idx,
            {x | t_fl ≤ ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
              wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i‖})
        ≤ ∑ a ∈ A_idx, (Measure.pi ν).real
            {x | t_fl ≤ ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
              wignerQuadFluct (symMatrixOfUpper x) S (z_pt a) i‖} :=
          measureReal_biUnion_finset_le A_idx _
      _ ≤ ∑ _a ∈ A_idx, (bggFluctMom p c_m 1 * (Φ ^ 2 / t_fl) ^ (2 * p)) :=
          Finset.sum_le_sum fun a ha ↦ hsingle a ha
      _ = (A_idx.card : ℝ) * (bggFluctMom p c_m 1 * (Φ ^ 2 / t_fl) ^ (2 * p)) := by simp
      _ ≤ (5 * (N : ℝ) ^ 6) * (bggFluctMom p c_m 1 *
            ((100 : ℝ) ^ (2 * p) * (N : ℝ) ^ (-(11 / 30 : ℝ) * (p : ℝ)))) := by
          rw [hrat]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_fl * ((N : ℝ) ^ (6 : ℝ) * (N : ℝ) ^ (-(11 / 30 : ℝ) * (p : ℝ))) := by
          rw [Real.rpow_ofNat]; dsimp only [C_fl]; ring
      _ ≤ ((N : ℝ) ^ (1 : ℝ) / 2) * (N : ℝ) ^ (6 - (11 / 30 : ℝ) * (p : ℝ)) := by
          rw [← Real.rpow_add hN_pos, show (6 : ℝ) + -(11 / 30 : ℝ) * (p : ℝ) =
            6 - (11 / 30 : ℝ) * (p : ℝ) by ring]
          have hC : C_fl ≤ (N : ℝ) ^ (1 : ℝ) / 2 := by
            have := hN_fl N hNfl_le; linarith only [this]
          exact mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (N : ℝ) ^ (7 - (11 / 30 : ℝ) * (p : ℝ)) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (N : ℝ) ^ (-D) / 2 :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hp_exp])) (by norm_num)
  have hΩmid_prob : (Measure.pi ν).real Ω_midᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl : Ω_midᶜ = Ω_weakᶜ ∪ Ω_fluctᶜ := by simp [Ω_mid]
    rw [hcompl]
    have h1 := measureReal_union_le (μ := Measure.pi ν) Ω_weakᶜ Ω_fluctᶜ
    have hw2 : (Measure.pi ν).real Ω_weakᶜ ≤ (N : ℝ) ^ (-D) / 2 := by
      have hDw_ge : D + 2 ≤ D_w := le_max_left _ _
      calc (Measure.pi ν).real Ω_weakᶜ ≤ (N : ℝ) ^ (-D_w) := hΩw_prob
        _ ≤ (N : ℝ) ^ (-(D + 2)) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hDw_ge])
        _ = (N : ℝ) ^ (-D) / (N : ℝ) ^ (2 : ℝ) := by
            rw [show -(D + 2) = -D - 2 by ring, Real.rpow_sub hN_pos]
        _ ≤ (N : ℝ) ^ (-D) / 2 := by
            refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
            rw [Real.rpow_ofNat]; nlinarith only [hN_ge3]
    linarith only [h1, hw2, hΩfl_prob]
  refine ⟨Ω_mid, hΩw_meas.inter hΩfl_meas, hΩmid_prob, fun x hx hbd k ↦ ?_⟩
  exact spectralExclusion_contra hc₁ hc₂ hc₃ hM1 hN1 hN_ge3 hM1_leN h202c3 hN_ge hc₃_le ν K'
    hS_lo hS_le hrow hNB_le hBη hBη_ext (hN_ext N hNext_le) (hN_off N hNoff_le) hΦ_le_cm
    hΦ_le_int (hN_res N hNres_le) hΩw_diag x hx.1
    (fun a ha_lo ha_hi ↦ Set.mem_iInter₂.mp hx.2 a (Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      ha_lo, ha_hi⟩)) hbd k

end IntermediateExclusion

end

end ProbabilityTheory
