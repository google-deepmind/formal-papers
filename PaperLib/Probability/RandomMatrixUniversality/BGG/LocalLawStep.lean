/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.OptimalLocalLaw

/-!
# Deterministic One-Step Optimal Local Law Bootstrap

This file isolates the deterministic one-step improvement for the optimal local semicircle law on
the spectral rectangle `[-5, 5] × [η_min, η_max]`:
1. `opt_grid_point_estimates`: given diagonal closeness and an averaged error bound `Λ_g` on
   `weakLocalLawEvent`, establishes every hypothesis required by `FluctuationMoment` together with
   Schur residual and diagonal dispersion bounds at any `optGridPt` point.
2. `opt_step_of_grid_fluct`: combines `opt_grid_point_estimates`, fluctuation averaging on the
   `N⁻⁴`-net, vertical IVT branch selection, and the additive quadratic stability dichotomy to
   produce sharp residual, averaged, entrywise, and branch-selection bounds across the rectangle.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Bootstrap constants -/

section BootstrapConstants

/-- Uniform spectral modulus bound `6 + η_max` on `[-5, 5] × [0, η_max]`. -/
noncomputable def optZMax (c₁ c₂ : ℝ) : ℝ := 6 + localLawEtaMax c₁ c₂

/-- Definitional expansion of `ProbabilityTheory.optZMax`. -/
theorem optZMax_def (c₁ c₂ : ℝ) : optZMax c₁ c₂ = 6 + localLawEtaMax c₁ c₂ := rfl

/-- Uniform lower bound `(2 optZMax)⁻¹` for diagonal resolvent entries in the bootstrap. -/
noncomputable def optDiagMin (c₁ c₂ : ℝ) : ℝ := (2 * optZMax c₁ c₂)⁻¹

/-- Definitional expansion of `ProbabilityTheory.optDiagMin`. -/
theorem optDiagMin_def (c₁ c₂ : ℝ) :
    optDiagMin c₁ c₂ = (2 * optZMax c₁ c₂)⁻¹ := rfl

/-- Schur-error prefactor in the one-step optimal local-law bootstrap. -/
noncomputable def optRhoConst (c₁ c₂ : ℝ) : ℝ :=
  optZMax c₁ c₂ + 2 + 8 * c₂ + 4 * c₂ * optZMax c₁ c₂ ^ 2

/-- Definitional expansion of `ProbabilityTheory.optRhoConst`. -/
theorem optRhoConst_def (c₁ c₂ : ℝ) :
    optRhoConst c₁ c₂ =
      optZMax c₁ c₂ + 2 + 8 * c₂ + 4 * c₂ * optZMax c₁ c₂ ^ 2 := rfl

/-- Diagonal-dispersion prefactor in the one-step optimal local-law bootstrap. -/
noncomputable def optUConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  (1 + 4 * c₂ / c₁) * (40 * c₃ * optZMax c₁ c₂ ^ 2 + 8 * optRhoConst c₁ c₂)

/-- Definitional expansion of `ProbabilityTheory.optUConst`. -/
theorem optUConst_def (c₁ c₂ c₃ : ℝ) :
    optUConst c₁ c₂ c₃ =
      (1 + 4 * c₂ / c₁) * (40 * c₃ * optZMax c₁ c₂ ^ 2 + 8 * optRhoConst c₁ c₂) := rfl

/-- Off-diagonal and quadratic-fluctuation control prefactor `Φ_g`. -/
noncomputable def optPhiConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  max (optZMax c₁ c₂ + 2) (5 + 2 * optUConst c₁ c₂ c₃)

/-- Definitional expansion of `ProbabilityTheory.optPhiConst`. -/
theorem optPhiConst_def (c₁ c₂ c₃ : ℝ) :
    optPhiConst c₁ c₂ c₃ =
      max (optZMax c₁ c₂ + 2) (5 + 2 * optUConst c₁ c₂ c₃) := rfl

/-- Quadratic-residual prefactor on `Ψ²` in the one-step optimal local-law bootstrap. -/
noncomputable def optResAConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  9 * (4 * optPhiConst c₁ c₂ c₃ ^ 2 + 8 * c₂ + 4 * c₂ * optZMax c₁ c₂ ^ 2 +
      2 * optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ + 4 * optUConst c₁ c₂ c₃ ^ 2 +
      6 * c₃ * optZMax c₁ c₂ ^ 2) +
    (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 + 1

/-- Definitional expansion of `ProbabilityTheory.optResAConst`. -/
theorem optResAConst_def (c₁ c₂ c₃ : ℝ) :
    optResAConst c₁ c₂ c₃ =
      9 * (4 * optPhiConst c₁ c₂ c₃ ^ 2 + 8 * c₂ + 4 * c₂ * optZMax c₁ c₂ ^ 2 +
          2 * optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ + 4 * optUConst c₁ c₂ c₃ ^ 2 +
          6 * c₃ * optZMax c₁ c₂ ^ 2) +
        (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 + 1 := rfl

/-- Quadratic-residual prefactor on `E²` in the one-step optimal local-law bootstrap. -/
noncomputable def optResEConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  4 * optPhiConst c₁ c₂ c₃ ^ 2 + 8 * c₂ +
    2 * optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ + 4 * optUConst c₁ c₂ c₃ ^ 2 + 1

/-- Definitional expansion of `ProbabilityTheory.optResEConst`. -/
theorem optResEConst_def (c₁ c₂ c₃ : ℝ) :
    optResEConst c₁ c₂ c₃ =
      4 * optPhiConst c₁ c₂ c₃ ^ 2 + 8 * c₂ +
        2 * optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ +
        4 * optUConst c₁ c₂ c₃ ^ 2 + 1 := rfl

/-- Entrywise resolvent error prefactor in the one-step optimal local-law bootstrap. -/
noncomputable def optEntryConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  3 * optPhiConst c₁ c₂ c₃ + 8 * optZMax c₁ c₂ ^ 2 + 1

/-- Definitional expansion of `ProbabilityTheory.optEntryConst`. -/
theorem optEntryConst_def (c₁ c₂ c₃ : ℝ) :
    optEntryConst c₁ c₂ c₃ =
      3 * optPhiConst c₁ c₂ c₃ + 8 * optZMax c₁ c₂ ^ 2 + 1 := rfl

/-- Lower bound `6 ≤ optZMax c₁ c₂`. -/
theorem optZMax_ge_six (c₁ c₂ : ℝ) : 6 ≤ optZMax c₁ c₂ := by
  rw [optZMax_def, localLawEtaMax_def]
  linarith [le_max_left (4000 : ℝ) (120 * (1 + 4 * c₂ / c₁))]

/-- Positivity of `optZMax`. -/
@[simp] theorem optZMax_pos (c₁ c₂ : ℝ) : 0 < optZMax c₁ c₂ := by
  linarith [optZMax_ge_six c₁ c₂]

/-- Positivity of `optDiagMin`. -/
@[simp] theorem optDiagMin_pos (c₁ c₂ : ℝ) : 0 < optDiagMin c₁ c₂ := by
  have := optZMax_ge_six c₁ c₂
  rw [optDiagMin_def]; positivity

/-- Upper bound `optDiagMin c₁ c₂ ≤ 1`. -/
theorem optDiagMin_le_one (c₁ c₂ : ℝ) : optDiagMin c₁ c₂ ≤ 1 := by
  have := optZMax_ge_six c₁ c₂
  rw [optDiagMin_def]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Spectral modulus bound `‖z‖ + 1 ≤ optZMax c₁ c₂` on `[-5, 5] × [0, η_max]`. -/
theorem norm_add_one_le_optZMax {c₁ c₂ : ℝ} {z : ℂ} (hre : |z.re| ≤ 5)
    (him_nn : 0 ≤ z.im) (him_hi : z.im ≤ localLawEtaMax c₁ c₂) :
    ‖z‖ + 1 ≤ optZMax c₁ c₂ := by
  have h1 := norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg him_nn] at h1
  rw [optZMax_def]; linarith

/-- Uniform upper bound `localLawControl N z ≤ 2` whenever `1 ≤ N Im z`. -/
theorem localLawControl_le_two {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hNη : 1 ≤ (N : ℝ) * z.im) : localLawControl N z ≤ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz : 0 < z.im := pos_of_mul_pos_right (by linarith : (0 : ℝ) < (N : ℝ) * z.im) hN_pos.le
  have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz))
  have hdiv : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤ 1 :=
    (div_le_one (by linarith)).mpr (hm_im.trans hNη)
  have hsqrt :
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) ≤ 1 :=
    (Real.sqrt_le_sqrt hdiv).trans_eq Real.sqrt_one
  have hinv : ((N : ℝ) * z.im)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNη
  rw [localLawControl_def]; linarith

end BootstrapConstants

/-! ### 2. Grid-point Schur and fluctuation-moment input estimates -/

section GridPointEstimates

/-- Deterministic grid-point estimates on `weakLocalLawEvent`: given diagonal closeness and an
averaged bound `Λ_g` at `z_g = optGridPt`, derives all inputs required by `FluctuationMoment`
(`c_m ≤ ‖G_{ii}‖`, `‖w_i‖ ≤ Φ_g`, `‖G_{ij}‖ ≤ Φ_g`, `N⁻¹ ≤ C_0² Φ_g²`)
plus Schur residual and diagonal-dispersion bounds. -/
theorem opt_grid_point_estimates {N : ℕ} (hN : 3 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    {K : ℝ≥0} {c₁ c₂ c₃ η_min L : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    (hS_lo : ∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j)))
    (hS_le : ∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N,
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hη_lo : (N : ℝ)⁻¹ ≤ η_min) (hη_le : η_min ≤ localLawEtaMax c₁ c₂)
    (hL_nn : 0 ≤ L) (hNB_ge : 1 ≤ (N : ℝ) * (L * (K : ℝ)))
    (hBη : 4 * (L * (K : ℝ)) ≤ η_min)
    {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    (hx : x ∈ weakLocalLawEvent N ν K (localLawEtaMax c₁ c₂) η_min L)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈localLawEtaMax c₁ c₂ * (N : ℝ) ^ 4⌉₊ + 1))
    {Λg : ℝ} (hΛg_nn : 0 ≤ Λg) (hΛg_le1 : Λg ≤ 1)
    (hdiag_cap : ∀ i : Fin N,
      ‖(symMatrixOfUpper x - optGridPt N (localLawEtaMax c₁ c₂) η_min a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1)
            (optGridPt N (localLawEtaMax c₁ c₂) η_min a b)‖ ≤
        min (optDiagMin c₁ c₂) (28 * (1 + 4 * c₂ / c₁))⁻¹)
    (havg_g :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (symMatrixOfUpper x - optGridPt N (localLawEtaMax c₁ c₂) η_min a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1)
            (optGridPt N (localLawEtaMax c₁ c₂) η_min a b)‖ ≤ Λg) :
    let zg := optGridPt N (localLawEtaMax c₁ c₂) η_min a b
    let A := symMatrixOfUpper x
    let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
    let B : ℝ := L * (K : ℝ)
    let Ψg : ℝ := localLawControl N zg
    let Eg : ℝ := Real.sqrt (Λg / ((N : ℝ) * zg.im))
    let ρg : ℝ := optRhoConst c₁ c₂ * ((N : ℝ) * B) * (Ψg + Eg)
    let Ug : ℝ := optUConst c₁ c₂ c₃ * ((N : ℝ) * B) * (Ψg + Eg)
    let Φg : ℝ := optPhiConst c₁ c₂ c₃ * ((N : ℝ) * B) * (Ψg + Eg)
    let mNg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - zg • 1)⁻¹ i i
    (∀ i : Fin N, optDiagMin c₁ c₂ ≤ ‖(A - zg • 1)⁻¹ i i‖) ∧
    (∀ i : Fin N, ‖wignerQuadFluct A S zg i‖ ≤ Φg) ∧
    (∀ i : Fin N,
      ‖wignerMinorShift A S zg i‖ ≤ 4 * c₂ * ((N : ℝ) * B) * (Ψg ^ 2 + Eg ^ 2)) ∧
    (∀ i : Fin N, ‖(A - zg • 1)⁻¹ i i - mNg‖ ≤ Ug) ∧
    (∀ i j : Fin N, i ≠ j → ‖(A - zg • 1)⁻¹ i j‖ ≤ Φg) ∧
    ‖semicircleResidual 0 1 zg mNg‖ ≤
      2 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S zg i‖ +
        ρg * Ug + 6 * (c₃ / (N : ℝ)) + 2 * Ug ^ 2 ∧
    (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Φg ^ 2 := by
  intro zg A S B Ψg Eg ρg Ug Φg mNg
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hη_pos : 0 < η_min := lt_of_lt_of_le (inv_pos.mpr hN_pos) hη_lo
  have hzg_b := optGridPt_bounds hN1 hη_le a b
  have hzg_pos : 0 < zg.im := lt_of_lt_of_le hη_pos hzg_b.2.1
  have hNηg_ge : 1 ≤ (N : ℝ) * zg.im := by
    have h1 : (N : ℝ) * (N : ℝ)⁻¹ ≤ (N : ℝ) * zg.im :=
      mul_le_mul_of_nonneg_left (hη_lo.trans hzg_b.2.1) hN_pos.le
    rwa [mul_inv_cancel₀ hN_pos.ne'] at h1
  have hB_nn : 0 ≤ B := mul_nonneg hL_nn K.coe_nonneg
  have hBηg : 4 * B ≤ zg.im := hBη.trans hzg_b.2.1
  have hA : A.IsHermitian := isHermitian_symMatrixOfUpper x
  have hR_real : ∀ u v, (A u v).im = 0 := fun u v ↦ by
    simp [A, symMatrixOfUpper_apply_eq_upperIdx]
  have hS_sym : ∀ i j, S i j = S j i := fun i j ↦ by simp [S, upperIdx_comm i j]
  have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun r ↦ sq_nonneg r
  have hzmax_ge6 : 6 ≤ optZMax c₁ c₂ := optZMax_ge_six c₁ c₂
  have hz_le : ‖zg‖ + 1 ≤ optZMax c₁ c₂ :=
    norm_add_one_le_optZMax hzg_b.1 hzg_pos.le hzg_b.2.2
  have hΨg_pos : 0 < Ψg := localLawControl_pos hN1 hzg_pos
  have hΨg_le2 : Ψg ≤ 2 := localLawControl_le_two hN1 hNηg_ge
  have hEg_nn : 0 ≤ Eg := Real.sqrt_nonneg _
  have hEg_le1 : Eg ≤ 1 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
    exact (div_le_one (by linarith)).mpr (hΛg_le1.trans hNηg_ge)
  have hinvN_Ψ : (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Ψg ^ 2 := by
    calc (N : ℝ)⁻¹ ≤ (‖zg‖ + 1) ^ 2 * Ψg ^ 2 :=
          inv_le_sq_mul_localLawControl_sq hN1 hzg_pos
      _ ≤ optZMax c₁ c₂ ^ 2 * Ψg ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz_le 2) (sq_nonneg _)
  have hdiag_ge (i : Fin N) : optDiagMin c₁ c₂ ≤ ‖(A - zg • 1)⁻¹ i i‖ := by
    have hm_ge : (optZMax c₁ c₂)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) zg‖ :=
      (inv_anti₀ (by positivity) (by linarith : 1 + ‖zg‖ ≤ optZMax c₁ c₂)).trans
        (bgg_norm_resTrans_semi_ge hzg_pos)
    have htri :=
      norm_sub_norm_le (resolventTransform (semicircleReal 0 1) zg) ((A - zg • 1)⁻¹ i i)
    rw [norm_sub_rev] at htri
    have hcap := (hdiag_cap i).trans (min_le_left _ _)
    have h2 : (optZMax c₁ c₂)⁻¹ = 2 * optDiagMin c₁ c₂ := by
      rw [optDiagMin_def]; field_simp [(by linarith : optZMax c₁ c₂ ≠ 0)]
    linarith only [hm_ge, htri, hcap, h2]
  have hGii_le2 (i : Fin N) : ‖(A - zg • 1)⁻¹ i i‖ ≤ 2 := by
    have hm_le : ‖resolventTransform (semicircleReal 0 1) zg‖ ≤ 1 :=
      norm_resolventTransform_semicircleReal_zero_one_le_one hzg_pos
    have htri :=
      norm_sub_norm_le ((A - zg • 1)⁻¹ i i) (resolventTransform (semicircleReal 0 1) zg)
    have hcap := ((hdiag_cap i).trans (min_le_left _ _)).trans (optDiagMin_le_one c₁ c₂)
    linarith only [hm_le, htri, hcap]
  obtain ⟨a', b', hzg_eq⟩ := optGridPt_eq_localLawGridPt hN hη_pos a b
  rw [weakLocalLawEvent_def] at hx
  obtain ⟨hx_diag, hx_grid⟩ := hx
  have hdiag_le (i : Fin N) : ‖A i i‖ ≤ Real.sqrt B := by
    have h1 := (hx_diag i).le
    rw [← Real.sqrt_mul hL_nn] at h1
    rw [show A i i = (x (upperIdx i i) : ℂ) from symMatrixOfUpper_apply_eq_upperIdx x i i,
      Complex.norm_real, Real.norm_eq_abs]
    simpa [B] using h1
  have hoff_g (i : Fin N) (j : {u : Fin N // u ≠ i}) :
      ‖∑ u : {u // u ≠ i},
        (((A.submatrix (↑) (↑) :
          Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zg • 1)⁻¹) j u * A u.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) :
            Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zg • 1)⁻¹) j j).im / zg.im) := by
    have h1 := ((hx_grid a' b').1 i j).le
    rw [← hzg_eq] at h1
    have h2 : Real.sqrt L * Real.sqrt ((K : ℝ) * minorImDiag x zg i j) =
        Real.sqrt B * Real.sqrt (minorImDiag x zg i j) := by
      rw [← Real.sqrt_mul hL_nn, ← mul_assoc, Real.sqrt_mul hB_nn]
    rw [h2, minorImDiag_def] at h1
    exact h1
  have hquad_g (i : Fin N) :
      ‖star (fun u : {u // u ≠ i} ↦ A u.val i) ⬝ᵥ
          ((((A.submatrix (↑) (↑) :
            Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zg • 1)⁻¹) *ᵥ
            fun u : {u // u ≠ i} ↦ A u.val i) -
          ∑ j : {u // u ≠ i}, (S i j.val : ℂ) *
            (((A.submatrix (↑) (↑) :
              Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zg • 1)⁻¹) j j‖ ≤
        B * Real.sqrt
          (((((A.submatrix (↑) (↑) :
            Matrix {u // u ≠ i} {u // u ≠ i} ℂ) - zg • 1)⁻¹).trace).im / zg.im) := by
    have h1 := ((hx_grid a' b').2 i).le
    rw [← hzg_eq, minorImTrace_def] at h1
    exact h1
  set mg := resolventTransform (semicircleReal 0 1) zg
  have hmg_im_nn : 0 ≤ mg.im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzg_pos).le
  have hmNg_im_le : mNg.im ≤ mg.im + Λg := by
    have h1 := (le_abs_self _).trans ((Complex.abs_im_le_norm (mNg - mg)).trans havg_g)
    simp only [Complex.sub_im] at h1; linarith only [h1]
  have hmgΛ_div : (mg.im + Λg) / ((N : ℝ) * zg.im) ≤ Ψg ^ 2 + Eg ^ 2 := by
    have h1 : mg.im / ((N : ℝ) * zg.im) ≤ Ψg ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hmg_im_nn (by linarith only [hNηg_ge]))]
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
      rw [show Ψg = Real.sqrt (mg.im / ((N : ℝ) * zg.im)) + ((N : ℝ) * zg.im)⁻¹ from
        localLawControl_def N zg]
      linarith only [inv_nonneg.mpr (by linarith only [hNηg_ge] : (0 : ℝ) ≤ (N : ℝ) * zg.im)]
    have h2 : Λg / ((N : ℝ) * zg.im) = Eg ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [add_div]; linarith only [h1, h2]
  have hmNg_div_le : mNg.im / ((N : ℝ) * zg.im) ≤ Ψg ^ 2 + Eg ^ 2 :=
    (div_le_div_of_nonneg_right hmNg_im_le (by linarith only [hNηg_ge])).trans hmgΛ_div
  have hsqrt_mNg : Real.sqrt (2 * mNg.im / ((N : ℝ) * zg.im)) ≤ 2 * (Ψg + Eg) := by
    have h1 : 2 * mNg.im / ((N : ℝ) * zg.im) ≤ (2 * (Ψg + Eg)) ^ 2 := by
      have hrew : 2 * mNg.im / ((N : ℝ) * zg.im) = 2 * (mNg.im / ((N : ℝ) * zg.im)) := by ring
      rw [hrew]
      nlinarith only [hmNg_div_le, mul_nonneg hΨg_pos.le hEg_nn, sq_nonneg Ψg, sq_nonneg Eg]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrtB_le : Real.sqrt B ≤ optZMax c₁ c₂ * ((N : ℝ) * B) * Ψg := by
    have hsq : B ≤ (optZMax c₁ c₂ * ((N : ℝ) * B) * Ψg) ^ 2 := by
      have h1 : B = ((N : ℝ) * B) * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
      have h2 : ((N : ℝ) * B) ≤ ((N : ℝ) * B) ^ 2 := by nlinarith only [hNB_ge]
      calc B = ((N : ℝ) * B) * (N : ℝ)⁻¹ := h1
        _ ≤ ((N : ℝ) * B) ^ 2 * (optZMax c₁ c₂ ^ 2 * Ψg ^ 2) :=
            mul_le_mul h2 hinvN_Ψ (by positivity) (by positivity)
        _ = (optZMax c₁ c₂ * ((N : ℝ) * B) * Ψg) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsharp (i : Fin N) := norm_wignerQuadFluct_and_minorShift_le_sharp hN1 hA hR_real S
    hS_nn hS_le hzg_pos hB_nn hBηg i (hGii_le2 i) (hdiag_le i) (hoff_g i) (hquad_g i)
  have hqf_le (i : Fin N) : ‖wignerQuadFluct A S zg i‖ ≤
      (optZMax c₁ c₂ + 2) * ((N : ℝ) * B) * (Ψg + Eg) := by
    have h1 := (hsharp i).1
    have h2 : ((N : ℝ) * B) * Real.sqrt (2 * mNg.im / ((N : ℝ) * zg.im)) ≤
        2 * ((N : ℝ) * B) * (Ψg + Eg) := by
      calc ((N : ℝ) * B) * Real.sqrt (2 * mNg.im / ((N : ℝ) * zg.im))
          ≤ ((N : ℝ) * B) * (2 * (Ψg + Eg)) :=
            mul_le_mul_of_nonneg_left hsqrt_mNg (by linarith only [hNB_ge])
        _ = 2 * ((N : ℝ) * B) * (Ψg + Eg) := by ring
    have h3 : optZMax c₁ c₂ * ((N : ℝ) * B) * Ψg ≤
        optZMax c₁ c₂ * ((N : ℝ) * B) * (Ψg + Eg) :=
      mul_le_mul_of_nonneg_left (by linarith only [hEg_nn]) (by positivity)
    linarith only [h1, h2, h3, hsqrtB_le]
  have hms_le (i : Fin N) :
      ‖wignerMinorShift A S zg i‖ ≤ 4 * c₂ * ((N : ℝ) * B) * (Ψg ^ 2 + Eg ^ 2) := by
    have h1 := (hsharp i).2
    have hrew : 4 * c₂ * ((N : ℝ) * B) * mNg.im / ((N : ℝ) * zg.im) =
        4 * c₂ * ((N : ℝ) * B) * (mNg.im / ((N : ℝ) * zg.im)) := by ring
    rw [hrew] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hmNg_div_le (by positivity))
  have hΨg_sq_le : Ψg ^ 2 ≤ 2 * ((N : ℝ) * B) * (Ψg + Eg) := by
    calc Ψg ^ 2 = Ψg * Ψg := sq Ψg
      _ ≤ 2 * Ψg := mul_le_mul_of_nonneg_right hΨg_le2 hΨg_pos.le
      _ ≤ (2 * ((N : ℝ) * B)) * (Ψg + Eg) :=
          mul_le_mul (by linarith only [hNB_ge]) (by linarith only [hEg_nn])
            hΨg_pos.le (by positivity)
  have hschur_le (i : Fin N) : ‖wignerSchurError A S zg i‖ ≤ ρg := by
    rw [wignerSchurError_def]
    have hms_lin : 4 * c₂ * ((N : ℝ) * B) * (Ψg ^ 2 + Eg ^ 2) ≤
        8 * c₂ * ((N : ℝ) * B) * (Ψg + Eg) := by
      have hsq : Ψg ^ 2 + Eg ^ 2 ≤ 2 * (Ψg + Eg) := by
        nlinarith only [hΨg_pos, hΨg_le2, hEg_nn, hEg_le1]
      calc 4 * c₂ * ((N : ℝ) * B) * (Ψg ^ 2 + Eg ^ 2)
          ≤ 4 * c₂ * ((N : ℝ) * B) * (2 * (Ψg + Eg)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 8 * c₂ * ((N : ℝ) * B) * (Ψg + Eg) := by ring
    have hSii : ‖(S i i : ℂ) * (A - zg • 1)⁻¹ i i‖ ≤
        4 * c₂ * optZMax c₁ c₂ ^ 2 * ((N : ℝ) * B) * (Ψg + Eg) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i i)]
      have h1 : S i i * ‖(A - zg • 1)⁻¹ i i‖ ≤ (c₂ / (N : ℝ)) * 2 :=
        mul_le_mul (hS_le i i) (hGii_le2 i) (norm_nonneg _) (by positivity)
      have h2 : (c₂ / (N : ℝ)) * 2 ≤ 2 * c₂ * optZMax c₁ c₂ ^ 2 * Ψg ^ 2 := by
        rw [div_eq_mul_inv]
        calc c₂ * (N : ℝ)⁻¹ * 2 = 2 * c₂ * (N : ℝ)⁻¹ := by ring
          _ ≤ 2 * c₂ * (optZMax c₁ c₂ ^ 2 * Ψg ^ 2) :=
              mul_le_mul_of_nonneg_left hinvN_Ψ (by positivity)
          _ = 2 * c₂ * optZMax c₁ c₂ ^ 2 * Ψg ^ 2 := by ring
      calc S i i * ‖(A - zg • 1)⁻¹ i i‖
          ≤ 2 * c₂ * optZMax c₁ c₂ ^ 2 * Ψg ^ 2 := h1.trans h2
        _ ≤ 2 * c₂ * optZMax c₁ c₂ ^ 2 * (2 * ((N : ℝ) * B) * (Ψg + Eg)) :=
            mul_le_mul_of_nonneg_left hΨg_sq_le (by positivity)
        _ = 4 * c₂ * optZMax c₁ c₂ ^ 2 * ((N : ℝ) * B) * (Ψg + Eg) := by ring
    have hsum : (optZMax c₁ c₂ + 2) * ((N : ℝ) * B) * (Ψg + Eg) +
        8 * c₂ * ((N : ℝ) * B) * (Ψg + Eg) +
        4 * c₂ * optZMax c₁ c₂ ^ 2 * ((N : ℝ) * B) * (Ψg + Eg) = ρg := by
      dsimp only [ρg]; rw [optRhoConst_def]; ring
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith only [hsum, hqf_le i, (hms_le i).trans hms_lin, hSii])
  have hρg_nn : 0 ≤ ρg := by
    dsimp only [ρg]; rw [optRhoConst_def]; positivity
  have hint := selfConsistent_interior_stability hN1 hc₁ hc₂ hc₃ hN_ge hc₃_le hzg_pos S
    hS_sym hS_nn hS_lo hS_le hrow (fun i ↦ (A - zg • 1)⁻¹ i i) (wignerSchurError A S zg)
    (fun i ↦ resolvent_diag_mul_selfConsistent_eq_neg_one hA S hzg_pos i) hρg_nn
    (fun i ↦ (hdiag_cap i).trans (min_le_right _ _)) hschur_le
  have hU_le :
      20 * (1 + 4 * c₂ / c₁) * (c₃ / (N : ℝ)) + 8 * (1 + 4 * c₂ / c₁) * ρg ≤ Ug := by
    have hc₃N :
        c₃ / (N : ℝ) ≤ 2 * c₃ * optZMax c₁ c₂ ^ 2 * ((N : ℝ) * B) * (Ψg + Eg) := by
      rw [div_eq_mul_inv]
      calc c₃ * (N : ℝ)⁻¹ ≤ c₃ * (optZMax c₁ c₂ ^ 2 * Ψg ^ 2) :=
            mul_le_mul_of_nonneg_left hinvN_Ψ hc₃
        _ = c₃ * optZMax c₁ c₂ ^ 2 * Ψg ^ 2 := by ring
        _ ≤ c₃ * optZMax c₁ c₂ ^ 2 * (2 * ((N : ℝ) * B) * (Ψg + Eg)) :=
            mul_le_mul_of_nonneg_left hΨg_sq_le (by positivity)
        _ = 2 * c₃ * optZMax c₁ c₂ ^ 2 * ((N : ℝ) * B) * (Ψg + Eg) := by ring
    have h1 := mul_le_mul_of_nonneg_left hc₃N (by positivity : 0 ≤ 20 * (1 + 4 * c₂ / c₁))
    have hsum : 20 * (1 + 4 * c₂ / c₁) *
          (2 * c₃ * optZMax c₁ c₂ ^ 2 * ((N : ℝ) * B) * (Ψg + Eg)) +
        8 * (1 + 4 * c₂ / c₁) * ρg = Ug := by
      dsimp only [Ug, ρg]; rw [optUConst_def]; ring
    linarith only [h1, hsum]
  have hdiag_diff (i : Fin N) : ‖(A - zg • 1)⁻¹ i i - mNg‖ ≤ Ug := (hint.1 i).trans hU_le
  have hres_g : ‖semicircleResidual 0 1 zg mNg‖ ≤
      2 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S zg i‖ +
        ρg * Ug + 6 * (c₃ / (N : ℝ)) + 2 * Ug ^ 2 := by
    have hU0_nn :
        0 ≤ 20 * (1 + 4 * c₂ / c₁) * (c₃ / (N : ℝ)) +
          8 * (1 + 4 * c₂ / c₁) * ρg := by
      positivity
    have hsq :
        (20 * (1 + 4 * c₂ / c₁) * (c₃ / (N : ℝ)) + 8 * (1 + 4 * c₂ / c₁) * ρg) ^ 2 ≤
        Ug ^ 2 := pow_le_pow_left₀ hU0_nn hU_le 2
    have hmul := mul_le_mul_of_nonneg_left hU_le hρg_nn
    linarith only [hint.2, hsq, hmul]
  have hΦ_ge_qf : (optZMax c₁ c₂ + 2) * ((N : ℝ) * B) * (Ψg + Eg) ≤ Φg := by
    dsimp only [Φg]; rw [optPhiConst_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hNB_ge])) (by positivity)
  have hoff_res (i j : Fin N) (hij : i ≠ j) : ‖(A - zg • 1)⁻¹ i j‖ ≤ Φg := by
    have h1 := norm_resolvent_offDiag_le_of_schur hN1 hA hR_real hzg_pos hB_nn hBηg hij
      (hGii_le2 j) (hoff_g j ⟨i, hij⟩)
    have him_ii : ((A - zg • 1)⁻¹ i i).im ≤ mg.im + Λg + Ug := by
      have hd := (le_abs_self _).trans
        ((Complex.abs_im_le_norm ((A - zg • 1)⁻¹ i i - mNg)).trans (hdiag_diff i))
      simp only [Complex.sub_im] at hd; linarith only [hd, hmNg_im_le]
    have him_div : ((A - zg • 1)⁻¹ i i).im / ((N : ℝ) * zg.im) ≤
        Ψg ^ 2 + Eg ^ 2 + Ug / ((N : ℝ) * zg.im) := by
      calc ((A - zg • 1)⁻¹ i i).im / ((N : ℝ) * zg.im)
          ≤ (mg.im + Λg + Ug) / ((N : ℝ) * zg.im) :=
            div_le_div_of_nonneg_right him_ii (by linarith only [hNηg_ge])
        _ = (mg.im + Λg) / ((N : ℝ) * zg.im) + Ug / ((N : ℝ) * zg.im) := add_div _ _ _
        _ ≤ (Ψg ^ 2 + Eg ^ 2) + Ug / ((N : ℝ) * zg.im) := add_le_add hmgΛ_div le_rfl
    have hUg_nn : 0 ≤ Ug := by
      dsimp only [Ug]; rw [optUConst_def, optRhoConst_def]; positivity
    have hsqrt_split : Real.sqrt (((A - zg • 1)⁻¹ i i).im / ((N : ℝ) * zg.im)) ≤
        Ψg + Eg + Real.sqrt (Ug / ((N : ℝ) * zg.im)) := by
      refine (Real.sqrt_le_sqrt him_div).trans ((Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩)
      have hsq : Real.sqrt (Ug / ((N : ℝ) * zg.im)) ^ 2 = Ug / ((N : ℝ) * zg.im) :=
        Real.sq_sqrt (by positivity)
      have hc1 : 0 ≤ Ψg * Eg := mul_nonneg hΨg_pos.le hEg_nn
      have hc2 : 0 ≤ (Ψg + Eg) * Real.sqrt (Ug / ((N : ℝ) * zg.im)) :=
        mul_nonneg (add_nonneg hΨg_pos.le hEg_nn) (Real.sqrt_nonneg _)
      nlinarith only [hsq, hc1, hc2]
    have hamgm : 3 * Real.sqrt ((N : ℝ) * B) * Real.sqrt (Ug / ((N : ℝ) * zg.im)) ≤
        2 * Ug + 2 * ((N : ℝ) * B) * Ψg := by
      have hinv_Ψ : ((N : ℝ) * zg.im)⁻¹ ≤ Ψg := by
        rw [show Ψg = Real.sqrt (mg.im / ((N : ℝ) * zg.im)) + ((N : ℝ) * zg.im)⁻¹ from
          localLawControl_def N zg]
        linarith only [Real.sqrt_nonneg (mg.im / ((N : ℝ) * zg.im))]
      have hsq : (3 * Real.sqrt ((N : ℝ) * B) * Real.sqrt (Ug / ((N : ℝ) * zg.im))) ^ 2 ≤
          (2 * Ug + 2 * ((N : ℝ) * B) * Ψg) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hNB_ge]),
          Real.sq_sqrt (by positivity)]
        have h1' : 9 * ((N : ℝ) * B) * (Ug / ((N : ℝ) * zg.im)) ≤
            16 * Ug * (((N : ℝ) * B) * Ψg) := by
          have h2' :=
            mul_le_mul_of_nonneg_left hinv_Ψ (by positivity : 0 ≤ 9 * ((N : ℝ) * B) * Ug)
          have h3' : 9 * ((N : ℝ) * B) * (Ug / ((N : ℝ) * zg.im)) =
              9 * ((N : ℝ) * B) * Ug * ((N : ℝ) * zg.im)⁻¹ := by ring
          have h4' : 0 ≤ Ug * (((N : ℝ) * B) * Ψg) := by positivity
          nlinarith only [h2', h3', h4']
        nlinarith only [h1', sq_nonneg (2 * Ug - 2 * ((N : ℝ) * B) * Ψg)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hsqrtNB_le : Real.sqrt ((N : ℝ) * B) ≤ (N : ℝ) * B := by
      have hNB_nn : (0 : ℝ) ≤ (N : ℝ) * B := by linarith only [hNB_ge]
      nlinarith only [hNB_ge, Real.sq_sqrt hNB_nn, Real.sqrt_nonneg ((N : ℝ) * B)]
    have hmain :
        3 * Real.sqrt ((N : ℝ) * B) * (Ψg + Eg + Real.sqrt (Ug / ((N : ℝ) * zg.im))) ≤
          (5 + 2 * optUConst c₁ c₂ c₃) * ((N : ℝ) * B) * (Ψg + Eg) := by
      have h1' : 3 * Real.sqrt ((N : ℝ) * B) * (Ψg + Eg) ≤ 3 * ((N : ℝ) * B) * (Ψg + Eg) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsqrtNB_le]) (add_nonneg hΨg_pos.le hEg_nn)
      have h2' : 2 * ((N : ℝ) * B) * Ψg ≤ 2 * ((N : ℝ) * B) * (Ψg + Eg) :=
        mul_le_mul_of_nonneg_left (by linarith only [hEg_nn]) (by linarith only [hNB_ge])
      have hsum : 3 * ((N : ℝ) * B) * (Ψg + Eg) + 2 * Ug + 2 * ((N : ℝ) * B) * (Ψg + Eg) =
          (5 + 2 * optUConst c₁ c₂ c₃) * ((N : ℝ) * B) * (Ψg + Eg) := by
        dsimp only [Ug]; ring
      linarith only [h1', h2', hsum, hamgm]
    have hΦ_ge_off :
        (5 + 2 * optUConst c₁ c₂ c₃) * ((N : ℝ) * B) * (Ψg + Eg) ≤ Φg := by
      dsimp only [Φg]; rw [optPhiConst_def]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hNB_ge])) (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_left hsqrt_split (by positivity)).trans
      (hmain.trans hΦ_ge_off))
  have hΨ_le_Φ : Ψg ≤ Φg := by
    have h1 : 1 ≤ optPhiConst c₁ c₂ c₃ := by
      rw [optPhiConst_def]
      have hl := le_max_left (optZMax c₁ c₂ + 2) (5 + 2 * optUConst c₁ c₂ c₃)
      linarith only [hzmax_ge6, hl]
    calc Ψg = 1 * 1 * Ψg := by ring
      _ ≤ optPhiConst c₁ c₂ c₃ * ((N : ℝ) * B) * (Ψg + Eg) :=
          mul_le_mul (mul_le_mul h1 hNB_ge zero_le_one (by linarith only [h1]))
            (by linarith only [hEg_nn]) hΨg_pos.le (by positivity)
  have hΦ_lower : (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Φg ^ 2 :=
    hinvN_Ψ.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨg_pos.le hΨ_le_Φ 2) (sq_nonneg _))
  exact ⟨hdiag_ge, fun i ↦ (hqf_le i).trans hΦ_ge_qf, hms_le, hdiag_diff, hoff_res, hres_g,
    hΦ_lower⟩

end GridPointEstimates

/-! ### 3. Full rectangle one-step bootstrap with vertical IVT branch selection -/

section RectangleStep

/-- Deterministic one-step bootstrap on `[-5, 5] × [η_min, η_max]`: given an input averaged error
envelope `Λ`, diagonal closeness on `weakLocalLawEvent`, and the fluctuation-averaging bound at
every `optGridPt`, produces sharp quadratic residual, improved averaged law, entrywise diagonal and
off-diagonal bounds, and vertical IVT branch selection across the entire rectangle. -/
theorem opt_step_of_grid_fluct {N : ℕ} (hN : 3 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    {K : ℝ≥0} {c₁ c₂ c₃ η_min L γ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    (hS_lo : ∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j)))
    (hS_le : ∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N,
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hη_lo : (N : ℝ)⁻¹ ≤ η_min) (hη_le : η_min ≤ localLawEtaMax c₁ c₂)
    (hηmax_le : localLawEtaMax c₁ c₂ ≤ (N : ℝ))
    (hL_nn : 0 ≤ L) (hNB_ge : 1 ≤ (N : ℝ) * (L * (K : ℝ)))
    (hNB_le : (N : ℝ) * (L * (K : ℝ)) ≤ γ) (hBη : 4 * (L * (K : ℝ)) ≤ η_min)
    (Λ : ℝ → ℝ) (hΛ_nn : ∀ η ∈ Icc η_min (localLawEtaMax c₁ c₂), 0 ≤ Λ η)
    (hΛ_le1 : ∀ η ∈ Icc η_min (localLawEtaMax c₁ c₂), Λ η ≤ 1)
    (hΛ_anti : AntitoneOn Λ (Icc η_min (localLawEtaMax c₁ c₂)))
    {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    (hx : x ∈ weakLocalLawEvent N ν K (localLawEtaMax c₁ c₂) η_min L)
    (hdiag_cap : ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im →
      z.im ≤ localLawEtaMax c₁ c₂ →
      ∀ i : Fin N, ‖(symMatrixOfUpper x - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        min (optDiagMin c₁ c₂) (28 * (1 + 4 * c₂ / c₁))⁻¹)
    (havg_in : ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im →
      z.im ≤ localLawEtaMax c₁ c₂ →
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper x - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ Λ z.im)
    (hfluct : ∀ (a : Fin (10 * N ^ 4 + 1))
      (b : Fin (⌈localLawEtaMax c₁ c₂ * (N : ℝ) ^ 4⌉₊ + 1)),
      let zg := optGridPt N (localLawEtaMax c₁ c₂) η_min a b
      let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
      let Φg := optPhiConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K : ℝ))) *
        (localLawControl N zg + Real.sqrt (Λ zg.im / ((N : ℝ) * zg.im)))
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S zg i‖ ≤
        γ * Φg ^ 2) :
    let A := symMatrixOfUpper x
    let A_st := optResAConst c₁ c₂ c₃ * γ ^ 3
    let E_st := optResEConst c₁ c₂ c₃ * γ ^ 3
    ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ localLawEtaMax c₁ c₂ →
      let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
      let Ψ : ℝ := localLawControl N z
      let Ez : ℝ := Real.sqrt (Λ z.im / ((N : ℝ) * z.im))
      ‖semicircleResidual 0 1 z mN‖ ≤ A_st * Ψ ^ 2 + (Real.sqrt E_st * Ez) ^ 2 ∧
      ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
        20 * A_st / ((N : ℝ) * z.im) + 10 * Real.sqrt E_st * Ez ∧
      (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) + Λ z.im) ∧
      (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤
        optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez)) ∧
      (4 * Real.sqrt A_st * Ψ + 4 * (Real.sqrt E_st * Ez) ≤
          ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
          ‖semicircleStabilityDenom 0 1 z‖ / 2) := by
  intro A A_st E_st
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hη_pos : 0 < η_min := lt_of_lt_of_le (inv_pos.mpr hN_pos) hη_lo
  have hγ_ge1 : 1 ≤ γ := hNB_ge.trans hNB_le
  have hγ_nn : 0 ≤ γ := by linarith only [hγ_ge1]
  have hγ3_ge1 : 1 ≤ γ ^ 3 := one_le_pow₀ hγ_ge1
  have hA : A.IsHermitian := isHermitian_symMatrixOfUpper x
  let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
  have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun r ↦ sq_nonneg r
  set B : ℝ := L * (K : ℝ)
  set η_max := localLawEtaMax c₁ c₂
  have hηmax_ge4 : 4 ≤ η_max := by
    dsimp only [η_max]; rw [localLawEtaMax_def]
    linarith only [le_max_left (4000 : ℝ) (120 * (1 + 4 * c₂ / c₁))]
  have hZmax_ge6 : 6 ≤ optZMax c₁ c₂ := optZMax_ge_six c₁ c₂
  have hρC_nn : 0 ≤ optRhoConst c₁ c₂ := by rw [optRhoConst_def]; positivity
  have hUC_nn : 0 ≤ optUConst c₁ c₂ c₃ := by rw [optUConst_def]; positivity
  have hΦC_nn : 0 ≤ optPhiConst c₁ c₂ c₃ := by
    rw [optPhiConst_def]; exact le_trans (by positivity) (le_max_left _ _)
  have hA_st_ge1 : 1 ≤ A_st := by
    have h1 : 1 ≤ optResAConst c₁ c₂ c₃ := by
      rw [optResAConst_def]
      have hnn : 0 ≤ 9 * (4 * optPhiConst c₁ c₂ c₃ ^ 2 + 8 * c₂ +
            4 * c₂ * optZMax c₁ c₂ ^ 2 +
            2 * optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ +
            4 * optUConst c₁ c₂ c₃ ^ 2 + 6 * c₃ * optZMax c₁ c₂ ^ 2) +
          (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 := by positivity
      linarith only [hnn]
    exact one_le_mul_of_one_le_of_one_le h1 hγ3_ge1
  have hE_st_nn : 0 ≤ E_st := by
    have h1 : 0 ≤ optResEConst c₁ c₂ c₃ := by rw [optResEConst_def]; positivity
    positivity
  have hpt (z : ℂ) (hre : |z.re| ≤ 5) (him_lo : η_min ≤ z.im) (him_hi : z.im ≤ η_max) :
      let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
      let Ψ : ℝ := localLawControl N z
      let Ez : ℝ := Real.sqrt (Λ z.im / ((N : ℝ) * z.im))
      ‖semicircleResidual 0 1 z mN‖ ≤ A_st * Ψ ^ 2 + (Real.sqrt E_st * Ez) ^ 2 ∧
      (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) + Λ z.im) ∧
      (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤
        optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez)) := by
    intro mN Ψ Ez
    have hz_pos : 0 < z.im := lt_of_lt_of_le hη_pos him_lo
    obtain ⟨a, b, hdist, hzg_im_ge⟩ := exists_optGridPt_close hN1 hη_pos hre him_lo him_hi
    set zg := optGridPt N η_max η_min a b
    have hzg_b := optGridPt_bounds hN1 hη_le a b
    have hzg_pos : 0 < zg.im := lt_of_lt_of_le hz_pos hzg_im_ge
    have hzg_mem : zg.im ∈ Icc η_min η_max := ⟨hzg_b.2.1, hzg_b.2.2⟩
    have hz_mem : z.im ∈ Icc η_min η_max := ⟨him_lo, him_hi⟩
    have hgrid := opt_grid_point_estimates hN ν hc₁ hc₂ hc₃ hN_ge hc₃_le hS_lo hS_le hrow
      hη_lo hη_le hL_nn hNB_ge hBη hx a b (hΛ_nn zg.im hzg_mem) (hΛ_le1 zg.im hzg_mem)
      (hdiag_cap zg hzg_b.1 hzg_b.2.1 hzg_b.2.2) (havg_in zg hzg_b.1 hzg_b.2.1 hzg_b.2.2)
    obtain ⟨_, _, hms_g, hdiag_diff_g, hoff_g, hres_g, _⟩ := hgrid
    set Ψg := localLawControl N zg
    set Eg := Real.sqrt (Λ zg.im / ((N : ℝ) * zg.im))
    set Φg := optPhiConst c₁ c₂ c₃ * ((N : ℝ) * B) * (Ψg + Eg)
    set ρg := optRhoConst c₁ c₂ * ((N : ℝ) * B) * (Ψg + Eg)
    set Ug := optUConst c₁ c₂ c₃ * ((N : ℝ) * B) * (Ψg + Eg)
    set mNg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - zg • 1)⁻¹ i i
    have hΨ_pos : 0 < Ψ := localLawControl_pos hN1 hz_pos
    have hΨg_nn : 0 ≤ Ψg := (localLawControl_pos hN1 hzg_pos).le
    have hEg_nn : 0 ≤ Eg := Real.sqrt_nonneg _
    have hEz_nn : 0 ≤ Ez := Real.sqrt_nonneg _
    have hΨg_le : Ψg ≤ 3 * Ψ :=
      localLawControl_le_three_mul_of_close hN1 (hη_lo.trans him_lo) (him_hi.trans hηmax_le)
        hdist hzg_im_ge
    have hEg_le : Eg ≤ Ez := Real.sqrt_le_sqrt <|
      div_le_div₀ (hΛ_nn z.im hz_mem) (hΛ_anti hz_mem hzg_mem hzg_im_ge)
        (mul_pos hN_pos hz_pos) (mul_le_mul_of_nonneg_left hzg_im_ge hN_pos.le)
    have hinvN_Ψg : (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Ψg ^ 2 :=
      (inv_le_sq_mul_localLawControl_sq hN1 hzg_pos).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (norm_add_one_le_optZMax hzg_b.1 hzg_pos.le hzg_b.2.2) 2) (sq_nonneg _))
    have hinvN_Ψ : (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Ψ ^ 2 :=
      (inv_le_sq_mul_localLawControl_sq hN1 hz_pos).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (norm_add_one_le_optZMax hre hz_pos.le him_hi) 2) (sq_nonneg _))
    have hNη_ge : 1 ≤ (N : ℝ) * z.im := by
      have h1 := mul_le_mul_of_nonneg_left (hη_lo.trans him_lo) hN_pos.le
      rwa [mul_inv_cancel₀ hN_pos.ne'] at h1
    have hΨ_le2 : Ψ ≤ 2 := localLawControl_le_two hN1 hNη_ge
    have hlip : ‖z - zg‖ / (z.im * zg.im) ≤ 2 / (N : ℝ) ^ 2 := by
      have hprod : (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ≤ z.im * zg.im :=
        mul_le_mul (hη_lo.trans him_lo) (hη_lo.trans hzg_b.2.1) (by positivity) hz_pos.le
      calc ‖z - zg‖ / (z.im * zg.im)
          ≤ (2 / (N : ℝ) ^ 4) / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) :=
            div_le_div₀ (by positivity) hdist (by positivity) hprod
        _ = 2 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
    have h2divN2 : 2 / (N : ℝ) ^ 2 ≤ 2 * (N : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hN_pos (by nlinarith only [hN_ge1])) zero_le_two
    have h2divN2_Ψ : 2 / (N : ℝ) ^ 2 ≤ 4 * optZMax c₁ c₂ ^ 2 * Ψ := by
      have hΨ2 : Ψ ^ 2 ≤ 2 * Ψ := by nlinarith only [hΨ_pos, hΨ_le2]
      calc 2 / (N : ℝ) ^ 2 ≤ 2 * (N : ℝ)⁻¹ := h2divN2
        _ ≤ 2 * (optZMax c₁ c₂ ^ 2 * Ψ ^ 2) := mul_le_mul_of_nonneg_left hinvN_Ψ zero_le_two
        _ ≤ 2 * (optZMax c₁ c₂ ^ 2 * (2 * Ψ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ2 (sq_nonneg _)) zero_le_two
        _ = 4 * optZMax c₁ c₂ ^ 2 * Ψ := by ring
    have hNB_nn : 0 ≤ (N : ℝ) * B := by linarith only [hNB_ge]
    have hNB_le_γ3 : (N : ℝ) * B ≤ γ ^ 3 :=
      hNB_le.trans (by simpa only [pow_one] using pow_le_pow_right₀ hγ_ge1 (by omega : 1 ≤ 3))
    have hNB2_le_γ2 : ((N : ℝ) * B) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hNB_nn hNB_le 2
    have hNB2_le_γ3 : ((N : ℝ) * B) ^ 2 ≤ γ ^ 3 :=
      hNB2_le_γ2.trans (pow_le_pow_right₀ hγ_ge1 (by omega : 2 ≤ 3))
    have hγNB2_le_γ3 : γ * ((N : ℝ) * B) ^ 2 ≤ γ ^ 3 :=
      (mul_le_mul_of_nonneg_left hNB2_le_γ2 hγ_nn).trans_eq (by ring)
    have havg_schur : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S zg i‖ ≤
        γ * Φg ^ 2 + 4 * c₂ * ((N : ℝ) * B) * (Ψg ^ 2 + Eg ^ 2) + 2 * c₂ / (N : ℝ) := by
      have hsplit : (N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S zg i =
          (N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S zg i +
          (N : ℂ)⁻¹ * ∑ i : Fin N, wignerMinorShift A S zg i +
          (N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - zg • 1)⁻¹ i i := by
        simp_rw [wignerSchurError_def, Finset.sum_add_distrib, mul_add]
      rw [hsplit]
      have h1 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct A S zg i‖ ≤ γ * Φg ^ 2 :=
        hfluct a b
      have havg_le {f : Fin N → ℂ} {M : ℝ} (hf : ∀ i, ‖f i‖ ≤ M) :
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N, f i‖ ≤ M := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, f i‖
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f i‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
          _ = M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hN_pos.ne']
      have h2 := havg_le hms_g
      have h3 :
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (S i i : ℂ) * (A - zg • 1)⁻¹ i i‖ ≤
            2 * c₂ / (N : ℝ) := by
        refine havg_le fun i ↦ ?_
        have hGii : ‖(A - zg • 1)⁻¹ i i‖ ≤ 2 := by
          have hm_le := norm_resolventTransform_semicircleReal_zero_one_le_one hzg_pos
          have htri := norm_sub_norm_le
            ((A - zg • 1)⁻¹ i i) (resolventTransform (semicircleReal 0 1) zg)
          have hcap := ((hdiag_cap zg hzg_b.1 hzg_b.2.1 hzg_b.2.2 i).trans (min_le_left _ _)).trans
            (optDiagMin_le_one c₁ c₂)
          linarith only [hm_le, htri, hcap]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i i)]
        calc S i i * ‖(A - zg • 1)⁻¹ i i‖ ≤ (c₂ / (N : ℝ)) * 2 :=
              mul_le_mul (hS_le i i) hGii (norm_nonneg _) (by positivity)
          _ = 2 * c₂ / (N : ℝ) := by ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (by linarith only [h1, h2, h3])
    have hsq_sum : (Ψg + Eg) ^ 2 ≤ 2 * (Ψg ^ 2 + Eg ^ 2) := by
      nlinarith only [sq_nonneg (Ψg - Eg)]
    set K_E : ℝ := 4 * optPhiConst c₁ c₂ c₃ ^ 2 + 8 * c₂ +
      2 * optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ + 4 * optUConst c₁ c₂ c₃ ^ 2
    set K_A : ℝ := K_E + 4 * c₂ * optZMax c₁ c₂ ^ 2 + 6 * c₃ * optZMax c₁ c₂ ^ 2
    have hres_zg_bound :
        ‖semicircleResidual 0 1 zg mNg‖ ≤ K_A * γ ^ 3 * Ψg ^ 2 + K_E * γ ^ 3 * Eg ^ 2 := by
      have hΦg2 : 2 * (γ * Φg ^ 2) ≤
          4 * optPhiConst c₁ c₂ c₃ ^ 2 * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) := by
        calc 2 * (γ * Φg ^ 2) =
              2 * optPhiConst c₁ c₂ c₃ ^ 2 * (γ * ((N : ℝ) * B) ^ 2) * (Ψg + Eg) ^ 2 := by
                dsimp only [Φg]; ring
          _ ≤ 2 * optPhiConst c₁ c₂ c₃ ^ 2 * γ ^ 3 * (2 * (Ψg ^ 2 + Eg ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hγNB2_le_γ3 (by positivity)) hsq_sum
                (sq_nonneg _) (by positivity)
          _ = 4 * optPhiConst c₁ c₂ c₃ ^ 2 * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) := by ring
      have hms2 : 2 * (4 * c₂ * ((N : ℝ) * B) * (Ψg ^ 2 + Eg ^ 2)) ≤
          8 * c₂ * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNB_le_γ3 (by positivity : 0 ≤ 8 * c₂))
          (by positivity : 0 ≤ Ψg ^ 2 + Eg ^ 2)
        linarith only [h1]
      set CρU : ℝ :=
        optRhoConst c₁ c₂ * optUConst c₁ c₂ c₃ + 2 * optUConst c₁ c₂ c₃ ^ 2
      have hCρU_nn : 0 ≤ CρU := by dsimp only [CρU]; positivity
      have hρU : ρg * Ug + 2 * Ug ^ 2 ≤ 2 * CρU * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) := by
        calc ρg * Ug + 2 * Ug ^ 2 = CρU * ((N : ℝ) * B) ^ 2 * (Ψg + Eg) ^ 2 := by
              dsimp only [CρU, ρg, Ug]; ring
          _ ≤ CρU * γ ^ 3 * (2 * (Ψg ^ 2 + Eg ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hNB2_le_γ3 hCρU_nn) hsq_sum
                (sq_nonneg _) (by positivity)
          _ = 2 * CρU * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) := by ring
      set C23 : ℝ := 4 * c₂ * optZMax c₁ c₂ ^ 2 + 6 * c₃ * optZMax c₁ c₂ ^ 2
      have hc23 :
          2 * (2 * c₂ / (N : ℝ)) + 6 * (c₃ / (N : ℝ)) ≤ C23 * γ ^ 3 * Ψg ^ 2 := by
        calc 2 * (2 * c₂ / (N : ℝ)) + 6 * (c₃ / (N : ℝ))
            = (4 * c₂ + 6 * c₃) * (N : ℝ)⁻¹ := by ring
          _ ≤ (4 * c₂ + 6 * c₃) * (optZMax c₁ c₂ ^ 2 * Ψg ^ 2) :=
              mul_le_mul_of_nonneg_left hinvN_Ψg (by positivity)
          _ = C23 * 1 * Ψg ^ 2 := by dsimp only [C23]; ring
          _ ≤ C23 * γ ^ 3 * Ψg ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hγ3_ge1 (by dsimp only [C23]; positivity)) (sq_nonneg _)
      have hsum_eq :
          4 * optPhiConst c₁ c₂ c₃ ^ 2 * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) +
            8 * c₂ * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) +
            2 * CρU * γ ^ 3 * (Ψg ^ 2 + Eg ^ 2) + C23 * γ ^ 3 * Ψg ^ 2 =
          K_A * γ ^ 3 * Ψg ^ 2 + K_E * γ ^ 3 * Eg ^ 2 := by
        dsimp only [K_A, K_E, CρU, C23]; ring
      linarith only [hres_g, havg_schur, hΦg2, hms2, hρU, hc23, hsum_eq]
    have hres_diff : ‖semicircleResidual 0 1 z mN - semicircleResidual 0 1 zg mNg‖ ≤
        (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 * γ ^ 3 * Ψ ^ 2 := by
      have hm_le2 (w : ℂ) (hw_re : |w.re| ≤ 5) (hw_lo : η_min ≤ w.im)
          (hw_hi : w.im ≤ η_max) :
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i‖ ≤ 2 := by
        have h1 := (havg_in w hw_re hw_lo hw_hi).trans (hΛ_le1 w.im ⟨hw_lo, hw_hi⟩)
        have h2 := norm_sub_norm_le ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i)
          (resolventTransform (semicircleReal 0 1) w)
        have h3 :=
          norm_resolventTransform_semicircleReal_zero_one_le_one (lt_of_lt_of_le hη_pos hw_lo)
        linarith only [h1, h2, h3]
      have hmN_le2 : ‖mN‖ ≤ 2 := hm_le2 z hre him_lo him_hi
      have hmNg_le2 : ‖mNg‖ ≤ 2 := hm_le2 zg hzg_b.1 hzg_b.2.1 hzg_b.2.2
      have hz_norm : ‖z‖ ≤ optZMax c₁ c₂ := by
        linarith only [norm_add_one_le_optZMax hre hz_pos.le him_hi]
      have hdiff_alg : semicircleResidual 0 1 z mN - semicircleResidual 0 1 zg mNg =
          (mN - mNg) * (mN + mNg + z) + (z - zg) * mNg := by
        rw [semicircleResidual_def, semicircleResidual_def]
        simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul]; ring
      rw [hdiff_alg]
      have h1 : ‖mN - mNg‖ ≤ 2 / (N : ℝ) ^ 2 :=
        (norm_resolvent_avg_sub_avg_le hN1 hA hz_pos hzg_pos).trans hlip
      have h2 : ‖mN + mNg + z‖ ≤ 4 + optZMax c₁ c₂ :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (by linarith only [hmN_le2, hmNg_le2, hz_norm])
      have h3 : ‖z - zg‖ ≤ 2 / (N : ℝ) ^ 2 := hdist.trans
        (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hN_pos)
          (pow_le_pow_right₀ hN_ge1 (by omega : 2 ≤ 4)))
      calc ‖(mN - mNg) * (mN + mNg + z) + (z - zg) * mNg‖
          ≤ ‖mN - mNg‖ * ‖mN + mNg + z‖ + ‖z - zg‖ * ‖mNg‖ := by
            simpa only [norm_mul] using
              norm_add_le ((mN - mNg) * (mN + mNg + z)) ((z - zg) * mNg)
        _ ≤ (2 / (N : ℝ) ^ 2) * (4 + optZMax c₁ c₂) + (2 / (N : ℝ) ^ 2) * 2 :=
            add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (mul_le_mul h3 hmNg_le2 (norm_nonneg _) (by positivity))
        _ = (6 + optZMax c₁ c₂) * (2 / (N : ℝ) ^ 2) := by ring
        _ ≤ (6 + optZMax c₁ c₂) * (2 * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h2divN2 (by linarith only [hZmax_ge6])
        _ = (12 + 2 * optZMax c₁ c₂) * (N : ℝ)⁻¹ := by ring
        _ ≤ (12 + 2 * optZMax c₁ c₂) * (optZMax c₁ c₂ ^ 2 * Ψ ^ 2) :=
            mul_le_mul_of_nonneg_left hinvN_Ψ (by linarith only [hZmax_ge6])
        _ = (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 * 1 * Ψ ^ 2 := by ring
        _ ≤ (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 * γ ^ 3 * Ψ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ3_ge1 (by positivity)) (sq_nonneg _)
    have hΨg2_le : Ψg ^ 2 ≤ 9 * Ψ ^ 2 := by
      calc Ψg ^ 2 ≤ (3 * Ψ) ^ 2 := pow_le_pow_left₀ hΨg_nn hΨg_le 2
        _ = 9 * Ψ ^ 2 := by ring
    have hEg2_le : Eg ^ 2 ≤ Ez ^ 2 := pow_le_pow_left₀ hEg_nn hEg_le 2
    have hres_final :
        ‖semicircleResidual 0 1 z mN‖ ≤ A_st * Ψ ^ 2 + (Real.sqrt E_st * Ez) ^ 2 := by
      have htri : ‖semicircleResidual 0 1 z mN‖ ≤
          ‖semicircleResidual 0 1 zg mNg‖ +
            ‖semicircleResidual 0 1 z mN - semicircleResidual 0 1 zg mNg‖ := by
        simpa only [add_sub_cancel] using norm_add_le (semicircleResidual 0 1 zg mNg)
          (semicircleResidual 0 1 z mN - semicircleResidual 0 1 zg mNg)
      rw [mul_pow, Real.sq_sqrt hE_st_nn]
      have hKA_nn : 0 ≤ K_A := by dsimp only [K_A, K_E]; positivity
      have h1 : K_A * γ ^ 3 * Ψg ^ 2 ≤ 9 * K_A * γ ^ 3 * Ψ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hΨg2_le (by positivity : 0 ≤ K_A * γ ^ 3)
        linarith only [this]
      have h2 : K_E * γ ^ 3 * Eg ^ 2 ≤ E_st * Ez ^ 2 := by
        have hKE_le : K_E * γ ^ 3 ≤ E_st := by
          dsimp only [E_st, K_E]; rw [optResEConst_def]; linarith only [hγ3_ge1]
        exact mul_le_mul hKE_le hEg2_le (sq_nonneg _) hE_st_nn
      have h3 : 9 * K_A * γ ^ 3 * Ψ ^ 2 +
          (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 * γ ^ 3 * Ψ ^ 2 ≤
          A_st * Ψ ^ 2 := by
        have hA_eq : A_st =
            (9 * K_A + (12 + 2 * optZMax c₁ c₂) * optZMax c₁ c₂ ^ 2 + 1) * γ ^ 3 := by
          dsimp only [A_st, K_A, K_E]; rw [optResAConst_def]; ring
        rw [hA_eq]; nlinarith only [hγ3_ge1, sq_nonneg Ψ]
      linarith only [htri, hres_zg_bound, hres_diff, h1, h2, h3]
    have hΦg_4 : Φg + 4 / (N : ℝ) ^ 2 ≤ optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) := by
      have hΦ1 : Φg ≤ 3 * optPhiConst c₁ c₂ c₃ * γ * (Ψ + Ez) := by
        dsimp only [Φg]
        calc optPhiConst c₁ c₂ c₃ * ((N : ℝ) * B) * (Ψg + Eg)
            ≤ optPhiConst c₁ c₂ c₃ * γ * (3 * (Ψ + Ez)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hNB_le hΦC_nn)
                (by linarith only [hΨg_le, hEg_le, hEz_nn])
                (add_nonneg hΨg_nn hEg_nn) (by positivity)
          _ = 3 * optPhiConst c₁ c₂ c₃ * γ * (Ψ + Ez) := by ring
      have h4 : 4 / (N : ℝ) ^ 2 ≤ 8 * optZMax c₁ c₂ ^ 2 * γ * (Ψ + Ez) := by
        calc 4 / (N : ℝ) ^ 2 = 2 * (2 / (N : ℝ) ^ 2) := by ring
          _ ≤ 2 * (4 * optZMax c₁ c₂ ^ 2 * Ψ) :=
              mul_le_mul_of_nonneg_left h2divN2_Ψ zero_le_two
          _ = 8 * optZMax c₁ c₂ ^ 2 * 1 * Ψ := by ring
          _ ≤ 8 * optZMax c₁ c₂ ^ 2 * γ * (Ψ + Ez) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hγ_ge1 (by positivity))
                (by linarith only [hEz_nn]) hΨ_pos.le (by positivity)
      have hE_eq : optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) =
          3 * optPhiConst c₁ c₂ c₃ * γ * (Ψ + Ez) +
            8 * optZMax c₁ c₂ ^ 2 * γ * (Ψ + Ez) + γ * (Ψ + Ez) := by
        rw [optEntryConst_def]; ring
      have hrem_nn : 0 ≤ γ * (Ψ + Ez) := mul_nonneg hγ_nn (add_nonneg hΨ_pos.le hEz_nn)
      linarith only [hΦ1, h4, hE_eq, hrem_nn]
    have hdiag_final (i : Fin N) :
        ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) + Λ z.im := by
      have h1 : ‖(A - z • 1)⁻¹ i i - (A - zg • 1)⁻¹ i i‖ ≤ 2 / (N : ℝ) ^ 2 :=
        (bgg_norm_res_apply_sub_le hA hz_pos hzg_pos i i).trans hlip
      have h2 : ‖mNg - mN‖ ≤ 2 / (N : ℝ) ^ 2 := by
        rw [norm_sub_rev]
        exact (norm_resolvent_avg_sub_avg_le hN1 hA hz_pos hzg_pos).trans hlip
      have hUg_le : Ug ≤ Φg := by
        have hU_le_Φ : optUConst c₁ c₂ c₃ ≤ optPhiConst c₁ c₂ c₃ := by
          rw [optPhiConst_def]
          have hr := le_max_right (optZMax c₁ c₂ + 2) (5 + 2 * optUConst c₁ c₂ c₃)
          linarith only [hUC_nn, hr]
        dsimp only [Ug, Φg]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hU_le_Φ hNB_nn) (add_nonneg hΨg_nn hEg_nn)
      have hrew : (A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z =
          ((A - z • 1)⁻¹ i i - (A - zg • 1)⁻¹ i i) + ((A - zg • 1)⁻¹ i i - mNg) +
            (mNg - mN) + (mN - resolventTransform (semicircleReal 0 1) z) := by ring
      rw [hrew]
      have hdg : ‖(A - zg • 1)⁻¹ i i - mNg‖ ≤ Ug := hdiag_diff_g i
      have havg_z : ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ Λ z.im :=
        havg_in z hre him_lo him_hi
      have h22 : 2 / (N : ℝ) ^ 2 + 2 / (N : ℝ) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
      exact (((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))).trans
        (by linarith only [h1, h2, hdg, hUg_le, hΦg_4, havg_z, h22])
    have hoff_final (i j : Fin N) (hij : i ≠ j) :
        ‖(A - z • 1)⁻¹ i j‖ ≤ optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) := by
      have h1 : ‖(A - z • 1)⁻¹ i j - (A - zg • 1)⁻¹ i j‖ ≤ 2 / (N : ℝ) ^ 2 :=
        (bgg_norm_res_apply_sub_le hA hz_pos hzg_pos i j).trans hlip
      have h2_le_4 : 2 / (N : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      have hoff_ij : ‖(A - zg • 1)⁻¹ i j‖ ≤ Φg := hoff_g i j hij
      have hrew : (A - z • 1)⁻¹ i j =
          ((A - z • 1)⁻¹ i j - (A - zg • 1)⁻¹ i j) + (A - zg • 1)⁻¹ i j := by ring
      rw [hrew]
      exact (norm_add_le _ _).trans (by linarith only [h1, hoff_ij, h2_le_4, hΦg_4])
    exact ⟨hres_final, hdiag_final, hoff_final⟩
  intro z hre him_lo him_hi mN Ψ Ez
  obtain ⟨hres_z, hdiag_z, hoff_z⟩ := hpt z hre him_lo him_hi
  have hz_pos : 0 < z.im := lt_of_lt_of_le hη_pos him_lo
  have hEz_nn : 0 ≤ Ez := Real.sqrt_nonneg _
  have hbranch : 4 * Real.sqrt A_st * Ψ + 4 * (Real.sqrt E_st * Ez) ≤
      ‖semicircleStabilityDenom 0 1 z‖ →
      ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
    intro hD_z
    let w : ℝ → ℂ := fun η ↦
      (N : ℂ)⁻¹ * ∑ i : Fin N, (A - ((z.re : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
    have hw_cont : ContinuousOn w (Icc z.im η_max) := by
      refine Metric.continuousOn_iff.mpr fun η hη ε hε ↦
        ⟨min (z.im / 2) (ε * z.im ^ 2 / 2),
          lt_min (half_pos hz_pos) (by positivity), fun η' hη' hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
      have hη_pos' : 0 < η := lt_of_lt_of_le hz_pos hη.1
      have hη'_pos : 0 < η' := lt_of_lt_of_le hz_pos hη'.1
      have hzd : ‖((z.re : ℂ) + (η' : ℂ) * I) -
          ((z.re : ℂ) + (η : ℂ) * I)‖ = |η' - η| := by
        have : ((z.re : ℂ) + (η' : ℂ) * I) - ((z.re : ℂ) + (η : ℂ) * I) =
            ((η' - η : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
      have hlip_w := norm_resolvent_avg_sub_avg_le hN1 hA (z := (z.re : ℂ) + (η' : ℂ) * I)
        (w := (z.re : ℂ) + (η : ℂ) * I) (by simpa using hη'_pos) (by simpa using hη_pos')
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero] at hlip_w
      rw [hzd] at hlip_w
      calc ‖w η' - w η‖ ≤ |η' - η| / (η' * η) := hlip_w
        _ ≤ |η' - η| / z.im ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _)
            (sq_pos_of_pos hz_pos) (by rw [sq]; exact mul_le_mul hη'.1 hη.1 hz_pos.le hη'_pos.le)
        _ < (ε * z.im ^ 2 / 2) / z.im ^ 2 :=
            div_lt_div_of_pos_right (lt_of_lt_of_le hdist (min_le_right _ _)) (sq_pos_of_pos hz_pos)
        _ = ε / 2 := by field_simp [hz_pos.ne']
        _ < ε := half_lt_self hε
    have hinit : ‖w η_max - resolventTransform (semicircleReal 0 1)
          ((z.re : ℂ) + (η_max : ℂ) * I)‖ <
        ‖semicircleStabilityDenom 0 1 ((z.re : ℂ) + (η_max : ℂ) * I)‖ / 2 := by
      have him_top : 0 < ((z.re : ℂ) + (η_max : ℂ) * I).im := by
        simp; linarith only [hηmax_ge4]
      have h1 : ‖w η_max - resolventTransform (semicircleReal 0 1)
            ((z.re : ℂ) + (η_max : ℂ) * I)‖ ≤ 2 / η_max := by
        simpa [w] using norm_resolvent_avg_sub_m_sc_le_of_diag hN1
          (fun i ↦ norm_resolvent_diag_sub_m_sc_le_two_div_im hA him_top i)
      have h2 : Real.sqrt (2 * η_max) ≤
          ‖semicircleStabilityDenom 0 1 ((z.re : ℂ) + (η_max : ℂ) * I)‖ := by
        simpa using bgg_sqrt2_im_le_norm_semiDenom him_top
      have h3 : 2 / η_max ≤ 1 / 2 :=
        (div_le_iff₀ (by linarith only [hηmax_ge4])).mpr (by linarith only [hηmax_ge4])
      have h4 : 2 < Real.sqrt (2 * η_max) :=
        (Real.lt_sqrt (by norm_num)).mpr (by linarith only [hηmax_ge4])
      linarith only [h1, h2, h3, h4]
    have hbarrier : ∀ η ∈ Icc z.im η_max,
        4 * ‖semicircleResidual 0 1 ((z.re : ℂ) + (η : ℂ) * I) (w η)‖ <
          ‖semicircleStabilityDenom 0 1 ((z.re : ℂ) + (η : ℂ) * I)‖ ^ 2 := by
      intro η hη
      set zη := (z.re : ℂ) + (η : ℂ) * I
      have hzη_re : zη.re = z.re := by simp [zη]
      have hzη_im : zη.im = η := by simp [zη]
      have hzη_pos : 0 < zη.im := by rw [hzη_im]; exact lt_of_lt_of_le hz_pos hη.1
      have hres_η := (hpt zη (by rwa [hzη_re]) (by rw [hzη_im]; exact him_lo.trans hη.1)
        (by rw [hzη_im]; exact hη.2)).1
      have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
      have hη_mem_ioi : η ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hz_pos hη.1
      have hΨ_le : localLawControl N zη ≤ Ψ := by
        simpa [zη, Ψ, hz_eq] using antitoneOn_localLawControl_vert hN1 z.re
          (show z.im ∈ Ioi (0 : ℝ) from hz_pos) hη_mem_ioi hη.1
      have hE_le : Real.sqrt (Λ η / ((N : ℝ) * η)) ≤ Ez := Real.sqrt_le_sqrt <|
        div_le_div₀ (hΛ_nn z.im ⟨him_lo, him_hi⟩)
          (hΛ_anti ⟨him_lo, him_hi⟩ ⟨him_lo.trans hη.1, hη.2⟩ hη.1)
          (mul_pos hN_pos hz_pos) (mul_le_mul_of_nonneg_left hη.1 hN_pos.le)
      have hD_le :
          ‖semicircleStabilityDenom 0 1 z‖ ≤ ‖semicircleStabilityDenom 0 1 zη‖ := by
        simpa [zη, hz_eq] using (strictMonoOn_norm_semicircleStabilityDenom_vert z.re).monotoneOn
          (show z.im ∈ Ioi (0 : ℝ) from hz_pos) hη_mem_ioi hη.1
      have hD_η : 4 * Real.sqrt A_st * localLawControl N zη +
          4 * (Real.sqrt E_st * Real.sqrt (Λ η / ((N : ℝ) * η))) ≤
          ‖semicircleStabilityDenom 0 1 zη‖ := by
        have h1 := mul_le_mul_of_nonneg_left hΨ_le (by positivity : 0 ≤ 4 * Real.sqrt A_st)
        have h2 := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ 4 * Real.sqrt E_st)
        linarith only [hD_z, hD_le, h1, h2]
      exact four_mul_residual_lt_denom_sq_of_le_add hN1 hzη_pos (by linarith only [hA_st_ge1])
        (by positivity) (by simpa [zη, hzη_im, w] using hres_η) hD_η
    have hivt := norm_sub_m_sc_lt_half_denom_of_ivt hz_pos hw_cont hinit hbarrier z.im
      ⟨le_rfl, him_hi⟩
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
    simpa [w, mN, hz_eq] using hivt.le
  have havg_final := norm_sub_m_sc_le_of_quadratic_dichotomy_add hN1 hz_pos hA_st_ge1
    (by positivity) hres_z hbranch
  exact ⟨hres_z, by simpa only [mul_assoc] using havg_final, hdiag_z, hoff_z, hbranch⟩

end RectangleStep

end

end ProbabilityTheory
