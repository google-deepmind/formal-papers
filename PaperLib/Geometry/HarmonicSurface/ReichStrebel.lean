module

public import PaperLib.Analysis.Quasiconformal.BeltramiVariational
public import PaperLib.Analysis.StokesOseenExterior.ExteriorHardy.Radial

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Reich–Strebel Energy Identities, Wolf–Hitchin Monotonicity, and Planar Logarithmic Cutoffs

Analytic and variational infrastructure on `ℂ` for conformal energy densities, Hopf differentials,
Reich–Strebel quasiconformal energy differences, Wolf–Hitchin hyperbolic-cosine monotonicity,
second variations of Beltrami rational terms, and planar 2D logarithmic cutoff Dirichlet energies.

## Main declarations

- **Reich–Strebel**: `conformalEnergyDensity`, `hopfDiffCoeff`, `reichStrebelLinearTerm`,
  `reichStrebelQuadTerm`, `reichStrebelDiff`, `reichStrebel_pointwise_eq`,
  `reichStrebel_pointwise_comp_eq`, `reichStrebelDiff_tree_eq`, `reichStrebelDiff_le_of_le`,
  `reichStrebelDiff_lt_of_lt`.
- **Wolf–Hitchin**: `cosh_log_inv_eq`, `strictAntiOn_cosh_log_inv`, `tendsto_cosh_log_inv_one`,
  `conformalEnergyDensity_eq_two_mul_norm_hopf_mul_cosh`,
  `wolf_energyDensity_strictAnti_and_tendsto`.
- **Beltrami second variation**: `hasDerivAt_beltramiNormSqRatio_zero`,
  `hasDerivAt_deriv_beltramiNormSqRatio_zero`, `hasDerivAt_beltramiRatio_zero`,
  `hasDerivAt_deriv_beltramiRatio_zero`, `hasDerivAt_reichStrebelDiff_zero`,
  `hasDerivAt_deriv_reichStrebelDiff_zero`.
- **Planar cutoffs**: `annulusLogCutoff`, `norm_fderiv_comp_norm`,
  `integral_polar_annulusLogCutoff`, `norm_fderiv_annulusLogCutoff`,
  `dirichletEnergy_annulusLogCutoff`, `tendsto_dirichletEnergy_annulusLogCutoff`,
  `smoothAnnulusLogCutoff`, `contDiff_smoothAnnulusLogCutoff`, `smoothTransitionDirichletConst`,
  `dirichletEnergy_smoothAnnulusLogCutoff`, `dirichletEnergy_smoothAnnulusLogCutoff_le`,
  `tendsto_dirichletEnergy_smoothAnnulusLogCutoff`.

## References

* Vladimir Markovic, Nathaniel Sagman, Peter Smillie, *Unstable minimal surfaces in
  $\mathbb{R}^n$ and in products of hyperbolic surfaces*, arXiv:2206.02938 (2022) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate ContDiff Real Topology

/-! ### 1. Pointwise Reich–Strebel energy identity and rank-one specialization -/

section ReichStrebelIdentity

/-- Pointwise conformal energy density `σ * (‖a‖^2 + ‖b‖^2)`. -/
noncomputable def conformalEnergyDensity (σ : ℝ) (a b : ℂ) : ℝ := σ * (‖a‖ ^ 2 + ‖b‖ ^ 2)

lemma conformalEnergyDensity_def (σ : ℝ) (a b : ℂ) :
    conformalEnergyDensity σ a b = σ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := rfl

@[simp, grind =] lemma conformalEnergyDensity_zero_left (a b : ℂ) :
    conformalEnergyDensity 0 a b = 0 := by simp [conformalEnergyDensity_def]

@[simp, grind =] lemma conformalEnergyDensity_zero_right (σ : ℝ) :
    conformalEnergyDensity σ 0 0 = 0 := by simp [conformalEnergyDensity_def]

/-- Nonnegativity of `conformalEnergyDensity σ a b` when `0 ≤ σ`. -/
theorem conformalEnergyDensity_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℂ) :
    0 ≤ conformalEnergyDensity σ a b := mul_nonneg hσ (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Pointwise Hopf differential coefficient `σ * a * conj b`. -/
def hopfDiffCoeff (σ : ℝ) (a b : ℂ) : ℂ := σ * a * conj b

lemma hopfDiffCoeff_def (σ : ℝ) (a b : ℂ) : hopfDiffCoeff σ a b = σ * a * conj b := rfl

@[simp, grind =] lemma hopfDiffCoeff_zero_left (a b : ℂ) : hopfDiffCoeff 0 a b = 0 := by
  simp [hopfDiffCoeff_def]

@[simp, grind =] lemma hopfDiffCoeff_zero_mid (σ : ℝ) (b : ℂ) : hopfDiffCoeff σ 0 b = 0 := by
  simp [hopfDiffCoeff_def]

@[simp, grind =] lemma hopfDiffCoeff_zero_right (σ : ℝ) (a : ℂ) : hopfDiffCoeff σ a 0 = 0 := by
  simp [hopfDiffCoeff_def]

/-- Exact modulus `‖hopfDiffCoeff σ a b‖ = |σ| * ‖a‖ * ‖b‖`. -/
@[simp, grind =] theorem norm_hopfDiffCoeff (σ : ℝ) (a b : ℂ) :
    ‖hopfDiffCoeff σ a b‖ = |σ| * ‖a‖ * ‖b‖ := by
  rw [hopfDiffCoeff_def, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_conj]

/-- Pointwise AM–GM bound `2 * ‖hopfDiffCoeff σ a b‖ ≤ conformalEnergyDensity σ a b` for `0 ≤ σ`. -/
theorem two_mul_norm_hopfDiffCoeff_le {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℂ) :
    2 * ‖hopfDiffCoeff σ a b‖ ≤ conformalEnergyDensity σ a b := by
  rw [norm_hopfDiffCoeff, abs_of_nonneg hσ, conformalEnergyDensity_def]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Linear (Hopf-pairing) term `-4 * Re(φ * μ / (1 - ‖μ‖^2))` in the Reich–Strebel formula. -/
noncomputable def reichStrebelLinearTerm (φ μ : ℂ) : ℝ := -4 * (φ * (μ / (1 - ‖μ‖ ^ 2))).re

lemma reichStrebelLinearTerm_def (φ μ : ℂ) :
    reichStrebelLinearTerm φ μ = -4 * (φ * (μ / (1 - ‖μ‖ ^ 2))).re := rfl

@[simp, grind =] lemma reichStrebelLinearTerm_zero (φ : ℂ) :
    reichStrebelLinearTerm φ 0 = 0 := by simp [reichStrebelLinearTerm_def]

@[simp, grind =] lemma reichStrebelLinearTerm_zero_left (μ : ℂ) :
    reichStrebelLinearTerm 0 μ = 0 := by simp [reichStrebelLinearTerm_def]

/-- Quadratic energy-density term `2 * e * (‖μ‖^2 / (1 - ‖μ‖^2))` in the Reich–Strebel formula. -/
noncomputable def reichStrebelQuadTerm (e : ℝ) (μ : ℂ) : ℝ := 2 * e * (‖μ‖ ^ 2 / (1 - ‖μ‖ ^ 2))

lemma reichStrebelQuadTerm_def (e : ℝ) (μ : ℂ) :
    reichStrebelQuadTerm e μ = 2 * e * (‖μ‖ ^ 2 / (1 - ‖μ‖ ^ 2)) := rfl

@[simp, grind =] lemma reichStrebelQuadTerm_zero (e : ℝ) :
    reichStrebelQuadTerm e 0 = 0 := by simp [reichStrebelQuadTerm_def]

@[simp, grind =] lemma reichStrebelQuadTerm_zero_left (μ : ℂ) :
    reichStrebelQuadTerm 0 μ = 0 := by simp [reichStrebelQuadTerm_def]

/-- Total pointwise Reich–Strebel energy difference integrand. -/
noncomputable def reichStrebelDiff (φ : ℂ) (e : ℝ) (μ : ℂ) : ℝ :=
  reichStrebelLinearTerm φ μ + reichStrebelQuadTerm e μ

lemma reichStrebelDiff_def (φ : ℂ) (e : ℝ) (μ : ℂ) :
    reichStrebelDiff φ e μ = reichStrebelLinearTerm φ μ + reichStrebelQuadTerm e μ := rfl

@[simp, grind =] lemma reichStrebelDiff_zero (φ : ℂ) (e : ℝ) :
    reichStrebelDiff φ e 0 = 0 := by simp [reichStrebelDiff_def]

private lemma norm_sq_eq_re_sq_add_im_sq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma one_sub_norm_sq_pos' {μ : ℂ} (hμ : ‖μ‖ < 1) : 0 < 1 - ‖μ‖ ^ 2 := by
  nlinarith [norm_nonneg μ]

private lemma ofReal_one_sub_norm_sq (μ : ℂ) :
    ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) = 1 - (‖μ‖ : ℂ) ^ 2 := by push_cast; rfl

/-- **Exact pointwise Reich–Strebel algebraic identity.** For `σ : ℝ`, `a b fz μ : ℂ` with
`fz ≠ 0` and `‖μ‖ < 1`, setting `J := ‖fz‖^2 * (1 - ‖μ‖^2)`,
`gw := (conj fz / J) * (a - conj μ * b)`, and `gwbar := (fz / J) * (b - μ * a)`, we have
`conformalEnergyDensity σ gw gwbar * J - conformalEnergyDensity σ a b =
reichStrebelDiff (hopfDiffCoeff σ a b) (conformalEnergyDensity σ a b) μ`. -/
theorem reichStrebel_pointwise_eq (σ : ℝ) (a b : ℂ) {fz μ : ℂ} (hfz : fz ≠ 0) (hμ : ‖μ‖ < 1) :
    let J : ℝ := ‖fz‖ ^ 2 * (1 - ‖μ‖ ^ 2)
    let gw : ℂ := (conj fz / J) * (a - conj μ * b)
    let gwbar : ℂ := (fz / J) * (b - μ * a)
    conformalEnergyDensity σ gw gwbar * J - conformalEnergyDensity σ a b =
      reichStrebelDiff (hopfDiffCoeff σ a b) (conformalEnergyDensity σ a b) μ := by
  dsimp only; set d : ℝ := 1 - ‖μ‖ ^ 2; have hd : 0 < d := one_sub_norm_sq_pos' hμ
  have hfz2 : 0 < ‖fz‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfz)
  set J : ℝ := ‖fz‖ ^ 2 * d; have hJ : 0 < J := mul_pos hfz2 hd
  have hgw : ‖(conj fz / (J : ℂ)) * (a - conj μ * b)‖ ^ 2 =
      (‖fz‖ ^ 2 / J ^ 2) * ‖a - conj μ * b‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_conj, norm_real, Real.norm_of_nonneg hJ.le, mul_pow, div_pow]
  have hgwbar : ‖(fz / (J : ℂ)) * (b - μ * a)‖ ^ 2 = (‖fz‖ ^ 2 / J ^ 2) * ‖b - μ * a‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg hJ.le, mul_pow, div_pow]
  have hsum : ‖a - conj μ * b‖ ^ 2 + ‖b - μ * a‖ ^ 2 =
      (1 + ‖μ‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) - 4 * (a * conj b * μ).re := by
    rw [norm_sq_eq_re_sq_add_im_sq', norm_sq_eq_re_sq_add_im_sq', norm_sq_eq_re_sq_add_im_sq' a,
      norm_sq_eq_re_sq_add_im_sq' b, norm_sq_eq_re_sq_add_im_sq' μ]
    simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]; ring
  have hre : (hopfDiffCoeff σ a b * (μ / (1 - (‖μ‖ : ℂ) ^ 2))).re =
      σ * (a * conj b * μ).re / d := by
    rw [hopfDiffCoeff_def, ← ofReal_one_sub_norm_sq, show ((σ : ℂ) * a * conj b) * (μ / (d : ℂ)) =
      (((σ / d : ℝ) : ℂ)) * (a * conj b * μ) by rw [ofReal_div]; ring, re_ofReal_mul]; ring
  rw [conformalEnergyDensity_def, conformalEnergyDensity_def, reichStrebelDiff_def,
    reichStrebelLinearTerm_def, reichStrebelQuadTerm_def, hgw, hgwbar, ← mul_add, hsum, hre]
  change σ * (‖fz‖ ^ 2 / J ^ 2 * ((1 + ‖μ‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) -
      4 * (a * conj b * μ).re)) * J - σ * (‖a‖ ^ 2 + ‖b‖ ^ 2) =
    -4 * (σ * (a * conj b * μ).re / d) + 2 * (σ * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * (‖μ‖ ^ 2 / d)
  rw [show J = ‖fz‖ ^ 2 * d from rfl]; field_simp [hfz2.ne', hd.ne']
  rw [show d = 1 - ‖μ‖ ^ 2 from rfl]; ring

/-- Bridge to `BeltramiVariational` and `TauCeti.Analysis.Complex.Wirtinger`: at `μ = 0` and
`σ = 1`, `conformalEnergyDensity` agrees with both `lsqcDirichletDensity (fun _ ↦ 0) u z` and
`‖TauCeti.wirtingerDeriv u z 1‖^2 + ‖TauCeti.conjWirtingerDeriv u z 1‖^2`. -/
theorem conformalEnergyDensity_planarWirtingerDeriv_eq_lsqcDirichletDensity (u : ℂ → ℂ) (z : ℂ) :
    conformalEnergyDensity 1 (planarWirtingerDeriv u z) (planarWirtingerDerivBar u z) =
      lsqcDirichletDensity (fun _ ↦ 0) u z ∧
      conformalEnergyDensity 1 (planarWirtingerDeriv u z) (planarWirtingerDerivBar u z) =
        ‖TauCeti.wirtingerDeriv u z 1‖ ^ 2 + ‖TauCeti.conjWirtingerDeriv u z 1‖ ^ 2 := by
  have hw1 : TauCeti.wirtingerDeriv u z 1 = planarWirtingerDeriv u z := by
    rw [TauCeti.wirtingerDeriv_apply, planarWirtingerDeriv_eq_fderiv]; simp [smul_eq_mul]
  have hw2 : TauCeti.conjWirtingerDeriv u z 1 = planarWirtingerDerivBar u z := by
    rw [TauCeti.conjWirtingerDeriv_apply, planarWirtingerDerivBar_eq_fderiv]; simp [smul_eq_mul]
  refine ⟨?_, by rw [conformalEnergyDensity_def, one_mul, hw1, hw2]⟩
  rw [conformalEnergyDensity_def, one_mul, lsqcDirichletDensity_apply,
    beltramiDilatationQuadForm_eq, beltramiDilatationQuadForm_eq, norm_sq_eq_re_sq_add_im_sq',
    norm_sq_eq_re_sq_add_im_sq', planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  simp only [fderivJacobianMatrix2_apply_00, fderivJacobianMatrix2_apply_01,
    fderivJacobianMatrix2_apply_10, fderivJacobianMatrix2_apply_11, zero_re, zero_im, norm_zero,
    sub_re, sub_im, add_re, add_im, mul_re, mul_im, I_re, I_im, inv_re, inv_im, re_ofNat, im_ofNat,
    normSq_ofNat]; ring

/-- Map-level pointwise Reich–Strebel identity for `g ∘ f =ᶠ[𝓝 z] u` when `f` solves the
pointwise Beltrami equation `∂_{\bar z} f(z) = μ ∂_z f(z)` with `∂_z f(z) ≠ 0` and `‖μ‖ < 1`. -/
theorem reichStrebel_pointwise_comp_eq (σ : ℝ) {u f g : ℂ → ℂ} {z μ : ℂ}
    (hcomp : g ∘ f =ᶠ[𝓝 z] u) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (hbel : planarWirtingerDerivBar f z = μ * planarWirtingerDeriv f z)
    (hfz : planarWirtingerDeriv f z ≠ 0) (hμ : ‖μ‖ < 1) :
    conformalEnergyDensity σ (planarWirtingerDeriv g (f z)) (planarWirtingerDerivBar g (f z)) *
        complexJacobian f z -
      conformalEnergyDensity σ (planarWirtingerDeriv u z) (planarWirtingerDerivBar u z) =
    reichStrebelDiff
      (hopfDiffCoeff σ (planarWirtingerDeriv u z) (planarWirtingerDerivBar u z))
      (conformalEnergyDensity σ (planarWirtingerDeriv u z) (planarWirtingerDerivBar u z)) μ := by
  set fz := planarWirtingerDeriv f z; set a := planarWirtingerDeriv u z
  set b := planarWirtingerDerivBar u z
  set gw := planarWirtingerDeriv g (f z); set gwbar := planarWirtingerDerivBar g (f z)
  have hJ : complexJacobian f z = ‖fz‖ ^ 2 * (1 - ‖μ‖ ^ 2) := by
    rw [complexJacobian_apply, hbel, norm_mul, mul_pow]; ring
  have h1 : gw * fz + gwbar * (conj μ * conj fz) = a := by
    have hc := planarWirtingerDeriv_comp hg hf
    rw [hcomp.planarWirtingerDeriv, hbel, map_mul] at hc; exact hc.symm
  have h2 : gw * (μ * fz) + gwbar * conj fz = b := by
    have hc := planarWirtingerDerivBar_comp hg hf
    rw [hcomp.planarWirtingerDerivBar, hbel] at hc; exact hc.symm
  set Jc : ℂ := ((‖fz‖ ^ 2 * (1 - ‖μ‖ ^ 2) : ℝ) : ℂ)
  have hJc : Jc ≠ 0 := by
    dsimp only [Jc]
    exact_mod_cast (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hfz)) (one_sub_norm_sq_pos' hμ)).ne'
  have hJfac : Jc = fz * conj fz * (1 - μ * conj μ) := by
    simp only [Jc, ofReal_mul, ofReal_sub, ofReal_one, ← normSq_eq_norm_sq, ← mul_conj]
  have hgw : gw = (conj fz / Jc) * (a - conj μ * b) := by
    rw [(eq_div_iff hJc).mpr (by rw [hJfac, ← h1, ← h2]; ring :
      gw * Jc = conj fz * (a - conj μ * b))]; ring
  have hgwbar : gwbar = (fz / Jc) * (b - μ * a) := by
    rw [(eq_div_iff hJc).mpr (by rw [hJfac, ← h1, ← h2]; ring :
      gwbar * Jc = fz * (b - μ * a))]; ring
  rw [hJ, hgw, hgwbar]; exact reichStrebel_pointwise_eq σ a b hfz hμ

/-- Rank-one / `ℝ`-tree specialization of `reichStrebelDiff` when `e = 2 * ‖ψ‖`. -/
theorem reichStrebelDiff_tree_eq (ψ μ : ℂ) {e : ℝ} (he : e = 2 * ‖ψ‖) :
    reichStrebelDiff ψ e μ =
      -4 * (ψ * (μ / (1 - ‖μ‖ ^ 2))).re + 4 * ‖ψ‖ * (‖μ‖ ^ 2 / (1 - ‖μ‖ ^ 2)) := by
  rw [reichStrebelDiff_def, reichStrebelLinearTerm_def, reichStrebelQuadTerm_def, he]; ring

/-- Monotonicity of `reichStrebelDiff` in the energy density `e` whenever `‖μ‖ < 1`. -/
theorem reichStrebelDiff_le_of_le {φ μ : ℂ} {e₁ e₂ : ℝ} (hμ : ‖μ‖ < 1) (he : e₁ ≤ e₂) :
    reichStrebelDiff φ e₁ μ ≤ reichStrebelDiff φ e₂ μ := by
  simp only [reichStrebelDiff_def, reichStrebelQuadTerm_def]
  have hq : 0 ≤ ‖μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) := div_nonneg (sq_nonneg _) (one_sub_norm_sq_pos' hμ).le
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he zero_le_two) hq]

/-- Strict monotonicity of `reichStrebelDiff` in the energy density `e` for `‖μ‖ < 1`, `μ ≠ 0`. -/
theorem reichStrebelDiff_lt_of_lt {φ μ : ℂ} {e₁ e₂ : ℝ} (hμ : ‖μ‖ < 1) (hμ0 : μ ≠ 0)
    (he : e₁ < e₂) : reichStrebelDiff φ e₁ μ < reichStrebelDiff φ e₂ μ := by
  simp only [reichStrebelDiff_def, reichStrebelQuadTerm_def]
  have hq : 0 < ‖μ‖ ^ 2 / (1 - ‖μ‖ ^ 2) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hμ0)) (one_sub_norm_sq_pos' hμ)
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he zero_lt_two) hq]

end ReichStrebelIdentity

/-! ### 2. Wolf–Hitchin hyperbolic-cosine identity and monotonicity -/

section WolfHitchinMonotonicity

/-- Hyperbolic-cosine logarithm identity: for `0 < u`, `cosh(log u⁻¹) = (u + u⁻¹) / 2`. -/
theorem cosh_log_inv_eq {u : ℝ} (hu : 0 < u) : Real.cosh (Real.log u⁻¹) = (u + u⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_log (inv_pos.mpr hu), Real.log_inv, neg_neg, Real.exp_log hu]; ring

private lemma cosh_log_inv_one : Real.cosh (Real.log (1 : ℝ)⁻¹) = 1 := by simp

/-- Strict antitonicity of `u ↦ cosh(log u⁻¹)` on `(0, 1]`. -/
theorem strictAntiOn_cosh_log_inv :
    StrictAntiOn (fun u : ℝ ↦ Real.cosh (Real.log u⁻¹)) (Ioc 0 1) := by
  intro u hu v hv huv; dsimp only; rw [cosh_log_inv_eq hu.1, cosh_log_inv_eq hv.1]
  have huv_lt : u * v < 1 := by nlinarith [hu.1, hv.1, hv.2]
  have hdiff : (u + u⁻¹) / 2 - (v + v⁻¹) / 2 = (v - u) * (1 - u * v) / (2 * u * v) := by
    field_simp [hu.1.ne', hv.1.ne']; ring
  linarith [div_pos (mul_pos (sub_pos.mpr huv) (sub_pos.mpr huv_lt))
    (mul_pos (mul_pos two_pos hu.1) hv.1)]

/-- Continuity at `u = 1`: `cosh(log u⁻¹) → 1` as `u → 1`. -/
theorem tendsto_cosh_log_inv_one :
    Tendsto (fun u : ℝ ↦ Real.cosh (Real.log u⁻¹)) (𝓝 1) (𝓝 1) := by
  have h : ContinuousAt (fun u : ℝ ↦ Real.cosh (Real.log u⁻¹)) 1 :=
    Real.continuous_cosh.continuousAt.comp
      ((Real.continuousAt_log (by norm_num : (1 : ℝ)⁻¹ ≠ 0)).comp (continuousAt_inv₀ one_ne_zero))
  simpa only [cosh_log_inv_one] using h.tendsto

/-- **Wolf–Hitchin energy-density identity.** For `σ > 0`, `a ≠ 0`, `b ≠ 0`, and `μ = b / a`,
`conformalEnergyDensity σ a b = 2 * ‖hopfDiffCoeff σ a b‖ * cosh(log ‖μ‖⁻¹)`. -/
theorem conformalEnergyDensity_eq_two_mul_norm_hopf_mul_cosh {σ : ℝ} (hσ : 0 < σ)
    {a b μ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hμ : μ = b / a) :
    conformalEnergyDensity σ a b = 2 * ‖hopfDiffCoeff σ a b‖ * Real.cosh (Real.log ‖μ‖⁻¹) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha; have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hμ_norm : ‖μ‖ = ‖b‖ / ‖a‖ := by rw [hμ, norm_div]
  rw [conformalEnergyDensity_def, norm_hopfDiffCoeff, abs_of_pos hσ,
    cosh_log_inv_eq (hμ_norm ▸ div_pos hb0 ha0), hμ_norm]
  field_simp [ha0.ne', hb0.ne']; ring

/-- **Wolf–Hitchin monotonicity and asymptotic convergence along Wolf rays.** If
`e t = 2 * t * ‖φ‖ * cosh(log ‖μ t‖⁻¹)` for `t > 0` with `φ ≠ 0`, then `e t / t > e s / s > 2 ‖φ‖`
whenever `0 < ‖μ t‖ < ‖μ s‖ < 1`, and `e t / t → 2 ‖φ‖` if `‖μ t‖ → 1` as `t → ∞`. -/
theorem wolf_energyDensity_strictAnti_and_tendsto {φ : ℂ} (hφ : φ ≠ 0) {μ : ℝ → ℂ} {e : ℝ → ℝ}
    (he : ∀ t > 0, e t = 2 * t * ‖φ‖ * Real.cosh (Real.log ‖μ t‖⁻¹)) :
    (∀ {t s : ℝ}, 0 < t → 0 < s → 0 < ‖μ t‖ → ‖μ t‖ < ‖μ s‖ → ‖μ s‖ < 1 →
      2 * ‖φ‖ < e s / s ∧ e s / s < e t / t) ∧
    (Tendsto (fun t ↦ ‖μ t‖) atTop (𝓝 1) → Tendsto (fun t ↦ e t / t) atTop (𝓝 (2 * ‖φ‖))) := by
  have h2φ : 0 < 2 * ‖φ‖ := mul_pos two_pos (norm_pos_iff.mpr hφ)
  have hdiv : ∀ {t : ℝ}, 0 < t → e t / t = 2 * ‖φ‖ * Real.cosh (Real.log ‖μ t‖⁻¹) := fun {t} ht ↦ by
    rw [he t ht]; field_simp [ht.ne']
  refine ⟨fun {t s} ht hs hμt hts hμs ↦ ?_, fun hlim ↦ ?_⟩
  · rw [hdiv ht, hdiv hs]
    have h1 : 1 < Real.cosh (Real.log ‖μ s‖⁻¹) := cosh_log_inv_one ▸
      strictAntiOn_cosh_log_inv ⟨hμt.trans hts, hμs.le⟩ ⟨zero_lt_one, le_rfl⟩ hμs
    have h2 : Real.cosh (Real.log ‖μ s‖⁻¹) < Real.cosh (Real.log ‖μ t‖⁻¹) :=
      strictAntiOn_cosh_log_inv ⟨hμt, (hts.trans hμs).le⟩ ⟨hμt.trans hts, hμs.le⟩ hts
    exact ⟨by simpa using mul_lt_mul_of_pos_left h1 h2φ, mul_lt_mul_of_pos_left h2 h2φ⟩
  · have htend : Tendsto (fun t ↦ 2 * ‖φ‖ * Real.cosh (Real.log ‖μ t‖⁻¹)) atTop (𝓝 (2 * ‖φ‖)) := by
      simpa using (tendsto_cosh_log_inv_one.comp hlim).const_mul (2 * ‖φ‖)
    exact htend.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using
      (hdiv ht).symm)

end WolfHitchinMonotonicity

/-! ### 3. Second variation of Beltrami rational terms along `C^2` paths -/

section BeltramiSecondVariation

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (hf : HasDerivAt f f' r) :
    HasDerivAt (fun s ↦ (f s).re) f'.re r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hf

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (hf : HasDerivAt f f' r) :
    HasDerivAt (fun s ↦ (f s).im) f'.im r := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hf

private lemma hasDerivAt_norm_sq_comp {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (hf : HasDerivAt f f' r) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ((f r).re * f'.re + (f r).im * f'.im)) r :=
  (((hasDerivAt_re_comp hf).pow 2).fun_add ((hasDerivAt_im_comp hf).pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ norm_sq_eq_re_sq_add_im_sq' (f s)) |>.congr_deriv (by ring)

private lemma hasDerivAt_mul_of_zero {u v : ℝ → ℝ} {u' : ℝ}
    (hu0 : u 0 = 0) (hu' : HasDerivAt u u' 0) (hv : ContinuousAt v 0) :
    HasDerivAt (fun r ↦ u r * v r) (u' * v 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hu'
  have hv' : Tendsto (fun t : ℝ ↦ v (0 + t)) (𝓝[≠] 0) (𝓝 (v 0)) := by
    simpa only [zero_add] using hv.tendsto.mono_left nhdsWithin_le_nhds
  refine (hsl.mul hv').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [hu0, zero_mul, sub_zero, smul_eq_mul, mul_assoc]

private lemma hasDerivAt_normSqDeriv_zero {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) (hcont : ContinuousAt (deriv μ) 0) :
    HasDerivAt (fun r ↦ 2 * ((μ r).re * (deriv μ r).re + (μ r).im * (deriv μ r).im))
      (2 * ‖μ'‖ ^ 2) 0 := by
  have hdre : HasDerivAt (fun r ↦ (μ r).re * (deriv μ r).re) (μ'.re ^ 2) 0 := by
    simpa [hμ'.deriv, sq] using hasDerivAt_mul_of_zero (by simp [hμ0])
      (hasDerivAt_re_comp hμ') (Complex.continuous_re.continuousAt.comp hcont)
  have hdim : HasDerivAt (fun r ↦ (μ r).im * (deriv μ r).im) (μ'.im ^ 2) 0 := by
    simpa [hμ'.deriv, sq] using hasDerivAt_mul_of_zero (by simp [hμ0])
      (hasDerivAt_im_comp hμ') (Complex.continuous_im.continuousAt.comp hcont)
  have h := (hdre.fun_add hdim).const_mul (2 : ℝ)
  rwa [← norm_sq_eq_re_sq_add_im_sq' μ'] at h

private lemma eventually_one_sub_norm_sq_ne_zero {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) : ∀ᶠ r in 𝓝 (0 : ℝ), 1 - ‖μ r‖ ^ 2 ≠ 0 :=
  (continuousAt_const.sub ((hμ'.continuousAt.norm).pow 2)).eventually_ne (by simp [hμ0])

private lemma hasDerivAt_one_sub_norm_sq_zero {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) :
    HasDerivAt (fun r ↦ 1 - ‖μ r‖ ^ 2) 0 0 := by
  simpa [hμ0] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_norm_sq_comp hμ')

/-- First derivative at `0` of `r ↦ ‖μ r‖^2 / (1 - ‖μ r‖^2)` when `μ 0 = 0`. -/
theorem hasDerivAt_beltramiNormSqRatio_zero {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) :
    HasDerivAt (fun r ↦ ‖μ r‖ ^ 2 / (1 - ‖μ r‖ ^ 2)) 0 0 := by
  have hN : HasDerivAt (fun r ↦ ‖μ r‖ ^ 2) 0 0 := by simpa [hμ0] using hasDerivAt_norm_sq_comp hμ'
  simpa [hμ0] using hN.fun_div (hasDerivAt_one_sub_norm_sq_zero hμ0 hμ') (by simp [hμ0])

/-- Second derivative at `0` of `r ↦ ‖μ r‖^2 / (1 - ‖μ r‖^2)` when `μ 0 = 0`, `deriv μ` is
continuous at `0`, and `μ` is differentiable near `0`. -/
theorem hasDerivAt_deriv_beltramiNormSqRatio_zero {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) (hcont : ContinuousAt (deriv μ) 0)
    (hdiff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ μ r) :
    HasDerivAt (deriv (fun r ↦ ‖μ r‖ ^ 2 / (1 - ‖μ r‖ ^ 2))) (2 * ‖μ'‖ ^ 2) 0 := by
  set N : ℝ → ℝ := fun r ↦ ‖μ r‖ ^ 2
  set N' : ℝ → ℝ := fun r ↦ 2 * ((μ r).re * (deriv μ r).re + (μ r).im * (deriv μ r).im)
  have hderiv_ev : deriv (fun r ↦ N r / (1 - N r)) =ᶠ[𝓝 0] fun r ↦ N' r / (1 - N r) ^ 2 := by
    filter_upwards [hdiff, eventually_one_sub_norm_sq_ne_zero hμ0 hμ'] with r hr hnr
    have hNr : HasDerivAt N (N' r) r := hasDerivAt_norm_sq_comp hr.hasDerivAt
    have hDr : HasDerivAt (fun s ↦ 1 - N s) (-N' r) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub hNr
    rw [(hNr.fun_div hDr hnr).deriv]; ring
  have hden : HasDerivAt (fun r ↦ (1 - N r) ^ 2) 0 0 := by
    simpa [N, hμ0] using (hasDerivAt_one_sub_norm_sq_zero hμ0 hμ').fun_pow 2
  exact (show HasDerivAt (fun r ↦ N' r / (1 - N r) ^ 2) (2 * ‖μ'‖ ^ 2) 0 by
    simpa [N, N', hμ0] using (hasDerivAt_normSqDeriv_zero hμ0 hμ' hcont).fun_div hden
      (by simp [N, hμ0])).congr_of_eventuallyEq hderiv_ev

private lemma hasDerivAt_one_sub_norm_sq_complex {μ : ℝ → ℂ} {μ' : ℂ} {r : ℝ}
    (hμ : HasDerivAt μ μ' r) :
    HasDerivAt (fun s ↦ 1 - (‖μ s‖ : ℂ) ^ 2)
      ((-2 * ((μ r).re * μ'.re + (μ r).im * μ'.im) : ℝ) : ℂ) r := by
  simpa [ofReal_one_sub_norm_sq, neg_mul] using
    ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_norm_sq_comp hμ)).ofReal_comp

/-- First derivative at `0` of `r ↦ μ r / (1 - ‖μ r‖^2)` when `μ 0 = 0`. -/
theorem hasDerivAt_beltramiRatio_zero {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) :
    HasDerivAt (fun r ↦ μ r / (1 - (‖μ r‖ : ℂ) ^ 2)) μ' 0 := by
  simpa [hμ0] using hμ'.fun_div (hasDerivAt_one_sub_norm_sq_complex hμ') (by simp [hμ0])

/-- Second derivative at `0` of `r ↦ μ r / (1 - ‖μ r‖^2)` along a `C^2` path with `μ 0 = 0`. -/
theorem hasDerivAt_deriv_beltramiRatio_zero {μ : ℝ → ℂ} {μ' μ'' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) (hμ'' : HasDerivAt (deriv μ) μ'' 0)
    (hdiff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ μ r) :
    HasDerivAt (deriv (fun r ↦ μ r / (1 - (‖μ r‖ : ℂ) ^ 2))) μ'' 0 := by
  set N' : ℝ → ℝ := fun r ↦ 2 * ((μ r).re * (deriv μ r).re + (μ r).im * (deriv μ r).im)
  set D : ℝ → ℂ := fun r ↦ 1 - (‖μ r‖ : ℂ) ^ 2
  have hderiv_ev : deriv (fun r ↦ μ r / D r) =ᶠ[𝓝 0]
      fun r ↦ (deriv μ r * D r + μ r * (N' r : ℂ)) / D r ^ 2 := by
    filter_upwards [hdiff, eventually_one_sub_norm_sq_ne_zero hμ0 hμ'] with r hr hnr
    have hDc : D r ≠ 0 := by
      rw [show D r = ((1 - ‖μ r‖ ^ 2 : ℝ) : ℂ) from (ofReal_one_sub_norm_sq (μ r)).symm]
      exact_mod_cast hnr
    have hDr : HasDerivAt D ((-N' r : ℝ) : ℂ) r := by
      simpa [D, N', neg_mul] using hasDerivAt_one_sub_norm_sq_complex hr.hasDerivAt
    rw [(hr.hasDerivAt.fun_div hDr hDc).deriv, ofReal_neg]; ring
  have hD0 : HasDerivAt D 0 0 := by simpa [D, hμ0] using hasDerivAt_one_sub_norm_sq_complex hμ'
  have hD0_val : D 0 = 1 := by simp [D, hμ0]
  have hnum : HasDerivAt (fun r ↦ deriv μ r * D r + μ r * (N' r : ℂ)) μ'' 0 := by
    simpa using (show HasDerivAt (fun r ↦ deriv μ r * D r) μ'' 0 by
      simpa [hD0_val] using hμ''.fun_mul hD0).fun_add
      (show HasDerivAt (fun r ↦ μ r * (N' r : ℂ)) 0 0 by
        simpa [N', hμ0] using hμ'.fun_mul
          (hasDerivAt_normSqDeriv_zero hμ0 hμ' hμ''.continuousAt).ofReal_comp)
  have hden : HasDerivAt (fun r ↦ D r ^ 2) 0 0 := by simpa [hD0_val] using hD0.fun_pow 2
  exact (show HasDerivAt (fun r ↦ (deriv μ r * D r + μ r * (N' r : ℂ)) / D r ^ 2) μ'' 0 by
    simpa [hD0_val, hμ0, N'] using hnum.fun_div hden (by simp [hD0_val])).congr_of_eventuallyEq
    hderiv_ev

/-- First variation of `r ↦ reichStrebelDiff φ e (μ r)` at `0` when `μ 0 = 0`. -/
theorem hasDerivAt_reichStrebelDiff_zero (φ : ℂ) (e : ℝ) {μ : ℝ → ℂ} {μ' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) :
    HasDerivAt (fun r ↦ reichStrebelDiff φ e (μ r)) (-4 * (φ * μ').re) 0 := by
  simpa [reichStrebelDiff_def, reichStrebelLinearTerm_def, reichStrebelQuadTerm_def] using
    ((hasDerivAt_re_comp ((hasDerivAt_beltramiRatio_zero hμ0 hμ').const_mul φ)).const_mul
      (-4)).fun_add ((hasDerivAt_beltramiNormSqRatio_zero hμ0 hμ').const_mul (2 * e))

/-- **Second variation of the Reich–Strebel energy difference integrand.** Along a path with
`μ 0 = 0`, `μ'(0) = μ'`, `μ''(0) = μ''`, and `μ` differentiable near `0`,
`(d^2/dr^2)|_{r=0} reichStrebelDiff φ e (μ r) = -4 * Re(φ * μ'') + 4 * e * ‖μ'‖^2`. -/
theorem hasDerivAt_deriv_reichStrebelDiff_zero (φ : ℂ) (e : ℝ) {μ : ℝ → ℂ} {μ' μ'' : ℂ}
    (hμ0 : μ 0 = 0) (hμ' : HasDerivAt μ μ' 0) (hμ'' : HasDerivAt (deriv μ) μ'' 0)
    (hdiff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ μ r) :
    HasDerivAt (deriv (fun r ↦ reichStrebelDiff φ e (μ r)))
      (-4 * (φ * μ'').re + 4 * e * ‖μ'‖ ^ 2) 0 := by
  set g : ℝ → ℂ := fun r ↦ μ r / (1 - (‖μ r‖ : ℂ) ^ 2)
  set q : ℝ → ℝ := fun r ↦ ‖μ r‖ ^ 2 / (1 - ‖μ r‖ ^ 2)
  have hderiv_ev : deriv (fun r ↦ reichStrebelDiff φ e (μ r)) =ᶠ[𝓝 0]
      fun r ↦ -4 * (φ * deriv g r).re + 2 * e * deriv q r := by
    filter_upwards [hdiff, eventually_one_sub_norm_sq_ne_zero hμ0 hμ'] with r hr hnr
    have hNr := hasDerivAt_norm_sq_comp hr.hasDerivAt
    have hqr : DifferentiableAt ℝ q r :=
      (hNr.fun_div ((hasDerivAt_const r (1 : ℝ)).fun_sub hNr) hnr).differentiableAt
    have hgr : DifferentiableAt ℝ g r :=
      (hr.hasDerivAt.fun_div (hasDerivAt_one_sub_norm_sq_complex hr.hasDerivAt)
        (by rw [← ofReal_one_sub_norm_sq]; exact_mod_cast hnr)).differentiableAt
    have htot : HasDerivAt (fun s ↦ reichStrebelDiff φ e (μ s))
        (-4 * (φ * deriv g r).re + 2 * e * deriv q r) r := by
      simpa [reichStrebelDiff_def, reichStrebelLinearTerm_def, reichStrebelQuadTerm_def, g, q] using
        ((hasDerivAt_re_comp (hgr.hasDerivAt.const_mul φ)).const_mul (-4)).fun_add
          (hqr.hasDerivAt.const_mul (2 * e))
    exact htot.deriv
  have hg'' := hasDerivAt_deriv_beltramiRatio_zero hμ0 hμ' hμ'' hdiff
  have hq'' := hasDerivAt_deriv_beltramiNormSqRatio_zero hμ0 hμ' hμ''.continuousAt hdiff
  have h2 : HasDerivAt (fun r ↦ 2 * e * deriv q r) (4 * e * ‖μ'‖ ^ 2) 0 := by
    convert hq''.const_mul (2 * e) using 1; ring
  exact (((hasDerivAt_re_comp (hg''.const_mul φ)).const_mul (-4)).fun_add
    h2).congr_of_eventuallyEq hderiv_ev

end BeltramiSecondVariation

/-! ### 4. Planar 2D logarithmic cutoff Dirichlet energy -/

section PlanarLogCutoffEnergy

/-- Piecewise-harmonic radial logarithmic cutoff on `ℂ` transitioning from `0` on `‖z‖ ≤ δ^2`
to `1` on `‖z‖ ≥ δ` via `TauCeti.PDE.planarLogCutoff (δ^2) δ ‖z‖`. -/
noncomputable def annulusLogCutoff (δ : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ ≤ δ ^ 2 then 0
  else if ‖z‖ ≤ δ then TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖z‖ else 1

lemma annulusLogCutoff_def (δ : ℝ) (z : ℂ) :
    annulusLogCutoff δ z = if ‖z‖ ≤ δ ^ 2 then 0
      else if ‖z‖ ≤ δ then TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖z‖ else 1 := rfl

@[simp, grind =] lemma annulusLogCutoff_of_norm_le_sq {δ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ δ ^ 2) :
    annulusLogCutoff δ z = 0 := by simp [annulusLogCutoff_def, hz]

@[simp, grind =] lemma annulusLogCutoff_zero (δ : ℝ) : annulusLogCutoff δ 0 = 0 :=
  annulusLogCutoff_of_norm_le_sq (by simp [sq_nonneg])

lemma annulusLogCutoff_of_sq_lt_of_le {δ : ℝ} {z : ℂ} (h1 : δ ^ 2 < ‖z‖) (h2 : ‖z‖ ≤ δ) :
    annulusLogCutoff δ z = TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖z‖ := by
  simp [annulusLogCutoff_def, not_le.mpr h1, h2]

@[simp, grind =] lemma annulusLogCutoff_of_norm_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : δ ≤ ‖z‖) : annulusLogCutoff δ z = 1 := by
  have hsq : δ ^ 2 < δ := by nlinarith
  have h1 : δ ^ 2 < ‖z‖ := hsq.trans_le hz
  rcases hz.eq_or_lt with hEq | hlt
  · rw [annulusLogCutoff_of_sq_lt_of_le h1 hEq.symm.le, ← hEq]
    exact TauCeti.PDE.planarLogCutoff_right (sq_pos_of_pos hδ0) hδ0 hsq.ne
  · simp [annulusLogCutoff_def, not_le.mpr h1, not_le.mpr hlt]

private lemma log_div_sq_eq_log_inv {δ : ℝ} (hδ0 : 0 < δ) :
    Real.log (δ / δ ^ 2) = Real.log δ⁻¹ := by
  rw [show δ / δ ^ 2 = δ⁻¹ by field_simp [hδ0.ne']]

private lemma log_inv_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < Real.log δ⁻¹ :=
  Real.log_pos (one_lt_inv₀ hδ0 |>.mpr hδ1)

/-- Nonnegativity of `annulusLogCutoff δ z` for `0 < δ < 1`. -/
theorem annulusLogCutoff_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (z : ℂ) :
    0 ≤ annulusLogCutoff δ z := by
  rw [annulusLogCutoff_def]; split_ifs with h1 h2
  · exact le_rfl
  · rw [TauCeti.PDE.planarLogCutoff_def, log_div_sq_eq_log_inv hδ0]
    exact div_nonneg (Real.log_nonneg ((one_le_div (sq_pos_of_pos hδ0)).mpr (not_le.mp h1).le))
      (log_inv_pos hδ0 hδ1).le
  · exact zero_le_one

/-- Upper bound `annulusLogCutoff δ z ≤ 1` for `0 < δ < 1`. -/
theorem annulusLogCutoff_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (z : ℂ) :
    annulusLogCutoff δ z ≤ 1 := by
  rw [annulusLogCutoff_def]; split_ifs with h1 h2
  · exact zero_le_one
  · rw [TauCeti.PDE.planarLogCutoff_def]
    exact (div_le_one (log_div_sq_eq_log_inv hδ0 ▸ log_inv_pos hδ0 hδ1)).mpr
      (Real.log_le_log (div_pos ((sq_pos_of_pos hδ0).trans (not_le.mp h1)) (sq_pos_of_pos hδ0))
        (div_le_div_of_nonneg_right h2 (sq_nonneg δ)))
  · exact le_rfl

/-- **Radial Fréchet gradient norm on `ℂ \ {0}`.** For any `g : ℝ → ℝ` with derivative `g'` at
`‖z‖` (`z ≠ 0`), `‖fderiv ℝ (fun x : ℂ ↦ g ‖x‖) z‖ = |g'|`. -/
theorem norm_fderiv_comp_norm {g : ℝ → ℝ} {g' : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hg : HasDerivAt g g' ‖z‖) : ‖fderiv ℝ (fun x : ℂ ↦ g ‖x‖) z‖ = |g'| := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : HasFDerivAt (fun x : ℂ ↦ ‖x‖) ((‖z‖⁻¹ : ℝ) • innerSL ℝ z) z := by
    refine (((Real.hasDerivAt_sqrt (sq_pos_of_pos hz0).ne').comp_hasFDerivAt z
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (Real.sqrt_sq (norm_nonneg x)).symm)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg z), nsmul_eq_mul,
      Nat.cast_ofNat]; field_simp [hz0.ne']
  have hL : ‖(‖z‖⁻¹ : ℝ) • innerSL ℝ z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), innerSL_apply_norm,
      inv_mul_cancel₀ hz0.ne']
  rw [show (fun x : ℂ ↦ g ‖x‖) = g ∘ norm from rfl, (hg.comp_hasFDerivAt z hnorm).fderiv,
    norm_smul, Real.norm_eq_abs, hL, mul_one]

private lemma hasDerivAt_planarLogCutoff_annulus {δ r : ℝ} (hδ0 : 0 < δ) (hr : 0 < r) :
    HasDerivAt (TauCeti.PDE.planarLogCutoff (δ ^ 2) δ) (1 / (r * Real.log δ⁻¹)) r := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / δ ^ 2)) r⁻¹ r := by
    convert ((hasDerivAt_id' r).div_const (δ ^ 2)).log
      (div_pos hr (sq_pos_of_pos hδ0)).ne' using 1; field_simp [hδ0.ne', hr.ne']
  exact ((hlog.div_const (Real.log (δ / δ ^ 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ TauCeti.PDE.planarLogCutoff_def (δ ^ 2) δ s)).congr_deriv
    (by rw [log_div_sq_eq_log_inv hδ0]; ring)

/-- **Exact 1D polar integral of the logarithmic cutoff.** For `0 < δ < 1`,
`(1 / 2) * ∫ r in (δ^2)..δ, (2 * π) / (r * (log δ⁻¹)^2) = π / log δ⁻¹`. -/
theorem integral_polar_annulusLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2 : ℝ) * ∫ r in (δ ^ 2)..δ, (2 * Real.pi) / (r * (Real.log δ⁻¹) ^ 2) =
      Real.pi / Real.log δ⁻¹ := by
  have hsq : δ ^ 2 < δ := by nlinarith
  have hlog : 0 < Real.log δ⁻¹ := log_inv_pos hδ0 hδ1
  have hrad := TauCeti.PDE.integral_deriv_sq_planarLogCutoff (sq_pos_of_pos hδ0) hsq
  rw [log_div_sq_eq_log_inv hδ0] at hrad
  have hcongr : ∫ r in (δ ^ 2)..δ, (2 * Real.pi) / (r * (Real.log δ⁻¹) ^ 2) =
      (2 * Real.pi) * ∫ r in (δ ^ 2)..δ,
        deriv (TauCeti.PDE.planarLogCutoff (δ ^ 2) δ) r ^ 2 * r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hsq.le] at hr; have hr0 : 0 < r := (sq_pos_of_pos hδ0).trans_le hr.1
    rw [(hasDerivAt_planarLogCutoff_annulus hδ0 hr0).deriv]; field_simp [hr0.ne', hlog.ne']
  rw [hcongr, hrad]; ring

/-- **Exact 2D radial gradient norm of `annulusLogCutoff δ`** on `{z : ℂ | δ^2 < ‖z‖ ∧ ‖z‖ < δ}`. -/
theorem norm_fderiv_annulusLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ}
    (hz : δ ^ 2 < ‖z‖ ∧ ‖z‖ < δ) :
    ‖fderiv ℝ (annulusLogCutoff δ) z‖ = (‖z‖ * Real.log δ⁻¹)⁻¹ := by
  have hopen : IsOpen {x : ℂ | δ ^ 2 < ‖x‖ ∧ ‖x‖ < δ} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hev : annulusLogCutoff δ =ᶠ[𝓝 z] fun x : ℂ ↦ TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖x‖ := by
    filter_upwards [hopen.mem_nhds hz] with x hx using annulusLogCutoff_of_sq_lt_of_le hx.1 hx.2.le
  have hz0 : 0 < ‖z‖ := (sq_pos_of_pos hδ0).trans hz.1
  rw [hev.fderiv_eq, norm_fderiv_comp_norm (norm_pos_iff.mp hz0)
    (hasDerivAt_planarLogCutoff_annulus hδ0 hz0), one_div,
    abs_of_pos (inv_pos.mpr (mul_pos hz0 (log_inv_pos hδ0 hδ1)))]

private lemma annulus_open_ae_eq_closed {a b : ℝ} :
    ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} : Set ℂ) =ᵐ[volume] {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  have hsub : ({z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} \ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} : Set ℂ) ⊆
      Metric.sphere (0 : ℂ) a ∪ Metric.sphere (0 : ℂ) b := fun z ⟨⟨h1, h2⟩, hnot⟩ ↦ by
    rcases h1.eq_or_lt with h1 | h1
    · exact Or.inl (by simp [h1])
    · rcases h2.eq_or_lt with h2 | h2
      · exact Or.inr (by simp [h2])
      · exact False.elim (hnot ⟨h1, h2⟩)
  exact ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr (show {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ⊆ {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
        from fun _ h ↦ ⟨h.1.le, h.2.le⟩), measure_empty],
      measure_mono_null hsub (measure_union_null (Measure.addHaar_sphere volume 0 a)
        (Measure.addHaar_sphere volume 0 b))⟩

/-- **Exact 2D Lebesgue Dirichlet energy of `annulusLogCutoff δ`.** For `0 < δ < 1`,
`(1 / 2) * ∫ z in {z : ℂ | δ^2 < ‖z‖ ∧ ‖z‖ < δ}, ‖fderiv ℝ (annulusLogCutoff δ) z‖^2 =
π / log δ⁻¹`. -/
theorem dirichletEnergy_annulusLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2 : ℝ) * ∫ z in {z : ℂ | δ ^ 2 < ‖z‖ ∧ ‖z‖ < δ},
        ‖fderiv ℝ (annulusLogCutoff δ) z‖ ^ 2 = Real.pi / Real.log δ⁻¹ := by
  have hsq : δ ^ 2 < δ := by nlinarith
  have hlog : 0 < Real.log δ⁻¹ := log_inv_pos hδ0 hδ1
  let F : ℂ → ℝ := fun z ↦ 1 / (‖z‖ ^ 2 * (Real.log δ⁻¹) ^ 2)
  have hcongr : ∫ z in {z : ℂ | δ ^ 2 < ‖z‖ ∧ ‖z‖ < δ},
        ‖fderiv ℝ (annulusLogCutoff δ) z‖ ^ 2 =
      ∫ z in {z : ℂ | δ ^ 2 < ‖z‖ ∧ ‖z‖ < δ}, F z :=
    setIntegral_congr_fun ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet fun z hz ↦ by
        rw [norm_fderiv_annulusLogCutoff hδ0 hδ1 hz]; simp only [F, one_div, inv_pow, mul_pow]
  have hcont : ContinuousOn F {z : ℂ | δ ^ 2 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ δ} :=
    continuousOn_const.div ((continuous_norm.pow 2).continuousOn.mul continuousOn_const) fun z hz ↦
      mul_ne_zero (pow_ne_zero 2 ((sq_pos_of_pos hδ0).trans_le (by simpa using hz.1)).ne')
        (pow_ne_zero 2 hlog.ne')
  rw [hcongr, setIntegral_congr_set annulus_open_ae_eq_closed,
    show ({z : ℂ | δ ^ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ δ} : Set ℂ) = {z : ℂ | δ ^ 2 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ δ}
      by simp,
    TauCeti.integral_annulus_eq_integral_circleMap (z₀ := 0) (sq_nonneg δ) hsq.le
      (hcont.integrableOn_compact (TauCeti.isCompact_setOf_le_norm_sub_le 0 (δ ^ 2) δ))]
  rw [show ∫ r in (δ ^ 2)..δ, r • ∫ θ in (-Real.pi)..Real.pi, F (circleMap 0 r θ) =
      ∫ r in (δ ^ 2)..δ, (2 * Real.pi) / (r * (Real.log δ⁻¹) ^ 2) from
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hsq.le] at hr; have hr0 : 0 < r := (sq_pos_of_pos hδ0).trans_le hr.1
      simp_rw [F, norm_circleMap_zero, abs_of_pos hr0, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hr0.ne', hlog.ne']; ring]
  exact integral_polar_annulusLogCutoff hδ0 hδ1

/-- Asymptotic vanishing `c / log δ⁻¹ → 0` as `δ → 0+`. -/
theorem tendsto_div_log_inv_nhdsGT_zero (c : ℝ) :
    Tendsto (fun δ : ℝ ↦ c / Real.log δ⁻¹) (𝓝[>] 0) (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).const_mul c

/-- Vanishing Dirichlet capacity of `annulusLogCutoff δ` as `δ → 0+`: `π / log δ⁻¹ → 0`. -/
theorem tendsto_dirichletEnergy_annulusLogCutoff :
    Tendsto (fun δ : ℝ ↦ Real.pi / Real.log δ⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_div_log_inv_nhdsGT_zero Real.pi

/-- Globally `C^∞` smooth radial logarithmic cutoff on `ℂ`, composing `Real.smoothTransition`
with `TauCeti.PDE.planarLogCutoff (δ^2) δ ‖z‖`. -/
noncomputable def smoothAnnulusLogCutoff (δ : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖z‖)

lemma smoothAnnulusLogCutoff_def (δ : ℝ) (z : ℂ) :
    smoothAnnulusLogCutoff δ z =
      Real.smoothTransition (TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖z‖) := rfl

/-- The smooth radial cutoff is everywhere nonnegative. -/
theorem smoothAnnulusLogCutoff_nonneg (δ : ℝ) (z : ℂ) : 0 ≤ smoothAnnulusLogCutoff δ z :=
  Real.smoothTransition.nonneg _

/-- The smooth radial cutoff is everywhere bounded above by `1`. -/
theorem smoothAnnulusLogCutoff_le_one (δ : ℝ) (z : ℂ) : smoothAnnulusLogCutoff δ z ≤ 1 :=
  Real.smoothTransition.le_one _

@[simp, grind =] lemma smoothAnnulusLogCutoff_zero (δ : ℝ) : smoothAnnulusLogCutoff δ 0 = 0 := by
  simp [smoothAnnulusLogCutoff_def, TauCeti.PDE.planarLogCutoff_def]

/-- For `0 < δ < 1`, `smoothAnnulusLogCutoff δ` vanishes on the closed disk `‖z‖ ≤ δ^2`. -/
@[simp, grind =] theorem smoothAnnulusLogCutoff_of_norm_le_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ δ ^ 2) : smoothAnnulusLogCutoff δ z = 0 := by
  rw [smoothAnnulusLogCutoff_def, TauCeti.PDE.planarLogCutoff_def, log_div_sq_eq_log_inv hδ0]
  refine Real.smoothTransition.zero_of_nonpos ?_
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · simp [← h0]
  · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_nonneg hpos.le (sq_nonneg δ))
      ((div_le_one (sq_pos_of_pos hδ0)).mpr hz)) (log_inv_pos hδ0 hδ1).le

/-- For `0 < δ < 1`, `smoothAnnulusLogCutoff δ` equals `1` on the exterior `‖z‖ ≥ δ`. -/
@[simp, grind =] theorem smoothAnnulusLogCutoff_of_norm_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : δ ≤ ‖z‖) : smoothAnnulusLogCutoff δ z = 1 := by
  rw [smoothAnnulusLogCutoff_def, TauCeti.PDE.planarLogCutoff_def]
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div (log_div_sq_eq_log_inv hδ0 ▸ log_inv_pos hδ0 hδ1)).mpr
      (Real.log_le_log (div_pos hδ0 (sq_pos_of_pos hδ0))
        (div_le_div_of_nonneg_right hz (sq_nonneg δ))))

private lemma smoothAnnulusLogCutoff_eventuallyEq_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hlt : ‖z‖ < δ ^ 2) : smoothAnnulusLogCutoff δ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with x hx using
    smoothAnnulusLogCutoff_of_norm_le_sq hδ0 hδ1 hx.le

private lemma smoothAnnulusLogCutoff_eventuallyEq_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hgt : δ < ‖z‖) : smoothAnnulusLogCutoff δ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with x hx using
    smoothAnnulusLogCutoff_of_norm_ge hδ0 hδ1 hx.le

/-- **Global `C^∞` smoothness of `smoothAnnulusLogCutoff δ`** on `ℂ` for `0 < δ < 1`. -/
theorem contDiff_smoothAnnulusLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContDiff ℝ ∞ (smoothAnnulusLogCutoff δ) := by
  rw [contDiff_iff_contDiffAt]; intro z
  rcases lt_or_ge ‖z‖ (δ ^ 2) with hlt | hge
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (smoothAnnulusLogCutoff_eventuallyEq_zero hδ0 hδ1 hlt)
  · have hz_pos : 0 < ‖z‖ := (sq_pos_of_pos hδ0).trans_le hge
    have hlog : ContDiffAt ℝ ∞ (fun r : ℝ ↦ Real.log (r / δ ^ 2) / Real.log (δ / δ ^ 2)) ‖z‖ :=
      ((Real.contDiffAt_log.mpr (div_pos hz_pos (sq_pos_of_pos hδ0)).ne').comp ‖z‖
        ((contDiff_id.div_const (δ ^ 2)).contDiffAt)).div_const _
    exact (Real.smoothTransition.contDiffAt.comp z
      (hlog.comp z (contDiffAt_norm ℝ (norm_pos_iff.mp hz_pos)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        rw [smoothAnnulusLogCutoff_def, TauCeti.PDE.planarLogCutoff_def]; rfl)

/-- Exact radial gradient norm of `smoothAnnulusLogCutoff δ` for `z ≠ 0` and `0 < δ < 1`. -/
theorem norm_fderiv_smoothAnnulusLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ}
    (hz : z ≠ 0) :
    ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖ =
      |deriv Real.smoothTransition (TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖z‖)| /
        (‖z‖ * Real.log δ⁻¹) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [show smoothAnnulusLogCutoff δ =
        fun x : ℂ ↦ Real.smoothTransition (TauCeti.PDE.planarLogCutoff (δ ^ 2) δ ‖x‖) from rfl,
      norm_fderiv_comp_norm hz (hasDerivAt_planarLogCutoff_annulus hδ0 hz0).smoothTransition,
      abs_mul, one_div, abs_of_pos (inv_pos.mpr (mul_pos hz0 (log_inv_pos hδ0 hδ1))),
      ← div_eq_mul_inv]

/-- Explicit positive constant `π * ∫₀¹ (ψ'(t))^2 dt` governing the 2D Dirichlet energy of
`smoothAnnulusLogCutoff δ`. -/
noncomputable def smoothTransitionDirichletConst : ℝ :=
  Real.pi * ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2

lemma smoothTransitionDirichletConst_def :
    smoothTransitionDirichletConst =
      Real.pi * ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2 := rfl

/-- Explicit lower bound `π ≤ smoothTransitionDirichletConst` (in particular, positivity). -/
theorem pi_le_smoothTransitionDirichletConst : Real.pi ≤ smoothTransitionDirichletConst := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hint1 := hcont.intervalIntegrable (μ := volume) 0 1
  have hI1 : ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact Real.smoothTransition.setIntegral_Icc_deriv le_rfl le_rfl
  have hmono : ∫ t in (0 : ℝ)..1, (2 * deriv Real.smoothTransition t - 1) ≤
      ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hint1.const_mul 2).sub intervalIntegrable_const)
      ((hcont.pow 2).intervalIntegrable (μ := volume) 0 1) fun t _ ↦ by
        nlinarith [sq_nonneg (deriv Real.smoothTransition t - 1)]
  rw [intervalIntegral.integral_sub (hint1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hI1] at hmono
  rw [smoothTransitionDirichletConst_def]; nlinarith [Real.pi_pos]

/-- Strict positivity of `smoothTransitionDirichletConst`. -/
theorem smoothTransitionDirichletConst_pos : 0 < smoothTransitionDirichletConst :=
  Real.pi_pos.trans_le pi_le_smoothTransitionDirichletConst

/-- **Exact global 2D Lebesgue Dirichlet energy of `smoothAnnulusLogCutoff δ`.** For `0 < δ < 1`,
`(1 / 2) * ∫ z : ℂ, ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖^2 =
smoothTransitionDirichletConst / log δ⁻¹`. -/
theorem dirichletEnergy_smoothAnnulusLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2 : ℝ) * ∫ z : ℂ, ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖ ^ 2 =
      smoothTransitionDirichletConst / Real.log δ⁻¹ := by
  have hsq : δ ^ 2 < δ := by nlinarith
  have hlog : 0 < Real.log δ⁻¹ := log_inv_pos hδ0 hδ1
  let A : Set ℂ := {z : ℂ | δ ^ 2 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ δ}
  have hzero_compl : ∀ z ∉ A, ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖ ^ 2 = 0 := by
    intro z hz; simp only [A, mem_ofPred_eq, sub_zero, not_and_or, not_le] at hz
    rcases hz with hlt | hgt
    · simp [(smoothAnnulusLogCutoff_eventuallyEq_zero hδ0 hδ1 hlt).fderiv_eq, fderiv_const_apply]
    · simp [(smoothAnnulusLogCutoff_eventuallyEq_one hδ0 hδ1 hgt).fderiv_eq, fderiv_const_apply]
  have hcont_fd : Continuous (fun z : ℂ ↦ ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖ ^ 2) :=
    (((contDiff_smoothAnnulusLogCutoff hδ0 hδ1).continuous_fderiv (by simp)).norm).pow 2
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl).symm,
    TauCeti.integral_annulus_eq_integral_circleMap (z₀ := 0) (sq_nonneg δ) hsq.le
      (hcont_fd.continuousOn.integrableOn_compact
        (TauCeti.isCompact_setOf_le_norm_sub_le 0 (δ ^ 2) δ))]
  let φ : ℝ → ℝ := TauCeti.PDE.planarLogCutoff (δ ^ 2) δ
  let φ' : ℝ → ℝ := fun r ↦ 1 / (r * Real.log δ⁻¹)
  have hinner : ∫ r in (δ ^ 2)..δ,
        r • ∫ θ in (-Real.pi)..Real.pi,
          ‖fderiv ℝ (smoothAnnulusLogCutoff δ) (circleMap 0 r θ)‖ ^ 2 =
      (2 * Real.pi / Real.log δ⁻¹) *
        ∫ r in (δ ^ 2)..δ, deriv Real.smoothTransition (φ r) ^ 2 * φ' r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hsq.le] at hr; have hr0 : 0 < r := (sq_pos_of_pos hδ0).trans_le hr.1
    have hcirc : ∀ θ : ℝ, ‖fderiv ℝ (smoothAnnulusLogCutoff δ) (circleMap 0 r θ)‖ ^ 2 =
        deriv Real.smoothTransition (φ r) ^ 2 / (r ^ 2 * (Real.log δ⁻¹) ^ 2) := fun θ ↦ by
      rw [norm_fderiv_smoothAnnulusLogCutoff hδ0 hδ1 (by
        rw [← norm_ne_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr0.ne'),
        norm_circleMap_zero, abs_of_pos hr0, div_pow, sq_abs, mul_pow]
    simp_rw [hcirc, intervalIntegral.integral_const, smul_eq_mul, φ']
    field_simp [hr0.ne', hlog.ne']; ring
  have hsubst : ∫ r in (δ ^ 2)..δ, deriv Real.smoothTransition (φ r) ^ 2 * φ' r =
      ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_deriv'
      (f := φ) (f' := φ') (g := fun t : ℝ ↦ deriv Real.smoothTransition t ^ 2)
      (fun r hr ↦ hasDerivAt_planarLogCutoff_annulus hδ0
        ((sq_pos_of_pos hδ0).trans_le (uIcc_of_le hsq.le ▸ hr).1))
      (by rw [uIcc_of_le hsq.le]
          exact continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun r hr ↦
            mul_ne_zero ((sq_pos_of_pos hδ0).trans_le hr.1).ne' hlog.ne')
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).pow 2).continuousOn
    rwa [show φ (δ ^ 2) = 0 from TauCeti.PDE.planarLogCutoff_left (sq_pos_of_pos hδ0) δ,
      show φ δ = 1 from TauCeti.PDE.planarLogCutoff_right (sq_pos_of_pos hδ0) hδ0 hsq.ne] at h
  rw [hinner, hsubst, smoothTransitionDirichletConst_def]; ring

/-- Upper-bound form of the global 2D Dirichlet energy of `smoothAnnulusLogCutoff δ`. -/
theorem dirichletEnergy_smoothAnnulusLogCutoff_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2 : ℝ) * ∫ z : ℂ, ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖ ^ 2 ≤
      smoothTransitionDirichletConst / Real.log δ⁻¹ :=
  (dirichletEnergy_smoothAnnulusLogCutoff hδ0 hδ1).le

/-- Vanishing global 2D Dirichlet energy of `smoothAnnulusLogCutoff δ` as `δ → 0+`. -/
theorem tendsto_dirichletEnergy_smoothAnnulusLogCutoff :
    Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * ∫ z : ℂ, ‖fderiv ℝ (smoothAnnulusLogCutoff δ) z‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_div_log_inv_nhdsGT_zero smoothTransitionDirichletConst).congr'
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using
      (dirichletEnergy_smoothAnnulusLogCutoff hδ.1 hδ.2).symm)

end PlanarLogCutoffEnergy

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active witness: strict monotonicity of `reichStrebelDiff` at `φ = 1`, `μ = 1/2`, `2 < 3`. -/
theorem reichStrebelDiff_one_two_half_lt_three :
    reichStrebelDiff (1 : ℂ) 2 (1 / 2 : ℂ) < reichStrebelDiff (1 : ℂ) 3 (1 / 2 : ℂ) :=
  reichStrebelDiff_lt_of_lt (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness witness: at `μ = 0`, `reichStrebelDiff` loses strictness (`e₁ = 2 < 3` yields `0`). -/
theorem reichStrebelDiff_one_zero_eq :
    reichStrebelDiff (1 : ℂ) 2 0 = reichStrebelDiff (1 : ℂ) 3 0 := by simp

/-- Active witness: exact evaluations `cosh(log (1/2)⁻¹) = 5/4`, `cosh(log (3/4)⁻¹) = 25/24`,
and strict antitonicity `1 < cosh(log (3/4)⁻¹) < cosh(log (1/2)⁻¹)`. -/
theorem cosh_log_inv_strictAnti_witness :
    Real.cosh (Real.log (1 / 2 : ℝ)⁻¹) = 5 / 4 ∧ Real.cosh (Real.log (3 / 4 : ℝ)⁻¹) = 25 / 24 ∧
      1 < Real.cosh (Real.log (3 / 4 : ℝ)⁻¹) ∧
      Real.cosh (Real.log (3 / 4 : ℝ)⁻¹) < Real.cosh (Real.log (1 / 2 : ℝ)⁻¹) := by
  rw [cosh_log_inv_eq (by norm_num), cosh_log_inv_eq (by norm_num)]; norm_num

/-- Active boundary witness for `annulusLogCutoff` and `smoothAnnulusLogCutoff` at `δ = 1/2`. -/
theorem annulusLogCutoff_half_witness :
    annulusLogCutoff (1 / 2) (1 / 4 : ℂ) = 0 ∧ annulusLogCutoff (1 / 2) (1 / 2 : ℂ) = 1 ∧
      smoothAnnulusLogCutoff (1 / 2) (1 / 4 : ℂ) = 0 ∧
      smoothAnnulusLogCutoff (1 / 2) (1 / 2 : ℂ) = 1 :=
  ⟨annulusLogCutoff_of_norm_le_sq (by norm_num),
    annulusLogCutoff_of_norm_ge (by norm_num) (by norm_num) (by norm_num),
    smoothAnnulusLogCutoff_of_norm_le_sq (by norm_num) (by norm_num) (by norm_num),
    smoothAnnulusLogCutoff_of_norm_ge (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete 2D Dirichlet energy evaluation of `annulusLogCutoff (1 / 2)` equal to `π / log 2`. -/
theorem dirichletEnergy_annulusLogCutoff_half :
    (1 / 2 : ℝ) * ∫ z in {z : ℂ | (1 / 2 : ℝ) ^ 2 < ‖z‖ ∧ ‖z‖ < 1 / 2},
        ‖fderiv ℝ (annulusLogCutoff (1 / 2)) z‖ ^ 2 = Real.pi / Real.log 2 := by
  simpa using dirichletEnergy_annulusLogCutoff (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

end Witnesses

end Complex
