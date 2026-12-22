module

public import PaperLib.Probability.RandomMatrix.ComplexHouseholderJacobian
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Edelman Smallest-Eigenvalue Tails and Inverse Moments for Complex Wishart Matrices

In Lean with standard axioms, this module integrates out the complex stereographic fiber `y ∈ ℂ^m`
(`π^m / m!`) on the complex Householder chart of `ComplexHouseholderChart`, derives Edelman's exact
marginal smallest-eigenvalue integral formula for standard nonsingular complex Wishart matrices
`W ~ CW_k(k + p, I_k)`, and proves the lower-tail bounds and inverse smallest-eigenvalue moment
bound `𝔼[λ_min(W)⁻¹] ≤ e² (k + p) / (p (p + 1))` for all `k ≥ 1`, `p ≥ 1`.

## Main declarations

* `ProbabilityTheory.lintegral_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure_eq`:
  exact complex Householder marginal integral identity for measurable functions of
  `complexWishartMinEigenvalue`.
* `ProbabilityTheory.measureReal_complexWishartMinEigenvalue_lt_le_pow`,
  `ProbabilityTheory.measureReal_complexWishartMinEigenvalue_lt_le`: Edelman smallest-eigenvalue
  lower-tail bounds.
* `ProbabilityTheory.integrable_inv_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure`,
  `ProbabilityTheory.integral_inv_complexWishartMinEigenvalue_le`: integrability and upper bound
  `𝔼[λ_min(W)⁻¹] ≤ e² (k + p) / (p (p + 1))` for all `k ≥ 1`, `p ≥ 1`.

## References

* Anna Yesypenko, *Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices*,
  arXiv:2610.04574 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev Herm (n : ℕ) := selfAdjoint.submodule ℝ (CMat n)

/-! ### 1. Stereographic complex fiber integral and Householder pullback -/

private lemma lintegral_Ioi_rpow_mul_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(c * t))) =
      ENNReal.ofReal (Real.Gamma a * c ^ (-a)) := by
  have h1 := ProbabilityTheory.lintegral_gammaPDF_eq_one ha hc
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDF a c t =
      ENNReal.ofReal (c ^ a / Real.Gamma a) *
        ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(c * t))) := fun t ht ↦ by
    rw [ProbabilityTheory.gammaPDF_of_nonneg (le_of_lt ht), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [← lintegral_add_compl _ measurableSet_Ici, setLIntegral_eq_zero measurableSet_Ici.compl
      fun t ht ↦ ProbabilityTheory.gammaPDF_of_neg (not_le.mp ht), add_zero,
    ← setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have hmul := congrArg (ENNReal.ofReal (Real.Gamma a * c ^ (-a)) * ·) h1
  rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show Real.Gamma a * c ^ (-a) * (c ^ a / Real.Gamma a) = 1 by
      rw [Real.rpow_neg hc.le]
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hc a).ne'],
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

private lemma lintegral_complex_exp_neg_mul_normSq {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-t * Complex.normSq z)) =
      ENNReal.ofReal (Real.pi / t) := by
  have hgauss : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t * x ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / t)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ht)
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), integral_gaussian]
  have heq : (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-t * Complex.normSq z))) =
      ∫⁻ w : Fin 2 → ℝ, ∏ i : Fin 2, ENNReal.ofReal (Real.exp (-t * w i ^ 2)) := by
    calc _ = ∫⁻ z : ℂ, (fun w : Fin 2 → ℝ ↦
            ENNReal.ofReal (Real.exp (-t * Complex.normSq (Complex.measurableEquivPi.symm w))))
            (Complex.measurableEquivPi z) := by
          refine lintegral_congr fun z ↦ ?_
          simp only [MeasurableEquiv.symm_apply_apply]
      _ = ∫⁻ w : Fin 2 → ℝ,
            ENNReal.ofReal (Real.exp (-t * Complex.normSq (Complex.measurableEquivPi.symm w))) := by
          rw [← Complex.volume_preserving_equiv_pi.lintegral_comp_emb
            Complex.measurableEquivPi.measurableEmbedding]
      _ = _ := by
          refine lintegral_congr fun w ↦ ?_
          rw [Fin.prod_univ_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2
          have h0 : (Complex.measurableEquivPi.symm w).re = w 0 := by
            simp [Complex.measurableEquivPi]
          have h1 : (Complex.measurableEquivPi.symm w).im = w 1 := by
            simp [Complex.measurableEquivPi]
          rw [Complex.normSq_apply, h0, h1]; ring
  rw [heq]
  have hm0 : ∀ _ : Fin 2, Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-t * x ^ 2)) :=
    fun _ ↦ (Real.measurable_exp.comp ((measurable_id.pow_const 2).const_mul (-t))).ennreal_ofReal
  rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
    TauCeti.lintegral_fintype_prod_eq_prod _ hm0, Finset.prod_const, Finset.card_fin, hgauss,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg Real.pi_pos.le ht.le)]

private lemma lintegral_one_add_sum_normSq_rpow (m : ℕ) :
    ∫⁻ y : Fin m → ℂ, ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ))) =
      ENNReal.ofReal (Real.pi ^ m / (m.factorial : ℝ)) := by
  set a : ℝ := (m : ℝ) + 1
  have ha : 0 < a := by positivity
  have hpoint : ∀ y : Fin m → ℂ,
      ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-a)) =
        ENNReal.ofReal (Real.Gamma a)⁻¹ *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
            Real.exp (-(t * ∑ j : Fin m, Complex.normSq (y j)))) := fun y ↦ by
    have hc : 0 < 1 + ∑ j : Fin m, Complex.normSq (y j) := by
      have : 0 ≤ ∑ j : Fin m, Complex.normSq (y j) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _; linarith
    have heq : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
        Real.exp (-(t * ∑ j : Fin m, Complex.normSq (y j))))) =
        ENNReal.ofReal (Real.Gamma a * (1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-a)) := by
      rw [← lintegral_Ioi_rpow_mul_exp ha hc]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)]
    congr 1; rw [← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos ha).ne', one_mul]
  rw [lintegral_congr hpoint]
  have hmeas_F : Measurable fun p : (Fin m → ℂ) × ℝ ↦ ENNReal.ofReal (p.2 ^ (a - 1) *
      Real.exp (-p.2) * Real.exp (-(p.2 * ∑ j : Fin m, Complex.normSq (p.1 j)))) :=
    (((measurable_snd.pow_const _).mul (Real.measurable_exp.comp measurable_snd.neg)).mul
      (Real.measurable_exp.comp (measurable_snd.mul (Finset.measurable_sum _ fun j _ ↦
        Complex.continuous_normSq.measurable.comp
          ((measurable_pi_apply j).comp measurable_fst))).neg)).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas_F.aemeasurable]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ y : Fin m → ℂ, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
          Real.exp (-(t * ∑ j : Fin m, Complex.normSq (y j)))) =
        ENNReal.ofReal (Real.pi ^ m) * ENNReal.ofReal (Real.exp (-(1 * t))) :=
      fun t (ht0 : 0 < t) ↦ by
    have hsplit : ∀ y : Fin m → ℂ,
        ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t) *
            Real.exp (-(t * ∑ j : Fin m, Complex.normSq (y j)))) =
          ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t)) *
            ∏ j : Fin m, ENNReal.ofReal (Real.exp (-t * Complex.normSq (y j))) := fun y ↦ by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _))]
      congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit]
    have hm : ∀ _ : Fin m,
        Measurable fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-t * Complex.normSq z)) :=
      fun _ ↦ (Real.measurable_exp.comp
        (Complex.continuous_normSq.measurable.const_mul (-t))).ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show (volume : Measure (Fin m → ℂ)) = Measure.pi fun _ ↦ volume from rfl,
      TauCeti.lintegral_fintype_prod_eq_prod _ hm]
    simp_rw [lintegral_complex_exp_neg_mul_normSq ht0, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (div_nonneg Real.pi_pos.le ht0.le),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (pow_nonneg Real.pi_pos.le m)]
    congr 1; rw [one_mul, div_pow, show t ^ (a - 1) = t ^ m by
        simp only [a, add_sub_cancel_right, Real.rpow_natCast]]
    field_simp [(pow_pos ht0 m).ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 * t)))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((1 : ℝ) - 1) * Real.exp (-(1 * t))) from
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp,
    lintegral_Ioi_rpow_mul_exp one_pos one_pos, Real.Gamma_one, Real.one_rpow, mul_one,
    ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)]
  congr 1; rw [Real.Gamma_nat_eq_factorial, inv_mul_eq_div]

private lemma lintegral_cHouse_pullback {m : ℕ} (ν : ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W : Herm (m + 1), g (complexWishartMinEigenvalue W) ∂(nonsingularComplexWishartMeasure ν) =
      ∫⁻ q in cHouseDomain m, ENNReal.ofReal ((((q.2.2 : CMat m) - (q.1 : ℂ) • 1).det.re) ^ 2 *
          (1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
        (g q.1 * nonsingularComplexWishartPDF ν (cHouseChart q))
        ∂(volume.prod (volume.prod (hermitianLebesgue m))) := by
  classical
  set S := hermSplitEquiv m '' cHouseDomain m
  have hS_meas : MeasurableSet S :=
    (hermSplitEquiv m).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (measurableSet_cHouseDomain m)
  set Ψ := cHouseChart (m := m) ∘ (hermSplitEquiv m).symm
  have hΨ_img : Ψ '' S = cHouseChart '' cHouseDomain m := by
    ext A; simp only [Set.mem_image, Ψ, S, Function.comp_apply]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hA⟩ ↦ ⟨q, hq, by simpa using hA⟩,
      fun ⟨q, hq, hA⟩ ↦ ⟨hermSplitEquiv m q, ⟨q, hq, rfl⟩, by simpa using hA⟩⟩
  have hΨ_inj : Set.InjOn Ψ S := by
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩ heq
    simp only [Ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [injOn_cHouseChart m hq1 hq2 heq]
  have hlhs : ∫⁻ W : Herm (m + 1), g (complexWishartMinEigenvalue W)
        ∂(nonsingularComplexWishartMeasure ν) =
      ∫⁻ W in Ψ '' S, g (complexWishartMinEigenvalue W) * nonsingularComplexWishartPDF ν W
        ∂hermitianLebesgue (m + 1) := by
    rw [nonsingularComplexWishartMeasure_def]
    have hwd := lintegral_withDensity_eq_lintegral_mul (hermitianLebesgue (m + 1))
      (measurable_nonsingularComplexWishartPDF (m + 1) ν)
      (hg.comp (measurable_complexWishartMinEigenvalue (m + 1)))
    have hwd' : (∫⁻ W : Herm (m + 1), g (complexWishartMinEigenvalue W)
          ∂(hermitianLebesgue (m + 1)).withDensity (nonsingularComplexWishartPDF ν)) =
        ∫⁻ W : Herm (m + 1), g (complexWishartMinEigenvalue W) * nonsingularComplexWishartPDF ν W
          ∂hermitianLebesgue (m + 1) := by
      simpa only [Pi.mul_apply, Function.comp_apply, mul_comm] using hwd
    have hae : (cHouseChart '' cHouseDomain m : Set _) =ᵐ[hermitianLebesgue (m + 1)]
        {W : Herm (m + 1) | (W : CMat (m + 1)).PosDef} :=
      MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun W ⟨⟨q, hq, hqW⟩, hnot⟩ ↦
        hnot (hqW ▸ cHouseChart_posDef hq)) measure_empty,
        hermitianLebesgue_posDef_diff_cHouseImage_eq_zero m⟩
    rw [hwd', ← lintegral_add_compl _ (measurableSet_posDefHermMat (m + 1)),
      setLIntegral_eq_zero (measurableSet_posDefHermMat (m + 1)).compl fun W hW ↦ by
        rw [nonsingularComplexWishartPDF_of_not_posDef hW, mul_zero]; rfl, add_zero, hΨ_img]
    exact (setLIntegral_congr hae).symm
  choose f' hf' hdet' using fun (x : {x // x ∈ S}) ↦
    hasFDerivAt_cHouseChart_det ((hermSplitEquiv m).symm x.val) (by
      rcases x.property with ⟨q, hq, hqx⟩; rwa [← hqx, ContinuousLinearEquiv.symm_apply_apply])
  let Dmap x := if hx : x ∈ S then f' ⟨x, hx⟩ else 0
  have hDmap : ∀ x ∈ S, HasFDerivWithinAt Ψ (Dmap x) S x := fun x hx ↦ by
    simp only [Dmap, dite_eq_left hx]
    have h := hf' ⟨x, hx⟩; rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.hasFDerivWithinAt
  have hme : MeasurableEmbedding (hermSplitEquiv m) :=
    (hermSplitEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hlhs, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := hermitianLebesgue (m + 1)) hS_meas hDmap hΨ_inj,
    ← (measurePreserving_hermSplitEquiv m).map_eq, Measure.restrict_map hme.measurable hS_meas,
    hme.lintegral_map, show (hermSplitEquiv m) ⁻¹' S = cHouseDomain m by ext q; simp [S]]
  refine setLIntegral_congr_fun (measurableSet_cHouseDomain m) fun q hq ↦ ?_
  have hqS : hermSplitEquiv m q ∈ S := ⟨q, hq, rfl⟩
  have hd := hdet' ⟨hermSplitEquiv m q, hqS⟩
  simp only [Dmap, dite_eq_left hqS, Ψ, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hd ⊢
  rw [hd, (cHouseChart_sub_posSemidef_and_ker hq).1]

private lemma cHouse_integrand_eq {m p : ℕ} (g : ℝ → ℝ≥0∞)
    {q : ℝ × (Fin m → ℂ) × Herm m} (hq : q ∈ cHouseDomain m) :
    let ν : ℕ := m + 1 + p
    let C1 : ℝ := Real.pi ^ ((m + 1) * m / 2) *
      ∏ j : Fin (m + 1), ((ν - 1 - j.val).factorial : ℝ)
    let C2 : ℝ := Real.pi ^ (m * (m - 1) / 2) *
      ∏ j : Fin m, (((ν + 1) - 1 - j.val).factorial : ℝ)
    ENNReal.ofReal ((((q.2.2 : CMat m) - (q.1 : ℂ) • 1).det.re) ^ 2 *
        (1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
      (g q.1 * nonsingularComplexWishartPDF ν (cHouseChart q)) =
    ENNReal.ofReal (C2 / C1) * (g q.1 * ENNReal.ofReal (q.1 ^ p * Real.exp (-q.1))) *
      (ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
        ({B : Herm m | ((B : CMat m) - (q.1 : ℂ) • 1).PosDef}.indicator
          (fun B ↦ ENNReal.ofReal (((((B : CMat m) - (q.1 : ℂ) • 1).det.re) ^ 2) /
            ((B : CMat m).det.re) ^ 2)) q.2.2 *
          nonsingularComplexWishartPDF (ν + 1) q.2.2)) := by
  intro ν C1 C2
  rcases q with ⟨lam, y, B⟩
  rcases mem_cHouseDomain_iff.mp hq with ⟨hlam, hBlam⟩
  have hC1 : 0 < C1 := mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun _ _ ↦ by positivity)
  have hC2 : 0 < C2 := mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun _ _ ↦ by positivity)
  have hBpos := cPosDef_of_sub_smul_posDef hlam hBlam
  have hdetB_re : 0 < (B : CMat m).det.re := (Complex.pos_iff.mp hBpos.det_pos).1
  have hdetW : (cHouseChart (lam, y, B) : CMat (m + 1)).det =
      (lam : ℂ) * (B : CMat m).det := by
    rw [coe_cHouseChart, Matrix.det_mul, Matrix.det_mul, det_diagBlockHerm]
    have hq2 : (cHouseRefl y).det * (cHouseRefl y).det = 1 := by
      rw [← Matrix.det_mul, cHouseRefl_mul_self, Matrix.det_one]
    linear_combination ((lam : ℂ) * (B : CMat m).det) * hq2
  have hdetW_re : (cHouseChart (lam, y, B) : CMat (m + 1)).det.re = lam * (B : CMat m).det.re := by
    rw [hdetW, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htrW : ((cHouseChart (lam, y, B) : CMat (m + 1)).trace).re =
      lam + ((B : CMat m).trace).re := by
    rw [coe_cHouseChart, Matrix.trace_mul_cycle, cHouseRefl_mul_self, Matrix.one_mul,
      trace_diagBlockHerm, Complex.add_re, Complex.ofReal_re]
  rw [Set.indicator_of_mem (show B ∈ {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef}
    from hBlam)]
  simp only [nonsingularComplexWishartPDF_of_posDef (show m + 1 ≤ ν by omega)
      (cHouseChart_posDef hq),
    nonsingularComplexWishartPDF_of_posDef (show m ≤ ν + 1 by omega) hBpos,
    hdetW_re, htrW]
  have h1y : 0 < 1 + ∑ j : Fin m, Complex.normSq (y j) := by
    have : 0 ≤ ∑ j : Fin m, Complex.normSq (y j) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _; linarith
  rw [show ν - (m + 1) = p by omega, show ν + 1 - m = p + 2 by omega,
    mul_pow, pow_add _ p 2, show -(lam + ((B : CMat m).trace).re) = -lam + -((B : CMat m).trace).re
      by ring, Real.exp_add]
  have hr1 : ∀ a b c : ℝ≥0∞, a * (b * c) = b * (a * c) := fun _ _ _ ↦ by ring
  have hr2 : ∀ a b c d e f : ℝ≥0∞, a * (b * c) * (d * (e * f)) = b * (a * c * d * e * f) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hr1, hr2]; congr 1
  have hnn1 : 0 ≤ lam ^ p * Real.exp (-lam) := mul_nonneg (pow_nonneg hlam.le _) (Real.exp_nonneg _)
  have hnn2 : 0 ≤ (1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ)) :=
    Real.rpow_nonneg h1y.le _
  have hnn3 : 0 ≤ (((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2 / ((B : CMat m).det.re) ^ 2 := by
    positivity
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hnn2),
    ← ENNReal.ofReal_mul (div_nonneg hC2.le hC1.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1) hnn2),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC2.le hC1.le) hnn1)
      hnn2) hnn3)]
  have halg : ∀ a2 b c d2 e f1 f2 g1 g2 : ℝ, b ≠ 0 → c ≠ 0 → d2 ≠ 0 →
      (a2 * e) * (f1 * g1 * (f2 * g2) / c) =
        (b / c) * (f1 * f2) * e * (a2 / d2) * (g1 * d2 * g2 / b) :=
    fun _ _ _ _ _ _ _ _ _ hb hc hd ↦ by field_simp [hb, hc, hd]
  exact congrArg ENNReal.ofReal (halg ((((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2) C2 C1
    (((B : CMat m).det.re) ^ 2) ((1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ)))
    (lam ^ p) (Real.exp (-lam)) (((B : CMat m).det.re) ^ p)
    (Real.exp (-((B : CMat m).trace).re)) hC2.ne' hC1.ne' (pow_ne_zero 2 hdetB_re.ne'))

private lemma measurable_cDet_sub_div_det (m : ℕ) :
    Measurable fun q : ℝ × Herm m ↦
      {B : Herm m | ((B : CMat m) - (q.1 : ℂ) • 1).PosDef}.indicator
        (fun B ↦ ENNReal.ofReal (((((B : CMat m) - (q.1 : ℂ) • 1).det.re) ^ 2) /
          ((B : CMat m).det.re) ^ 2)) q.2 := by
  have hcast : ∀ (lam : ℝ) (B : Herm m),
      ((B : CMat m) - (lam : ℂ) • 1) =
        ((B - lam • (⟨1, Matrix.isHermitian_one⟩ : Herm m) : Herm m) : CMat m) :=
    fun lam B ↦ by ext; simp [Complex.real_smul]
  have heq : (fun q : ℝ × Herm m ↦
        {B : Herm m | ((B : CMat m) - (q.1 : ℂ) • 1).PosDef}.indicator
          (fun B ↦ ENNReal.ofReal (((((B : CMat m) - (q.1 : ℂ) • 1).det.re) ^ 2) /
            ((B : CMat m).det.re) ^ 2)) q.2) =
      {p : ℝ × Herm m | ((p.2 : CMat m) - (p.1 : ℂ) • 1).PosDef}.indicator
        (fun p ↦ ENNReal.ofReal (((((p.2 : CMat m) - (p.1 : ℂ) • 1).det.re) ^ 2) /
          ((p.2 : CMat m).det.re) ^ 2)) := by
    funext ⟨lam, B⟩
    by_cases h : ((B : CMat m) - (lam : ℂ) • 1).PosDef
    · simp only [Set.indicator_of_mem (show B ∈ {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef}
        from h), Set.indicator_of_mem (show (lam, B) ∈
        {p : ℝ × Herm m | ((p.2 : CMat m) - (p.1 : ℂ) • 1).PosDef} from h)]
    · simp only [Set.indicator_of_notMem (show B ∉
        {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef} from h), Set.indicator_of_notMem
        (show (lam, B) ∉ {p : ℝ × Herm m | ((p.2 : CMat m) - (p.1 : ℂ) • 1).PosDef} from h)]
  have hopen : IsOpen {p : ℝ × Herm m | ((p.2 : CMat m) - (p.1 : ℂ) • 1).PosDef} := by
    have heqS : {p : ℝ × Herm m | ((p.2 : CMat m) - (p.1 : ℂ) • 1).PosDef} =
        (fun p : ℝ × Herm m ↦ p.2 - p.1 • (⟨1, Matrix.isHermitian_one⟩ : Herm m)) ⁻¹'
          {B : Herm m | (B : CMat m).PosDef} := by
      ext ⟨lam, B⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hcast]
    rw [heqS]
    exact (isOpen_posDefHermMat m).preimage
      (continuous_snd.sub (continuous_fst.smul continuous_const))
  rw [heq]
  have hdet1 : Measurable fun p : ℝ × Herm m ↦ (((p.2 : CMat m) - (p.1 : ℂ) • 1).det).re :=
    Complex.continuous_re.measurable.comp
      ((Continuous.matrix_det continuous_id).measurable.comp
        ((continuous_subtypeVal.comp continuous_snd).sub
          ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)).measurable)
  have hdet2 : Measurable fun p : ℝ × Herm m ↦ ((p.2 : CMat m).det).re :=
    Complex.continuous_re.measurable.comp
      ((Continuous.matrix_det continuous_id).measurable.comp
        (continuous_subtypeVal.comp continuous_snd).measurable)
  exact (((hdet1.pow_const 2).div (hdet2.pow_const 2)).ennreal_ofReal).indicator hopen.measurableSet

private lemma lintegral_cHouse_tonelli {m : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {H : ℝ → Herm m → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ q : ℝ × (Fin m → ℂ) × Herm m,
        c * (Set.Ioi (0 : ℝ)).indicator f q.1 *
          (ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
            H q.1 q.2.2)
        ∂(volume.prod (volume.prod (hermitianLebesgue m))) =
      c * ENNReal.ofReal (Real.pi ^ m / (m.factorial : ℝ)) *
        ∫⁻ lam in Set.Ioi (0 : ℝ), f lam * ∫⁻ B, H lam B ∂hermitianLebesgue m := by
  have hmy : Measurable fun y : Fin m → ℂ ↦
      ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ))) :=
    (((Finset.measurable_sum _ fun j _ ↦ Complex.continuous_normSq.measurable.comp
      (measurable_pi_apply j)).const_add 1).pow_const _).ennreal_ofReal
  have hmt : Measurable fun q : ℝ × (Fin m → ℂ) × Herm m ↦ c * (Set.Ioi (0 : ℝ)).indicator f q.1 *
      (ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
        H q.1 q.2.2) :=
    (measurable_const.mul ((hf.indicator measurableSet_Ioi).comp measurable_fst)).mul
      ((hmy.comp (measurable_fst.comp measurable_snd)).mul
        (hH.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  rw [lintegral_prod _ hmt.aemeasurable]
  have hin : ∀ lam : ℝ,
      ∫⁻ p2 : (Fin m → ℂ) × Herm m, c * (Set.Ioi (0 : ℝ)).indicator f lam *
          (ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (p2.1 j)) ^ (-(m + 1 : ℝ))) *
            H lam p2.2)
          ∂(volume.prod (hermitianLebesgue m)) =
        (c * ENNReal.ofReal (Real.pi ^ m / (m.factorial : ℝ))) *
          ((Set.Ioi (0 : ℝ)).indicator f lam * ∫⁻ B, H lam B ∂hermitianLebesgue m) := fun lam ↦ by
    have hHl : Measurable (H lam) := hH.comp (measurable_const.prodMk measurable_id)
    have hpm : Measurable fun p2 : (Fin m → ℂ) × Herm m ↦
        ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (p2.1 j)) ^ (-(m + 1 : ℝ))) * H lam p2.2 :=
      (hmy.comp measurable_fst).mul (hHl.comp measurable_snd)
    rw [lintegral_const_mul _ hpm, lintegral_prod_mul hmy.aemeasurable hHl.aemeasurable,
      lintegral_one_add_sum_normSq_rpow m]; ring
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top),
    ← lintegral_indicator measurableSet_Ioi]
  congr 1; exact lintegral_congr fun lam ↦ by by_cases h : lam ∈ Set.Ioi (0 : ℝ) <;> simp [h]

private lemma cHouse_const_eq (m p : ℕ) :
    (Real.pi ^ m / (m.factorial : ℝ)) *
      (Real.pi ^ (m * (m - 1) / 2) *
        ∏ j : Fin m, ((((m + 1 + p + 1) - 1 - j.val).factorial : ℝ))) /
      (Real.pi ^ ((m + 1) * m / 2) *
        ∏ j : Fin (m + 1), ((((m + 1 + p) - 1 - j.val).factorial : ℝ))) =
    ((m + 1 + p).factorial : ℝ) / ((m.factorial : ℝ) * (p.factorial : ℝ) *
      ((p + 1).factorial : ℝ)) := by
  have hpi_exp : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
    cases m with
    | zero => simp
    | succ k =>
      have hdiv : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
        rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ two_pos]
      simp only [Nat.add_sub_cancel]
      rw [add_comm (k + 1), show k + 1 + 1 = k + 2 from rfl, hdiv]
  have hpi : Real.pi ^ m * Real.pi ^ (m * (m - 1) / 2) = Real.pi ^ ((m + 1) * m / 2) := by
    rw [← pow_add, hpi_exp]
  have hprod_num : ∏ j : Fin m, ((((m + 1 + p + 1) - 1 - j.val).factorial : ℝ)) =
      ∏ j : Fin m, (((m + 1 + p - j.val).factorial : ℝ)) := rfl
  have hprod_den : ∏ j : Fin (m + 1), ((((m + 1 + p) - 1 - j.val).factorial : ℝ)) =
      (p.factorial : ℝ) * ∏ j : Fin m, (((m + p - j.val).factorial : ℝ)) := by
    rw [Fin.prod_univ_castSucc, mul_comm]
    simp only [Fin.val_last, Fin.val_castSucc]
    congr 1
    · congr 2; omega
    · exact Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
  have hprod_ratio : (∏ j : Fin m, (((m + 1 + p - j.val).factorial : ℝ))) /
      ∏ j : Fin m, (((m + p - j.val).factorial : ℝ)) =
      ∏ j : Fin m, (((m + 1 + p - j.val : ℕ) : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsub : m + 1 + p - j.val = (m + p - j.val) + 1 := by have := j.isLt; omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  have htelesc : (∏ j : Fin m, (((m + 1 + p - j.val : ℕ) : ℝ))) * ((p + 1).factorial : ℝ) =
      ((m + 1 + p).factorial : ℝ) := by
    clear hpi hprod_num hprod_den hprod_ratio hpi_exp
    induction m with
    | zero => simp [add_comm]
    | succ k ih =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
      have hshift : ∏ i : Fin k, (((k + 1 + 1 + p - (i.val + 1) : ℕ) : ℝ)) =
          ∏ i : Fin k, (((k + 1 + p - i.val : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by congr 1; omega
      rw [hshift, mul_assoc, ih, show k + 1 + 1 + p = (k + 1 + p) + 1 by omega,
        Nat.factorial_succ, Nat.cast_mul]
  have hm_prod : ∏ j : Fin m, (((m + 1 + p - j.val : ℕ) : ℝ)) =
      ((m + 1 + p).factorial : ℝ) / ((p + 1).factorial : ℝ) :=
    (eq_div_iff (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne').mpr htelesc
  have hpi_ne : Real.pi ^ ((m + 1) * m / 2) ≠ 0 := (pow_pos Real.pi_pos _).ne'
  rw [hprod_num, hprod_den]
  calc (Real.pi ^ m / (m.factorial : ℝ)) *
        (Real.pi ^ (m * (m - 1) / 2) * ∏ j : Fin m, (((m + 1 + p - j.val).factorial : ℝ))) /
        (Real.pi ^ ((m + 1) * m / 2) *
          ((p.factorial : ℝ) * ∏ j : Fin m, (((m + p - j.val).factorial : ℝ))))
      = (Real.pi ^ m * Real.pi ^ (m * (m - 1) / 2) / Real.pi ^ ((m + 1) * m / 2)) *
          ((∏ j : Fin m, (((m + 1 + p - j.val).factorial : ℝ))) /
            ∏ j : Fin m, (((m + p - j.val).factorial : ℝ))) /
          ((m.factorial : ℝ) * (p.factorial : ℝ)) := by ring
    _ = 1 * (((m + 1 + p).factorial : ℝ) / ((p + 1).factorial : ℝ)) /
          ((m.factorial : ℝ) * (p.factorial : ℝ)) := by
          rw [hpi, div_self hpi_ne, hprod_ratio, hm_prod]
    _ = _ := by ring

/-- **Exact complex Householder marginal formula for the smallest eigenvalue of a standard complex
Wishart matrix.** For any `m p : ℕ` and measurable `g : ℝ → ℝ≥0∞`, the Lebesgue integral of
`g (complexWishartMinEigenvalue W)` under `nonsingularComplexWishartMeasure (m + 1 + p)` factors
as `((m + 1 + p)! / (m! p! (p + 1)!))` times a `λ > 0` integral against the `m × m` complex
Wishart law `nonsingularComplexWishartMeasure (m + 1 + p + 1)`. -/
theorem lintegral_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure_eq {m p : ℕ}
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        g (complexWishartMinEigenvalue W)
        ∂(nonsingularComplexWishartMeasure (m + 1 + p)) =
      ENNReal.ofReal (((m + 1 + p).factorial : ℝ) /
        ((m.factorial : ℝ) * (p.factorial : ℝ) * ((p + 1).factorial : ℝ))) *
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        g lam * ENNReal.ofReal (lam ^ p * Real.exp (-lam)) *
          ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) |
              ((B : Matrix (Fin m) (Fin m) ℂ) - (lam : ℂ) • 1).PosDef},
            ENNReal.ofReal (((((B : Matrix (Fin m) (Fin m) ℂ) -
              (lam : ℂ) • 1).det.re) ^ 2) /
              ((B : Matrix (Fin m) (Fin m) ℂ).det.re) ^ 2)
            ∂(nonsingularComplexWishartMeasure (m + 1 + p + 1)) := by
  set ν : ℕ := m + 1 + p
  rw [lintegral_cHouse_pullback ν hg]
  set C1 : ℝ := Real.pi ^ ((m + 1) * m / 2) *
    ∏ j : Fin (m + 1), ((ν - 1 - j.val).factorial : ℝ)
  set C2 : ℝ := Real.pi ^ (m * (m - 1) / 2) *
    ∏ j : Fin m, (((ν + 1) - 1 - j.val).factorial : ℝ)
  have hC1 : 0 < C1 := mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun _ _ ↦ by positivity)
  have hC2 : 0 < C2 := mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun _ _ ↦ by positivity)
  let H : ℝ → Herm m → ℝ≥0∞ := fun lam B ↦
    {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef}.indicator
      (fun B ↦ ENNReal.ofReal (((((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2) /
        ((B : CMat m).det.re) ^ 2)) B * nonsingularComplexWishartPDF (ν + 1) B
  have hH_meas : Measurable (Function.uncurry H) := (measurable_cDet_sub_div_det m).mul
    ((measurable_nonsingularComplexWishartPDF m (ν + 1)).comp measurable_snd)
  let f : ℝ → ℝ≥0∞ := fun lam ↦ g lam * ENNReal.ofReal (lam ^ p * Real.exp (-lam))
  have hf_meas : Measurable f :=
    hg.mul (((measurable_id.pow_const p).mul
      (Real.measurable_exp.comp measurable_id.neg)).ennreal_ofReal)
  rw [setLIntegral_congr_fun (measurableSet_cHouseDomain m) (fun _ hq ↦
      cHouse_integrand_eq g hq), ← lintegral_indicator (measurableSet_cHouseDomain m)]
  have hind : ∀ q : ℝ × (Fin m → ℂ) × Herm m, (cHouseDomain m).indicator (fun q ↦
        ENNReal.ofReal (C2 / C1) * f q.1 *
          (ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
            H q.1 q.2.2)) q =
      ENNReal.ofReal (C2 / C1) * (Set.Ioi (0 : ℝ)).indicator f q.1 *
        (ENNReal.ofReal ((1 + ∑ j : Fin m, Complex.normSq (q.2.1 j)) ^ (-(m + 1 : ℝ))) *
          H q.1 q.2.2) := by
    rintro ⟨lam, y, B⟩
    by_cases h1 : 0 < lam
    · by_cases h2 : ((B : CMat m) - (lam : ℂ) • 1).PosDef
      · have hmem : (lam, y, B) ∈ cHouseDomain m := mem_cHouseDomain_iff.mpr ⟨h1, h2⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.mpr h1)]
      · have hnmem : (lam, y, B) ∉ cHouseDomain m := fun h ↦ h2 (mem_cHouseDomain_iff.mp h).2
        have hH0 : H lam B = 0 := by
          change _ * _ = 0
          rw [Set.indicator_of_notMem
            (show B ∉ {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef} from h2), zero_mul]
        rw [Set.indicator_of_notMem hnmem, hH0, mul_zero, mul_zero]
    · have hnmem : (lam, y, B) ∉ cHouseDomain m := fun h ↦ h1 (mem_cHouseDomain_iff.mp h).1
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem h1, mul_zero, zero_mul]
  rw [lintegral_congr hind, lintegral_cHouse_tonelli ENNReal.ofReal_ne_top hf_meas hH_meas,
    ← ENNReal.ofReal_mul (div_nonneg hC2.le hC1.le),
    show C2 / C1 * (Real.pi ^ m / (m.factorial : ℝ)) =
        (Real.pi ^ m / (m.factorial : ℝ)) * C2 / C1 by ring,
    cHouse_const_eq m p]
  have hB : ∀ lam : ℝ, ∫⁻ B, H lam B ∂hermitianLebesgue m =
      ∫⁻ B in {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef},
        ENNReal.ofReal (((((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2) /
          ((B : CMat m).det.re) ^ 2)
        ∂(nonsingularComplexWishartMeasure (ν + 1)) := fun lam ↦ by
    have hcast : ∀ B : Herm m, ((B : CMat m) - (lam : ℂ) • 1) =
        ((B - lam • (⟨1, Matrix.isHermitian_one⟩ : Herm m) : Herm m) : CMat m) := fun B ↦ by
      ext; simp [Complex.real_smul]
    have hms : MeasurableSet {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef} := by
      have heqS : {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef} =
          (fun B : Herm m ↦ B - lam • (⟨1, Matrix.isHermitian_one⟩ : Herm m)) ⁻¹'
            {B : Herm m | (B : CMat m).PosDef} := by
        ext B; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hcast]
      rw [heqS]
      exact ((isOpen_posDefHermMat m).preimage
        (continuous_id.sub continuous_const)).measurableSet
    rw [nonsingularComplexWishartMeasure_def, ← lintegral_indicator hms]
    exact (lintegral_congr fun B ↦ mul_comm _ _).trans (lintegral_withDensity_eq_lintegral_mul
      (hermitianLebesgue m) (measurable_nonsingularComplexWishartPDF m (ν + 1))
      ((measurable_cDet_sub_div_det m).comp
        ((measurable_const : Measurable fun _ : Herm m ↦ lam).prodMk measurable_id))).symm
  simp_rw [hB]; rfl

/-! ### 2. Edelman lower-tail and inverse smallest-eigenvalue moment bounds -/

private lemma cDet_sub_smul_div_det_le_one {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {B : Herm m} (hB : (B : CMat m).PosDef) (hBlam : ((B : CMat m) - (lam : ℂ) • 1).PosDef) :
    ((((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2) / ((B : CMat m).det.re) ^ 2 ≤ 1 := by
  let hH := isHermitian_coe_herm B
  let U : CMat m := (hH.eigenvectorUnitary : CMat m)
  let β : Fin m → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.2
  have hspec : (B : CMat m) = U * Matrix.diagonal (fun i ↦ (β i : ℂ)) * Uᴴ := by
    change (B : CMat m) = (hH.eigenvectorUnitary : CMat m) *
      Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * (hH.eigenvectorUnitary : CMat m)ᴴ
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hBsub : (B : CMat m) - (lam : ℂ) • 1 =
      U * Matrix.diagonal (fun i ↦ ((β i - lam : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (lam : ℂ) • (1 : CMat m) = U * Matrix.diagonal (fun _ ↦ (lam : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
      show Matrix.diagonal (fun i ↦ (β i : ℂ)) - Matrix.diagonal (fun _ ↦ (lam : ℂ)) =
        Matrix.diagonal (fun i ↦ ((β i - lam : ℝ) : ℂ)) by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]]
  have hβ_pos : ∀ i, 0 < β i := hB.eigenvalues_pos
  have hβ_gt : ∀ i, lam < β i := fun i ↦ by
    let v : Fin m → ℂ := ⇑(hH.eigenvectorBasis i)
    have hv1 : star v ⬝ᵥ v = 1 := by
      have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hsum : (star v ⬝ᵥ v) = ((∑ j : Fin m, ‖hH.eigenvectorBasis i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, hsq, Complex.ofReal_one]
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hpos := hBlam.re_dotProduct_pos hv0
    have hBv : star v ⬝ᵥ ((B : CMat m) *ᵥ v) = (β i : ℂ) := by
      have hev := hH.mulVec_eigenvectorBasis i
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hev
      change star v ⬝ᵥ ((B : CMat m) *ᵥ v) = _
      rw [show (B : CMat m) *ᵥ v = (β i : ℂ) • v from hev, dotProduct_smul, smul_eq_mul,
        hv1, mul_one]
    rw [Matrix.sub_mulVec, dotProduct_sub, hBv, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hv1, smul_eq_mul, mul_one, RCLike.re_to_complex, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re] at hpos
    linarith
  have hU_det : Complex.normSq (U.det * (Uᴴ).det) = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one, Complex.normSq_one]
  have hdet_B_re : ((B : CMat m).det.re) ^ 2 = (∏ i, β i) ^ 2 := by
    have hdet_eq : (B : CMat m).det = U.det * (∏ i, (β i : ℂ)) * (Uᴴ).det := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have h := congrArg Complex.normSq hdet_eq
    rw [map_mul, map_mul, mul_comm (Complex.normSq U.det), mul_assoc, ← map_mul,
      show U.det * (Uᴴ).det = 1 by rw [← Matrix.det_mul, hUU, Matrix.det_one],
      map_one, mul_one] at h
    have hB_im : (B : CMat m).det.im = 0 := by
      have hc := Matrix.det_conjTranspose (B : CMat m)
      rw [(isHermitian_coe_herm B).eq] at hc
      have him := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have hprod_eq : (∏ i : Fin m, (β i : ℂ)) = ((∏ i : Fin m, β i : ℝ) : ℂ) := by
      simp [Complex.ofReal_prod]
    rw [Complex.normSq_apply, hB_im, mul_zero, add_zero, ← sq, hprod_eq, Complex.normSq_ofReal,
      ← sq] at h
    exact h
  have hdet_sub_re : (((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2 = (∏ i, (β i - lam)) ^ 2 := by
    have hdet_eq : ((B : CMat m) - (lam : ℂ) • 1).det =
        U.det * (∏ i, ((β i - lam : ℝ) : ℂ)) * (Uᴴ).det := by
      rw [hBsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have h := congrArg Complex.normSq hdet_eq
    rw [map_mul, map_mul, mul_comm (Complex.normSq U.det), mul_assoc, ← map_mul,
      show U.det * (Uᴴ).det = 1 by rw [← Matrix.det_mul, hUU, Matrix.det_one],
      map_one, mul_one] at h
    have hS_herm : ((B : CMat m) - (lam : ℂ) • 1).IsHermitian :=
      (isHermitian_coe_herm B).sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
    have hS_im : ((B : CMat m) - (lam : ℂ) • 1).det.im = 0 := by
      have hc := Matrix.det_conjTranspose ((B : CMat m) - (lam : ℂ) • 1)
      rw [hS_herm.eq] at hc
      have him := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have hprod_eq : (∏ i : Fin m, ((β i - lam : ℝ) : ℂ)) =
        ((∏ i : Fin m, (β i - lam) : ℝ) : ℂ) := by simp [Complex.ofReal_prod]
    rw [Complex.normSq_apply, hS_im, mul_zero, add_zero, ← sq, hprod_eq, Complex.normSq_ofReal,
      ← sq] at h
    exact h
  rw [hdet_sub_re, hdet_B_re, ← div_pow]
  have hdiv_nn : 0 ≤ (∏ i : Fin m, (β i - lam)) / ∏ i : Fin m, β i :=
    div_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hβ_gt i).le)
      (Finset.prod_nonneg fun i _ ↦ (hβ_pos i).le)
  have hdiv_le : (∏ i : Fin m, (β i - lam)) / ∏ i : Fin m, β i ≤ 1 := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_le_one₀
      (fun i _ ↦ div_nonneg (sub_nonneg.mpr (hβ_gt i).le) (hβ_pos i).le)
      (fun i _ ↦ div_le_one_of_le₀ (by linarith) (hβ_pos i).le)
  exact pow_le_one₀ hdiv_nn hdiv_le

private lemma lintegral_Ioo_pow_eq {L : ℝ} (hL : 0 < L) (q : ℕ) :
    ∫⁻ lam in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (lam ^ q) =
      ENNReal.ofReal (L ^ (q + 1) / ((q : ℝ) + 1)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ q) (Set.Ioc 0 L) volume :=
    (continuous_id.pow q).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 L)] fun x : ℝ ↦ x ^ q :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ pow_nonneg hx.1.le q
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hL.le,
    integral_pow, zero_pow (Nat.succ_ne_zero q), sub_zero]

private lemma measure_complexWishartMinEigenvalue_lt_le_exact {k p : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    nonsingularComplexWishartMeasure (k + p) (k := k) {W | complexWishartMinEigenvalue W < ε} ≤
      ENNReal.ofReal (((k + p).factorial : ℝ) /
        (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ)) *
        ε ^ (p + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hμ_eq : nonsingularComplexWishartMeasure (m + 1 + p) (k := m + 1)
        {W | complexWishartMinEigenvalue W < ε} =
      ∫⁻ W : Herm (m + 1),
        (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (complexWishartMinEigenvalue W)
        ∂nonsingularComplexWishartMeasure (m + 1 + p) := by
    change nonsingularComplexWishartMeasure (m + 1 + p)
      (complexWishartMinEigenvalue ⁻¹' Set.Iio ε) = _
    rw [← lintegral_indicator_one
      (measurableSet_Iio.preimage (measurable_complexWishartMinEigenvalue (m + 1)))]
    exact lintegral_congr fun W ↦ by by_cases h : complexWishartMinEigenvalue W < ε <;> simp [h]
  rw [hμ_eq, lintegral_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure_eq
      (measurable_const.indicator measurableSet_Iio)]
  have : IsProbabilityMeasure (nonsingularComplexWishartMeasure (m + 1 + p + 1) (k := m)) :=
    isProbabilityMeasure_nonsingularComplexWishartMeasure (by omega)
  have hinner_le : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ∫⁻ B in {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef},
        ENNReal.ofReal (((((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2) /
          ((B : CMat m).det.re) ^ 2)
        ∂(nonsingularComplexWishartMeasure (m + 1 + p + 1)) ≤ 1 := fun lam (hlam : 0 < lam) ↦ by
    have hcast : ∀ B : Herm m, ((B : CMat m) - (lam : ℂ) • 1) =
        ((B - lam • (⟨1, Matrix.isHermitian_one⟩ : Herm m) : Herm m) : CMat m) := fun B ↦ by
      ext; simp [Complex.real_smul]
    have hms : MeasurableSet {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef} := by
      have heqS : {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef} =
          (fun B : Herm m ↦ B - lam • (⟨1, Matrix.isHermitian_one⟩ : Herm m)) ⁻¹'
            {B : Herm m | (B : CMat m).PosDef} := by
        ext B; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hcast]
      rw [heqS]
      exact ((isOpen_posDefHermMat m).preimage
        (continuous_id.sub continuous_const)).measurableSet
    calc _ ≤ ∫⁻ _B in {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef}, (1 : ℝ≥0∞)
            ∂(nonsingularComplexWishartMeasure (m + 1 + p + 1)) := by
          refine setLIntegral_mono_ae' hms ?_
          filter_upwards [ae_posDef_nonsingularComplexWishartMeasure m (m + 1 + p + 1)]
            with B hB hBlam
          exact (ENNReal.ofReal_le_ofReal (cDet_sub_smul_div_det_le_one hlam hB hBlam)).trans_eq
            ENNReal.ofReal_one
      _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one
  have hlam_bound : ∫⁻ lam in Set.Ioi (0 : ℝ),
        (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
          ENNReal.ofReal (lam ^ p * Real.exp (-lam)) *
          ∫⁻ B in {B : Herm m | ((B : CMat m) - (lam : ℂ) • 1).PosDef},
            ENNReal.ofReal (((((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2) /
              ((B : CMat m).det.re) ^ 2)
            ∂(nonsingularComplexWishartMeasure (m + 1 + p + 1)) ≤
      ENNReal.ofReal (ε ^ (p + 1) / ((p : ℝ) + 1)) := by
    calc _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ),
            (Set.Iio ε).indicator (fun lam ↦ ENNReal.ofReal (lam ^ p)) lam := by
          refine setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ ?_
          have hlam0 : 0 < lam := hlam
          by_cases hlt : lam < ε
          · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), one_mul]
            calc _ ≤ ENNReal.ofReal (lam ^ p * Real.exp (-lam)) * 1 := by
                  gcongr; exact hinner_le lam hlam
              _ ≤ ENNReal.ofReal (lam ^ p) := by
                  rw [mul_one]; exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
                    (pow_nonneg hlam0.le p) (Real.exp_le_one_iff.mpr (by linarith)))
          · simp [Set.indicator_of_notMem (fun h ↦ hlt (Set.mem_Iio.mp h))]
      _ = ∫⁻ lam in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (lam ^ p) := by
          rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            show Set.Iio ε ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 ε by ext x; simp [and_comm]]
      _ = ENNReal.ofReal (ε ^ (p + 1) / ((p : ℝ) + 1)) := lintegral_Ioo_pow_eq hε p
  calc _ ≤ ENNReal.ofReal (((m + 1 + p).factorial : ℝ) /
            ((m.factorial : ℝ) * (p.factorial : ℝ) * ((p + 1).factorial : ℝ))) *
          ENNReal.ofReal (ε ^ (p + 1) / ((p : ℝ) + 1)) := by gcongr
    _ = ENNReal.ofReal (((m + 1 + p).factorial : ℝ) /
          ((((m + 1) - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ)) *
          ε ^ (p + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hfac : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * (p.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        rw [show m + 1 - 1 = m by omega, hfac]
        have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
        have hfacp : (p.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        have hfacm : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        field_simp [hp1_ne, hfacp, hfacm]

private lemma complexWishart_prefactor_le {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    ((k + p).factorial : ℝ) /
        (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ)) ≤
      (2 * Real.pi * ((p : ℝ) + 1))⁻¹ *
        ((Real.exp 1) ^ 2 * ((k : ℝ) + (p : ℝ) / 2) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hst := Stirling.le_factorial_stirling (p + 1); push_cast at hst
  have hst_sq : (2 * Real.pi * ((p : ℝ) + 1)) * (((p : ℝ) + 1) / Real.exp 1) ^ (2 * (p + 1)) ≤
      ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ) := by
    have hsq := mul_self_le_mul_self (by positivity) hst
    have hsq1 : (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1))) ^ 2 = 2 * Real.pi * ((p : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    calc (2 * Real.pi * ((p : ℝ) + 1)) * (((p : ℝ) + 1) / Real.exp 1) ^ (2 * (p + 1))
        = (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1))) ^ 2 *
            ((((p : ℝ) + 1) / Real.exp 1) ^ (p + 1)) ^ 2 := by
            rw [hsq1, ← pow_mul']
      _ = (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)) * (((p : ℝ) + 1) / Real.exp 1) ^ (p + 1)) *
            (Real.sqrt (2 * Real.pi * ((p : ℝ) + 1)) *
              (((p : ℝ) + 1) / Real.exp 1) ^ (p + 1)) := by ring
      _ ≤ _ := hsq
  have hrise : ((k + p).factorial : ℝ) / ((k - 1).factorial : ℝ) ≤
      ((k : ℝ) + (p : ℝ) / 2) ^ (p + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 1 - 1 = m by omega]
    have hprod : ((m + 1 + p).factorial : ℝ) / (m.factorial : ℝ) =
        ∏ j : Fin (p + 1), ((m + 1 : ℝ) + (j : ℝ)) := by
      clear hkpos hp1 hst hst_sq
      induction p with
      | zero =>
        simp only [add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [Fin.prod_univ_one]; simp only [Fin.val_zero, Nat.cast_zero, add_zero]
        exact mul_div_cancel_right₀ ((m : ℝ) + 1) (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
      | succ q ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih, show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, Nat.factorial_succ,
          Nat.cast_mul]
        push_cast; ring
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (p + 1))), (0 : ℝ) ≤ (m + 1 : ℝ) + (j : ℝ) :=
      fun _ _ ↦ by positivity
    have ham := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin (p + 1)))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ (m + 1 : ℝ) + (j : ℝ)) (fun _ _ ↦ zero_le_one)
      (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_one]
        positivity) hnn
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at ham
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg hnn) _) ham
      (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)
    rw [← Real.rpow_mul (Finset.prod_nonneg hnn), inv_mul_cancel₀ hp1.ne', Real.rpow_one] at hpow
    nth_rw 2 [show ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) by push_cast; rfl] at hpow
    rw [Real.rpow_natCast] at hpow
    have havg : (∑ j : Fin (p + 1), ((m + 1 : ℝ) + (j : ℝ))) / ((p : ℝ) + 1) =
        ((m + 1 : ℕ) : ℝ) + (p : ℝ) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, show ∑ j : Fin (p + 1), (j : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 by
          have hs : (∑ j : Fin (p + 1), j.val) * 2 = p * (p + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ n) (p + 1), Finset.sum_range_id_mul_two]
            simp [mul_comm]
          have hsr := congrArg ((↑) : ℕ → ℝ) hs
          push_cast at hsr; linarith]
      push_cast; field_simp [hp1.ne']
    rw [havg] at hpow
    exact hprod ▸ hpow
  calc ((k + p).factorial : ℝ) /
        (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ))
      = (((k + p).factorial : ℝ) / ((k - 1).factorial : ℝ)) /
          (((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ)) := by ring
    _ ≤ ((k : ℝ) + (p : ℝ) / 2) ^ (p + 1) /
          ((2 * Real.pi * ((p : ℝ) + 1)) * (((p : ℝ) + 1) / Real.exp 1) ^ (2 * (p + 1))) :=
        div_le_div₀ (by positivity) hrise (by positivity) hst_sq
    _ = (2 * Real.pi * ((p : ℝ) + 1))⁻¹ *
          ((Real.exp 1) ^ 2 * ((k : ℝ) + (p : ℝ) / 2) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
        field_simp [(by positivity : 0 < 2 * Real.pi * ((p : ℝ) + 1)).ne',
          (pow_pos hp1 (2 * (p + 1))).ne', (pow_pos (Real.exp_pos 1) (2 * (p + 1))).ne']

/-- **Edelman smallest-eigenvalue lower-tail bound (`ε` form) for complex Wishart matrices.**
For all `k ≥ 1`, `p : ℕ`, and `ε > 0`,
`P(W ≻ 0 ∧ λ_min(W) < ε) ≤ (e ^ 2 * (k + p) / (p + 1) ^ 2 * ε) ^ (p + 1)`. -/
theorem measureReal_complexWishartMinEigenvalue_lt_le_pow {k p : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    (nonsingularComplexWishartMeasure (k + p) (k := k)).real
        {W | (W : Matrix (Fin k) (Fin k) ℂ).PosDef ∧ complexWishartMinEigenvalue W < ε} ≤
      ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2 * ε) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hinv1 : (2 * Real.pi * ((p : ℝ) + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
  have hpref : ((k + p).factorial : ℝ) /
        (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ)) ≤
      ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) := by
    calc _ ≤ (2 * Real.pi * ((p : ℝ) + 1))⁻¹ *
            ((Real.exp 1) ^ 2 * ((k : ℝ) + (p : ℝ) / 2) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) :=
          complexWishart_prefactor_le hk p
      _ ≤ 1 * ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) p]
      _ = _ := one_mul _
  have hsub : {W : Herm k | (W : CMat k).PosDef ∧ complexWishartMinEigenvalue W < ε} ⊆
      {W | complexWishartMinEigenvalue W < ε} := fun _ h ↦ h.2
  have hbound : nonsingularComplexWishartMeasure (k + p) (k := k)
        {W | (W : CMat k).PosDef ∧ complexWishartMinEigenvalue W < ε} ≤
      ENNReal.ofReal (((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2 * ε) ^ (p + 1)) := by
    calc _ ≤ nonsingularComplexWishartMeasure (k + p) (k := k)
            {W | complexWishartMinEigenvalue W < ε} := measure_mono hsub
      _ ≤ ENNReal.ofReal (((k + p).factorial : ℝ) /
            (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ)) *
            ε ^ (p + 1)) := measure_complexWishartMinEigenvalue_lt_le_exact hk hε
      _ ≤ _ := by
          rw [mul_pow]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpref (by positivity))
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
    ENNReal.ofReal_ne_top).mpr hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- **Edelman smallest-eigenvalue lower-tail bound (`t` form) for complex Wishart matrices.**
For all `k ≥ 1`, `p : ℕ`, and `t > 0`,
`P(W ≻ 0 ∧ λ_min(W) < ((p + 1) / (e * √(k + p))) ^ 2 * t⁻¹) ≤ t ^ (-(p + 1))`. -/
theorem measureReal_complexWishartMinEigenvalue_lt_le {k p : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    (nonsingularComplexWishartMeasure (k + p) (k := k)).real
        {W | (W : Matrix (Fin k) (Fin k) ℂ).PosDef ∧
          complexWishartMinEigenvalue W <
            (((p : ℝ) + 1) / (Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2 / t} ≤
      t ^ (-((p : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set eps : ℝ := (((p : ℝ) + 1) / (Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2 / t
  have heps : 0 < eps := by positivity
  refine (measureReal_complexWishartMinEigenvalue_lt_le_pow (p := p) hk heps).trans_eq ?_
  have hsq : Real.sqrt ((k : ℝ) + p) ^ 2 = (k : ℝ) + p := Real.sq_sqrt (by positivity)
  have h1 : (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2 * eps = t⁻¹ := by
    simp only [eps, div_pow, mul_pow, hsq]
    field_simp [(Real.exp_pos 1).ne', show (k : ℝ) + p ≠ 0 by positivity,
      show (p : ℝ) + 1 ≠ 0 by positivity, ht.ne']
  rw [h1, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le]; push_cast; rfl

private lemma lintegral_inv_complexWishartMinEigenvalue_le_exact {k p : ℕ} (hk : 1 ≤ k)
    (hp : 1 ≤ p) :
    ∫⁻ W : Herm k, ENNReal.ofReal (complexWishartMinEigenvalue W)⁻¹
        ∂nonsingularComplexWishartMeasure (k + p) ≤
      ENNReal.ofReal ((((p : ℝ) + 1) / (p : ℝ)) *
        (((k + p).factorial : ℝ) /
          (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) *
            ((p + 1).factorial : ℝ))) ^ (1 / ((p : ℝ) + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  set μ := nonsingularComplexWishartMeasure ((m + 1) + p) (k := m + 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nonsingularComplexWishartMeasure (by omega)
  set A : ℝ := ((m + 1 + p).factorial : ℝ) /
      ((((m + 1) - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ))
  have hA : 0 < A := by positivity
  set c0 : ℝ := A ^ (1 / ((p : ℝ) + 1))
  have hc0 : 0 < c0 := Real.rpow_pos_of_pos hA _
  have hnn : 0 ≤ᵐ[μ] fun W ↦ (complexWishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularComplexWishartMeasure (m + 1) ((m + 1) + p)).mono fun _ hW ↦
      inv_nonneg.mpr (complexWishartMinEigenvalue_pos hW).le
  rw [lintegral_eq_lintegral_meas_lt μ hnn
      ((measurable_complexWishartMinEigenvalue (m + 1)).inv).aemeasurable,
    (Set.Ioc_union_Ioi_eq_Ioi hc0.le).symm,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have hpart1 : ∫⁻ x in Set.Ioc (0 : ℝ) c0, μ {W | x < (complexWishartMinEigenvalue W)⁻¹} ≤
      ENNReal.ofReal c0 :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  have hpart2 : ∫⁻ x in Set.Ioi c0, μ {W | x < (complexWishartMinEigenvalue W)⁻¹} ≤
      ENNReal.ofReal ((1 / (p : ℝ)) * c0) := by
    have htail : ∀ x ∈ Set.Ioi c0, μ {W | x < (complexWishartMinEigenvalue W)⁻¹} ≤
        ENNReal.ofReal (A * x ^ (-((p : ℝ) + 1))) := fun x hx ↦ by
      have hx0 : 0 < x := hc0.trans hx
      have hsub : {W : Herm (m + 1) | x < (complexWishartMinEigenvalue W)⁻¹} ⊆
          {W | complexWishartMinEigenvalue W < x⁻¹} := fun W hW ↦
        (lt_inv_comm₀ hx0 (inv_pos.mp (hx0.trans hW))).mp hW
      calc _ ≤ μ {W | complexWishartMinEigenvalue W < x⁻¹} := measure_mono hsub
        _ ≤ ENNReal.ofReal (A * (x⁻¹) ^ (p + 1)) :=
            measure_complexWishartMinEigenvalue_lt_le_exact (Nat.succ_pos m) (inv_pos.mpr hx0)
        _ = ENNReal.ofReal (A * x ^ (-((p : ℝ) + 1))) := by
            rw [← Real.rpow_natCast (x⁻¹), Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
            push_cast; rfl
    calc _ ≤ ∫⁻ x in Set.Ioi c0, ENNReal.ofReal (A * x ^ (-((p : ℝ) + 1))) :=
          setLIntegral_mono' measurableSet_Ioi htail
      _ = ENNReal.ofReal A * ∫⁻ x in Set.Ioi c0, ENNReal.ofReal (x ^ (-((p : ℝ) + 1))) := by
          simp_rw [ENNReal.ofReal_mul hA.le]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal ((1 / (p : ℝ)) * c0) := by
          have hexp : -((p : ℝ) + 1) < -1 := by linarith
          have hnn_x : 0 ≤ᵐ[volume.restrict (Set.Ioi c0)] fun x : ℝ ↦ x ^ (-((p : ℝ) + 1)) :=
            (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ Real.rpow_nonneg (hc0.trans hx).le _
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp hc0) hnn_x,
            integral_Ioi_rpow_of_lt hexp hc0, ← ENNReal.ofReal_mul hA.le]
          congr 1
          rw [show c0 ^ (-((p : ℝ) + 1) + 1) = A⁻¹ * c0 by
              simp only [c0]; rw [← Real.rpow_mul hA.le, ← Real.rpow_neg_one A, ← Real.rpow_add hA]
              congr 1; field_simp [show (p : ℝ) + 1 ≠ 0 by linarith],
            show -((p : ℝ) + 1) + 1 = -(p : ℝ) by ring]
          field_simp [hA.ne', hp_pos.ne']
  calc _ ≤ ENNReal.ofReal c0 + ENNReal.ofReal ((1 / (p : ℝ)) * c0) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((((p : ℝ) + 1) / (p : ℝ)) * c0) := by
        rw [← ENNReal.ofReal_add hc0.le (by positivity)]; congr 1; field_simp [hp_pos.ne']

/-- For `k ≥ 1` and `p ≥ 1`, `(complexWishartMinEigenvalue W)⁻¹` is integrable under the standard
nonsingular complex Wishart law `nonsingularComplexWishartMeasure (k + p)`. -/
theorem integrable_inv_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Integrable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) ↦
        (complexWishartMinEigenvalue W)⁻¹)
      (nonsingularComplexWishartMeasure (k + p)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hnn : 0 ≤ᵐ[nonsingularComplexWishartMeasure (m + 1 + p) (k := m + 1)]
      fun W ↦ (complexWishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularComplexWishartMeasure (m + 1) (m + 1 + p)).mono fun _ hW ↦
      inv_nonneg.mpr (complexWishartMinEigenvalue_pos hW).le
  refine ⟨((measurable_complexWishartMinEigenvalue (m + 1)).inv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  exact lt_of_le_of_lt (lintegral_inv_complexWishartMinEigenvalue_le_exact (Nat.succ_pos m) hp)
    ENNReal.ofReal_lt_top

/-- **Stirling + AM--GM inverse smallest-eigenvalue moment bound for complex Wishart matrices.**
For all `k ≥ 1` and `p ≥ 1`, the expectation of `(complexWishartMinEigenvalue W)⁻¹` under
`nonsingularComplexWishartMeasure (k + p)` is bounded above by `e ^ 2 * (k + p) / (p * (p + 1))`. -/
theorem integral_inv_complexWishartMinEigenvalue_le {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ),
        (complexWishartMinEigenvalue W)⁻¹ ∂nonsingularComplexWishartMeasure (k + p) ≤
      (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) * ((p : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hnn : 0 ≤ᵐ[nonsingularComplexWishartMeasure (k + p) (k := k)]
      fun W ↦ (complexWishartMinEigenvalue W)⁻¹ :=
    (ae_posDef_nonsingularComplexWishartMeasure k (k + p)).mono fun _ hW ↦
      inv_nonneg.mpr (by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        exact (complexWishartMinEigenvalue_pos hW).le)
  set A : ℝ := ((k + p).factorial : ℝ) /
      (((k - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((p + 1).factorial : ℝ))
  have hA : 0 < A := by positivity
  have hle_exact := lintegral_inv_complexWishartMinEigenvalue_le_exact hk hp
  have hofReal : ENNReal.ofReal (∫ W : Herm k, (complexWishartMinEigenvalue W)⁻¹
        ∂nonsingularComplexWishartMeasure (k + p)) =
      ∫⁻ W : Herm k, ENNReal.ofReal (complexWishartMinEigenvalue W)⁻¹
        ∂nonsingularComplexWishartMeasure (k + p) :=
    ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_complexWishartMinEigenvalue_nonsingularComplexWishartMeasure hk hp) hnn
  have hstep1 : ∫ W : Herm k, (complexWishartMinEigenvalue W)⁻¹
        ∂nonsingularComplexWishartMeasure (k + p) ≤
      (((p : ℝ) + 1) / (p : ℝ)) * A ^ (1 / ((p : ℝ) + 1)) := by
    rw [← hofReal] at hle_exact
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_exact
  have hpref : A ≤ ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) := by
    have hinv1 : (2 * Real.pi * ((p : ℝ) + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    calc A ≤ (2 * Real.pi * ((p : ℝ) + 1))⁻¹ *
            ((Real.exp 1) ^ 2 * ((k : ℝ) + (p : ℝ) / 2) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) :=
          complexWishart_prefactor_le hk p
      _ ≤ 1 * ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2) ^ (p + 1) := by
          gcongr; linarith
      _ = _ := one_mul _
  have hA_rpow : A ^ (1 / ((p : ℝ) + 1)) ≤
      (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2 := by
    have hr := Real.rpow_le_rpow hA.le hpref (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) + 1))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at hr
  calc ∫ W : Herm k, (complexWishartMinEigenvalue W)⁻¹
          ∂nonsingularComplexWishartMeasure (k + p)
      ≤ (((p : ℝ) + 1) / (p : ℝ)) * A ^ (1 / ((p : ℝ) + 1)) := hstep1
    _ ≤ (((p : ℝ) + 1) / (p : ℝ)) *
          ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) ^ 2) := by gcongr
    _ = (Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) * ((p : ℝ) + 1)) := by
        field_simp [hp_pos.ne', hp1_pos.ne']

end ProbabilityTheory
