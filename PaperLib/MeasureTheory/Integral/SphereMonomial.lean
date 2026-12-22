/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Complex Sphere Monomial Integrals, $L^p$ Limits, Moment Convergence, and Polar-Simplex Bounds

This module develops normalized surface integration and exact monomial Beta formulas on the complex
unit sphere $S^{2n-1} \subset \mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`), Bochner $L^p \to L^\infty$
norm convergence on finite measure spaces, Weierstrass and Lagrange-interpolation criteria for weak
convergence and support-extremum convergence of compactly supported real measures from moments and
shifted norms, and multivariate complex polar-simplex volume bounds for simple-normal-crossing
polydisc fiber slices.

## Main declarations

- `MeasureTheory.complexSphereMeasure`, `MeasureTheory.isProbabilityMeasure_complexSphereMeasure`,
  `MeasureTheory.instIsProbabilityMeasureComplexSphereMeasure`,
  `MeasureTheory.volume_toSphere_complex_univ`, `MeasureTheory.integral_complexSphereMeasure`,
  `MeasureTheory.integral_complex_norm_even_pow_mul_exp_neg_norm_sq`,
  `MeasureTheory.integrable_complex_norm_even_pow_mul_exp_neg_norm_sq`,
  `MeasureTheory.integral_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq`,
  `MeasureTheory.integrable_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq`,
  `MeasureTheory.integral_complexSphere_monomial`.
- `MeasureTheory.integrable_norm_rpow_of_eLpNormEssSup_ne_top`,
  `MeasureTheory.tendsto_lpNorm_atTop_essSup`.
- `MeasureTheory.tendsto_integral_of_tendsto_moments_of_continuousOn`,
  `MeasureTheory.tendsto_integral_of_tendsto_moments`,
  `MeasureTheory.tendsto_toProbabilityMeasure_of_tendsto_moments`,
  `MeasureTheory.pow_eq_sum_lagrange_abs_sub_even_pow`,
  `MeasureTheory.tendsto_moments_of_tendsto_shifted_even_abs_pow`,
  `MeasureTheory.tendsto_integral_of_tendsto_shifted_even_abs_pow`.
- `MeasureTheory.eLpNormEssSup_sub_const_toReal_eq`,
  `MeasureTheory.eLpNormEssSup_add_radius_toReal_eq`,
  `MeasureTheory.eLpNormEssSup_sub_radius_toReal_eq`,
  `MeasureTheory.tendsto_essSup_of_tendsto_shifted_essSup`,
  `MeasureTheory.tendsto_shifted_essSup_iff_tendsto_essSup_and_essInf`.
- `MeasureTheory.polarSimplexDomain`, `MeasureTheory.sncPolydiscSlice`,
  `MeasureTheory.sncPolydiscSlice_eq_preimage_polarSimplexDomain`,
  `MeasureTheory.measurableSet_polarSimplexDomain`, `MeasureTheory.measurableSet_sncPolydiscSlice`,
  `MeasureTheory.polarSimplexDomain_subset_pi_Icc`,
  `MeasureTheory.polarSimplexDomain_eq_empty_of_pow_lt`, `MeasureTheory.setIntegral_pi_Icc_prod`,
  `MeasureTheory.setIntegral_polarSimplexDomain_prod_le`,
  `MeasureTheory.volume_real_sncPolydiscSlice_eq`, `MeasureTheory.volume_real_sncPolydiscSlice_le`,
  `MeasureTheory.exists_pos_forall_polarSimplexDomain_integral_le`,
  `MeasureTheory.exists_pos_forall_volume_real_sncPolydiscSlice_le`.
- `MeasureTheory.integral_complexSphere_monomial_fin_two_one_zero`,
  `MeasureTheory.integral_complexSphere_monomial_fin_two_one_one`,
  `MeasureTheory.volume_toSphere_complex_univ_fin_two`,
  `MeasureTheory.tendsto_dirac_inv_succ_integral_of_moments_witness`,
  `MeasureTheory.volume_real_sncPolydiscSlice_fin_two_witness`.

## References

* Hassan Issa, Hassan Abbas, Bassam Mourad, *On an integral representation of the normalized
  trace of the $k$-th symmetric tensor power of matrices and some applications*,
  arXiv:2106.01486 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Polynomial Real

namespace MeasureTheory

/-! ### Normalized complex unit sphere measure and exact monomial integrals -/

section ComplexSphereMonomial

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).finrank_eq, Module.finrank_pi_fintype ℝ]
  simp [Complex.finrank_real_complex, Nat.mul_comm]

private lemma nontrivial_euclideanSpace_complex {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_real_euclideanSpace_complex]; omega)

/-- Normalized surface measure on the unit sphere $S^{2n-1} \subset \mathbb{C}^n$, defined by
scaling `volume.toSphere` on `EuclideanSpace ℂ (Fin n)` by the inverse of its total mass. -/
def complexSphereMeasure (n : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere

theorem complexSphereMeasure_def (n : ℕ) :
    complexSphereMeasure n =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := rfl

@[simp, grind =]
theorem complexSphereMeasure_apply (n : ℕ)
    (s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    complexSphereMeasure n s =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ)⁻¹ *
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere s := by
  simp [complexSphereMeasure_def]

@[simp]
theorem complexSphereMeasure_zero : complexSphereMeasure 0 = 0 := by
  have hzero : (volume : Measure (EuclideanSpace ℂ (Fin 0))).toSphere = 0 :=
    (Measure.toSphere_eq_zero_iff volume).mpr inferInstance
  rw [complexSphereMeasure_def, hzero, smul_zero]

/-- For $n > 0$, `complexSphereMeasure n` is a probability measure on $S^{2n-1} \subset
\mathbb{C}^n$. -/
theorem isProbabilityMeasure_complexSphereMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (complexSphereMeasure n) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex hn
  refine ⟨?_⟩
  rw [complexSphereMeasure_apply]
  exact ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)) (measure_ne_top _ _)

/-- Probability-measure instance on `complexSphereMeasure n` whenever `NeZero n`. -/
instance instIsProbabilityMeasureComplexSphereMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (complexSphereMeasure n) :=
  isProbabilityMeasure_complexSphereMeasure (NeZero.pos n)

/-- Exact total surface area $\sigma(S^{2n-1}) = 2 \pi^n / (n - 1)!$ ($n > 0$) for
`volume.toSphere` on `EuclideanSpace ℂ (Fin n)`. -/
theorem volume_toSphere_complex_univ {n : ℕ} (hn : 0 < n) :
    ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ).toReal =
      2 * Real.pi ^ n / ((n - 1).factorial : ℝ) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_real_euclideanSpace_complex]
  have hn_div : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  have hgamma : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hn).symm,
      Real.Gamma_nat_eq_factorial]
  rw [hn_div, Real.rpow_natCast, hgamma, ENNReal.toReal_ofReal (by positivity)]

/-- Bochner integration against `complexSphereMeasure n` ($n > 0$) rescales `volume.toSphere` by
$(n - 1)! / (2 \pi^n)$. -/
theorem integral_complexSphereMeasure {n : ℕ} (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → F) :
    ∫ z, f z ∂(complexSphereMeasure n) =
      (((n - 1).factorial : ℝ) / (2 * Real.pi ^ n)) •
        ∫ z, f z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  rw [complexSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    volume_toSphere_complex_univ hn, inv_div]

/-- Exact one-dimensional complex Gaussian even-power integral:
$\int_{\mathbb{C}} \lVert z \rVert^{2k} e^{-\lVert z \rVert^2} \, \mathrm{d}z = \pi \, k!$. -/
theorem integral_complex_norm_even_pow_mul_exp_neg_norm_sq (k : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) = Real.pi * (k.factorial : ℝ) := by
  have hrw : (fun z : ℂ ↦ ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2)) =
      fun z : ℂ ↦ ‖z‖ ^ ((2 * k : ℕ) : ℝ) * Real.exp (-‖z‖ ^ (2 : ℝ)) := by
    ext z; rw [Real.rpow_natCast, Real.rpow_two]
  rw [hrw, Complex.integral_rpow_mul_exp_neg_rpow (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]),
    show (((2 * k : ℕ) : ℝ) + 2) / 2 = (k : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  ring

/-- Lebesgue integrability of $z \mapsto \lVert z \rVert^{2k} e^{-\lVert z \rVert^2}$ on
$\mathbb{C}$. -/
theorem integrable_complex_norm_even_pow_mul_exp_neg_norm_sq (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2)) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_complex_norm_even_pow_mul_exp_neg_norm_sq]; positivity

/-- Multivariate complex Gaussian monomial integral on `EuclideanSpace ℂ (Fin n)`:
$\int_{\mathbb{C}^n} (\prod_{j=1}^n \lVert z_j \rVert^{2\alpha_j}) e^{-\lVert z \rVert^2} \,
\mathrm{d}z = \pi^n \prod_{j=1}^n \alpha_j!$. -/
theorem integral_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq (n : ℕ) (α : Fin n → ℕ) :
    ∫ z : EuclideanSpace ℂ (Fin n),
        (∏ j : Fin n, ‖z j‖ ^ (2 * α j)) * Real.exp (-‖z‖ ^ 2) =
      Real.pi ^ n * ∏ j : Fin n, ((α j).factorial : ℝ) := by
  have hmp := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin n ↦ ℂ)
  have hfactor (z : EuclideanSpace ℂ (Fin n)) :
      (∏ j : Fin n, ‖z j‖ ^ (2 * α j)) * Real.exp (-‖z‖ ^ 2) =
        ∏ j : Fin n, (‖z.ofLp j‖ ^ (2 * α j) * Real.exp (-‖z.ofLp j‖ ^ 2)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  have hcomp :
      (∫ z : EuclideanSpace ℂ (Fin n),
          ∏ j : Fin n, (‖z.ofLp j‖ ^ (2 * α j) * Real.exp (-‖z.ofLp j‖ ^ 2))) =
        ∫ x : Fin n → ℂ, ∏ j : Fin n, (‖x j‖ ^ (2 * α j) * Real.exp (-‖x j‖ ^ 2)) := by
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding]; rfl
  rw [hcomp, volume_pi, integral_fin_nat_prod_eq_prod
    (fun j (w : ℂ) ↦ ‖w‖ ^ (2 * α j) * Real.exp (-‖w‖ ^ 2))]
  simp_rw [integral_complex_norm_even_pow_mul_exp_neg_norm_sq, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]

/-- Lebesgue integrability of the Gaussian-weighted monomial on `EuclideanSpace ℂ (Fin n)`. -/
theorem integrable_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq (n : ℕ) (α : Fin n → ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      (∏ j : Fin n, ‖z j‖ ^ (2 * α j)) * Real.exp (-‖z‖ ^ 2)) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq]
  have hprod : 0 < ∏ j : Fin n, ((α j).factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α j))
  positivity

/-- Exact monomial integral on $S^{2n-1} \subset \mathbb{C}^n$ ($n > 0$) for `complexSphereMeasure`:
$(n - 1)! (\prod_{j=1}^n \alpha_j!) / (\sum_{j=1}^n \alpha_j + n - 1)!$. -/
theorem integral_complexSphere_monomial {n : ℕ} (hn : 0 < n) (α : Fin n → ℕ) :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ j : Fin n, ‖z.val j‖ ^ (2 * α j)) ∂(complexSphereMeasure n) =
      ((n - 1).factorial : ℝ) * (∏ j : Fin n, ((α j).factorial : ℝ)) /
        (((∑ j : Fin n, α j) + n - 1).factorial : ℝ) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex hn
  set K := ∑ j : Fin n, α j
  set F : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun z ↦ (∏ j : Fin n, ‖z j‖ ^ (2 * α j)) * Real.exp (-‖z‖ ^ 2)
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi F
    (integrable_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq n α)
  rw [integral_euclideanSpace_complex_monomial_mul_exp_neg_norm_sq,
    finrank_real_euclideanSpace_complex] at hpolar
  have hray (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n - 1) • F (r • (u : EuclideanSpace ℂ (Fin n)))) =
        (((K + n - 1).factorial : ℝ) / 2) * ∏ j : Fin n, ‖u.val j‖ ^ (2 * α j) := by
    have hcongr : EqOn
        (fun r : ℝ ↦ r ^ (2 * n - 1) • F (r • (u : EuclideanSpace ℂ (Fin n))))
        (fun r : ℝ ↦ (r ^ (((2 * n - 1) + 2 * K : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ))) *
          ∏ j : Fin n, ‖u.val j‖ ^ (2 * α j)) (Set.Ioi 0) := by
      intro r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      have hprod : (∏ j : Fin n, ‖(r • (u : EuclideanSpace ℂ (Fin n))) j‖ ^ (2 * α j)) =
          r ^ (2 * K) * ∏ j : Fin n, ‖u.val j‖ ^ (2 * α j) := by
        calc (∏ j : Fin n, ‖(r • (u : EuclideanSpace ℂ (Fin n))) j‖ ^ (2 * α j))
            = ∏ j : Fin n, (r ^ (2 * α j) * ‖u.val j‖ ^ (2 * α j)) :=
              Finset.prod_congr rfl fun j _ ↦ by
                rw [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hr0, mul_pow]
          _ = r ^ (2 * K) * ∏ j : Fin n, ‖u.val j‖ ^ (2 * α j) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      simp only [F, smul_eq_mul, hprod, norm_smul, Real.norm_of_nonneg hr0,
        norm_eq_of_mem_sphere u, mul_one, Real.rpow_natCast, Real.rpow_two, pow_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
      integral_rpow_mul_exp_neg_rpow two_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) ((2 * n - 1) + 2 * K)])]
    have harg : ((((2 * n - 1) + 2 * K : ℕ) : ℝ) + 1) / 2 = ((K + n - 1 : ℕ) : ℝ) + 1 := by
      have hreal : (((2 * n - 1) + 2 * K : ℕ) : ℝ) + 1 = 2 * (((K + n - 1 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (show (2 * n - 1) + 2 * K + 1 = 2 * ((K + n - 1) + 1) by omega)
      linarith
    rw [harg, Real.Gamma_nat_eq_factorial]; ring
  simp_rw [hray, integral_const_mul] at hpolar
  rw [integral_complexSphereMeasure hn, smul_eq_mul]
  have hfac_pos : (0 : ℝ) < ((K + n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpi_pos : (0 : ℝ) < Real.pi ^ n := by positivity
  have htoSphere :
      (∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, (∏ j : Fin n, ‖z.val j‖ ^ (2 * α j))
          ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere) =
        2 * Real.pi ^ n * (∏ j : Fin n, ((α j).factorial : ℝ)) / ((K + n - 1).factorial : ℝ) := by
    rw [eq_div_iff hfac_pos.ne']; linarith
  rw [htoSphere]
  field_simp [hpi_pos.ne', hfac_pos.ne']

end ComplexSphereMonomial

/-! ### $L^p \to L^\infty$ norm limit on finite measure spaces -/

section LpNormLimit

/-- On a finite measure space, if $f$ is almost everywhere strongly measurable with finite
essential supremum, then $x \mapsto \lVert f(x) \rVert^p$ is integrable for every $p \ge 0$. -/
theorem integrable_norm_rpow_of_eLpNormEssSup_ne_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (hbdd : eLpNormEssSup f μ ≠ ⊤) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · have htop : MemLp f ∞ μ := by
      rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_exponent_top hf]
      exact hbdd.lt_top
    have hp_mem : MemLp f (ENNReal.ofReal p) μ := htop.mono_exponent le_top
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hp_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top

/-- On a finite measure space (in particular any probability space), for any almost everywhere
strongly measurable $f$ with finite essential supremum, $(\int \lVert f(x) \rVert^p \,
\mathrm{d}\mu(x))^{1/p} \to \lVert f \rVert_{L^\infty(\mu)}$ as $p \to \infty$. -/
theorem tendsto_lpNorm_atTop_essSup {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (hbdd : eLpNormEssSup f μ ≠ ⊤) :
    Tendsto (fun p : ℝ ↦ (∫ x, ‖f x‖ ^ p ∂μ) ^ p⁻¹) atTop (𝓝 (eLpNormEssSup f μ).toReal) := by
  have heLp : Tendsto (fun q : ℝ≥0 ↦ eLpNorm f q μ) atTop (𝓝 (eLpNormEssSup f μ)) := by
    simpa only [eLpNorm_exponent_top hf] using TauCeti.tendsto_eLpNorm_atTop (μ := μ) (f := f)
  have htoReal : Tendsto (fun q : ℝ≥0 ↦ (eLpNorm f q μ).toReal) atTop
      (𝓝 (eLpNormEssSup f μ).toReal) := (ENNReal.continuousAt_toReal hbdd).tendsto.comp heLp
  have htoNNReal : Tendsto Real.toNNReal atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun p hp ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal p (b.coe_nonneg.trans hp)]; exact hp⟩
  refine (htoReal.comp htoNNReal).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_nn : ((Real.toNNReal p : ℝ≥0) : ℝ) = p := Real.coe_toNNReal p hp_pos.le
  have hp_ne : (Real.toNNReal p : ℝ≥0) ≠ 0 := fun h0 ↦ by
    have : p = 0 := by simpa [h0] using hp_nn.symm
    linarith
  dsimp only [Function.comp_def]
  rw [eLpNorm_nnreal_eq_lintegral hp_ne hf, hp_nn, one_div, ← ENNReal.toReal_rpow]
  congr 1
  have hint := integrable_norm_rpow_of_eLpNormEssSup_ne_top hf hbdd hp_pos.le
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]

end LpNormLimit

/-! ### Moment convergence, shifted even moments, and essential support bounds on $[-R, R]$ -/

section CompactSupportMoments

private lemma integrable_of_continuousOn_Icc {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-R) R)) :
    Integrable g ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)]
  exact hg.integrableOn_compact isCompact_Icc

private lemma abs_integral_sub_le_of_Icc_bound {ν : Measure ℝ} [IsFiniteMeasure ν] {R δ : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-R) R)) (hg : ContinuousOn g (Set.Icc (-R) R))
    (hfg : ∀ x ∈ Set.Icc (-R) R, |f x - g x| ≤ δ) :
    |∫ x, f x ∂ν - ∫ x, g x ∂ν| ≤ δ * ν.real Set.univ := by
  have hf_int := integrable_of_continuousOn_Icc hν hf
  have hg_int := integrable_of_continuousOn_Icc hν hg
  have hae : ∀ᵐ x ∂ν, ‖f x - g x‖ ≤ δ :=
    (ae_iff.mpr hν).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hfg x hx
  calc |∫ x, f x ∂ν - ∫ x, g x ∂ν|
      = ‖∫ x, (f x - g x) ∂ν‖ := by rw [integral_sub hf_int hg_int, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - g x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _, δ ∂ν := integral_mono_ae (hf_int.sub hg_int).norm (integrable_const δ) hae
    _ = δ * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- For finite Borel measures on $\mathbb{R}$ vanishing outside $[-R, R]$, convergence of all
moments $\int x^k \, \mathrm{d}\mu_i \to \int x^k \, \mathrm{d}\mu$ implies $\int g \,
\mathrm{d}\mu_i \to \int g \, \mathrm{d}\mu$ for every $g$ continuous on $[-R, R]$. -/
theorem tendsto_integral_of_tendsto_moments_of_continuousOn {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i)) l (𝓝 (∫ x, x ^ k ∂μ)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-R) R)) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) l (𝓝 (∫ x, g x ∂μ)) := by
  by_cases hR : 0 ≤ R
  · have hpoly (P : ℝ[X]) :
        Tendsto (fun i ↦ ∫ x, P.eval x ∂(μs i)) l (𝓝 (∫ x, P.eval x ∂μ)) := by
      have heval (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
          (∫ x, P.eval x ∂ν) =
            ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∫ x, x ^ k ∂ν := by
        simp_rw [Polynomial.eval_eq_sum_range]
        rw [integral_finsetSum _ fun k _ ↦ integrable_of_continuousOn_Icc hν (by fun_prop)]
        simp_rw [integral_const_mul]
      simp_rw [heval _ (hμs _), heval μ hμ]
      exact tendsto_finsetSum _ fun k _ ↦ (hmom k).const_mul (P.coeff k)
    have hmass : Tendsto (fun i ↦ (μs i).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
      simpa using hmom 0
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := μ.real Set.univ + 1
    have hM_pos : 0 < M := by positivity
    set δ := ε / (3 * M)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-R) R
      ⟨(Set.Icc (-R) R).domRestrict g, hg.domRestrict⟩ δ hδ
    have hP_le (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : |P.eval x - g x| ≤ δ := by
      have hx' := (ContinuousMap.norm_lt_iff _ hδ).mp hP ⟨x, hx⟩
      change |P.eval x - g x| < δ at hx'; exact hx'.le
    have hP_cont : ContinuousOn (fun x ↦ P.eval x) (Set.Icc (-R) R) := P.continuous.continuousOn
    have hμ_approx : |∫ x, P.eval x ∂μ - ∫ x, g x ∂μ| ≤ ε / 3 := by
      calc |∫ x, P.eval x ∂μ - ∫ x, g x ∂μ|
          ≤ δ * μ.real Set.univ := abs_integral_sub_le_of_Icc_bound hμ hP_cont hg hP_le
        _ ≤ δ * M := by gcongr; linarith
        _ = ε / 3 := by simp only [δ]; field_simp [hM_pos.ne']
    filter_upwards [hmass.eventually (gt_mem_nhds (by linarith : μ.real Set.univ < M)),
      (Metric.tendsto_nhds.mp (hpoly P)) (ε / 3) (by positivity)] with i hi_mass hi_poly
    have hμs_approx : |∫ x, g x ∂(μs i) - ∫ x, P.eval x ∂(μs i)| ≤ ε / 3 := by
      calc |∫ x, g x ∂(μs i) - ∫ x, P.eval x ∂(μs i)|
          ≤ δ * (μs i).real Set.univ := abs_integral_sub_le_of_Icc_bound (hμs i) hg hP_cont
              fun x hx ↦ by rw [abs_sub_comm]; exact hP_le x hx
        _ ≤ δ * M := by gcongr
        _ = ε / 3 := by simp only [δ]; field_simp [hM_pos.ne']
    rw [Real.dist_eq] at hi_poly ⊢
    have htri : |∫ x, g x ∂(μs i) - ∫ x, g x ∂μ| ≤
        |∫ x, g x ∂(μs i) - ∫ x, P.eval x ∂(μs i)| +
          |∫ x, P.eval x ∂(μs i) - ∫ x, P.eval x ∂μ| +
          |∫ x, P.eval x ∂μ - ∫ x, g x ∂μ| := by
      convert abs_add_three (∫ x, g x ∂(μs i) - ∫ x, P.eval x ∂(μs i))
        (∫ x, P.eval x ∂(μs i) - ∫ x, P.eval x ∂μ)
        (∫ x, P.eval x ∂μ - ∫ x, g x ∂μ) using 2
      ring
    linarith
  · have hempty : Set.Icc (-R) R = ∅ := Set.Icc_eq_empty_of_lt (by linarith)
    have hzero (ν : Measure ℝ) (hν : ν (Set.Icc (-R) R)ᶜ = 0) : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]; simpa [hempty] using hν
    simp_rw [hzero _ (hμs _), hzero μ hμ, integral_zero_measure]
    exact tendsto_const_nhds

/-- For finite (in particular probability) Borel measures on $\mathbb{R}$ supported in $[-R, R]$,
moment convergence implies $\int g \, \mathrm{d}\mu_i \to \int g \, \mathrm{d}\mu$ for every
continuous $g : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_integral_of_tendsto_moments {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i)) l (𝓝 (∫ x, x ^ k ∂μ)))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) l (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_tendsto_moments_of_continuousOn hμs hμ hmom hg.continuousOn

/-- Weak convergence in `ProbabilityMeasure ℝ` from moment convergence for probability measures
supported in $[-R, R]$. -/
theorem tendsto_toProbabilityMeasure_of_tendsto_moments {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] [IsProbabilityMeasure μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i)) l (𝓝 (∫ x, x ^ k ∂μ))) :
    Tendsto (fun i ↦ (μs i).toProbabilityMeasure) l (𝓝 μ.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact fun f ↦ tendsto_integral_of_tendsto_moments hμs hμ hmom f.continuous

/-- Lagrange interpolation identity expressing every monomial $x^k$ ($k \in \mathbb{N}$) as a
universal finite linear combination of $\lvert x - n \rvert^{2k}$ at $n \in \{0, \dots, 2k\}$. -/
theorem pow_eq_sum_lagrange_abs_sub_even_pow (k : ℕ) (x : ℝ) :
    x ^ k = ∑ n ∈ Finset.range (2 * k + 1),
      (((-1 : ℝ) ^ k * ((2 * k).choose k : ℝ))⁻¹ *
        (Lagrange.basis (Finset.range (2 * k + 1)) (Nat.cast : ℕ → ℝ) n).coeff k) *
        |x - (n : ℝ)| ^ (2 * k) := by
  set s : Finset ℕ := Finset.range (2 * k + 1)
  have hvs : Set.InjOn (Nat.cast : ℕ → ℝ) s := Nat.cast_injective.injOn
  set P : ℝ[X] := (Polynomial.C x - Polynomial.X) ^ (2 * k)
  have hdeg_P : P.natDegree ≤ 2 * k :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (2 * k)
      ((Polynomial.natDegree_sub_le _ _).trans (by simp))).trans (Nat.mul_one _).le)
  have hdeg_lt : P.degree < s.card := by
    rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg_P))
  have hinterp := congrArg (fun Q : ℝ[X] ↦ Q.coeff k) (Lagrange.eq_interpolate hvs hdeg_lt)
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hinterp
  simp_rw [Polynomial.coeff_C_mul] at hinterp
  have heval (n : ℕ) : P.eval (n : ℝ) = |x - (n : ℝ)| ^ (2 * k) := by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      pow_mul, sq_abs]
  simp_rw [heval] at hinterp
  have hcoeff : P.coeff k = (-1 : ℝ) ^ k * ((2 * k).choose k : ℝ) * x ^ k := by
    have hpow : P = ∑ j ∈ Finset.range (2 * k + 1),
        Polynomial.C ((-1 : ℝ) ^ j * x ^ (2 * k - j) * ((2 * k).choose j : ℝ)) *
          Polynomial.X ^ j := by
      rw [show P = (-Polynomial.X + Polynomial.C x) ^ (2 * k) by simp [P, sub_eq_neg_add], add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnegX : (-Polynomial.X : ℝ[X]) ^ j = Polynomial.C ((-1 : ℝ) ^ j) * Polynomial.X ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow]
      rw [hnegX, ← map_pow, ← Polynomial.C_eq_natCast]; simp only [map_mul]; ring
    rw [hpow, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hk_mem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq (Finset.range (2 * k + 1)) k,
      ite_eq_left_iff.mpr fun h ↦ absurd hk_mem h, show 2 * k - k = k by omega]
    ring
  rw [hcoeff] at hinterp
  have hc_ne : (-1 : ℝ) ^ k * ((2 * k).choose k : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [← inv_mul_cancel_left₀ hc_ne (x ^ k), hinterp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- For finite Borel measures on $\mathbb{R}$ supported in $[-R, R]$, convergence of
$\int \lvert x - c \rvert^{2m} \, \mathrm{d}\mu_i$ for all $m \in \mathbb{N}$ and $c \in \mathbb{R}$
implies raw moment convergence. -/
theorem tendsto_moments_of_tendsto_shifted_even_abs_pow {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hshift : ∀ (m : ℕ) (c : ℝ),
      Tendsto (fun i ↦ ∫ x, |x - c| ^ (2 * m) ∂(μs i)) l (𝓝 (∫ x, |x - c| ^ (2 * m) ∂μ)))
    (k : ℕ) :
    Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i)) l (𝓝 (∫ x, x ^ k ∂μ)) := by
  let w (n : ℕ) : ℝ := ((-1 : ℝ) ^ k * ((2 * k).choose k : ℝ))⁻¹ *
    (Lagrange.basis (Finset.range (2 * k + 1)) (Nat.cast : ℕ → ℝ) n).coeff k
  have hfun : (fun x : ℝ ↦ x ^ k) =
      fun x ↦ ∑ n ∈ Finset.range (2 * k + 1), w n * |x - (n : ℝ)| ^ (2 * k) :=
    funext (pow_eq_sum_lagrange_abs_sub_even_pow k)
  have hexpand (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
      (∫ x, x ^ k ∂ν) =
        ∑ n ∈ Finset.range (2 * k + 1), w n * ∫ x, |x - (n : ℝ)| ^ (2 * k) ∂ν := by
    rw [hfun, integral_finsetSum _ fun n _ ↦ integrable_of_continuousOn_Icc hν (by fun_prop)]
    simp_rw [integral_const_mul]
  simp_rw [hexpand _ (hμs _), hexpand μ hμ]
  exact tendsto_finsetSum _ fun n _ ↦ (hshift k (n : ℝ)).const_mul (w n)

/-- Convergence of all shifted even absolute moments $\int \lvert x - c \rvert^{2m} \,
\mathrm{d}\mu_i$ on $[-R, R]$ implies convergence of $\int g \, \mathrm{d}\mu_i$ for every
continuous $g : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_integral_of_tendsto_shifted_even_abs_pow {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hshift : ∀ (m : ℕ) (c : ℝ),
      Tendsto (fun i ↦ ∫ x, |x - c| ^ (2 * m) ∂(μs i)) l (𝓝 (∫ x, |x - c| ^ (2 * m) ∂μ)))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) l (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_tendsto_moments hμs hμ
    (tendsto_moments_of_tendsto_shifted_even_abs_pow hμs hμ hshift) hg

private lemma isBounded_and_isCobounded_of_Icc {ν : Measure ℝ} [NeZero ν] {R : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
    IsBoundedUnder (· ≤ ·) (ae ν) id ∧ IsCoboundedUnder (· ≤ ·) (ae ν) id ∧
      IsBoundedUnder (· ≥ ·) (ae ν) id ∧ IsCoboundedUnder (· ≥ ·) (ae ν) id := by
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (-R) R := ae_iff.mpr hν
  exact ⟨⟨R, hae.mono fun _ hx ↦ hx.2⟩,
    ⟨-R, fun a ha ↦ let ⟨x, hx1, hx2⟩ := (hae.and ha).exists; hx1.1.trans hx2⟩,
    ⟨-R, hae.mono fun _ hx ↦ hx.1⟩,
    ⟨R, fun a ha ↦ let ⟨x, hx1, hx2⟩ := (hae.and ha).exists; hx2.trans hx1.2⟩⟩

private lemma essInf_and_essSup_bounds_of_Icc {ν : Measure ℝ} [NeZero ν] {R : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
    -R ≤ essInf (id : ℝ → ℝ) ν ∧ essInf (id : ℝ → ℝ) ν ≤ essSup (id : ℝ → ℝ) ν ∧
      essSup (id : ℝ → ℝ) ν ≤ R := by
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (-R) R := ae_iff.mpr hν
  obtain ⟨hbdd_up, hcobdd_up, hbdd_lo, hcobdd_lo⟩ := isBounded_and_isCobounded_of_Icc hν
  obtain ⟨x₀, hx₀_inf, hx₀_sup⟩ := ((ae_essInf_le hbdd_lo).and (ae_le_essSup hbdd_up)).exists
  exact ⟨le_essInf_of_ae_le (-R) (hae.mono fun _ hx ↦ hx.1) hcobdd_lo,
    hx₀_inf.trans hx₀_sup, essSup_le_of_ae_le R (hae.mono fun _ hx ↦ hx.2) hcobdd_up⟩

/-- For any nonzero Borel measure $\nu$ on $\mathbb{R}$ vanishing outside $[-R, R]$ and $c \in
\mathbb{R}$, $\lVert x - c \rVert_{L^\infty(\nu)} = \max(\mathrm{ess\,sup}_\nu(\mathrm{id}) - c,
c - \mathrm{ess\,inf}_\nu(\mathrm{id}))$. -/
theorem eLpNormEssSup_sub_const_toReal_eq {ν : Measure ℝ} [NeZero ν] {R : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) (c : ℝ) :
    (eLpNormEssSup (fun x : ℝ ↦ x - c) ν).toReal =
      max (essSup (id : ℝ → ℝ) ν - c) (c - essInf (id : ℝ → ℝ) ν) := by
  obtain ⟨hbdd_up, hcobdd_up, hbdd_lo, hcobdd_lo⟩ := isBounded_and_isCobounded_of_Icc hν
  obtain ⟨_, hinf_le_sup, _⟩ := essInf_and_essSup_bounds_of_Icc hν
  set K := max (essSup (id : ℝ → ℝ) ν - c) (c - essInf (id : ℝ → ℝ) ν)
  have hK_nonneg : 0 ≤ K := by
    linarith [le_max_left (essSup (id : ℝ → ℝ) ν - c) (c - essInf (id : ℝ → ℝ) ν),
      le_max_right (essSup (id : ℝ → ℝ) ν - c) (c - essInf (id : ℝ → ℝ) ν)]
  have hle_K : eLpNormEssSup (fun x : ℝ ↦ x - c) ν ≤ ENNReal.ofReal K := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_essInf_le hbdd_lo, ae_le_essSup hbdd_up] with x hx_inf hx_sup
    dsimp only [id] at hx_inf hx_sup
    rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [le_max_right (essSup (id : ℝ → ℝ) ν - c) (c - essInf (id : ℝ → ℝ) ν)]
    · linarith [le_max_left (essSup (id : ℝ → ℝ) ν - c) (c - essInf (id : ℝ → ℝ) ν)]
  have hne_top := (hle_K.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal hK_nonneg hle_K) ?_
  set L := (eLpNormEssSup (fun x : ℝ ↦ x - c) ν).toReal
  have hL_ae : ∀ᵐ x ∂ν, |x - c| ≤ L := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x : ℝ ↦ x - c) ν] with x hx
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hne_top] at hx
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  have hsup_le := essSup_le_of_ae_le (c + L)
    (hL_ae.mono fun x hx ↦ by change x ≤ c + L; linarith [(abs_le.mp hx).2]) hcobdd_up
  have hinf_ge := le_essInf_of_ae_le (c - L)
    (hL_ae.mono fun x hx ↦ by change c - L ≤ x; linarith [(abs_le.mp hx).1]) hcobdd_lo
  exact max_le (by linarith) (by linarith)

/-- Shifting by $c = -R$ gives $\lVert x + R \rVert_{L^\infty(\nu)} =
\mathrm{ess\,sup}_\nu(\mathrm{id}) + R$ for nonzero $\nu$ supported in $[-R, R]$. -/
theorem eLpNormEssSup_add_radius_toReal_eq {ν : Measure ℝ} [NeZero ν] {R : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
    (eLpNormEssSup (fun x : ℝ ↦ x - (-R)) ν).toReal = essSup (id : ℝ → ℝ) ν + R := by
  obtain ⟨hinf_ge, hinf_le_sup, _⟩ := essInf_and_essSup_bounds_of_Icc hν
  rw [eLpNormEssSup_sub_const_toReal_eq hν (-R), sub_neg_eq_add, max_eq_left]; linarith

/-- Shifting by $c = R$ gives $\lVert x - R \rVert_{L^\infty(\nu)} = R -
\mathrm{ess\,inf}_\nu(\mathrm{id})$ for nonzero $\nu$ supported in $[-R, R]$. -/
theorem eLpNormEssSup_sub_radius_toReal_eq {ν : Measure ℝ} [NeZero ν] {R : ℝ}
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
    (eLpNormEssSup (fun x : ℝ ↦ x - R) ν).toReal = R - essInf (id : ℝ → ℝ) ν := by
  obtain ⟨_, hinf_le_sup, hsup_le⟩ := essInf_and_essSup_bounds_of_Icc hν
  rw [eLpNormEssSup_sub_const_toReal_eq hν R, max_eq_right]; linarith

/-- For nonzero Borel measures on $\mathbb{R}$ supported in $[-R, R]$, convergence of
$\lVert x - c \rVert_{L^\infty(\mu_i)} \to \lVert x - c \rVert_{L^\infty(\mu)}$ for all $c \in
\mathbb{R}$ implies convergence of both `essSup id` and `essInf id`. -/
theorem tendsto_essSup_of_tendsto_shifted_essSup {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [∀ i, NeZero (μs i)] [NeZero μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hshift : ∀ c : ℝ,
      Tendsto (fun i ↦ (eLpNormEssSup (fun x : ℝ ↦ x - c) (μs i)).toReal) l
        (𝓝 ((eLpNormEssSup (fun x : ℝ ↦ x - c) μ).toReal))) :
    Tendsto (fun i ↦ essSup (id : ℝ → ℝ) (μs i)) l (𝓝 (essSup (id : ℝ → ℝ) μ)) ∧
      Tendsto (fun i ↦ essInf (id : ℝ → ℝ) (μs i)) l (𝓝 (essInf (id : ℝ → ℝ) μ)) := by
  have h1 := hshift (-R); have h2 := hshift R
  simp_rw [eLpNormEssSup_add_radius_toReal_eq (hμs _), eLpNormEssSup_add_radius_toReal_eq hμ] at h1
  simp_rw [eLpNormEssSup_sub_radius_toReal_eq (hμs _), eLpNormEssSup_sub_radius_toReal_eq hμ] at h2
  exact ⟨by simpa using h1.sub_const R,
    by simpa [sub_sub_cancel] using (tendsto_const_nhds (x := R)).sub h2⟩

/-- Equivalence between shifted $L^\infty$ norm convergence for all $c \in \mathbb{R}$ and joint
convergence of `essSup id` and `essInf id` for nonzero Borel measures supported in $[-R, R]$. -/
theorem tendsto_shifted_essSup_iff_tendsto_essSup_and_essInf {ι : Type*} {l : Filter ι}
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [∀ i, NeZero (μs i)] [NeZero μ]
    {R : ℝ} (hμs : ∀ i, μs i (Set.Icc (-R) R)ᶜ = 0) (hμ : μ (Set.Icc (-R) R)ᶜ = 0) :
    (∀ c : ℝ,
      Tendsto (fun i ↦ (eLpNormEssSup (fun x : ℝ ↦ x - c) (μs i)).toReal) l
        (𝓝 ((eLpNormEssSup (fun x : ℝ ↦ x - c) μ).toReal))) ↔
      Tendsto (fun i ↦ essSup (id : ℝ → ℝ) (μs i)) l (𝓝 (essSup (id : ℝ → ℝ) μ)) ∧
        Tendsto (fun i ↦ essInf (id : ℝ → ℝ) (μs i)) l (𝓝 (essInf (id : ℝ → ℝ) μ)) := by
  refine ⟨tendsto_essSup_of_tendsto_shifted_essSup hμs hμ, fun ⟨hsup, hinf⟩ c ↦ ?_⟩
  simp_rw [eLpNormEssSup_sub_const_toReal_eq (hμs _), eLpNormEssSup_sub_const_toReal_eq hμ]
  exact (hsup.sub_const c).max ((tendsto_const_nhds (x := c)).sub hinf)

end CompactSupportMoments

/-! ### Local polar-simplex and SNC polydisc fiber-slice integral estimates -/

section PolarSimplexSnc

/-- The radial polar-simplex domain $\{r \in [0, \delta]^n : \prod_{i \in s} r_i \ge t\}$ arising
from polar reduction of a simple-normal-crossing fiber inside a $\delta$-polydisc. -/
def polarSimplexDomain (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) : Set (Fin n → ℝ) :=
  {r | (∀ i, r i ∈ Set.Icc 0 δ) ∧ t ≤ ∏ i ∈ s, r i}

theorem polarSimplexDomain_def (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    polarSimplexDomain n s δ t = {r | (∀ i, r i ∈ Set.Icc 0 δ) ∧ t ≤ ∏ i ∈ s, r i} := rfl

@[simp, grind =]
theorem mem_polarSimplexDomain_iff {n : ℕ} {s : Finset (Fin n)} {δ t : ℝ} {r : Fin n → ℝ} :
    r ∈ polarSimplexDomain n s δ t ↔ (∀ i, r i ∈ Set.Icc 0 δ) ∧ t ≤ ∏ i ∈ s, r i := Iff.rfl

/-- The complex adapted-coordinate fiber slice $\{z \in \mathbb{C}^n : (\forall i, \lVert z_i \rVert
\le \delta) \wedge \prod_{i \in s} \lVert z_i \rVert \ge t\}$ on `EuclideanSpace ℂ (Fin n)`. -/
def sncPolydiscSlice (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (∀ i, ‖z i‖ ≤ δ) ∧ t ≤ ∏ i ∈ s, ‖z i‖}

theorem sncPolydiscSlice_def (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    sncPolydiscSlice n s δ t = {z | (∀ i, ‖z i‖ ≤ δ) ∧ t ≤ ∏ i ∈ s, ‖z i‖} := rfl

@[simp, grind =]
theorem mem_sncPolydiscSlice_iff {n : ℕ} {s : Finset (Fin n)} {δ t : ℝ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ sncPolydiscSlice n s δ t ↔ (∀ i, ‖z i‖ ≤ δ) ∧ t ≤ ∏ i ∈ s, ‖z i‖ := Iff.rfl

/-- `sncPolydiscSlice` is the preimage of `polarSimplexDomain` under $z \mapsto (\lVert z_i
\rVert)_i$. -/
theorem sncPolydiscSlice_eq_preimage_polarSimplexDomain (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    sncPolydiscSlice n s δ t =
      (fun z : EuclideanSpace ℂ (Fin n) ↦ fun i : Fin n ↦ ‖z i‖) ⁻¹'
        polarSimplexDomain n s δ t := by
  ext z; simp [norm_nonneg]

/-- Borel measurability of `polarSimplexDomain n s δ t`. -/
theorem measurableSet_polarSimplexDomain (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    MeasurableSet (polarSimplexDomain n s δ t) := by
  have h1 : MeasurableSet {r : Fin n → ℝ | ∀ i, r i ∈ Set.Icc 0 δ} := by
    rw [show {r : Fin n → ℝ | ∀ i, r i ∈ Set.Icc 0 δ} = Set.univ.pi fun _ ↦ Set.Icc 0 δ from
      Set.ext fun _ ↦ ⟨fun h ↦ Set.mem_univ_pi.mpr h, fun h i ↦ Set.mem_univ_pi.mp h i⟩]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcont : Continuous (fun r : Fin n → ℝ ↦ ∏ i ∈ s, r i) := by fun_prop
  exact h1.inter (isClosed_le continuous_const hcont).measurableSet

/-- Borel measurability of `sncPolydiscSlice n s δ t`. -/
theorem measurableSet_sncPolydiscSlice (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    MeasurableSet (sncPolydiscSlice n s δ t) := by
  rw [sncPolydiscSlice_eq_preimage_polarSimplexDomain]
  exact (measurableSet_polarSimplexDomain n s δ t).preimage (by fun_prop)

/-- `polarSimplexDomain n s δ t` is contained in the radial cube $[0, \delta]^n$. -/
theorem polarSimplexDomain_subset_pi_Icc (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    polarSimplexDomain n s δ t ⊆ Set.univ.pi fun _ : Fin n ↦ Set.Icc 0 δ :=
  fun _ hr ↦ Set.mem_univ_pi.mpr hr.1

/-- When $\delta^{\lvert s \rvert} < t$, `polarSimplexDomain n s δ t` is empty. -/
theorem polarSimplexDomain_eq_empty_of_pow_lt {n : ℕ} {s : Finset (Fin n)} {δ t : ℝ}
    (ht : δ ^ s.card < t) : polarSimplexDomain n s δ t = ∅ := by
  ext r
  simp only [mem_polarSimplexDomain_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun hr ↦ (Finset.prod_le_prod₀ (fun i _ ↦ (hr i).1) (fun i _ ↦ (hr i).2)).trans_lt
    (by simpa [Finset.prod_const] using ht)

/-- Exact evaluation $\int_{[0, \delta]^n} r_1 \cdots r_n \, \mathrm{d}r = (\delta^2 / 2)^n$ for
$\delta \ge 0$. -/
theorem setIntegral_pi_Icc_prod (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ r in Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 δ), (∏ i : Fin n, r i)) =
      (δ ^ 2 / 2) ^ n := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fin_nat_prod_eq_prod (fun _ (x : ℝ) ↦ x)]
  have h1d : (∫ x in Set.Icc (0 : ℝ) δ, x) = δ ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ, integral_id,
      zero_pow two_ne_zero, sub_zero]
  simp_rw [h1d, Finset.prod_const, Finset.card_fin]

/-- Uniform polar-simplex radial integral bound: for $\delta \ge 0$, $\prod_{i < n} r_i$ is
integrable on `polarSimplexDomain n s δ t`, nonnegative, and at most $(\delta^2 / 2)^n$. -/
theorem setIntegral_polarSimplexDomain_prod_le (n : ℕ) (s : Finset (Fin n)) {δ : ℝ}
    (hδ : 0 ≤ δ) (t : ℝ) :
    IntegrableOn (fun r : Fin n → ℝ ↦ ∏ i : Fin n, r i) (polarSimplexDomain n s δ t) volume ∧
      0 ≤ (∫ r in polarSimplexDomain n s δ t, (∏ i : Fin n, r i)) ∧
      (∫ r in polarSimplexDomain n s δ t, (∏ i : Fin n, r i)) ≤ (δ ^ 2 / 2) ^ n := by
  have hcont : Continuous (fun r : Fin n → ℝ ↦ ∏ i : Fin n, r i) := by fun_prop
  have hint_cube : IntegrableOn (fun r : Fin n → ℝ ↦ ∏ i : Fin n, r i)
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc 0 δ) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hnonneg_cube : ∀ r ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 δ), 0 ≤ (∏ i : Fin n, r i) :=
    fun r hr ↦ Finset.prod_nonneg fun i _ ↦ (Set.mem_univ_pi.mp hr i).1
  refine ⟨hint_cube.mono_set (polarSimplexDomain_subset_pi_Icc n s δ t),
    setIntegral_nonneg (measurableSet_polarSimplexDomain n s δ t) fun r hr ↦
      hnonneg_cube r (polarSimplexDomain_subset_pi_Icc n s δ t hr), ?_⟩
  exact (setIntegral_mono_set hint_cube
    ((ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mono hnonneg_cube)
    (Eventually.of_forall (polarSimplexDomain_subset_pi_Icc n s δ t))).trans_eq
    (setIntegral_pi_Icc_prod n hδ)

private lemma map_volume_complex_norm :
    (volume : Measure ℂ).map (fun z : ℂ ↦ ‖z‖) =
      (volume.restrict (Set.Ici (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal (2 * Real.pi * r)) := by
  have hm : Measurable (fun z : ℂ ↦ ‖z‖) := measurable_norm
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ hA, Measure.restrict_restrict hA,
    ← lintegral_indicator_one (hm hA), ← Complex.lintegral_comp_polarCoord_symm]
  have hpolar : ∀ p ∈ _root_.polarCoord.target,
      ENNReal.ofReal p.1 •
        ((fun z : ℂ ↦ ‖z‖) ⁻¹' A).indicator 1 (Complex.polarCoord.symm p) =
      (A ∩ Set.Ioi 0).indicator ENNReal.ofReal p.1 := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    by_cases hrA : r ∈ A
    · have hpre : Complex.polarCoord.symm (r, θ) ∈ (fun z : ℂ ↦ ‖z‖) ⁻¹' A := by
        change ‖Complex.polarCoord.symm (r, θ)‖ ∈ A; rwa [hnorm]
      have hmem : r ∈ A ∩ Set.Ioi 0 := ⟨hrA, hr⟩
      rw [smul_eq_mul, Set.indicator_of_mem hpre, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · have hpre : Complex.polarCoord.symm (r, θ) ∉ (fun z : ℂ ↦ ‖z‖) ⁻¹' A := by
        change ‖Complex.polarCoord.symm (r, θ)‖ ∉ A; rwa [hnorm]
      rw [smul_eq_mul, Set.indicator_of_notMem hpre,
        Set.indicator_of_notMem (fun h : r ∈ A ∩ Set.Ioi 0 ↦ hrA h.1), mul_zero]
  rw [setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hpolar,
    _root_.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hAI : MeasurableSet (A ∩ Set.Ioi 0) := hA.inter measurableSet_Ioi
  have hf_meas : Measurable ((A ∩ Set.Ioi 0).indicator ENNReal.ofReal) :=
    ENNReal.measurable_ofReal.indicator hAI
  rw [lintegral_prod (fun p : ℝ × ℝ ↦ (A ∩ Set.Ioi 0).indicator ENNReal.ofReal p.1)
    (hf_meas.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  have hind (r : ℝ) :
      (A ∩ Set.Ioi 0).indicator ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi) =
        (A ∩ Set.Ioi 0).indicator (fun x ↦ ENNReal.ofReal (2 * Real.pi * x)) r := by
    by_cases hr : r ∈ A ∩ Set.Ioi 0
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, mul_comm,
        ← ENNReal.ofReal_mul (by positivity)]
    · simp [Set.indicator_of_notMem hr]
  simp_rw [hind]
  rw [lintegral_indicator hAI, Measure.restrict_restrict hAI,
    Set.inter_eq_self_of_subset_left Set.inter_subset_right]

/-- Multivariate complex polar reduction: the Lebesgue volume of `sncPolydiscSlice n s δ t` equals
$(2\pi)^n$ times the radial Jacobian integral over `polarSimplexDomain n s δ t`. -/
theorem volume_real_sncPolydiscSlice_eq (n : ℕ) (s : Finset (Fin n)) (δ t : ℝ) :
    volume.real (sncPolydiscSlice n s δ t) =
      (2 * Real.pi) ^ n * ∫ r in polarSimplexDomain n s δ t, (∏ i : Fin n, r i) := by
  by_cases hδ : 0 ≤ δ
  · have hmp := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin n ↦ ℂ)
    have : SigmaFinite ((volume : Measure ℂ).map (fun z : ℂ ↦ ‖z‖)) := by
      rw [map_volume_complex_norm]; infer_instance
    have hmap_eucl :
        (volume : Measure (EuclideanSpace ℂ (Fin n))).map (fun z i ↦ ‖z i‖) =
          (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Ici (0 : ℝ))).withDensity
            (fun r : Fin n → ℝ ↦ ∏ i : Fin n, ENNReal.ofReal (2 * Real.pi * r i)) := by
      have hcomp : (fun z : EuclideanSpace ℂ (Fin n) ↦ fun i : Fin n ↦ ‖z i‖) =
          (fun x : Fin n → ℂ ↦ fun i : Fin n ↦ ‖x i‖) ∘
            (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm := rfl
      rw [hcomp,
        ← Measure.map_map (by fun_prop) (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurable,
        hmp.map_eq, volume_pi, Measure.pi_map_pi fun _ ↦ measurable_norm.aemeasurable]
      simp_rw [map_volume_complex_norm]
      rw [TauCeti.pi_withDensity _ fun _ ↦ by fun_prop, ← Measure.restrict_pi_pi, ← volume_pi]
    have hB_meas := measurableSet_polarSimplexDomain n s δ t
    have hB_sub : polarSimplexDomain n s δ t ⊆ Set.univ.pi fun _ : Fin n ↦ Set.Ici (0 : ℝ) :=
      fun r hr ↦ Set.mem_univ_pi.mpr fun i ↦ (hr.1 i).1
    have hvol : volume (sncPolydiscSlice n s δ t) =
        ∫⁻ r in polarSimplexDomain n s δ t,
          ENNReal.ofReal ((2 * Real.pi) ^ n * ∏ i : Fin n, r i) := by
      rw [sncPolydiscSlice_eq_preimage_polarSimplexDomain,
        ← Measure.map_apply (by fun_prop) hB_meas, hmap_eucl, withDensity_apply _ hB_meas,
        Measure.restrict_restrict hB_meas, Set.inter_eq_self_of_subset_left hB_sub]
      refine setLIntegral_congr_fun hB_meas fun r hr ↦ ?_
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg (by positivity) (hr.1 i).1,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    obtain ⟨hint, hnonneg, _⟩ := setIntegral_polarSimplexDomain_prod_le n s hδ t
    rw [measureReal_def, hvol, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _),
      integral_const_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hnonneg)]
    exact (ae_restrict_mem hB_meas).mono fun r hr ↦
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (hr.1 i).1)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : s = ∅ := Finset.eq_empty_of_isEmpty s
      by_cases ht : t ≤ 1
      · have h1 : volume (Set.univ : Set (EuclideanSpace ℂ (Fin 0))) = 1 :=
          TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty
        have h2 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by simp [volume_pi]
        simp [show sncPolydiscSlice 0 ∅ δ t = Set.univ by ext z; simp [ht],
          show polarSimplexDomain 0 ∅ δ t = Set.univ by ext r; simp [ht], measureReal_def, h1, h2]
      · simp [show sncPolydiscSlice 0 ∅ δ t = ∅ by ext z; simp [ht],
          show polarSimplexDomain 0 ∅ δ t = ∅ by ext r; simp [ht]]
    · have hsnc : sncPolydiscSlice n s δ t = ∅ := by
        ext z; simp only [mem_sncPolydiscSlice_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hz ↦ by linarith [hz ⟨0, hn⟩, norm_nonneg (z ⟨0, hn⟩)]
      have hpol : polarSimplexDomain n s δ t = ∅ := by
        ext r; simp only [mem_polarSimplexDomain_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hr ↦ by linarith [(hr ⟨0, hn⟩).1, (hr ⟨0, hn⟩).2]
      simp [hsnc, hpol]

/-- Uniform upper bound $\mathrm{vol}(\mathrm{sncPolydiscSlice}(n, s, \delta, t)) \le
(\pi \delta^2)^n$ for $\delta \ge 0$. -/
theorem volume_real_sncPolydiscSlice_le (n : ℕ) (s : Finset (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    volume.real (sncPolydiscSlice n s δ t) ≤ (Real.pi * δ ^ 2) ^ n := by
  rw [volume_real_sncPolydiscSlice_eq]
  calc (2 * Real.pi) ^ n * ∫ r in polarSimplexDomain n s δ t, (∏ i : Fin n, r i)
      ≤ (2 * Real.pi) ^ n * (δ ^ 2 / 2) ^ n := by
        gcongr; exact (setIntegral_polarSimplexDomain_prod_le n s hδ t).2.2
    _ = (Real.pi * δ ^ 2) ^ n := by rw [← mul_pow]; ring

/-- Uniform $\varepsilon$-$\delta$ vanishing of the polar-simplex radial integral in dimension
$n > 0$ across all $s \subseteq \mathrm{Fin}\,n$ and $t \in \mathbb{R}$. -/
theorem exists_pos_forall_polarSimplexDomain_integral_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Finset (Fin n)) (t : ℝ),
      (∫ r in polarSimplexDomain n s δ t, (∏ i : Fin n, r i)) ≤ ε := by
  have hcont : Continuous (fun δ : ℝ ↦ (δ ^ 2 / 2) ^ n) := by fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ (δ ^ 2 / 2) ^ n) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hn.ne'] using hcont.tendsto 0
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun s t ↦ ?_⟩
  have hval := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀_pos)]; linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hval
  exact (setIntegral_polarSimplexDomain_prod_le n s (half_pos hδ₀_pos).le t).2.2.trans hval.le

/-- Uniform $\varepsilon$-$\delta$ vanishing of the SNC polydisc fiber-slice volume in dimension
$n > 0$ across all $s \subseteq \mathrm{Fin}\,n$ and $t \in \mathbb{R}$. -/
theorem exists_pos_forall_volume_real_sncPolydiscSlice_le {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Finset (Fin n)) (t : ℝ), volume.real (sncPolydiscSlice n s δ t) ≤ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_polarSimplexDomain_integral_le hn
    (div_pos hε (by positivity : 0 < (2 * Real.pi) ^ n))
  refine ⟨δ, hδ_pos, fun s t ↦ ?_⟩
  rw [volume_real_sncPolydiscSlice_eq]
  exact (mul_le_mul_of_nonneg_left (hδ s t) (by positivity)).trans_eq
    (mul_div_cancel₀ ε (by positivity))

end PolarSimplexSnc

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete evaluation on $S^3 \subset \mathbb{C}^2$ (`n = 2`, $\alpha = (1, 0)$):
$\int_{S^3} \lvert z_0 \rvert^2 \, \mathrm{d}\sigma_2(z) = 1 / 2$. -/
theorem integral_complexSphere_monomial_fin_two_one_zero :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (∏ j : Fin 2, ‖z.val j‖ ^ (2 * (![1, 0] j))) ∂(complexSphereMeasure 2) = 1 / 2 := by
  rw [integral_complexSphere_monomial (n := 2) (by decide) ![1, 0]]
  norm_num [Fin.sum_univ_two, Fin.prod_univ_two, Nat.factorial]

/-- Concrete evaluation on $S^3 \subset \mathbb{C}^2$ (`n = 2`, $\alpha = (1, 1)$):
$\int_{S^3} \lvert z_0 \rvert^2 \lvert z_1 \rvert^2 \, \mathrm{d}\sigma_2(z) = 1 / 6$. -/
theorem integral_complexSphere_monomial_fin_two_one_one :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (∏ j : Fin 2, ‖z.val j‖ ^ (2 * (![1, 1] j))) ∂(complexSphereMeasure 2) = 1 / 6 := by
  rw [integral_complexSphere_monomial (n := 2) (by decide) ![1, 1]]
  norm_num [Fin.sum_univ_two, Fin.prod_univ_two, Nat.factorial]

/-- Concrete surface-area check on $S^3 \subset \mathbb{C}^2$: $\sigma(S^3) = 2 \pi^2$. -/
theorem volume_toSphere_complex_univ_fin_two :
    ((volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere Set.univ).toReal = 2 * Real.pi ^ 2 := by
  rw [volume_toSphere_complex_univ (n := 2) (by decide)]; norm_num [Nat.factorial]

/-- Active Dirac-measure witness on $\mathbb{R}$ (`[Nontrivial]`): $\mu_m = \delta_{1 / (m + 1)}$
on $[-1, 1]$ satisfies all hypotheses of `tendsto_integral_of_tendsto_moments` toward $\delta_0$. -/
theorem tendsto_dirac_inv_succ_integral_of_moments_witness {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun m : ℕ ↦ ∫ x, g x ∂(Measure.dirac (1 / ((m : ℝ) + 1)))) atTop (𝓝 (g 0)) := by
  have hsupp_seq (m : ℕ) : (Measure.dirac (1 / ((m : ℝ) + 1))) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
    rw [Set.mem_compl_iff, not_not]
    exact ⟨by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity],
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
  have hsupp_0 : (Measure.dirac (0 : ℝ)) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp
  have hmom (k : ℕ) :
      Tendsto (fun m : ℕ ↦ ∫ x : ℝ, x ^ k ∂(Measure.dirac (1 / ((m : ℝ) + 1)))) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(Measure.dirac (0 : ℝ)))) := by
    simp only [integral_dirac]; exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow k
  simpa only [integral_dirac] using tendsto_integral_of_tendsto_moments hsupp_seq hsupp_0 hmom hg

/-- Active 2-dimensional polar-simplex / polydisc witness on $\mathbb{C}^2$ (`n = 2`, $\delta = 1$,
$t = 0$): the unit bidisc slice has exact radial integral $1 / 4$ and volume $\pi^2$. -/
theorem volume_real_sncPolydiscSlice_fin_two_witness :
    (∫ r in polarSimplexDomain 2 Finset.univ 1 0, (∏ i : Fin 2, r i)) = 1 / 4 ∧
      volume.real (sncPolydiscSlice 2 Finset.univ 1 0) = Real.pi ^ 2 := by
  have hdom : polarSimplexDomain 2 Finset.univ 1 0 =
      Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    ext r; simp only [mem_polarSimplexDomain_iff, mem_univ_pi, and_iff_left_iff_imp]
    exact fun hr ↦ Finset.prod_nonneg fun i _ ↦ (hr i).1
  have hrad : (∫ r in polarSimplexDomain 2 Finset.univ 1 0, (∏ i : Fin 2, r i)) = 1 / 4 := by
    rw [hdom, setIntegral_pi_Icc_prod 2 zero_le_one]; norm_num
  exact ⟨hrad, by rw [volume_real_sncPolydiscSlice_eq, hrad]; ring⟩

end Witnesses

end MeasureTheory

end
