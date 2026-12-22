module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# $L^p$ Symmetry and Asymmetry of Laplace Eigenfunctions

This module develops measure-theoretic, Riemannian, and flat-torus infrastructure for comparing
positive and negative parts of real-valued Laplace–Beltrami eigenfunctions across $L^p$ spaces
($1 \le p \le \infty$).

## Main declarations

* `MeasureTheory.indicator_pos_sub_indicator_neg`,
  `MeasureTheory.indicator_pos_add_indicator_neg`,
  `MeasureTheory.eLpNorm_indicator_neg_eq`,
  `MeasureTheory.integral_indicator_pos_eq_indicator_neg`,
  `MeasureTheory.eLpNorm_one_indicator_pos_eq_neg`: positive/negative indicator decomposition and
  zero-mean $L^1$ norm equality.
* `MeasureTheory.integrable_rpow_of_bounded_nonneg`,
  `MeasureTheory.integral_rpow_pos_of_pos`,
  `MeasureTheory.continuousOn_integral_rpow`,
  `MeasureTheory.integrable_rpow_mul_log_of_pos_le`,
  `MeasureTheory.hasDerivAt_integral_rpow`,
  `MeasureTheory.integral_rpow_mul_integral_rpow_le`,
  `MeasureTheory.monotoneOn_div_integral_rpow`,
  `MeasureTheory.antitoneOn_div_integral_rpow`,
  `MeasureTheory.div_integral_rpow_le_const`,
  `MeasureTheory.hasDerivAt_div_integral_rpow`,
  `MeasureTheory.two_sub_div_le_div_log_sub`: parametric $p$-moment calculus, Hölder
  monotonicity of moment ratios, and logarithmic-derivative lower bounds.
* `TauCeti.Manifold.IsLaplaceEigenfunction`,
  `TauCeti.Manifold.eigenvalue_pos_of_isLaplaceEigenfunction`,
  `TauCeti.Manifold.integral_eq_zero_of_isLaplaceEigenfunction`,
  `TauCeti.Manifold.eLpNorm_one_indicator_pos_eq_neg_of_isLaplaceEigenfunction`,
  `TauCeti.Manifold.eLpNorm_indicator_pos_pos_lt_top`,
  `TauCeti.Manifold.eLpNorm_indicator_neg_pos_lt_top`,
  `TauCeti.Manifold.eLpNorm_toReal_ratio_one_of_isLaplaceEigenfunction`: eigenfunction predicate,
  positivity of eigenvalues, and mean-zero $L^1$ symmetry on closed preconnected Riemannian
  manifolds.
* `TauCeti.Manifold.HasAsymptoticLpEigenfunctionSymmetry`,
  `TauCeti.Manifold.hasAsymptoticLpEigenfunctionSymmetry_one`,
  `TauCeti.Manifold.not_hasAsymptoticLpEigenfunctionSymmetry_of_seq`: asymptotic $L^p$ symmetry
  predicate (affirmative for $p = 1$ on any closed preconnected Riemannian manifold, and refutation
  criterion from an eigenfunction sequence).
* `UnitAddTorus.measurePreserving_nsmul`, `UnitAddTorus.measurePreserving_castLE`,
  `UnitAddTorus.laplaceBeltrami_comp_nsmul`, `UnitAddTorus.isLaplaceEigenfunction_comp_nsmul`,
  `UnitAddTorus.eLpNorm_indicator_pos_comp_nsmul`,
  `UnitAddTorus.eLpNorm_indicator_neg_comp_nsmul`,
  `UnitAddTorus.laplaceBeltrami_comp_castLE`, `UnitAddTorus.isLaplaceEigenfunction_comp_castLE`,
  `UnitAddTorus.eLpNorm_indicator_pos_comp_castLE`,
  `UnitAddTorus.eLpNorm_indicator_neg_comp_castLE`: frequency-scaling and coordinate-projection
  stability on `(UnitAddTorus (Fin d), flatMetric d)`.
* `UnitAddTorus.witness_laplaceEigenfunction_circle`,
  `UnitAddTorus.witness_const_one_eigenvalue_zero`: non-vacuity and sharpness witnesses on the
  flat unit circle `UnitAddTorus (Fin 1)`.

## References

* Gabriel Beiner, Nancy Mae Eagles, William Verreault, Runyue Wang, *A counterexample to
  symmetry of $L^p$ norms of eigenfunctions*, arXiv:2208.14880 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Real Topology

/-! ### Part 1: Signed Indicator Parts and Parametric $p$-Moment Calculus -/

namespace MeasureTheory

section SignedIndicators

section
variable {α : Type*}

/-- Pointwise decomposition `h = h 1_{h > 0} - (-h) 1_{h < 0}`. -/
@[simp]
theorem indicator_pos_sub_indicator_neg (h : α → ℝ) :
    {x | 0 < h x}.indicator h - {x | h x < 0}.indicator (-h) = h := by
  ext x
  simp only [Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.neg_apply]
  rcases lt_trichotomy (h x) 0 with hx | hx | hx
  · have hx' : ¬ 0 < h x := not_lt_of_gt hx
    simp [hx, hx']
  · simp [hx]
  · have hx' : ¬ h x < 0 := not_lt_of_gt hx
    simp [hx, hx']

/-- Pointwise decomposition `|h| = h 1_{h > 0} + (-h) 1_{h < 0}`. -/
@[simp]
theorem indicator_pos_add_indicator_neg (h : α → ℝ) :
    {x | 0 < h x}.indicator h + {x | h x < 0}.indicator (-h) = fun x ↦ |h x| := by
  ext x
  simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.neg_apply]
  rcases lt_trichotomy (h x) 0 with hx | hx | hx
  · have hx' : ¬ 0 < h x := not_lt_of_gt hx
    simp [hx, hx', abs_of_neg hx]
  · simp [hx]
  · have hx' : ¬ h x < 0 := not_lt_of_gt hx
    simp [hx, hx', abs_of_pos hx]

private lemma indicator_pos_eq_max_zero (h : α → ℝ) :
    {x | 0 < h x}.indicator h = fun x ↦ max (h x) 0 := by
  ext x
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hx
  · exact (max_eq_left hx.le).symm
  · exact (max_eq_right (not_lt.1 hx)).symm

private lemma indicator_neg_eq_max_zero (h : α → ℝ) :
    {x | h x < 0}.indicator (-h) = fun x ↦ max (-h x) 0 := by
  ext x
  have h1 := congrFun (indicator_pos_eq_max_zero (-h)) x
  simpa using h1

end

variable {α : Type*} [MeasurableSpace α]

private lemma aestronglyMeasurable_indicator_pos {μ : Measure α} {h : α → ℝ}
    (hm : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable ({x | 0 < h x}.indicator h) μ := by
  rw [indicator_pos_eq_max_zero]
  exact hm.sup aestronglyMeasurable_const

private lemma aestronglyMeasurable_indicator_neg {μ : Measure α} {h : α → ℝ}
    (hm : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable ({x | h x < 0}.indicator (-h)) μ := by
  rw [indicator_neg_eq_max_zero]
  exact hm.neg.sup aestronglyMeasurable_const

/-- Negating inside the negative-part indicator does not alter its $L^p$ seminorm. -/
@[simp]
theorem eLpNorm_indicator_neg_eq (h : α → ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm ({x | h x < 0}.indicator (-h)) p μ = eLpNorm ({x | h x < 0}.indicator h) p μ := by
  have hneg : {x | h x < 0}.indicator (-h) = -({x | h x < 0}.indicator h) := by
    ext x
    simp only [Set.indicator_apply, Pi.neg_apply]
    split_ifs <;> simp
  rw [hneg, eLpNorm_neg]

/-- An integrable function with mean zero satisfies `∫ h 1_{h > 0} = ∫ (-h) 1_{h < 0}`. -/
theorem integral_indicator_pos_eq_indicator_neg {μ : Measure α} {h : α → ℝ}
    (hint : Integrable h μ) (hzero : ∫ x, h x ∂μ = 0) :
    ∫ x, {x | 0 < h x}.indicator h x ∂μ = ∫ x, {x | h x < 0}.indicator (-h) x ∂μ := by
  have hpos_int : Integrable ({x | 0 < h x}.indicator h) μ :=
    hint.mono (aestronglyMeasurable_indicator_pos hint.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        by_cases hx : 0 < h x <;> simp [hx])
  have hneg_int : Integrable ({x | h x < 0}.indicator (-h)) μ :=
    hint.neg.mono (aestronglyMeasurable_indicator_neg hint.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        by_cases hx : h x < 0 <;> simp [hx])
  have hdiff := integral_sub hpos_int hneg_int
  change ∫ x, ({x | 0 < h x}.indicator h - {x | h x < 0}.indicator (-h)) x ∂μ = _ at hdiff
  rw [indicator_pos_sub_indicator_neg, hzero] at hdiff
  linarith

/-- An integrable real-valued function with integral zero has equal $L^1$ seminorms on its
positive and negative parts. -/
theorem eLpNorm_one_indicator_pos_eq_neg {μ : Measure α} {h : α → ℝ} (hint : Integrable h μ)
    (hzero : ∫ x, h x ∂μ = 0) :
    eLpNorm ({x | 0 < h x}.indicator h) 1 μ = eLpNorm ({x | h x < 0}.indicator (-h)) 1 μ := by
  have hpos_m := aestronglyMeasurable_indicator_pos hint.aestronglyMeasurable
  have hneg_m := aestronglyMeasurable_indicator_neg hint.aestronglyMeasurable
  have hpos_int : Integrable ({x | 0 < h x}.indicator h) μ :=
    hint.mono hpos_m (Eventually.of_forall fun x ↦ by
      by_cases hx : 0 < h x <;> simp [hx])
  have hneg_int : Integrable ({x | h x < 0}.indicator (-h)) μ :=
    hint.neg.mono hneg_m (Eventually.of_forall fun x ↦ by
      by_cases hx : h x < 0 <;> simp [hx])
  have hpos_nn : 0 ≤ᵐ[μ] {x | 0 < h x}.indicator h := Eventually.of_forall fun x ↦ by
    rw [indicator_pos_eq_max_zero]
    exact le_max_right _ _
  have hneg_nn : 0 ≤ᵐ[μ] {x | h x < 0}.indicator (-h) := Eventually.of_forall fun x ↦ by
    rw [indicator_neg_eq_max_zero]
    exact le_max_right _ _
  rw [eLpNorm_one_eq_lintegral_eNorm hpos_m, eLpNorm_one_eq_lintegral_eNorm hneg_m]
  have h1 : ENNReal.ofReal (∫ x, {x | 0 < h x}.indicator h x ∂μ) =
      ∫⁻ x, ‖{x | 0 < h x}.indicator h x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hpos_int hpos_nn]
    exact lintegral_congr_ae (hpos_nn.mono fun x hx ↦ (Real.eNorm_eq_ofReal hx).symm)
  have h2 : ENNReal.ofReal (∫ x, {x | h x < 0}.indicator (-h) x ∂μ) =
      ∫⁻ x, ‖{x | h x < 0}.indicator (-h) x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hneg_int hneg_nn]
    exact lintegral_congr_ae (hneg_nn.mono fun x hx ↦ (Real.eNorm_eq_ofReal hx).symm)
  rw [← h1, ← h2, integral_indicator_pos_eq_indicator_neg hint hzero]

end SignedIndicators

section ParamMoments

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma ae_nonneg_of_pos {w : α → ℝ} (hw : ∀ᵐ x ∂μ, 0 < w x) : ∀ᵐ x ∂μ, 0 ≤ w x :=
  hw.mono fun _ hx ↦ hx.le

/-- Any bounded a.e. nonnegative measurable function on a finite measure space has integrable `p`-th
power for all `p ≥ 0`. -/
theorem integrable_rpow_of_bounded_nonneg {w : α → ℝ} {C p : ℝ} (hp : 0 ≤ p)
    (hwm : AEStronglyMeasurable w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    Integrable (fun x ↦ w x ^ p) μ := by
  have hm : AEStronglyMeasurable (fun x ↦ w x ^ p) μ :=
    (hwm.aemeasurable.pow_const p).aestronglyMeasurable
  refine (integrable_const ((max C 1) ^ p)).mono' hm ?_
  filter_upwards [hw_nn, hw_le] with x hnn hle
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
  exact Real.rpow_le_rpow hnn (hle.trans (le_max_left C 1)) hp

/-- If `μ ≠ 0` is a finite measure and `0 < w x ≤ C` almost everywhere, then `∫ w ^ p > 0` for all
`p ≥ 0`. -/
theorem integral_rpow_pos_of_pos [hμ : NeZero μ] {w : α → ℝ} {C p : ℝ} (hp : 0 ≤ p)
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    0 < ∫ x, w x ^ p ∂μ := by
  have hint := integrable_rpow_of_bounded_nonneg hp hwm (ae_nonneg_of_pos hw_pos) hw_le
  have hnn : 0 ≤ᵐ[μ] fun x ↦ w x ^ p := hw_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le p
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  by_contra h0
  have hle : μ (Function.support fun x ↦ w x ^ p) = 0 := le_antisymm (not_lt.1 h0) bot_le
  have hu : μ Set.univ ≤ μ (Function.support fun x ↦ w x ^ p) + μ {x | ¬ 0 < w x} := by
    refine (measure_mono fun x _ ↦ ?_).trans (measure_union_le _ _)
    by_cases hx : 0 < w x
    · exact Or.inl ((Real.rpow_pos_of_pos hx p).ne')
    · exact Or.inr hx
  rw [hle, zero_add, ae_iff.1 hw_pos] at hu
  exact hμ.out (Measure.measure_univ_eq_zero.1 (le_antisymm hu bot_le))

/-- Continuity of `p ↦ ∫ w(x)^p ∂μ` on `[0, ∞)` when `0 < w ≤ C` almost everywhere on a finite
measure space. -/
theorem continuousOn_integral_rpow {w : α → ℝ} {C : ℝ}
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    ContinuousOn (fun p : ℝ ↦ ∫ x, w x ^ p ∂μ) (Set.Ici 0) := by
  intro p₀ _
  have hlt : p₀ < p₀ + 1 := lt_add_one p₀
  have hbound : ∀ p ∈ Set.Icc (0 : ℝ) (p₀ + 1), ∀ᵐ x ∂μ, ‖w x ^ p‖ ≤ (max C 1) ^ (p₀ + 1) := by
    intro p hp
    filter_upwards [hw_pos, hw_le] with x hpos hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le p)]
    exact (Real.rpow_le_rpow hpos.le (hle.trans (le_max_left C 1)) hp.1).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_right C 1) hp.2)
  have hcont : ∀ᵐ x ∂μ, ContinuousWithinAt (fun p : ℝ ↦ w x ^ p) (Set.Ici 0) p₀ :=
    hw_pos.mono fun x hpos ↦ (Real.continuousAt_const_rpow hpos.ne').continuousWithinAt
  have hball : Set.Icc (0 : ℝ) (p₀ + 1) ∩ Set.Ici 0 ∈ 𝓝[Set.Ici (0 : ℝ)] p₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (p₀ + 1), isOpen_Iio, hlt, fun p ⟨hp1, hp2⟩ ↦ ⟨⟨hp2, hp1.le⟩, hp2⟩⟩
  exact continuousWithinAt_of_dominated
    (Filter.Eventually.of_forall fun p ↦ (hwm.aemeasurable.pow_const p).aestronglyMeasurable)
    (Filter.Eventually.mono hball fun p ⟨hp, _⟩ ↦ hbound p hp)
    (integrable_const ((max C 1) ^ (p₀ + 1))) hcont

private lemma norm_rpow_mul_log_le {x p C : ℝ} (hpos : 0 < x) (hle : x ≤ C) (hp : 0 < p) :
    ‖x ^ p * Real.log x‖ ≤ (2 / p) + (max C 1) ^ p * max C 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le p)]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hq : 0 < x ^ (p / 2) := Real.rpow_pos_of_pos hpos (p / 2)
    have hq1 : x ^ (p / 2) ≤ 1 := Real.rpow_le_one hpos.le hx1 (by positivity)
    have hlog : |Real.log (x ^ (p / 2)) * x ^ (p / 2)| < 1 := Real.abs_log_mul_self_lt _ hq hq1
    have hmul : x ^ p * |Real.log x| =
        (2 / p) * (x ^ (p / 2) * |Real.log (x ^ (p / 2)) * x ^ (p / 2)|) := by
      rw [Real.log_rpow hpos, abs_mul, abs_mul, abs_of_pos (show 0 < p / 2 by positivity),
        abs_of_pos hq]
      have hp_split : x ^ p = x ^ (p / 2) * x ^ (p / 2) := by
        rw [← Real.rpow_add hpos, add_halves]
      rw [hp_split]
      field_simp [hp.ne']
    have hbound1 : x ^ p * |Real.log x| ≤ 2 / p := by
      rw [hmul]
      have : x ^ (p / 2) * |Real.log (x ^ (p / 2)) * x ^ (p / 2)| ≤ 1 * 1 :=
        mul_le_mul hq1 hlog.le (abs_nonneg _) zero_le_one
      linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / p by positivity)]
    exact hbound1.trans (le_add_of_nonneg_right (by positivity))
  · have hlog_le : |Real.log x| ≤ x := by
      rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
      exact Real.log_le_self hpos.le
    have hrpow_le : x ^ p ≤ (max C 1) ^ p :=
      Real.rpow_le_rpow hpos.le (hle.trans (le_max_left C 1)) hp.le
    have hprod_le : x ^ p * |Real.log x| ≤ (max C 1) ^ p * max C 1 :=
      mul_le_mul hrpow_le (hlog_le.trans (hle.trans (le_max_left C 1))) (abs_nonneg _)
        (by positivity)
    exact hprod_le.trans (le_add_of_nonneg_left (by positivity))

/-- For `p > 0` and `0 < w ≤ C` a.e. on a finite measure space, `x ↦ w(x)^p * log (w x)` is
integrable. -/
theorem integrable_rpow_mul_log_of_pos_le {w : α → ℝ} {C p : ℝ} (hp : 0 < p)
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    Integrable (fun x ↦ w x ^ p * Real.log (w x)) μ := by
  have hm : AEStronglyMeasurable (fun x ↦ w x ^ p * Real.log (w x)) μ :=
    (hwm.aemeasurable.pow_const p).aestronglyMeasurable.mul
      (hwm.aemeasurable.log).aestronglyMeasurable
  refine (integrable_const ((2 / p) + (max C 1) ^ p * max C 1)).mono' hm ?_
  filter_upwards [hw_pos, hw_le] with x hpos hle
  exact norm_rpow_mul_log_le hpos hle hp

/-- Differentiation under the integral sign of `p ↦ ∫ w(x)^p ∂μ` on `(0, ∞)`. -/
theorem hasDerivAt_integral_rpow {w : α → ℝ} {C p₀ : ℝ} (hp₀ : 0 < p₀)
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    HasDerivAt (fun p : ℝ ↦ ∫ x, w x ^ p ∂μ)
      (∫ x, w x ^ p₀ * Real.log (w x) ∂μ) p₀ := by
  let a : ℝ := p₀ / 2
  let b : ℝ := p₀ + 1
  have ha_pos : 0 < a := by positivity
  have hp_in : p₀ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let B : ℝ := (2 / a) + (max C 1) ^ b * max C 1
  have hmeas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (fun x ↦ w x ^ p) μ :=
    Filter.Eventually.of_forall fun p ↦ (hwm.aemeasurable.pow_const p).aestronglyMeasurable
  have hint0 : Integrable (fun x ↦ w x ^ p₀) μ :=
    integrable_rpow_of_bounded_nonneg hp₀.le hwm (ae_nonneg_of_pos hw_pos) hw_le
  have hmeas' : AEStronglyMeasurable (fun x ↦ w x ^ p₀ * Real.log (w x)) μ :=
    (hwm.aemeasurable.pow_const p₀).aestronglyMeasurable.mul
      (hwm.aemeasurable.log).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ p ∈ Set.Ioo a b, ‖w x ^ p * Real.log (w x)‖ ≤ B := by
    filter_upwards [hw_pos, hw_le] with x hpos hle p hp
    rcases le_or_gt (w x) 1 with hx1 | hx1
    · have hw_mono : w x ^ p ≤ w x ^ a :=
        Real.rpow_le_rpow_of_exponent_ge hpos hx1 hp.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le p)]
      have h1 : w x ^ p * |Real.log (w x)| ≤ ‖w x ^ a * Real.log (w x)‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le a)]
        exact mul_le_mul_of_nonneg_right hw_mono (abs_nonneg _)
      have h2 := norm_rpow_mul_log_le hpos hle ha_pos
      have hpow : (max C 1) ^ a ≤ (max C 1) ^ b :=
        Real.rpow_le_rpow_of_exponent_le (le_max_right C 1) (by dsimp [a, b]; linarith)
      linarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ max C 1 by positivity)]
    · have hp_pos : 0 < p := lt_trans ha_pos hp.1
      have h1 := norm_rpow_mul_log_le hpos hle hp_pos
      have hpow : (max C 1) ^ p ≤ (max C 1) ^ b :=
        Real.rpow_le_rpow_of_exponent_le (le_max_right C 1) hp.2.le
      have hinv : 2 / p ≤ 2 / a := div_le_div_of_nonneg_left zero_le_two ha_pos hp.1.le
      have hprod : (max C 1) ^ p * max C 1 ≤ (max C 1) ^ b * max C 1 :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      linarith
  have hdiff : ∀ᵐ x ∂μ, ∀ p ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ w x ^ t) (w x ^ p * Real.log (w x)) p :=
    hw_pos.mono fun x hpos p _ ↦ (Real.hasStrictDerivAt_const_rpow hpos p).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hp_in)
    hmeas hint0 hmeas' hbound (integrable_const B) hdiff).2

private lemma integral_rpow_holder_step {w : α → ℝ} {C r s u P Q : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hPQ : Real.HolderConjugate P Q)
    (hru : r / P + s / Q = u) (hwm : AEStronglyMeasurable w μ)
    (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    ∫ x, w x ^ u ∂μ ≤ (∫ x, w x ^ r ∂μ) ^ (1 / P) * (∫ x, w x ^ s ∂μ) ^ (1 / Q) := by
  have hm_rpow (t : ℝ) : AEStronglyMeasurable (fun x ↦ w x ^ t) μ :=
    (hwm.aemeasurable.pow_const t).aestronglyMeasurable
  have hint_rpow {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x ↦ w x ^ t) μ :=
    integrable_rpow_of_bounded_nonneg ht hwm hw_nn hw_le
  have hmul_eq : ∫ x, w x ^ u ∂μ = ∫ x, |w x ^ (r / P) * w x ^ (s / Q)| ∂μ := by
    refine integral_congr_ae (hw_nn.mono fun x hx ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hx _))]
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · by_cases hu0 : u = 0
      · subst hu0
        have hr0 : r / P = 0 := by
          have h1 : 0 ≤ r / P := div_nonneg hr hPQ.pos.le
          have h2 : 0 ≤ s / Q := div_nonneg hs hPQ.symm.pos.le
          linarith
        have hs0 : s / Q = 0 := by
          have h1 : 0 ≤ r / P := div_nonneg hr hPQ.pos.le
          have h2 : 0 ≤ s / Q := div_nonneg hs hPQ.symm.pos.le
          linarith
        simp [← hx0, hr0, hs0]
      · have hexp : r / P ≠ 0 ∨ s / Q ≠ 0 := by
          by_contra h
          push Not at h
          apply hu0
          linarith
        rcases hexp with hne | hne
        · rw [← hx0, Real.zero_rpow hu0, Real.zero_rpow hne, zero_mul]
        · rw [← hx0, Real.zero_rpow hu0, Real.zero_rpow hne, mul_zero]
    · rw [← Real.rpow_add hxpos, hru]
  have hP_eq : ∫ x, |w x ^ (r / P)| ^ P ∂μ = ∫ x, w x ^ r ∂μ :=
    integral_congr_ae (hw_nn.mono fun x hx ↦ by
      dsimp only
      rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
        div_mul_cancel₀ _ hPQ.ne_zero])
  have hQ_eq : ∫ x, |w x ^ (s / Q)| ^ Q ∂μ = ∫ x, w x ^ s ∂μ :=
    integral_congr_ae (hw_nn.mono fun x hx ↦ by
      dsimp only
      rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
        div_mul_cancel₀ _ hPQ.symm.ne_zero])
  rw [hmul_eq, ← hP_eq, ← hQ_eq]
  refine integral_abs_mul_le_rpow_mul_rpow hPQ (hm_rpow _) (hm_rpow _) ?_ ?_
  · exact (hint_rpow hr).congr (hw_nn.mono fun x hx ↦ by
      dsimp only
      rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
        div_mul_cancel₀ _ hPQ.ne_zero])
  · exact (hint_rpow hs).congr (hw_nn.mono fun x hx ↦ by
      dsimp only
      rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
        div_mul_cancel₀ _ hPQ.symm.ne_zero])

/-- Cross-product moment inequality from Hölder's inequality: for `0 ≤ p ≤ q` and `a ≥ 0`,
`(∫ w ^ (p + a)) * (∫ w ^ q) ≤ (∫ w ^ p) * (∫ w ^ (q + a))`. -/
theorem integral_rpow_mul_integral_rpow_le {w : α → ℝ} {C p q a : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (ha : 0 ≤ a)
    (hwm : AEStronglyMeasurable w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    (∫ x, w x ^ (p + a) ∂μ) * (∫ x, w x ^ q ∂μ) ≤
      (∫ x, w x ^ p ∂μ) * (∫ x, w x ^ (q + a) ∂μ) := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact (mul_comm _ _).le
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  have hd : 0 < q - p := sub_pos.2 hpq_lt
  let d : ℝ := q - p
  let P : ℝ := (d + a) / d
  let Q : ℝ := (d + a) / a
  have hda : d + a ≠ 0 := by positivity
  have hPQ : Real.HolderConjugate P Q :=
    { inv_add_inv_eq_inv := by
        dsimp [P, Q]
        rw [inv_one]
        field_simp [hda, hd.ne', ha_pos.ne']
      left_pos := by positivity
      right_pos := by positivity }
  have hexp1 : p / P + (q + a) / Q = p + a := by
    dsimp [P, Q, d]; field_simp [hda, hd.ne', ha_pos.ne']; ring
  have hexp2 : p / Q + (q + a) / P = q := by
    dsimp [P, Q, d]; field_simp [hda, hd.ne', ha_pos.ne']; ring
  have hbound1 := integral_rpow_holder_step (r := p) (s := q + a) (u := p + a)
    hp (by linarith) hPQ hexp1 hwm hw_nn hw_le
  have hbound2 := integral_rpow_holder_step (r := p) (s := q + a) (u := q)
    hp (by linarith) hPQ.symm hexp2 hwm hw_nn hw_le
  have h2_nn : 0 ≤ ∫ x, w x ^ q ∂μ :=
    integral_nonneg_of_ae (hw_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  have hIp_nn : 0 ≤ ∫ x, w x ^ p ∂μ :=
    integral_nonneg_of_ae (hw_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  have hIqa_nn : 0 ≤ ∫ x, w x ^ (q + a) ∂μ :=
    integral_nonneg_of_ae (hw_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  have hsum_inv : 1 / P + 1 / Q = 1 := by simpa using hPQ.one_div_add_one_div
  have hprod := mul_le_mul hbound1 hbound2 h2_nn (by positivity)
  calc
    (∫ x, w x ^ (p + a) ∂μ) * (∫ x, w x ^ q ∂μ)
        ≤ ((∫ x, w x ^ p ∂μ) ^ (1 / P) * (∫ x, w x ^ (q + a) ∂μ) ^ (1 / Q)) *
            ((∫ x, w x ^ p ∂μ) ^ (1 / Q) * (∫ x, w x ^ (q + a) ∂μ) ^ (1 / P)) := hprod
    _ = ((∫ x, w x ^ p ∂μ) ^ (1 / P) * (∫ x, w x ^ p ∂μ) ^ (1 / Q)) *
          ((∫ x, w x ^ (q + a) ∂μ) ^ (1 / Q) * (∫ x, w x ^ (q + a) ∂μ) ^ (1 / P)) := by ring
    _ = (∫ x, w x ^ p ∂μ) * (∫ x, w x ^ (q + a) ∂μ) := by
          rw [← Real.rpow_add' hIp_nn (by linarith), hsum_inv, Real.rpow_one,
            ← Real.rpow_add' hIqa_nn (by rw [add_comm]; linarith), add_comm (1 / Q), hsum_inv,
            Real.rpow_one]

/-- Monotonicity of `q ↦ (∫ w ^ (q + a)) / (∫ w ^ q)` on `[0, ∞)` for `a ≥ 0`. -/
theorem monotoneOn_div_integral_rpow [NeZero μ] {w : α → ℝ} {C a : ℝ} (ha : 0 ≤ a)
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    MonotoneOn (fun q : ℝ ↦ (∫ x, w x ^ (q + a) ∂μ) / (∫ x, w x ^ q ∂μ)) (Set.Ici 0) := by
  intro p hp q hq hpq
  have hp_pos := integral_rpow_pos_of_pos hp hwm hw_pos hw_le
  have hq_pos := integral_rpow_pos_of_pos hq hwm hw_pos hw_le
  dsimp only
  rw [div_le_div_iff₀ hp_pos hq_pos, mul_comm (∫ x, w x ^ (q + a) ∂μ)]
  exact integral_rpow_mul_integral_rpow_le hp hpq ha hwm (ae_nonneg_of_pos hw_pos) hw_le

/-- Antitonicity of `p ↦ (∫ w ^ (p - a)) / (∫ w ^ p)` on `[a, ∞)` for `a ≥ 0`. -/
theorem antitoneOn_div_integral_rpow [NeZero μ] {w : α → ℝ} {C a : ℝ} (ha : 0 ≤ a)
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    AntitoneOn (fun p : ℝ ↦ (∫ x, w x ^ (p - a) ∂μ) / (∫ x, w x ^ p ∂μ)) (Set.Ici a) := by
  intro p hp q hq hpq
  have hp_pos := integral_rpow_pos_of_pos (ha.trans hp) hwm hw_pos hw_le
  have hq_pos := integral_rpow_pos_of_pos (ha.trans hq) hwm hw_pos hw_le
  dsimp only
  rw [div_le_div_iff₀ hq_pos hp_pos]
  have hle := integral_rpow_mul_integral_rpow_le (sub_nonneg.2 hp) (sub_le_sub_right hpq a) ha
    hwm (ae_nonneg_of_pos hw_pos) hw_le
  simp_rw [sub_add_cancel] at hle
  rw [mul_comm (∫ x, w x ^ (q - a) ∂μ)]
  exact hle

/-- If `0 < w ≤ C` almost everywhere and `μ ≠ 0`, then `(∫ w ^ (q + 1)) / (∫ w ^ q) ≤ C`. -/
theorem div_integral_rpow_le_const [NeZero μ] {w : α → ℝ} {C q : ℝ} (hq : 0 ≤ q)
    (hwm : AEStronglyMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_le : ∀ᵐ x ∂μ, w x ≤ C) :
    (∫ x, w x ^ (q + 1) ∂μ) / (∫ x, w x ^ q ∂μ) ≤ C := by
  have hq_pos := integral_rpow_pos_of_pos hq hwm hw_pos hw_le
  rw [div_le_iff₀ hq_pos, ← integral_const_mul]
  refine integral_mono_ae
    (integrable_rpow_of_bounded_nonneg (by linarith) hwm (ae_nonneg_of_pos hw_pos) hw_le)
    ((integrable_rpow_of_bounded_nonneg hq hwm (ae_nonneg_of_pos hw_pos) hw_le).const_mul C) ?_
  filter_upwards [hw_pos, hw_le] with x hpos hle
  rw [Real.rpow_add hpos, Real.rpow_one, mul_comm (w x ^ q)]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le q)

/-- Exact derivative formula for the moment ratio `(∫ w₁ ^ p ∂μ) / (∫ w₂ ^ p ∂μ₂)` on
`(0, ∞)`. -/
theorem hasDerivAt_div_integral_rpow {β : Type*} [MeasurableSpace β] {μ₂ : Measure β}
    [IsFiniteMeasure μ₂] [NeZero μ] [NeZero μ₂] {w₁ : α → ℝ} {w₂ : β → ℝ} {C₁ C₂ p : ℝ}
    (hp : 0 < p)
    (hwm₁ : AEStronglyMeasurable w₁ μ) (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x)
    (hw₁_le : ∀ᵐ x ∂μ, w₁ x ≤ C₁)
    (hwm₂ : AEStronglyMeasurable w₂ μ₂) (hw₂_pos : ∀ᵐ y ∂μ₂, 0 < w₂ y)
    (hw₂_le : ∀ᵐ y ∂μ₂, w₂ y ≤ C₂) :
    HasDerivAt
      (fun t : ℝ ↦ (∫ x, w₁ x ^ t ∂μ) / (∫ y, w₂ y ^ t ∂μ₂))
      (((∫ x, w₁ x ^ p ∂μ) / (∫ y, w₂ y ^ p ∂μ₂)) *
        ((∫ x, w₁ x ^ p * Real.log (w₁ x) ∂μ) / (∫ x, w₁ x ^ p ∂μ) -
         (∫ y, w₂ y ^ p * Real.log (w₂ y) ∂μ₂) / (∫ y, w₂ y ^ p ∂μ₂))) p := by
  have h1 := hasDerivAt_integral_rpow hp hwm₁ hw₁_pos hw₁_le
  have h2 := hasDerivAt_integral_rpow hp hwm₂ hw₂_pos hw₂_le
  have hA1 : ∫ x, w₁ x ^ p ∂μ ≠ 0 := (integral_rpow_pos_of_pos hp.le hwm₁ hw₁_pos hw₁_le).ne'
  have hA2 : ∫ y, w₂ y ^ p ∂μ₂ ≠ 0 := (integral_rpow_pos_of_pos hp.le hwm₂ hw₂_pos hw₂_le).ne'
  convert h1.div h2 hA2 using 1
  field_simp [hA1, hA2]

/-- Logarithmic-derivative lower bound: using `1 - 1/x ≤ log x ≤ x - 1`,
`2 - (∫ w₁^(p-1)/∫ w₁^p) - (∫ w₂^(p+1)/∫ w₂^p) ≤`
`(∫ w₁^p log w₁)/∫ w₁^p - (∫ w₂^p log w₂)/∫ w₂^p`. -/
theorem two_sub_div_le_div_log_sub {β : Type*} [MeasurableSpace β] {μ₂ : Measure β}
    [IsFiniteMeasure μ₂] [NeZero μ] [NeZero μ₂] {w₁ : α → ℝ} {w₂ : β → ℝ} {C₁ C₂ p : ℝ}
    (hp : 1 ≤ p)
    (hwm₁ : AEStronglyMeasurable w₁ μ) (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x)
    (hw₁_le : ∀ᵐ x ∂μ, w₁ x ≤ C₁)
    (hwm₂ : AEStronglyMeasurable w₂ μ₂) (hw₂_pos : ∀ᵐ y ∂μ₂, 0 < w₂ y)
    (hw₂_le : ∀ᵐ y ∂μ₂, w₂ y ≤ C₂) :
    2 - (∫ x, w₁ x ^ (p - 1) ∂μ) / (∫ x, w₁ x ^ p ∂μ) -
        (∫ y, w₂ y ^ (p + 1) ∂μ₂) / (∫ y, w₂ y ^ p ∂μ₂) ≤
      (∫ x, w₁ x ^ p * Real.log (w₁ x) ∂μ) / (∫ x, w₁ x ^ p ∂μ) -
        (∫ y, w₂ y ^ p * Real.log (w₂ y) ∂μ₂) / (∫ y, w₂ y ^ p ∂μ₂) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hA1_pos : 0 < ∫ x, w₁ x ^ p ∂μ := integral_rpow_pos_of_pos hp0.le hwm₁ hw₁_pos hw₁_le
  have hA2_pos : 0 < ∫ y, w₂ y ^ p ∂μ₂ := integral_rpow_pos_of_pos hp0.le hwm₂ hw₂_pos hw₂_le
  have hint1_p : Integrable (fun x ↦ w₁ x ^ p) μ :=
    integrable_rpow_of_bounded_nonneg hp0.le hwm₁ (ae_nonneg_of_pos hw₁_pos) hw₁_le
  have hint1_pm1 : Integrable (fun x ↦ w₁ x ^ (p - 1)) μ :=
    integrable_rpow_of_bounded_nonneg (sub_nonneg.2 hp) hwm₁ (ae_nonneg_of_pos hw₁_pos) hw₁_le
  have hint1_log := integrable_rpow_mul_log_of_pos_le hp0 hwm₁ hw₁_pos hw₁_le
  have hint2_p : Integrable (fun y ↦ w₂ y ^ p) μ₂ :=
    integrable_rpow_of_bounded_nonneg hp0.le hwm₂ (ae_nonneg_of_pos hw₂_pos) hw₂_le
  have hint2_pp1 : Integrable (fun y ↦ w₂ y ^ (p + 1)) μ₂ :=
    integrable_rpow_of_bounded_nonneg (by linarith) hwm₂ (ae_nonneg_of_pos hw₂_pos) hw₂_le
  have hint2_log := integrable_rpow_mul_log_of_pos_le hp0 hwm₂ hw₂_pos hw₂_le
  have hlow : (∫ x, w₁ x ^ p ∂μ) - (∫ x, w₁ x ^ (p - 1) ∂μ) ≤
      ∫ x, w₁ x ^ p * Real.log (w₁ x) ∂μ := by
    rw [← integral_sub hint1_p hint1_pm1]
    refine integral_mono_ae (hint1_p.sub hint1_pm1) hint1_log ?_
    filter_upwards [hw₁_pos] with x hx
    have hlog := Real.one_sub_inv_le_log_of_pos hx
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.le p)
    have hinv : w₁ x ^ p * (w₁ x)⁻¹ = w₁ x ^ (p - 1) := by
      rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
    linarith
  have hup : ∫ y, w₂ y ^ p * Real.log (w₂ y) ∂μ₂ ≤
      (∫ y, w₂ y ^ (p + 1) ∂μ₂) - (∫ y, w₂ y ^ p ∂μ₂) := by
    rw [← integral_sub hint2_pp1 hint2_p]
    refine integral_mono_ae hint2_log (hint2_pp1.sub hint2_p) ?_
    filter_upwards [hw₂_pos] with y hy
    have hlog := Real.log_le_sub_one_of_pos hy
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hy.le p)
    have hadd : w₂ y ^ p * w₂ y = w₂ y ^ (p + 1) := by
      rw [Real.rpow_add hy, Real.rpow_one]
    linarith
  have hdiv1 : 1 - (∫ x, w₁ x ^ (p - 1) ∂μ) / (∫ x, w₁ x ^ p ∂μ) ≤
      (∫ x, w₁ x ^ p * Real.log (w₁ x) ∂μ) / (∫ x, w₁ x ^ p ∂μ) := by
    rw [one_sub_div hA1_pos.ne']
    exact div_le_div_of_nonneg_right hlow hA1_pos.le
  have hdiv2 : (∫ y, w₂ y ^ p * Real.log (w₂ y) ∂μ₂) / (∫ y, w₂ y ^ p ∂μ₂) ≤
      (∫ y, w₂ y ^ (p + 1) ∂μ₂) / (∫ y, w₂ y ^ p ∂μ₂) - 1 := by
    rw [div_sub_one hA2_pos.ne']
    exact div_le_div_of_nonneg_right hup hA2_pos.le
  linarith

end ParamMoments

end MeasureTheory

/-! ### Part 2: Laplace Eigenfunctions and Asymptotic $L^p$ Symmetry on Closed Manifolds -/

namespace TauCeti.Manifold

section Eigenfunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A real-valued $C^2$ function `u : M → ℝ` is a Laplace–Beltrami eigenfunction with eigenvalue
`lam` when `Δ u = -lam • u` pointwise (equivalently `laplaceBeltrami I u x = -(lam * u x)`). -/
@[expose] def IsLaplaceEigenfunction (u : M → ℝ) (lam : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x, laplaceBeltrami I u x = -(lam * u x)

/-- Unfolding lemma for `IsLaplaceEigenfunction`. -/
theorem isLaplaceEigenfunction_def {u : M → ℝ} {lam : ℝ} :
    IsLaplaceEigenfunction I u lam =
      (ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x, laplaceBeltrami I u x = -(lam * u x)) :=
  rfl

/-- Characterization lemma for `IsLaplaceEigenfunction`. -/
theorem isLaplaceEigenfunction_iff {u : M → ℝ} {lam : ℝ} :
    IsLaplaceEigenfunction I u lam ↔
      ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x, laplaceBeltrami I u x = -(lam * u x) :=
  Iff.rfl

variable {I}

/-- Smooth (`C²`) regularity of a Laplace eigenfunction. -/
theorem IsLaplaceEigenfunction.contMDiff {u : M → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction I u lam) : ContMDiff I 𝓘(ℝ) 2 u :=
  hu.1

/-- Pointwise eigenvalue equation for a Laplace eigenfunction (`Δu = -λ u`). -/
theorem IsLaplaceEigenfunction.laplaceBeltrami_eq {u : M → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction I u lam) (x : M) :
    laplaceBeltrami I u x = -(lam * u x) :=
  hu.2 x

end Eigenfunction

section ClosedEigenfunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma integral_neg_of_continuous_nonpos {f : M → ℝ} (hf : Continuous f)
    (hle : ∀ x, f x ≤ 0) (hne : ∃ x, f x ≠ 0) :
    ∫ x, f x ∂riemannianVolume I M < 0 := by
  have hint : Integrable (-f) (riemannianVolume I M) :=
    hf.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ x, 0 ≤ (-f) x := fun x ↦ neg_nonneg.2 (hle x)
  have hopen : IsOpen (Function.support (-f)) := by
    have hsup : Function.support (-f) = f ⁻¹' ({0}ᶜ : Set ℝ) := by
      ext x
      simp [Function.mem_support]
    rw [hsup]
    exact isOpen_compl_singleton.preimage hf
  obtain ⟨x₀, hx₀⟩ := hne
  have hne_sup : (Function.support (-f)).Nonempty := ⟨x₀, by simp [hx₀]⟩
  have hpos_m : 0 < riemannianVolume I M (Function.support (-f)) :=
    hopen.measure_pos (riemannianVolume I M) hne_sup
  have hint_neg : 0 < ∫ x, (-f) x ∂riemannianVolume I M :=
      (integral_pos_iff_support_of_nonneg hnn hint).2 hpos_m
  change 0 < ∫ x, -f x ∂riemannianVolume I M at hint_neg
  rw [integral_neg] at hint_neg
  linarith

/-- On a closed preconnected Riemannian manifold, every nonconstant Laplace eigenfunction has a
strictly positive eigenvalue. -/
theorem eigenvalue_pos_of_isLaplaceEigenfunction [PreconnectedSpace M] {u : M → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction I u lam) (hnc : ∃ x y, u x ≠ u y) : 0 < lam := by
  have hne0 : lam ≠ 0 := by
    rintro rfl
    have hΔ : ∀ x, laplaceBeltrami I u x = 0 := fun x ↦ by
      simpa using hu.laplaceBeltrami_eq x
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (apply_eq_of_laplaceBeltrami_eq_zero hu.contMDiff hΔ x y)
  have henergy := integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
    hu.contMDiff (HasCompactSupport.of_compactSpace u) fun x ↦ by
      rw [hu.laplaceBeltrami_eq, neg_mul]
  have hu2_pos : 0 < ∫ x, u x ^ 2 ∂riemannianVolume I M := by
    have hne : ∃ x, u x ^ 2 ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hnc
      by_cases hx : u x = 0
      · exact ⟨y, pow_ne_zero 2 fun hy ↦ hxy (hx.trans hy.symm)⟩
      · exact ⟨x, pow_ne_zero 2 hx⟩
    have hneg := integral_neg_of_continuous_nonpos (I := I) (f := fun x ↦ -(u x ^ 2))
      (hu.contMDiff.continuous.pow 2).neg (fun x ↦ neg_nonpos.2 (sq_nonneg _))
      (hne.imp fun x hx ↦ neg_ne_zero.2 hx)
    rw [integral_neg] at hneg
    linarith
  have hgrad_nn : 0 ≤ ∫ x, ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlam_nn : 0 ≤ lam := by nlinarith [henergy]
  exact lt_of_le_of_ne hlam_nn hne0.symm

/-- Every eigenfunction of a closed Riemannian manifold with nonzero eigenvalue has mean zero
against Riemannian volume. -/
theorem integral_eq_zero_of_isLaplaceEigenfunction {u : M → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction I u lam) (hlam : lam ≠ 0) :
    ∫ x, u x ∂riemannianVolume I M = 0 := by
  have h0 := integral_laplaceBeltrami_eq_zero hu.contMDiff (HasCompactSupport.of_compactSpace u)
  have heq : (fun x ↦ laplaceBeltrami I u x) = fun x ↦ -lam * u x := by
    ext x
    rw [hu.laplaceBeltrami_eq, neg_mul]
  rw [heq, integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 hlam)

/-- For every nonconstant eigenfunction on a closed preconnected Riemannian manifold, the positive
and negative parts have equal $L^1$ norms. -/
theorem eLpNorm_one_indicator_pos_eq_neg_of_isLaplaceEigenfunction [PreconnectedSpace M]
    {u : M → ℝ} {lam : ℝ} (hu : IsLaplaceEigenfunction I u lam) (hnc : ∃ x y, u x ≠ u y) :
    eLpNorm ({x | 0 < u x}.indicator u) 1 (riemannianVolume I M) =
      eLpNorm ({x | u x < 0}.indicator (-u)) 1 (riemannianVolume I M) :=
  eLpNorm_one_indicator_pos_eq_neg
    (hu.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u))
    (integral_eq_zero_of_isLaplaceEigenfunction hu
      (eigenvalue_pos_of_isLaplaceEigenfunction hu hnc).ne')

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma eLpNorm_indicator_pos_bounds_aux {u : M → ℝ}
    (hu : Continuous u) (hpos : ∃ x, 0 < u x) {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M) ∧
      eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M) < ⊤ := by
  have hlt : eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M) < ⊤ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
    have hm : AEStronglyMeasurable ({x | 0 < u x}.indicator u) (riemannianVolume I M) :=
      hu.measurable.indicator (measurableSet_lt measurable_const hu.measurable)
        |>.aestronglyMeasurable
    refine (MemLp.of_bound hm C (Eventually.of_forall fun x ↦ ?_)).eLpNorm_lt_top
    simp only [Set.indicator_apply, Real.norm_eq_abs]
    split_ifs
    · exact hC x (Set.mem_univ x)
    · simpa using le_trans (norm_nonneg (u x)) (hC x (Set.mem_univ x))
  refine ⟨?_, hlt⟩
  obtain ⟨x₀, hx₀⟩ := hpos
  let r : ℝ := u x₀ / 2
  have hr_pos : 0 < r := half_pos hx₀
  let U : Set M := {x | r < u x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hu
  have hx₀U : x₀ ∈ U := by simp [U, r, hx₀]
  have hU_pos : 0 < riemannianVolume I M U := hU_open.measure_pos (riemannianVolume I M) ⟨x₀, hx₀U⟩
  have hU_top : riemannianVolume I M U ≠ ⊤ := measure_ne_top _ _
  have hconst_pos : 0 < ‖r‖ₑ * riemannianVolume I M U ^ (1 / p.toReal) :=
    ENNReal.mul_pos (by simp [hr_pos.ne']) (ENNReal.rpow_pos hU_pos hU_top).ne'
  refine hconst_pos.trans_le ?_
  rw [← eLpNorm_indicator_const' hU_open.measurableSet.nullMeasurableSet hU_pos.ne' hp]
  refine eLpNorm_mono_eNorm
    (measurable_const.indicator hU_open.measurableSet |>.aestronglyMeasurable) fun x ↦ ?_
  by_cases hxU : x ∈ U
  · have hx_pos : 0 < u x := lt_trans hr_pos hxU
    rw [Set.indicator_of_mem hxU, Set.indicator_of_mem (show x ∈ {y | 0 < u y} from hx_pos),
      Real.eNorm_eq_ofReal hr_pos.le, Real.eNorm_eq_ofReal hx_pos.le]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hxU)
  · simp [Set.indicator_of_notMem hxU]

/-- On a closed preconnected Riemannian manifold, the positive part of any nonconstant eigenfunction
has strictly positive and finite $L^p$ norm for all `p ≠ 0`. -/
theorem eLpNorm_indicator_pos_pos_lt_top [PreconnectedSpace M] {u : M → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction I u lam) (hnc : ∃ x y, u x ≠ u y) {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M) ∧
      eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M) < ⊤ := by
  have hmean := integral_eq_zero_of_isLaplaceEigenfunction hu
    (eigenvalue_pos_of_isLaplaceEigenfunction hu hnc).ne'
  have hne0 : ∃ x, u x ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hnc
    by_cases hx : u x = 0
    · exact ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  have hex : ∃ x, 0 < u x := by
    by_contra hno
    push Not at hno
    have hlt := integral_neg_of_continuous_nonpos (I := I) hu.contMDiff.continuous hno hne0
    linarith
  exact eLpNorm_indicator_pos_bounds_aux hu.contMDiff.continuous hex hp

/-- On a closed preconnected Riemannian manifold, the negative part of any nonconstant eigenfunction
has strictly positive and finite $L^p$ norm for all `p ≠ 0`. -/
theorem eLpNorm_indicator_neg_pos_lt_top [PreconnectedSpace M] {u : M → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction I u lam) (hnc : ∃ x y, u x ≠ u y) {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < eLpNorm ({x | u x < 0}.indicator (-u)) p (riemannianVolume I M) ∧
      eLpNorm ({x | u x < 0}.indicator (-u)) p (riemannianVolume I M) < ⊤ := by
  have hmean := integral_eq_zero_of_isLaplaceEigenfunction hu
    (eigenvalue_pos_of_isLaplaceEigenfunction hu hnc).ne'
  have hne0 : ∃ x, (-u) x ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hnc
    by_cases hx : u x = 0
    · exact ⟨y, fun hy ↦ hxy (hx.trans (neg_eq_zero.1 hy).symm)⟩
    · exact ⟨x, neg_ne_zero.2 hx⟩
  have hex : ∃ x, 0 < (-u) x := by
    by_contra hno
    push Not at hno
    have hlt := integral_neg_of_continuous_nonpos (I := I) hu.contMDiff.continuous.neg hno hne0
    change ∫ x, -u x ∂riemannianVolume I M < 0 at hlt
    rw [integral_neg] at hlt
    linarith
  simpa using eLpNorm_indicator_pos_bounds_aux hu.contMDiff.continuous.neg hex hp

/-- For any nonconstant eigenfunction on a closed preconnected Riemannian manifold, the $L^1$ ratio
of positive and negative parts equals `1`. -/
theorem eLpNorm_toReal_ratio_one_of_isLaplaceEigenfunction [PreconnectedSpace M]
    {u : M → ℝ} {lam : ℝ} (hu : IsLaplaceEigenfunction I u lam) (hnc : ∃ x y, u x ≠ u y) :
    (eLpNorm ({x | 0 < u x}.indicator u) 1 (riemannianVolume I M)).toReal /
      (eLpNorm ({x | u x < 0}.indicator (-u)) 1 (riemannianVolume I M)).toReal = 1 := by
  have hlt := eLpNorm_indicator_neg_pos_lt_top hu hnc one_ne_zero
  have hne : (eLpNorm ({x | u x < 0}.indicator (-u)) 1 (riemannianVolume I M)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hlt.1.ne' hlt.2.ne).ne'
  rw [eLpNorm_one_indicator_pos_eq_neg_of_isLaplaceEigenfunction hu hnc, div_self hne]

end ClosedEigenfunction

section AsymptoticSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Asymptotic $L^p$-norm symmetry of eigenfunctions on a Riemannian manifold `(M, g)`: for every
`ε > 0`, there exists `Λ : ℝ` such that every nonconstant Laplace eigenfunction `u` with
eigenvalue `lam ≥ Λ` satisfies `|‖u₊‖_p / ‖u₋‖_p - 1| < ε`. -/
@[expose] def HasAsymptoticLpEigenfunctionSymmetry (p : ℝ≥0∞) : Prop :=
  ∀ ε > 0, ∃ Λ : ℝ, ∀ (lam : ℝ) (u : M → ℝ),
    Λ ≤ lam → IsLaplaceEigenfunction I u lam → (∃ x y, u x ≠ u y) →
      |(eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M)).toReal /
        (eLpNorm ({x | u x < 0}.indicator (-u)) p (riemannianVolume I M)).toReal - 1| < ε

/-- Unfolding lemma for `HasAsymptoticLpEigenfunctionSymmetry`. -/
theorem hasAsymptoticLpEigenfunctionSymmetry_def (p : ℝ≥0∞) :
    HasAsymptoticLpEigenfunctionSymmetry I M p =
      ∀ ε > 0, ∃ Λ : ℝ, ∀ (lam : ℝ) (u : M → ℝ),
        Λ ≤ lam → IsLaplaceEigenfunction I u lam → (∃ x y, u x ≠ u y) →
          |(eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M)).toReal /
            (eLpNorm ({x | u x < 0}.indicator (-u)) p (riemannianVolume I M)).toReal - 1| < ε :=
  rfl

/-- Characterization lemma for `HasAsymptoticLpEigenfunctionSymmetry`. -/
theorem hasAsymptoticLpEigenfunctionSymmetry_iff (p : ℝ≥0∞) :
    HasAsymptoticLpEigenfunctionSymmetry I M p ↔
      ∀ ε > 0, ∃ Λ : ℝ, ∀ (lam : ℝ) (u : M → ℝ),
        Λ ≤ lam → IsLaplaceEigenfunction I u lam → (∃ x y, u x ≠ u y) →
          |(eLpNorm ({x | 0 < u x}.indicator u) p (riemannianVolume I M)).toReal /
            (eLpNorm ({x | u x < 0}.indicator (-u)) p (riemannianVolume I M)).toReal - 1| < ε :=
  Iff.rfl

/-- On every closed preconnected Riemannian manifold, asymptotic $L^1$ symmetry holds (with exact
ratio `1` for every nonconstant eigenfunction). -/
theorem hasAsymptoticLpEigenfunctionSymmetry_one [I.Boundaryless] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [PreconnectedSpace M] :
    HasAsymptoticLpEigenfunctionSymmetry I M 1 := fun ε hε ↦ ⟨0, fun _ u _ hu hnc ↦ by
  rw [eLpNorm_toReal_ratio_one_of_isLaplaceEigenfunction hu hnc, sub_self, abs_zero]
  exact hε⟩

/-- Any sequence of nonconstant eigenfunctions `u n` with `lam n → ∞` whose $L^p$ ratios fail to
converge to `1` refutes `HasAsymptoticLpEigenfunctionSymmetry I M p`. -/
theorem not_hasAsymptoticLpEigenfunctionSymmetry_of_seq {p : ℝ≥0∞}
    {lam : ℕ → ℝ} {u : ℕ → M → ℝ}
    (hlim : Tendsto lam atTop atTop)
    (heig : ∀ n, IsLaplaceEigenfunction I (u n) (lam n))
    (hnc : ∀ n, ∃ x y, u n x ≠ u n y)
    (hnot : ¬ Tendsto (fun n ↦
      (eLpNorm ({x | 0 < u n x}.indicator (u n)) p (riemannianVolume I M)).toReal /
        (eLpNorm ({x | u n x < 0}.indicator (-u n)) p (riemannianVolume I M)).toReal)
      atTop (𝓝 1)) :
    ¬ HasAsymptoticLpEigenfunctionSymmetry I M p := by
  intro hsym
  apply hnot
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Λ, hΛ⟩ := hsym ε hε
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hlim Λ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact hΛ (lam n) (u n) (hN n hn) (heig n) (hnc n)

end AsymptoticSymmetry

end TauCeti.Manifold

/-! ### Part 3: Scaling and Coordinate-Projection Stability on the Flat Torus -/

namespace UnitAddTorus

open scoped FlatTorus

section Scaling

variable {d : ℕ}

private lemma measurePreserving_nsmul_unitAddCircle {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (fun x : UnitAddCircle ↦ n • x)
      (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hsurj : Function.Surjective (nsmulAddMonoidHom (α := UnitAddCircle) n) := by
    intro y
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((r / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    change n • ((r / (n : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  exact (nsmulAddMonoidHom (α := UnitAddCircle) n).measurePreserving
    (continuous_nsmul n) hsurj rfl

/-- Coordinatewise dilation `z ↦ n • z` (`n ≠ 0`) preserves Haar `volume` on
`UnitAddTorus (Fin d)`. -/
theorem measurePreserving_nsmul {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (fun z : UnitAddTorus (Fin d) ↦ n • z)
      (volume : Measure (UnitAddTorus (Fin d))) (volume : Measure (UnitAddTorus (Fin d))) := by
  change MeasurePreserving (fun z (i : Fin d) ↦ n • z i)
    (Measure.pi fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (Measure.pi fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_nsmul_unitAddCircle hn

/-- Compatibility of `n • ·` with `UnitAddTorus.ofEuclidean d`. -/
@[simp]
theorem ofEuclidean_nsmul (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ofEuclidean d ((n : ℝ) • x) = n • ofEuclidean d x := by
  ext i
  rw [ofEuclidean_apply, Pi.smul_apply, ofEuclidean_apply]
  change (((n : ℝ) * x.ofLp i : ℝ) : UnitAddCircle) = n • (x.ofLp i : UnitAddCircle)
  rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]

/-- Right-composition by `z ↦ n • z` scales the Laplace–Beltrami operator on the flat torus by
`n ^ 2`. -/
theorem laplaceBeltrami_comp_nsmul {u : UnitAddTorus (Fin d) → ℝ} (n : ℕ)
    (hu : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 u)
    (z : UnitAddTorus (Fin d)) :
    laplaceBeltrami (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (fun w ↦ u (n • w)) z =
      (n : ℝ) ^ 2 * laplaceBeltrami (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) u (n • z) := by
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean d z
  have hu_Eucl : ContDiff ℝ 2 (u ∘ ofEuclidean d) :=
    contMDiff_iff_contDiff_comp_ofEuclidean.1 hu
  have hcomp_fun : (fun w ↦ u (n • w)) ∘ ofEuclidean d =
      fun y ↦ (u ∘ ofEuclidean d) ((n : ℝ) • y) := by
    ext y
    simp [ofEuclidean_nsmul]
  have hcomp_reg : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 2
      (fun w ↦ u (n • w)) := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hcomp_fun]
    exact hu_Eucl.comp (contDiff_const_smul (n : ℝ))
  rw [laplaceBeltrami_ofEuclidean hcomp_reg.contMDiffAt, hcomp_fun,
    TauCeti.laplacian_comp_smul_right (n : ℝ) (u ∘ ofEuclidean d), ← ofEuclidean_nsmul,
    laplaceBeltrami_ofEuclidean hu.contMDiffAt]
  rfl

/-- Dilation by `n : ℕ` takes a Laplace eigenfunction with eigenvalue `lam` on
`UnitAddTorus (Fin d)` to one with eigenvalue `(n : ℝ) ^ 2 * lam`. -/
theorem isLaplaceEigenfunction_comp_nsmul {u : UnitAddTorus (Fin d) → ℝ} {lam : ℝ} (n : ℕ)
    (hu : IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) u lam) :
    IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (fun w ↦ u (n • w)) ((n : ℝ) ^ 2 * lam) := by
  have hu_Eucl : ContDiff ℝ 2 (u ∘ ofEuclidean d) :=
    contMDiff_iff_contDiff_comp_ofEuclidean.1 hu.contMDiff
  have hcomp_fun : (fun w ↦ u (n • w)) ∘ ofEuclidean d =
      fun y ↦ (u ∘ ofEuclidean d) ((n : ℝ) • y) := by
    ext y
    simp [ofEuclidean_nsmul]
  have hcomp_reg : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 2
      (fun w ↦ u (n • w)) := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hcomp_fun]
    exact hu_Eucl.comp (contDiff_const_smul (n : ℝ))
  refine ⟨hcomp_reg, fun z ↦ ?_⟩
  rw [laplaceBeltrami_comp_nsmul n hu.contMDiff z, hu.laplaceBeltrami_eq (n • z)]
  ring

private lemma eLpNorm_indicator_pos_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {u : β → ℝ} (hu : AEStronglyMeasurable u ν) (p : ℝ≥0∞) :
    eLpNorm ({x | 0 < u (f x)}.indicator (fun x ↦ u (f x))) p μ =
      eLpNorm ({y | 0 < u y}.indicator u) p ν := by
  have hfun : {x | 0 < u (f x)}.indicator (fun x ↦ u (f x)) =
      ({y | 0 < u y}.indicator u) ∘ f := by
    ext x
    simp [Set.indicator_apply]
  have hm_pos : AEStronglyMeasurable ({y | 0 < u y}.indicator u) ν :=
    MeasureTheory.aestronglyMeasurable_indicator_pos hu
  rw [hfun]
  exact eLpNorm_comp_measurePreserving hm_pos hf

private lemma eLpNorm_indicator_neg_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {u : β → ℝ} (hu : AEStronglyMeasurable u ν) (p : ℝ≥0∞) :
    eLpNorm ({x | u (f x) < 0}.indicator (fun x ↦ -(u (f x)))) p μ =
      eLpNorm ({y | u y < 0}.indicator (-u)) p ν := by
  simpa using eLpNorm_indicator_pos_comp_mp hf hu.neg p

/-- Dilation by `n ≠ 0` preserves the $L^p$ seminorm of the positive part on `(UnitAddTorus (Fin d),
flatMetric d)`. -/
theorem eLpNorm_indicator_pos_comp_nsmul {u : UnitAddTorus (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (UnitAddTorus (Fin d))))
    {n : ℕ} (hn : n ≠ 0) (p : ℝ≥0∞) :
    eLpNorm ({z | 0 < u (n • z)}.indicator (fun z ↦ u (n • z))) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) =
      eLpNorm ({z | 0 < u z}.indicator u) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) := by
  rw [riemannianVolume_flatMetric_eq_volume]
  exact eLpNorm_indicator_pos_comp_mp (measurePreserving_nsmul hn) hu p

/-- Dilation by `n ≠ 0` preserves the $L^p$ seminorm of the negative part on `(UnitAddTorus (Fin d),
flatMetric d)`. -/
theorem eLpNorm_indicator_neg_comp_nsmul {u : UnitAddTorus (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (UnitAddTorus (Fin d))))
    {n : ℕ} (hn : n ≠ 0) (p : ℝ≥0∞) :
    eLpNorm ({z | u (n • z) < 0}.indicator (fun z ↦ -(u (n • z)))) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) =
      eLpNorm ({z | u z < 0}.indicator (-u)) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) := by
  rw [riemannianVolume_flatMetric_eq_volume]
  exact eLpNorm_indicator_neg_comp_mp (measurePreserving_nsmul hn) hu p

end Scaling

section Projection

variable {m d : ℕ}

/-- Projection onto the first `m ≤ d` coordinates preserves Haar `volume` on the unit torus. -/
theorem measurePreserving_castLE (h : m ≤ d) :
    MeasurePreserving (fun (z : UnitAddTorus (Fin d)) (i : Fin m) ↦ z (Fin.castLE h i))
      (volume : Measure (UnitAddTorus (Fin d))) (volume : Measure (UnitAddTorus (Fin m))) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  exact TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) (Fin.castLEEmb h)

private def euclidCastLE (h : m ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin m ↦
      ContinuousLinearMap.proj (R := ℝ) (Fin.castLE h i))).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma ofEuclidean_euclidCastLE (h : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ofEuclidean m (euclidCastLE h x) = fun i ↦ ofEuclidean d x (Fin.castLE h i) := by
  ext i
  rw [ofEuclidean_apply, ofEuclidean_apply]
  rfl

private lemma euclidCastLE_basisFun (h : m ≤ d) (j : Fin d) :
    euclidCastLE h (EuclideanSpace.basisFun (Fin d) ℝ j) =
      if hj : (j : ℕ) < m then EuclideanSpace.basisFun (Fin m) ℝ ⟨j, hj⟩ else 0 := by
  by_cases hj : (j : ℕ) < m
  · simp only [hj, ↓reduceDIte]
    ext i
    change (EuclideanSpace.basisFun (Fin d) ℝ j).ofLp (Fin.castLE h i) =
      (EuclideanSpace.basisFun (Fin m) ℝ ⟨j, hj⟩).ofLp i
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    simp [Fin.ext_iff]
  · simp only [hj, ↓reduceDIte]
    ext i
    change (EuclideanSpace.basisFun (Fin d) ℝ j).ofLp (Fin.castLE h i) =
      (0 : EuclideanSpace ℝ (Fin m)).ofLp i
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hne : Fin.castLE h i ≠ j := fun heq ↦ hj (by simp [← heq])
    simp [hne]

/-- Lifting a `C²` function along coordinate projection `UnitAddTorus (Fin d) → UnitAddTorus
(Fin m)` (`m ≤ d`) commutes with the Laplace–Beltrami operator of the flat metric. -/
theorem laplaceBeltrami_comp_castLE (h : m ≤ d) {u : UnitAddTorus (Fin m) → ℝ}
    (hu : ContMDiff (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 u)
    (z : UnitAddTorus (Fin d)) :
    laplaceBeltrami (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (fun w ↦ u fun i ↦ w (Fin.castLE h i)) z =
      laplaceBeltrami (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ)) u
        (fun i ↦ z (Fin.castLE h i)) := by
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean d z
  have hu_Eucl : ContDiff ℝ 2 (u ∘ ofEuclidean m) :=
    contMDiff_iff_contDiff_comp_ofEuclidean.1 hu
  have hcomp_fun : (fun w : UnitAddTorus (Fin d) ↦ u fun i ↦ w (Fin.castLE h i)) ∘
      ofEuclidean d = (u ∘ ofEuclidean m) ∘ euclidCastLE h := by
    ext y
    simp only [Function.comp_apply, ofEuclidean_euclidCastLE]
  have hcomp_reg : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 2
      (fun w : UnitAddTorus (Fin d) ↦ u fun i ↦ w (Fin.castLE h i)) := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hcomp_fun]
    exact hu_Eucl.comp (euclidCastLE h).contDiff
  rw [laplaceBeltrami_ofEuclidean hcomp_reg.contMDiffAt, ← ofEuclidean_euclidCastLE h x,
    laplaceBeltrami_ofEuclidean hu.contMDiffAt, hcomp_fun,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin m) ℝ)]
  have hiter := (euclidCastLE h).iteratedFDeriv_comp_right hu_Eucl x (i := 2) (by norm_num)
  have hterm (j : Fin d) :
      iteratedFDeriv ℝ 2 ((u ∘ ofEuclidean m) ∘ euclidCastLE h) x
          ![(EuclideanSpace.basisFun (Fin d) ℝ) j, (EuclideanSpace.basisFun (Fin d) ℝ) j] =
        if hj : (j : ℕ) < m then
          iteratedFDeriv ℝ 2 (u ∘ ofEuclidean m) (euclidCastLE h x)
            ![(EuclideanSpace.basisFun (Fin m) ℝ) ⟨j, hj⟩,
              (EuclideanSpace.basisFun (Fin m) ℝ) ⟨j, hj⟩]
        else 0 := by
    rw [hiter, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hvec : (fun k : Fin 2 ↦ euclidCastLE h (![(EuclideanSpace.basisFun (Fin d) ℝ) j,
        (EuclideanSpace.basisFun (Fin d) ℝ) j] k)) =
        ![euclidCastLE h (EuclideanSpace.basisFun (Fin d) ℝ j),
          euclidCastLE h (EuclideanSpace.basisFun (Fin d) ℝ j)] := by
      ext k i
      fin_cases k <;> rfl
    rw [hvec, euclidCastLE_basisFun h j]
    split_ifs with hj
    · rfl
    · exact (iteratedFDeriv ℝ 2 (u ∘ ofEuclidean m) (euclidCastLE h x)).map_coord_zero 0 rfl
  simp_rw [hterm]
  let S : Finset (Fin d) := Finset.univ.image (Fin.castLE h)
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_]
  · dsimp only [S]
    have hinj : Set.InjOn (Fin.castLE h) (↑(Finset.univ : Finset (Fin m))) :=
      fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  · by_cases hj : (j : ℕ) < m
    · exfalso
      exact hjS (Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · simp [hj]

/-- Coordinate lifting from `UnitAddTorus (Fin m)` to `UnitAddTorus (Fin d)` (`m ≤ d`) preserves
Laplace eigenfunctions with the same eigenvalue. -/
theorem isLaplaceEigenfunction_comp_castLE (h : m ≤ d) {u : UnitAddTorus (Fin m) → ℝ} {lam : ℝ}
    (hu : IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ)) u lam) :
    IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (fun w : UnitAddTorus (Fin d) ↦ u fun i ↦ w (Fin.castLE h i)) lam := by
  have hu_Eucl : ContDiff ℝ 2 (u ∘ ofEuclidean m) :=
    contMDiff_iff_contDiff_comp_ofEuclidean.1 hu.contMDiff
  have hcomp_fun : (fun w : UnitAddTorus (Fin d) ↦ u fun i ↦ w (Fin.castLE h i)) ∘
      ofEuclidean d = (u ∘ ofEuclidean m) ∘ euclidCastLE h := by
    ext y
    simp only [Function.comp_apply, ofEuclidean_euclidCastLE]
  have hcomp_reg : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 2
      (fun w : UnitAddTorus (Fin d) ↦ u fun i ↦ w (Fin.castLE h i)) := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hcomp_fun]
    exact hu_Eucl.comp (euclidCastLE h).contDiff
  refine ⟨hcomp_reg, fun z ↦ ?_⟩
  rw [laplaceBeltrami_comp_castLE h hu.contMDiff z, hu.laplaceBeltrami_eq]

/-- Coordinate lifting preserves the $L^p$ seminorm of the positive part on `(UnitAddTorus (Fin d),
flatMetric d)`. -/
theorem eLpNorm_indicator_pos_comp_castLE (h : m ≤ d) {u : UnitAddTorus (Fin m) → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (UnitAddTorus (Fin m)))) (p : ℝ≥0∞) :
    eLpNorm ({w | 0 < u fun i ↦ w (Fin.castLE h i)}.indicator
        (fun w ↦ u fun i ↦ w (Fin.castLE h i))) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) =
      eLpNorm ({z | 0 < u z}.indicator u) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ)) (UnitAddTorus (Fin m))) := by
  rw [riemannianVolume_flatMetric_eq_volume, riemannianVolume_flatMetric_eq_volume]
  exact eLpNorm_indicator_pos_comp_mp (measurePreserving_castLE h) hu p

/-- Coordinate lifting preserves the $L^p$ seminorm of the negative part on `(UnitAddTorus (Fin d),
flatMetric d)`. -/
theorem eLpNorm_indicator_neg_comp_castLE (h : m ≤ d) {u : UnitAddTorus (Fin m) → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (UnitAddTorus (Fin m)))) (p : ℝ≥0∞) :
    eLpNorm ({w | (u fun i ↦ w (Fin.castLE h i)) < 0}.indicator
        (fun w ↦ -(u fun i ↦ w (Fin.castLE h i)))) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus (Fin d))) =
      eLpNorm ({z | u z < 0}.indicator (-u)) p
        (riemannianVolume (ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ)) (UnitAddTorus (Fin m))) := by
  rw [riemannianVolume_flatMetric_eq_volume, riemannianVolume_flatMetric_eq_volume]
  exact eLpNorm_indicator_neg_comp_mp (measurePreserving_castLE h) hu p

end Projection

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the flat unit circle `UnitAddTorus (Fin 1)`:
the Fourier mode `z ↦ cos (2π z₀)` is a nonconstant Laplace eigenfunction with eigenvalue
`4π² > 0`, every frequency-scaled mode `n • z` is an eigenfunction with eigenvalue `4π² n²`,
its $L^1$ positive/negative ratio is `1`, and asymptotic $L^1$ symmetry holds. -/
theorem witness_laplaceEigenfunction_circle :
    HasAsymptoticLpEigenfunctionSymmetry
        (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)) 1 ∧
      ∃ u : UnitAddTorus (Fin 1) → ℝ,
        IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) u (4 * π ^ 2) ∧
        (∃ x y, u x ≠ u y) ∧
        (∀ n : ℕ, IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
          (fun w ↦ u (n • w)) ((n : ℝ) ^ 2 * (4 * π ^ 2))) ∧
        (eLpNorm ({x | 0 < u x}.indicator u) 1
            (riemannianVolume (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
              (UnitAddTorus (Fin 1)))).toReal /
          (eLpNorm ({x | u x < 0}.indicator (-u)) 1
            (riemannianVolume (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
              (UnitAddTorus (Fin 1)))).toReal = 1 := by
  let k₀ : Fin 1 → ℤ := Pi.single (0 : Fin 1) (1 : ℤ)
  let u : UnitAddTorus (Fin 1) → ℝ := fun z ↦ (UnitAddTorus.mFourier k₀ z).re
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hu_comp : u ∘ ofEuclidean 1 = fun x ↦ Real.cos (2 * π * L x) := by
    ext x
    have hprod : ∏ i : Fin 1, AddCircle.fourier (k₀ i) (ofEuclidean 1 x i) =
        AddCircle.fourier (1 : ℤ) (ofEuclidean 1 x 0) := by
      rw [Fin.prod_univ_one]
      rfl
    change (UnitAddTorus.mFourier k₀ (ofEuclidean 1 x)).re = Real.cos (2 * π * L x)
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [hprod]
    simp only [ofEuclidean_apply, AddCircle.fourier_coe_apply, Int.cast_one]
    rw [show (2 * ↑π * Complex.I * 1 * ↑(x.ofLp 0) / ↑(1 : ℝ) : ℂ) =
        ↑(2 * π * x.ofLp 0) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
    rfl
  have hu_smooth : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 u := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hu_comp]
    exact Real.contDiff_cos.comp (contDiff_const.mul L.contDiff)
  have heig : IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) u (4 * π ^ 2) := by
    refine ⟨hu_smooth, fun z ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_ofEuclidean 1 z
    rw [laplaceBeltrami_ofEuclidean hu_smooth.contMDiffAt, hu_comp,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 1) ℝ)]
    have h1 : ∀ y : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt (fun t ↦ Real.cos (2 * π * L t)) ((-Real.sin (2 * π * L y) * (2 * π)) • L) y :=
      fun y ↦ by
        have hcos := (Real.hasDerivAt_cos (2 * π * L y)).comp_hasFDerivAt y
          (L.hasFDerivAt.const_mul (2 * π))
        rwa [smul_smul] at hcos
    have hf1 : fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (2 * π * L t)) =
        fun y ↦ (-Real.sin (2 * π * L y) * (2 * π)) • L := funext fun y ↦ (h1 y).fderiv
    have h2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (-Real.sin (2 * π * L y) * (2 * π)) • L)
        ((((-Real.cos (2 * π * L x) * (2 * π)) * (2 * π)) • L).smulRight L) x := by
      have hs := ((Real.hasDerivAt_sin (2 * π * L x)).neg.mul_const (2 * π)).comp_hasFDerivAt x
        (L.hasFDerivAt.const_mul (2 * π))
      rw [smul_smul] at hs
      exact hs.smul_const L
    dsimp only
    rw [Fin.sum_univ_one, iteratedFDeriv_two_apply, hf1, h2.fderiv]
    change (((-Real.cos (2 * π * L x) * (2 * π)) * (2 * π)) • L)
        ((EuclideanSpace.basisFun (Fin 1) ℝ) 0) *
        L ((EuclideanSpace.basisFun (Fin 1) ℝ) 0) = _
    have hL0 : L ((EuclideanSpace.basisFun (Fin 1) ℝ) 0) = 1 := by
      simp [L, EuclideanSpace.basisFun_apply]
    simp only [smul_apply, smul_eq_mul, hL0, mul_one]
    have hu_eq : u (ofEuclidean 1 x) = Real.cos (2 * π * L x) := congrFun hu_comp x
    rw [hu_eq]
    ring
  have hnc : ∃ x y, u x ≠ u y := by
    let x₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 0)
    let x₂ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / 2)
    refine ⟨ofEuclidean 1 x₁, ofEuclidean 1 x₂, ?_⟩
    have h1 : u (ofEuclidean 1 x₁) = Real.cos (2 * π * L x₁) := congrFun hu_comp x₁
    have h2 : u (ofEuclidean 1 x₂) = Real.cos (2 * π * L x₂) := congrFun hu_comp x₂
    have hLx1 : L x₁ = 0 := rfl
    have hLx2 : L x₂ = 1 / 2 := rfl
    rw [h1, h2, hLx1, hLx2, show (2 * π * (1 / 2 : ℝ)) = π by ring]
    norm_num [Real.cos_pi]
  exact ⟨hasAsymptoticLpEigenfunctionSymmetry_one _ _, u, heig, hnc,
    fun n ↦ isLaplaceEigenfunction_comp_nsmul n heig,
    eLpNorm_toReal_ratio_one_of_isLaplaceEigenfunction heig hnc⟩

/-- Sharpness witness for the nonconstancy hypothesis `(∃ x y, u x ≠ u y)` in
`eigenvalue_pos_of_isLaplaceEigenfunction` and `integral_eq_zero_of_isLaplaceEigenfunction`:
the constant eigenfunction `1` on `UnitAddTorus (Fin 1)` has eigenvalue `0` and integral `1`. -/
theorem witness_const_one_eigenvalue_zero :
    IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) 0 ∧
      (¬ ∃ x y : UnitAddTorus (Fin 1),
        (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) x ≠
          (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) y) ∧
      ∫ _ : UnitAddTorus (Fin 1), (1 : ℝ)
          ∂riemannianVolume (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 1)) = 1 :=
  ⟨⟨contMDiff_const, fun _ ↦ by simp [laplaceBeltrami_const]⟩,
    fun ⟨_, _, h⟩ ↦ h rfl, by simp [Measure.real, riemannianVolume_flatMetric_univ]⟩

end Witnesses

end UnitAddTorus
