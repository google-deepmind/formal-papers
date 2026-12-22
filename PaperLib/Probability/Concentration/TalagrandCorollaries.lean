module

public import PaperLib.Probability.Concentration.TalagrandConvex
public import TauCeti.Probability.Quantile.Median
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Corollaries of Talagrand's Convex-Distance Concentration Inequality

This module develops (under standard Lean axioms) measure-theoretic median and Gaussian layer-cake
transfer tools,
certifiable-function and geometric Lipschitz/convexity lemmas, and consequences in Lean with
standard axioms of
`ProbabilityTheory.talagrand_convexDist_concentration`: quasiconvex and concave box concentration,
median-to-mean and variance transfers, sub-critical exponential moments, Talagrand's certifiable
function inequality, convex-set distance concentration, and shift-free operator-norm concentration
for independent bounded-entry rectangular and symmetric matrices.

## Main declarations

* `ProbabilityTheory.IsMedian` (bridging to `MeasureTheory.Measure.IsMedian` on the pushforward
  law `μ.map Z`), `ProbabilityTheory.exists_isMedian`, and Gaussian layer-cake
  transfers (`integrable_of_gaussian_median_tail`, `memLp_two_of_gaussian_median_tail`,
  `abs_integral_sub_le_of_gaussian_median_tail`,
  `measureReal_abs_sub_integral_ge_le_of_gaussian_median_tail`,
  `variance_le_of_gaussian_median_tail`): proved under standard Lean axioms, medians and
  tail-to-moment transfers.
* `ProbabilityTheory.IsCertifiable`, `ProbabilityTheory.le_talagrandConvexDist_of_isCertifiable`,
  `ProbabilityTheory.convexOn_infDist_of_convex`,
  `ProbabilityTheory.abs_infDist_sub_le_sqrt_sum_sq`,
  `ProbabilityTheory.convexOn_l2_opNorm_matrix`,
  `ProbabilityTheory.abs_l2_opNorm_sub_le_sqrt_sum_sq`, `Matrix.symmOfUpperTri`,
  `ProbabilityTheory.convexOn_l2_opNorm_symmOfUpperTri`,
  `ProbabilityTheory.abs_l2_opNorm_symmOfUpperTri_sub_le`: proved under standard Lean axioms,
  certifiability and geometry.
* Quasiconvex/concave/mean/variance/unit-cube/exponential-moment/certifiable/distance/random-matrix
  consequences of `talagrand_convexDist_concentration`.

## References

* Michel Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publications Mathématiques de l'IHÉS **81** (1995), 73–205.
* Stéphane Boucheron, Gábor Lugosi, Pascal Massart, *Concentration Inequalities*,
  Oxford University Press, Oxford (2013).
* Michel Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  **89**, American Mathematical Society, Providence, RI (2001).
* Roman Vershynin, *High-Dimensional Probability*, Cambridge Series in Statistical and
  Probabilistic Mathematics **47**, Cambridge University Press, Cambridge (2018).
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace Matrix

/-- Symmetric `ι × ι` real matrix assembled from its upper-triangular entries (including the
diagonal), indexed by `{p : ι × ι // p.1 ≤ p.2}` for a linear order on `ι`. -/
def symmOfUpperTri {ι : Type*} [LinearOrder ι] (x : {p : ι × ι // p.1 ≤ p.2} → ℝ) :
    Matrix ι ι ℝ :=
  fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), (not_le.mp h).le⟩

/-- Definitional unfolding of `Matrix.symmOfUpperTri`. -/
theorem symmOfUpperTri_def {ι : Type*} [LinearOrder ι]
    (x : {p : ι × ι // p.1 ≤ p.2} → ℝ) :
    symmOfUpperTri x =
      fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), (not_le.mp h).le⟩ := by
  rfl

/-- Evaluation of `Matrix.symmOfUpperTri` on upper-triangular and diagonal entries (`i ≤ j`). -/
@[simp, grind =]
theorem symmOfUpperTri_apply_of_le {ι : Type*} [LinearOrder ι]
    (x : {p : ι × ι // p.1 ≤ p.2} → ℝ) {i j : ι} (h : i ≤ j) :
    symmOfUpperTri x i j = x ⟨(i, j), h⟩ := by simp [symmOfUpperTri, h]

/-- Evaluation of `Matrix.symmOfUpperTri` on strictly lower-triangular entries (`j < i`). -/
@[simp, grind =]
theorem symmOfUpperTri_apply_of_gt {ι : Type*} [LinearOrder ι]
    (x : {p : ι × ι // p.1 ≤ p.2} → ℝ) {i j : ι} (h : j < i) :
    symmOfUpperTri x i j = x ⟨(j, i), h.le⟩ := by simp [symmOfUpperTri, not_le.mpr h]

/-- Every matrix constructed by `Matrix.symmOfUpperTri` is symmetric. -/
theorem isSymm_symmOfUpperTri {ι : Type*} [LinearOrder ι]
    (x : {p : ι × ι // p.1 ≤ p.2} → ℝ) : (symmOfUpperTri x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [symmOfUpperTri_apply_of_gt x hij, symmOfUpperTri_apply_of_le x hij.le]
  · rfl
  · rw [symmOfUpperTri_apply_of_le x hji.le, symmOfUpperTri_apply_of_gt x hji]

end Matrix

namespace ProbabilityTheory

/-! ### standard Lean axioms Medians and Gaussian-Tail-to-Mean/Variance Transfers -/

section MediansAndGaussianTransfers

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real number `M` is a median of `Z : Ω → ℝ` under `μ` if both `{ω | Z ω ≤ M}` and
`{ω | M ≤ Z ω}` have `μ.real`-measure at least `1 / 2`. Whenever `Z` is `μ`-a.e.-measurable,
this coincides with `MeasureTheory.Measure.IsMedian (μ.map Z) M`. -/
def IsMedian (μ : Measure Ω) (Z : Ω → ℝ) (M : ℝ) : Prop :=
  (AEMeasurable Z μ → (μ.map Z).IsMedian M) ∧
    (¬ AEMeasurable Z μ →
      1 / 2 ≤ μ.real {ω | Z ω ≤ M} ∧ 1 / 2 ≤ μ.real {ω | M ≤ Z ω})

/-- Bridging lemma: for an a.e.-measurable random variable `Z`, `IsMedian μ Z M` is equivalent to
`MeasureTheory.Measure.IsMedian (μ.map Z) M`. -/
theorem isMedian_iff_map {μ : Measure Ω} {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {M : ℝ} :
    IsMedian μ Z M ↔ (μ.map Z).IsMedian M :=
  ⟨fun h ↦ h.1 hZ, fun hm ↦ ⟨fun _ ↦ hm, fun hna ↦ (hna hZ).elim⟩⟩

/-- Definitional unfolding of `IsMedian`. -/
theorem isMedian_def (μ : Measure Ω) (Z : Ω → ℝ) (M : ℝ) :
    IsMedian μ Z M ↔
      1 / 2 ≤ μ.real {ω | Z ω ≤ M} ∧ 1 / 2 ≤ μ.real {ω | M ≤ Z ω} := by
  by_cases hZ : AEMeasurable Z μ
  · rw [isMedian_iff_map hZ, MeasureTheory.Measure.isMedian_iff, Measure.real_def,
      Measure.real_def, Measure.map_apply_of_aemeasurable hZ measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hZ measurableSet_Ici]
    simp only [one_div]
    rfl
  · simp [IsMedian, hZ]

/-- Unfolding characterization of `IsMedian`. -/
@[grind =]
theorem isMedian_iff (μ : Measure Ω) (Z : Ω → ℝ) (M : ℝ) :
    IsMedian μ Z M ↔
      1 / 2 ≤ μ.real {ω | Z ω ≤ M} ∧ 1 / 2 ≤ μ.real {ω | M ≤ Z ω} :=
  isMedian_def μ Z M

/-- Negation sends medians of `Z` to negated medians of `-Z`. -/
theorem isMedian_neg (μ : Measure Ω) (Z : Ω → ℝ) (M : ℝ) :
    IsMedian μ (fun ω ↦ -Z ω) (-M) ↔ IsMedian μ Z M := by
  simp only [isMedian_iff, neg_le_neg_iff, and_comm]

/-- Adding a constant `c` shifts medians by `c`. -/
theorem isMedian_const_add (μ : Measure Ω) (Z : Ω → ℝ) (c M : ℝ) :
    IsMedian μ (fun ω ↦ c + Z ω) (c + M) ↔ IsMedian μ Z M := by
  simp only [isMedian_iff, add_le_add_iff_left]

/-- Every measurable real-valued random variable on a probability space admits a median,
given by `(μ.map Z).quantile 2⁻¹` via `MeasureTheory.Measure.isMedian_quantile_half`. -/
theorem exists_isMedian (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Measurable Z) : ∃ M : ℝ, IsMedian μ Z M := by
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  exact ⟨(μ.map Z).quantile 2⁻¹, (isMedian_iff_map hZ.aemeasurable).mpr
    (Measure.isMedian_quantile_half (μ.map Z))⟩

/-- Positive witness for `ProbabilityTheory.IsMedian` on `ℝ`: `1 / 2` is a median of `id` under
the symmetric Bernoulli measure on `{0, 1}`. -/
private theorem isMedian_bernoulli_half_witness :
    IsMedian
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      id (1 / 2 : ℝ) := by
  rw [isMedian_iff,
    show {x : ℝ | id x ≤ 1 / 2} = Set.Iic (1 / 2 : ℝ) from rfl,
    show {x : ℝ | 1 / 2 ≤ id x} = Set.Ici (1 / 2 : ℝ) from rfl]
  simp only [Measure.real, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_apply, Set.mem_Iic, Set.mem_Ici]
  norm_num

/-- Negative witness for `ProbabilityTheory.IsMedian` on `ℝ`: `2` is not a median of `id` under
the symmetric Bernoulli measure on `{0, 1}`. -/
private theorem not_isMedian_bernoulli_two_witness :
    ¬ IsMedian
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      id (2 : ℝ) := by
  intro h
  have hge : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)).real (Set.Ici (2 : ℝ)) :=
    ((isMedian_iff _ _ _).mp h).2
  simp only [Measure.real, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_apply, Set.mem_Ici] at hge
  norm_num at hge

private lemma lintegral_nonneg_le_of_gaussian_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω) {C v : ℝ} (hC : 0 < C)
    (hv : 0 < v) (htail : ∀ s ≥ 0, P.real {ω | s ≤ g ω} ≤ C * Real.exp (-(s ^ 2) / v)) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal (C * Real.sqrt (Real.pi * v) / 2) := by
  rw [lintegral_eq_lintegral_meas_le P (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable,
    show C * Real.sqrt (Real.pi * v) / 2 =
        ∫ s in Set.Ioi (0 : ℝ), C * Real.exp (-(v⁻¹) * s ^ 2) by
      rw [integral_const_mul, integral_gaussian_Ioi v⁻¹, div_inv_eq_mul, mul_div_assoc],
    ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (inv_pos.mpr hv)).const_mul C)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC.le (Real.exp_pos _).le)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [Measure.real, show -(v⁻¹) * s ^ 2 = -(s ^ 2) / v by ring] using htail s (le_of_lt hs))

private lemma lintegral_sq_sub_le_of_gaussian_median_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {M C v : ℝ} (hf : Measurable f) (hC : 0 < C) (hv : 0 < v)
    (htail : ∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤ C * Real.exp (-(s ^ 2) / v)) :
    ∫⁻ ω, ENNReal.ofReal ((f ω - M) ^ 2) ∂P ≤ ENNReal.ofReal (C * v) := by
  rw [lintegral_eq_lintegral_meas_le P (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hf.sub_const M).pow_const 2).aemeasurable,
    show C * v = ∫ u in Set.Ioi (0 : ℝ), C * Real.exp (-(v⁻¹) * u) by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hv)) 0]
      simp [div_neg],
    ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hv)) 0).const_mul C)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC.le (Real.exp_pos _).le)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [show {ω | u ≤ (f ω - M) ^ 2} = {ω | Real.sqrt u ≤ |f ω - M|} by
    ext ω; simp [Real.sqrt_le_iff, sq_abs], ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [Measure.real, Real.sq_sqrt (le_of_lt hu), neg_mul, div_eq_inv_mul] using
      htail (Real.sqrt u) (Real.sqrt_nonneg u))

/-- **Under standard Lean axioms, integrability transfer**: any measurable `f : Ω → ℝ` on a
probability space with a
Gaussian two-sided tail around `M` is `P`-integrable. -/
theorem integrable_of_gaussian_median_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {M C v : ℝ} (hf : Measurable f) (hC : 0 < C) (hv : 0 < v)
    (htail : ∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤ C * Real.exp (-(s ^ 2) / v)) :
    Integrable f P := by
  have hsub : Integrable (fun ω ↦ f ω - M) P := ⟨(hf.sub_const M).aestronglyMeasurable, by
    rw [HasFiniteIntegral,
      show (fun ω ↦ ‖f ω - M‖ₑ) = fun ω ↦ ENNReal.ofReal |f ω - M| from
        funext fun _ ↦ Real.eNorm_eq_ofReal_abs _]
    exact (lintegral_nonneg_le_of_gaussian_tail (continuous_abs.measurable.comp (hf.sub_const M))
      (fun _ ↦ abs_nonneg _) hC hv htail).trans_lt ENNReal.ofReal_lt_top⟩
  convert hsub.add (integrable_const M) using 1; ext ω; simp

/-- **standard Lean axioms `L^2` transfer**: any measurable `f : Ω → ℝ` on a probability space
with a Gaussian
two-sided tail around `M` belongs to `MemLp f 2 P`. -/
theorem memLp_two_of_gaussian_median_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {M C v : ℝ} (hf : Measurable f) (hC : 0 < C) (hv : 0 < v)
    (htail : ∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤ C * Real.exp (-(s ^ 2) / v)) :
    MemLp f 2 P := by
  have hsub := (memLp_two_iff_integrable_sq (hf.sub_const M).aestronglyMeasurable).mpr
    ⟨((hf.sub_const M).pow_const 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun ω ↦ ‖(f ω - M) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal ((f ω - M) ^ 2) from
          funext fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
      exact (lintegral_sq_sub_le_of_gaussian_median_tail hf hC hv htail).trans_lt
        ENNReal.ofReal_lt_top⟩
  convert hsub.add (memLp_const M) using 1; ext ω; simp

/-- **Under standard Lean axioms, median–mean gap bound**: under
`P(|f - M| ≥ s) ≤ C * exp (-(s ^ 2) / v)`, the expectation `∫ ω, f ω ∂P` lies within
`C * √(π * v) / 2` of `M`. -/
theorem abs_integral_sub_le_of_gaussian_median_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {M C v : ℝ} (hf : Measurable f) (hC : 0 < C) (hv : 0 < v)
    (htail : ∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤ C * Real.exp (-(s ^ 2) / v)) :
    |∫ ω, f ω ∂P - M| ≤ C * Real.sqrt (Real.pi * v) / 2 := by
  have hma : Measurable (fun ω ↦ |f ω - M|) := continuous_abs.measurable.comp (hf.sub_const M)
  calc |∫ ω, f ω ∂P - M| = |∫ ω, (f ω - M) ∂P| := by
        rw [integral_sub (integrable_of_gaussian_median_tail hf hC hv htail) (integrable_const M),
          integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, |f ω - M| ∂P := abs_integral_le_integral_abs
    _ = (∫⁻ ω, ENNReal.ofReal |f ω - M| ∂P).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hma.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (C * Real.sqrt (Real.pi * v) / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (lintegral_nonneg_le_of_gaussian_tail hma (fun _ ↦ abs_nonneg _) hC hv htail)
    _ = C * Real.sqrt (Real.pi * v) / 2 := ENNReal.toReal_ofReal (by positivity)

/-- **Under standard Lean axioms, shift-free concentration about the mean**: under
`P(|f - M| ≥ s) ≤ C * exp (-(s ^ 2) / v)`, `|f - ∫ f ∂P|` satisfies a shift-free Gaussian
tail bound for every `s ≥ 0`. -/
theorem measureReal_abs_sub_integral_ge_le_of_gaussian_median_tail
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {M C v : ℝ}
    (hf : Measurable f) (hC : 0 < C) (hv : 0 < v)
    (htail : ∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤ C * Real.exp (-(s ^ 2) / v))
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ |f ω - ∫ y, f y ∂P|} ≤
      max C (Real.exp (C ^ 2 * Real.pi / 4)) * Real.exp (-(s ^ 2) / (4 * v)) := by
  set μf : ℝ := ∫ y, f y ∂P; set Δ : ℝ := C * Real.sqrt (Real.pi * v) / 2
  have hgap : |μf - M| ≤ Δ := abs_integral_sub_le_of_gaussian_median_tail hf hC hv htail
  by_cases hbig : 2 * Δ ≤ s
  · have hsub : {ω | s ≤ |f ω - μf|} ⊆ {ω | s / 2 ≤ |f ω - M|} := fun ω hω ↦ by
      have htri := abs_sub_le (f ω) M μf; rw [abs_sub_comm M μf] at htri
      change s / 2 ≤ |f ω - M|; linarith [show s ≤ |f ω - μf| from hω]
    calc P.real {ω | s ≤ |f ω - μf|}
        ≤ P.real {ω | s / 2 ≤ |f ω - M|} := measureReal_mono hsub
      _ ≤ C * Real.exp (-((s / 2) ^ 2) / v) := htail (s / 2) (by linarith)
      _ = C * Real.exp (-(s ^ 2) / (4 * v)) := by congr 2; ring
      _ ≤ max C (Real.exp (C ^ 2 * Real.pi / 4)) * Real.exp (-(s ^ 2) / (4 * v)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hbig
    have hsq_lt : s ^ 2 / (4 * v) ≤ C ^ 2 * Real.pi / 4 := by
      have hΔsq : (2 * Δ) ^ 2 = C ^ 2 * Real.pi * v := by
        simp only [Δ]; rw [show 2 * (C * Real.sqrt (Real.pi * v) / 2) =
          C * Real.sqrt (Real.pi * v) by ring, mul_pow,
          Real.sq_sqrt (mul_nonneg Real.pi_pos.le hv.le)]; ring
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hΔsq ▸ pow_le_pow_left₀ hs hbig.le 2]
    have hone : (1 : ℝ) ≤ Real.exp (C ^ 2 * Real.pi / 4) * Real.exp (-(s ^ 2) / (4 * v)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, neg_div]; linarith
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
      (hone.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

/-- **Under standard Lean axioms, variance bound**: under `P(|f - M| ≥ s) ≤ C * exp (-(s ^ 2) /
v)`,
`variance f P ≤ C * v`. -/
theorem variance_le_of_gaussian_median_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {M C v : ℝ} (hf : Measurable f) (hC : 0 < C) (hv : 0 < v)
    (htail : ∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤ C * Real.exp (-(s ^ 2) / v)) :
    variance f P ≤ C * v :=
  calc variance f P ≤ ∫ ω, (f ω - M) ^ 2 ∂P := by
        rw [← variance_sub_const hf.aestronglyMeasurable M]
        exact variance_le_expectation_sq (hf.sub_const M).aestronglyMeasurable
    _ = (∫⁻ ω, ENNReal.ofReal ((f ω - M) ^ 2) ∂P).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((hf.sub_const M).pow_const 2).aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (C * v)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (lintegral_sq_sub_le_of_gaussian_median_tail hf hC hv htail)
    _ = C * v := ENNReal.toReal_ofReal (mul_pos hC hv).le

end MediansAndGaussianTransfers

/-! ### standard Lean axioms Certifiability and Geometric Lipschitz/Convexity Lemmas -/

section CertifiabilityAndGeometry

/-- A function `f : (∀ i : ι, α i) → ℝ` is `ψ`-certifiable if whenever `r ≤ f x`, there
exists a finite certificate `J : Finset ι` of size at most `ψ r` such that every `y` agreeing
with `x` on `J` satisfies `r ≤ f y`. -/
def IsCertifiable {ι : Type*} {α : ι → Type*} (f : (∀ i : ι, α i) → ℝ)
    (ψ : ℝ → ℝ) : Prop :=
  ∀ (x : ∀ i, α i) (r : ℝ), r ≤ f x →
    ∃ J : Finset ι, (J.card : ℝ) ≤ ψ r ∧
      ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → r ≤ f y

/-- Definitional unfolding of `IsCertifiable`. -/
theorem isCertifiable_def {ι : Type*} {α : ι → Type*} (f : (∀ i : ι, α i) → ℝ)
    (ψ : ℝ → ℝ) :
    IsCertifiable f ψ ↔
      ∀ (x : ∀ i, α i) (r : ℝ), r ≤ f x →
        ∃ J : Finset ι, (J.card : ℝ) ≤ ψ r ∧
          ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → r ≤ f y := by
  rfl

/-- Unfolding characterization of `IsCertifiable`. -/
@[grind =]
theorem isCertifiable_iff {ι : Type*} {α : ι → Type*} (f : (∀ i : ι, α i) → ℝ)
    (ψ : ℝ → ℝ) :
    IsCertifiable f ψ ↔
      ∀ (x : ∀ i, α i) (r : ℝ), r ≤ f x →
        ∃ J : Finset ι, (J.card : ℝ) ≤ ψ r ∧
          ∀ y : ∀ i, α i, (∀ i ∈ J, y i = x i) → r ≤ f y := by
  rfl

/-- Positive witness for `ProbabilityTheory.IsCertifiable` on `Fin 2 → Bool`. -/
private theorem isCertifiable_finTwo_bool_witness :
    IsCertifiable (fun x : Fin 2 → Bool ↦ ∑ i : Fin 2, if x i then (1 : ℝ) else 0)
      (fun _ ↦ 2) := fun x _ hr ↦
  ⟨Finset.univ, by simp, fun y hy ↦ by
    rwa [show y = x from funext fun i ↦ hy i (Finset.mem_univ i)]⟩

/-- Negative witness for `ProbabilityTheory.IsCertifiable` on `Fin 2 → Bool`. -/
private theorem not_isCertifiable_finTwo_bool_witness :
    ¬ IsCertifiable (fun x : Fin 2 → Bool ↦ ∑ i : Fin 2, if x i then (1 : ℝ) else 0)
      (fun _ ↦ 1) := by
  intro hcert
  obtain ⟨J, hJ_card, hJ_spec⟩ := hcert (fun _ ↦ true) 2 (by simp)
  have hJ_lt : J.card < 2 := by exact_mod_cast (by linarith : (J.card : ℝ) < 2)
  have hex : ∃ i₀ : Fin 2, i₀ ∉ J := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hJ_lt; omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hy_ge := hJ_spec (fun i ↦ decide (i ≠ i₀)) fun i hi ↦ by
    simp [show i ≠ i₀ from fun h ↦ hi₀ (h ▸ hi)]
  fin_cases i₀ <;> simp [Fin.sum_univ_two] at hy_ge

/-- **Under standard Lean axioms, certifiability convex-distance bound**: if `f` is
`c`-Hamming-Lipschitz (`c > 0`)
and `ψ`-certifiable, then `x` with `r ≤ f x` (`0 < ψ r`) has Talagrand convex distance at least
`(r - m) / (c * √(ψ r))` from `{y | f y ≤ m}`. -/
theorem le_talagrandConvexDist_of_isCertifiable
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
    {f : (∀ i, α i) → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_lip : ∀ x y, |f x - f y| ≤ c * (hammingDist x y : ℝ))
    {ψ : ℝ → ℝ} (hf_cert : IsCertifiable f ψ)
    {x : ∀ i, α i} {m r : ℝ} (hr : r ≤ f x) (hψ : 0 < ψ r) :
    ENNReal.ofReal ((r - m) / (c * Real.sqrt (ψ r))) ≤
      talagrandConvexDist x {y | f y ≤ m} := by
  classical
  obtain ⟨J, hJ_card, hJ_spec⟩ := hf_cert x r hr
  have hsqrt_pos : 0 < Real.sqrt (ψ r) := Real.sqrt_pos.mpr hψ
  let w : ι → ℝ≥0 := fun i ↦ if i ∈ J then Real.toNNReal (1 / Real.sqrt (ψ r)) else 0
  have hw_sq : ∑ i, w i ^ 2 ≤ 1 := by
    have hreal : ∑ i, (w i : ℝ) ^ 2 ≤ 1 := by
      simp_rw [show ∀ i, (w i : ℝ) ^ 2 = if i ∈ J then (1 / ψ r) else 0 from fun i ↦ by
        by_cases hi : i ∈ J <;> simp [w, hi, Real.sq_sqrt hψ.le],
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_le_one hψ).mpr hJ_card
    exact_mod_cast hreal
  rw [talagrandConvexDist_def]; refine le_iSup_of_le ⟨w, hw_sq⟩ (le_sInf ?_)
  rintro _ ⟨y, hy, rfl⟩; dsimp only
  let z : ∀ i, α i := fun i ↦ if i ∈ J then x i else y i
  have hham_eq : hammingDist z y = #(J.filter fun i ↦ x i ≠ y i) := by
    rw [hammingDist]; congr 1; ext i; by_cases hi : i ∈ J <;> simp [z, hi]
  have hdiff_le : r - m ≤ c * (#(J.filter fun i ↦ x i ≠ y i) : ℝ) := by
    have hz_ge : r ≤ f z := hJ_spec z fun i hi ↦ by simp [z, hi]
    linarith [hham_eq ▸ hf_lip z y, le_abs_self (f z - f y), show f y ≤ m from hy]
  rw [show (∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w j : ℝ≥0∞)) i) =
      ENNReal.ofReal ((#(J.filter fun i ↦ x i ≠ y i) : ℝ) / Real.sqrt (ψ r)) by
    rw [show (∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (w j : ℝ≥0∞)) i) =
        ENNReal.ofReal (∑ i, if i ∈ J ∧ x i ≠ y i then 1 / Real.sqrt (ψ r) else 0) by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> positivity]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hxy : x i = y i <;> by_cases hi : i ∈ J <;> simp [hxy, hi, w, ENNReal.ofReal]]
    congr 1
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i ↦ i ∈ J ∧ x i ≠ y i) =
      J.filter (fun i ↦ x i ≠ y i) by ext i; simp, Finset.sum_const, nsmul_eq_mul, mul_one_div]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (mul_pos hc hsqrt_pos) hsqrt_pos]; nlinarith

/-- For nonempty convex `K ⊆ EuclideanSpace ℝ ι`,
`x ↦ Metric.infDist (e.symm x) K` is convex. -/
theorem convexOn_infDist_of_convex {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ ι)} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) :
    ConvexOn ℝ Set.univ
      (fun x : ι → ℝ ↦ Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only; set e := EuclideanSpace.equiv ι ℝ
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, huK, hu_lt⟩ := (Metric.infDist_lt_iff hK_ne).mp
    (lt_add_of_pos_right (Metric.infDist (e.symm x) K) hε)
  obtain ⟨v, hvK, hv_lt⟩ := (Metric.infDist_lt_iff hK_ne).mp
    (lt_add_of_pos_right (Metric.infDist (e.symm y) K) hε)
  have hnorm : dist (a • e.symm x + b • e.symm y) (a • u + b • v) ≤
      a * dist (e.symm x) u + b * dist (e.symm y) v := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (a • e.symm x + b • e.symm y) - (a • u + b • v) =
        a • (e.symm x - u) + b • (e.symm y - v) by module]
    exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hu_lt.le ha)
    (mul_le_mul_of_nonneg_left hv_lt.le hb)
  have h2 : a * (Metric.infDist (e.symm x) K + ε) + b * (Metric.infDist (e.symm y) K + ε) =
      a * Metric.infDist (e.symm x) K + b * Metric.infDist (e.symm y) K + ε := by
    linear_combination ε * hab
  linarith [Metric.infDist_le_dist_of_mem (x := a • e.symm x + b • e.symm y)
    (hK_conv huK hvK ha hb hab)]

/-- For any `K ⊆ EuclideanSpace ℝ ι`, `x ↦ Metric.infDist (e.symm x) K` is `1`-Lipschitz. -/
theorem abs_infDist_sub_le_sqrt_sum_sq {ι : Type*} [Fintype ι]
    (K : Set (EuclideanSpace ℝ ι)) (x y : ι → ℝ) :
    |Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K -
        Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm y) K| ≤
      Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  set e := EuclideanSpace.equiv ι ℝ
  have hdist : dist (e.symm x) (e.symm y) = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  rw [← hdist, abs_le]
  have h1 := Metric.infDist_le_infDist_add_dist (x := e.symm y) (y := e.symm x) (s := K)
  have h2 := Metric.infDist_le_infDist_add_dist (x := e.symm x) (y := e.symm y) (s := K)
  rw [dist_comm] at h1; exact ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.L2Operator in
/-- The $\ell^2$ operator norm `A ↦ ‖A‖` is convex on `Matrix m n ℝ`. -/
theorem convexOn_l2_opNorm_matrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    ConvexOn ℝ Set.univ (fun A : Matrix m n ℝ ↦ ‖A‖) :=
  convexOn_univ_norm

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℝ) : ‖C‖ ≤ Real.sqrt (∑ i, ∑ j, C i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  set S : ℝ := ∑ i : m, ∑ j : n, C i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap C) x‖ ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      show S = ∑ i : m, ∑ j : n, C i j ^ 2 from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap C) x i‖ ^ 2 = (∑ j : n, C i j * x.ofLp j) ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    rw [hi]; simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ C i j) (fun j ↦ x.ofLp j)
  nlinarith [show 0 ≤ Real.sqrt S * ‖x‖ by positivity,
    norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap C) x)]

open scoped Matrix.Norms.L2Operator in
/-- The $\ell^2$ operator norm on `Matrix m n ℝ` is `1`-Lipschitz in Frobenius distance. -/
theorem abs_l2_opNorm_sub_le_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    |‖A‖ - ‖B‖| ≤ Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) :=
  (abs_norm_sub_norm_le A B).trans (l2_opNorm_le_sqrt_sum_sq (A - B))

open scoped Matrix.Norms.L2Operator in
/-- The $\ell^2$ operator norm `x ↦ ‖Matrix.symmOfUpperTri x‖` is convex. -/
theorem convexOn_l2_opNorm_symmOfUpperTri {ι : Type*} [Fintype ι] [LinearOrder ι] :
    ConvexOn ℝ Set.univ
      (fun x : {p : ι × ι // p.1 ≤ p.2} → ℝ ↦ ‖Matrix.symmOfUpperTri x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  dsimp only
  rw [show Matrix.symmOfUpperTri (a • x + b • y) =
      a • Matrix.symmOfUpperTri x + b • Matrix.symmOfUpperTri y by
    ext i j; rcases le_or_gt i j with hij | hji
    · simp [Matrix.symmOfUpperTri_apply_of_le _ hij]
    · simp [Matrix.symmOfUpperTri_apply_of_gt _ hji], smul_eq_mul, smul_eq_mul]
  exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb])

open scoped Matrix.Norms.L2Operator in
/-- The $\ell^2$ operator norm `x ↦ ‖Matrix.symmOfUpperTri x‖` is Euclidean
`√2`-Lipschitz. -/
theorem abs_l2_opNorm_symmOfUpperTri_sub_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x y : {p : ι × ι // p.1 ≤ p.2} → ℝ) :
    |‖Matrix.symmOfUpperTri x‖ - ‖Matrix.symmOfUpperTri y‖| ≤
      Real.sqrt 2 * Real.sqrt (∑ p, (x p - y p) ^ 2) := by
  refine (abs_l2_opNorm_sub_le_sqrt_sum_sq (Matrix.symmOfUpperTri x)
    (Matrix.symmOfUpperTri y)).trans ?_
  rw [← Real.sqrt_mul zero_le_two]; refine Real.sqrt_le_sqrt ?_
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : ι × ι ↦ p.1 ≤ p.2)]
  have hupper : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≤ p.2),
      (Matrix.symmOfUpperTri x p.1 p.2 - Matrix.symmOfUpperTri y p.1 p.2) ^ 2 =
      ∑ p : {p : ι × ι // p.1 ≤ p.2}, (x p - y p) ^ 2 :=
    Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun q _ ↦ ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩, rfl⟩)
      (fun p hp ↦ by simp [Matrix.symmOfUpperTri_apply_of_le _ (Finset.mem_filter.mp hp).2])
  have hlower : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 ≤ p.2),
      (Matrix.symmOfUpperTri x p.1 p.2 - Matrix.symmOfUpperTri y p.1 p.2) ^ 2 ≤
      ∑ p : {p : ι × ι // p.1 ≤ p.2}, (x p - y p) ^ 2 := by
    rw [show ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 ≤ p.2),
        (Matrix.symmOfUpperTri x p.1 p.2 - Matrix.symmOfUpperTri y p.1 p.2) ^ 2 =
        ∑ q ∈ Finset.univ.filter (fun q : {p : ι × ι // p.1 ≤ p.2} ↦ q.val.1 < q.val.2),
          (x q - y q) ^ 2 from
      Finset.sum_bij (fun p hp ↦ ⟨(p.2, p.1), (not_le.mp (Finset.mem_filter.mp hp).2).le⟩)
        (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          not_le.mp (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z : {p : ι × ι // p.1 ≤ p.2} ↦ z.val.2) h)
          (congrArg (fun z : {p : ι × ι // p.1 ≤ p.2} ↦ z.val.1) h))
        (fun q hq ↦ ⟨(q.val.2, q.val.1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, not_le.mpr (Finset.mem_filter.mp hq).2⟩, by rfl⟩)
        (fun p hp ↦ by simp [Matrix.symmOfUpperTri_apply_of_gt _
          (not_le.mp (Finset.mem_filter.mp hp).2)])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  linarith

end CertifiabilityAndGeometry

/-! ### Consequences of Talagrand's Inequality -/

section QuasiconvexAndMeanCorollaries

private lemma probReal_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma probReal_mul_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s t : Set Ω) : P.real s * P.real t ≤ 1 := by
  nlinarith [probReal_le_one (P := P) s, probReal_le_one (P := P) t,
    measureReal_nonneg (μ := P) (s := s), measureReal_nonneg (μ := P) (s := t)]

private lemma measureReal_inter_box_eq {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {a b : ι → ℝ} (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
    (S : Set (ι → ℝ)) :
    (Measure.pi μ).real (S ∩ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))) =
      (Measure.pi μ).real S := by
  set B := Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))
  have hB_one : (Measure.pi μ) B = 1 := by
    rw [Measure.pi_pi]; refine Finset.prod_eq_one fun i _ ↦ ?_
    have hc : μ i (Set.Icc (a i) (b i))ᶜ = 0 := ae_iff.mp (hsupp i)
    have hadd :=
      measure_add_measure_compl (μ := μ i) (s := Set.Icc (a i) (b i)) measurableSet_Icc
    rw [hc, add_zero, measure_univ] at hadd; exact hadd
  have hBc : (Measure.pi μ) Bᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
      measure_univ, hB_one, tsub_self]
  have hsub : S ⊆ (S ∩ B) ∪ Bᶜ := fun x hx ↦ by
    by_cases h : x ∈ B; exacts [Or.inl ⟨hx, h⟩, Or.inr h]
  simp [Measure.real, le_antisymm (measure_mono Set.inter_subset_left)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hBc, add_zero])))]

private lemma le_exp_neg_sq_div_of_forall_lt {A v t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t, 0 ≤ t → t < t₀ → A ≤ Real.exp (-(t ^ 2) / v)) :
    A ≤ Real.exp (-(t₀ ^ 2) / v) := by
  let seq : ℕ → ℝ := fun n ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 :
      Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hrhs : Filter.Tendsto (fun n ↦ Real.exp (-(seq n ^ 2) / v)) Filter.atTop
      (nhds (Real.exp (-(t₀ ^ 2) / v))) :=
    ((show Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2) / v)) by fun_prop).tendsto t₀).comp
      (by simpa [seq] using tendsto_const_nhds.mul h1)
  refine ge_of_tendsto hrhs (Filter.Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hflt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
  exact h (seq n) (mul_nonneg ht₀.le (by linarith)) (by nlinarith [div_pos zero_lt_one hpos])

private lemma continuous_of_euclid_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    Continuous f := by
  let e := EuclideanSpace.equiv ι ℝ
  have hlip : LipschitzWith (Real.toNNReal L) (f ∘ e) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, Real.coe_toNNReal _ hL,
        dist_eq_norm, EuclideanSpace.norm_eq]
      refine (hf (e u) (e v)).trans_eq ?_
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  simpa [Function.comp_def] using hlip.continuous.comp e.symm.continuous

section QuasiconvexBox

variable {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  {a b : ι → ℝ} {D L : ℝ}
  (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
  (hD_pos : 0 < D) (hdiam : ∀ i, b i - a i ≤ D)
  {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f)
  (hf_qconv :
    ∀ m : ℝ, Convex ℝ {y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) | f y ≤ m})
  (hf_lip : ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
    ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
      |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
  (hL_pos : 0 < L)

include hsupp hD_pos hdiam hf_meas hf_qconv hf_lip hL_pos

/-- **Talagrand's quasiconvex Lipschitz upper-tail inequality** on `∏ [a i, b i]`. -/
theorem talagrand_quasiconvex_lipschitz_upper_tail {m s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + s ≤ f x} ≤
      Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simpa using probReal_mul_le_one (P := Measure.pi μ) {x | f x ≤ m} {x | m + 0 ≤ f x}
  refine le_exp_neg_sq_div_of_forall_lt hs_pos fun u hu hus ↦ ?_
  set B := Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)); set A := {y ∈ B | f y ≤ m}
  have hA_meas : MeasurableSet A :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
      (measurableSet_le hf_meas measurable_const)
  have hA_eq : (Measure.pi μ).real A = (Measure.pi μ).real {x | f x ≤ m} := by
    rw [show A = {x | f x ≤ m} ∩ B by ext x; simp [A, and_comm],
      measureReal_inter_box_eq μ hsupp]
  set t : ℝ := u / (L * D); have ht : 0 ≤ t := div_nonneg hu (mul_pos hL_pos hD_pos).le
  have hsub : {x | m + s ≤ f x} ∩ B ⊆ (talagrandEnlargement A t)ᶜ := by
    rintro x ⟨hfx, hxB⟩ hxT
    have hle := le_add_mul_of_mem_talagrandEnlargement_convex hD_pos.le hL_pos.le ht hdiam
      hf_lip (hf_qconv m) hxB hxT
    have hmul : L * D * t = u := by simp only [t]; field_simp [hL_pos.ne', hD_pos.ne']
    linarith [show m + s ≤ f x from hfx]
  have htail_le : (Measure.pi μ).real {x | m + s ≤ f x} ≤
      (Measure.pi μ).real (talagrandEnlargement A t)ᶜ := by
    rw [← measureReal_inter_box_eq μ hsupp]; exact measureReal_mono hsub
  calc (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + s ≤ f x}
      ≤ (Measure.pi μ).real A * (Measure.pi μ).real (talagrandEnlargement A t)ᶜ := by
        rw [hA_eq]; exact mul_le_mul_of_nonneg_left htail_le measureReal_nonneg
    _ ≤ Real.exp (-(t ^ 2) / 4) := talagrand_convexDist_concentration μ hA_meas ht
    _ = Real.exp (-(u ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
        congr 1; simp only [t]; field_simp [hL_pos.ne', hD_pos.ne']

/-- **Talagrand's quasiconvex Lipschitz lower-tail inequality** on `∏ [a i, b i]`. -/
theorem talagrand_quasiconvex_lipschitz_lower_tail {m s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x ≤ m - s} * (Measure.pi μ).real {x | m ≤ f x} ≤
      Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  simpa [sub_add_cancel] using talagrand_quasiconvex_lipschitz_upper_tail μ hsupp hD_pos hdiam
    hf_meas hf_qconv hf_lip hL_pos (m := m - s) hs

/-- **Talagrand's two-sided median concentration for quasiconvex Lipschitz functions**. -/
theorem talagrand_quasiconvex_lipschitz_median_two_sided {M s : ℝ}
    (hM : IsMedian (Measure.pi μ) f M) (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |f x - M|} ≤
      4 * Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  have hup := talagrand_quasiconvex_lipschitz_upper_tail μ hsupp hD_pos hdiam hf_meas
    hf_qconv hf_lip hL_pos (m := M) hs
  have hlo := talagrand_quasiconvex_lipschitz_lower_tail μ hsupp hD_pos hdiam hf_meas
    hf_qconv hf_lip hL_pos (m := M) hs
  have hsub : {x | s ≤ |f x - M|} ⊆ {x | M + s ≤ f x} ∪ {x | f x ≤ M - s} := fun x hx ↦
    (le_abs.mp (show s ≤ |f x - M| from hx)).imp (fun h ↦ show M + s ≤ f x by linarith)
      (fun h ↦ show f x ≤ M - s by linarith)
  have hbound := (measureReal_mono (μ := Measure.pi μ) hsub).trans (measureReal_union_le _ _)
  linarith [mul_le_mul_of_nonneg_right hM1
      (measureReal_nonneg (μ := Measure.pi μ) (s := {x | M + s ≤ f x})),
    mul_le_mul_of_nonneg_left hM2
      (measureReal_nonneg (μ := Measure.pi μ) (s := {x | f x ≤ M - s}))]

end QuasiconvexBox

/-- **Talagrand's two-sided median concentration for concave Euclidean-Lipschitz functions**. -/
theorem talagrand_concave_lipschitz_median_two_sided
    {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {a b : ι → ℝ} {D L M s : ℝ}
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
    (hD_pos : 0 < D) (hdiam : ∀ i, b i - a i ≤ D)
    {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_conc : ConcaveOn ℝ (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) f)
    (hf_lip : ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hL_pos : 0 < L) (hM : IsMedian (Measure.pi μ) f M) (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |f x - M|} ≤
      4 * Real.exp (-(s ^ 2) / (4 * L ^ 2 * D ^ 2)) := by
  obtain ⟨hneg1, hneg2⟩ :=
    (isMedian_iff _ _ _).mp ((isMedian_neg (Measure.pi μ) f M).mpr hM)
  have hbound := talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hf_meas.neg
    hf_conc.neg (fun x hx y hy ↦ by
      rw [show (-f) x - (-f) y = -(f x - f y) by simp only [Pi.neg_apply]; ring, abs_neg]
      exact hf_lip x hx y hy)
    hL_pos hneg1 hneg2 hs
  rwa [show {x | s ≤ |f x - M|} = {x | s ≤ |(-f) x - -M|} by
    ext x; simp only [Set.mem_ofPred_eq]
    rw [show (-f) x - -M = -(f x - M) by simp only [Pi.neg_apply]; ring, abs_neg]]

private lemma integral_pos_part_le_of_one_sided_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} {v : ℝ} (hg : Measurable g)
    (hv : 0 < v)
    (htail : ∀ s > 0, P.real {ω | s ≤ g ω} ≤ 2 * Real.exp (-(s ^ 2) / v)) :
    ∫ ω, max (g ω) 0 ∂P ≤ Real.sqrt (Real.pi * v) := by
  have hmeas : Measurable (fun ω ↦ max (g ω) 0) := by fun_prop
  have htail' : ∀ s ≥ 0, P.real {ω | s ≤ max (g ω) 0} ≤ 2 * Real.exp (-(s ^ 2) / v) :=
    fun s hs ↦ by
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp
      rw [show {ω | s ≤ max (g ω) 0} = {ω | s ≤ g ω} by
        ext ω; simp only [Set.mem_ofPred_eq, le_max_iff]
        exact ⟨fun h ↦ h.resolve_right (not_le.mpr hs_pos), Or.inl⟩]
      exact htail s hs_pos
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ max (g ω) 0)
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hmeas.aestronglyMeasurable]
  have hfin := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_nonneg_le_of_gaussian_tail hmeas (fun _ ↦ le_max_right _ _) zero_lt_two hv
      htail')).trans_eq (ENNReal.toReal_ofReal (by positivity))
  simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hfin

section ConvexMeanVariance

variable {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  {a b : ι → ℝ} {D L : ℝ}
  (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
  (hD_pos : 0 < D) (hdiam : ∀ i, b i - a i ≤ D)
  {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f)
  (hf_conv : ConvexOn ℝ (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) f)
  (hf_lip : ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
    ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
      |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
  (hL_pos : 0 < L)

include hsupp hD_pos hdiam hf_meas hf_conv hf_lip hL_pos

/-- **Median–mean gap for convex Euclidean-Lipschitz functions**: every median `M` of `f` under
`Measure.pi μ` satisfies `|∫ x, f x ∂(Measure.pi μ) - M| ≤ 2 * L * D * √π`. -/
theorem talagrand_convex_lipschitz_abs_integral_sub_median_le {M : ℝ}
    (hM : IsMedian (Measure.pi μ) f M) :
    |∫ x, f x ∂(Measure.pi μ) - M| ≤ 2 * L * D * Real.sqrt Real.pi := by
  set P := Measure.pi μ; set v : ℝ := 4 * L ^ 2 * D ^ 2; have hv : 0 < v := by positivity
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  have hint : Integrable f P := integrable_of_gaussian_median_tail hf_meas (by norm_num) hv
    fun s hs ↦ talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hf_meas hf_conv
      hf_lip hL_pos hM1 hM2 hs
  have hsub_int : Integrable (fun x ↦ f x - M) P := hint.sub (integrable_const M)
  have hsqrt_v : Real.sqrt (Real.pi * v) = 2 * L * D * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul Real.pi_pos.le, show v = (2 * L * D) ^ 2 by simp only [v]; ring,
      Real.sqrt_sq (by positivity)]; ring
  have hup_int : ∫ x, max (f x - M) 0 ∂P ≤ 2 * L * D * Real.sqrt Real.pi := by
    rw [← hsqrt_v]
    refine integral_pos_part_le_of_one_sided_tail (hf_meas.sub_const M) hv fun s hs ↦ ?_
    rw [show {x | s ≤ f x - M} = {x | M + s ≤ f x} by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
    linarith [talagrand_convex_lipschitz_upper_tail_le μ hsupp hD_pos hdiam hf_meas hf_conv hf_lip
      hL_pos (m := M) hs.le,
      mul_le_mul_of_nonneg_right hM1 (measureReal_nonneg (μ := P) (s := {x | M + s ≤ f x}))]
  have hlo_int : ∫ x, max (M - f x) 0 ∂P ≤ 2 * L * D * Real.sqrt Real.pi := by
    rw [← hsqrt_v]
    refine integral_pos_part_le_of_one_sided_tail (measurable_const.sub hf_meas) hv fun s hs ↦ ?_
    rw [show {x | s ≤ M - f x} = {x | f x ≤ M - s} by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
    linarith [talagrand_convex_lipschitz_lower_tail μ hsupp hD_pos hdiam hf_meas hf_conv hf_lip
      hL_pos (m := M) hs.le,
      mul_le_mul_of_nonneg_left hM2 (measureReal_nonneg (μ := P) (s := {x | f x ≤ M - s}))]
  rw [show ∫ x, f x ∂P - M = ∫ x, max (f x - M) 0 ∂P - ∫ x, max (M - f x) 0 ∂P by
      rw [← integral_sub hsub_int.pos_part (by simpa [neg_sub] using hsub_int.neg_part),
        show (fun x ↦ max (f x - M) 0 - max (M - f x) 0) = fun x ↦ f x - M from
          funext fun x ↦ by rcases le_total (f x) M with h | h <;>
            simp [sub_nonneg.mpr, sub_nonpos.mpr, h],
        integral_sub hint (integrable_const M), integral_const, probReal_univ, one_smul],
    abs_le]
  exact ⟨by linarith [integral_nonneg (μ := P) fun x ↦ le_max_right (f x - M) 0],
    by linarith [integral_nonneg (μ := P) fun x ↦ le_max_right (M - f x) 0]⟩

/-- **Talagrand's shift-free two-sided concentration about the expectation** for a convex
Euclidean `L`-Lipschitz function on a product box of coordinate diameter at most `D > 0`. -/
theorem talagrand_convex_lipschitz_mean_two_sided {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |f x - ∫ y, f y ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(s ^ 2) / (64 * L ^ 2 * D ^ 2)) := by
  obtain ⟨M, hM⟩ := exists_isMedian (Measure.pi μ) hf_meas
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  set μf : ℝ := ∫ y, f y ∂(Measure.pi μ); set Δ : ℝ := 2 * L * D * Real.sqrt Real.pi
  have hgap := talagrand_convex_lipschitz_abs_integral_sub_median_le μ hsupp hD_pos hdiam hf_meas
    hf_conv hf_lip hL_pos hM
  by_cases hbig : 2 * Δ ≤ s
  · have hsub : {x | s ≤ |f x - μf|} ⊆ {x | s / 2 ≤ |f x - M|} := fun x hx ↦ by
      have htri := abs_sub_le (f x) M μf; rw [abs_sub_comm M μf] at htri
      change s / 2 ≤ |f x - M|; linarith [show s ≤ |f x - μf| from hx]
    calc (Measure.pi μ).real {x | s ≤ |f x - μf|}
        ≤ (Measure.pi μ).real {x | s / 2 ≤ |f x - M|} := measureReal_mono hsub
      _ ≤ 4 * Real.exp (-((s / 2) ^ 2) / (4 * L ^ 2 * D ^ 2)) :=
          talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hf_meas hf_conv hf_lip
            hL_pos hM1 hM2 (by linarith)
      _ ≤ 4 * Real.exp (-(s ^ 2) / (64 * L ^ 2 * D ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [show -((s / 2) ^ 2) / (4 * L ^ 2 * D ^ 2) = -(s ^ 2) / (16 * L ^ 2 * D ^ 2) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show 0 ≤ s ^ 2 * (L ^ 2 * D ^ 2) by positivity]
  · push Not at hbig
    have hsq_lt : s ^ 2 / (64 * L ^ 2 * D ^ 2) ≤ 1 := by
      have hΔsq : (2 * Δ) ^ 2 = 16 * Real.pi * L ^ 2 * D ^ 2 := by
        simp only [Δ]; rw [show 2 * (2 * L * D * Real.sqrt Real.pi) =
          4 * L * D * Real.sqrt Real.pi by ring, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
      rw [div_le_one (by positivity)]
      nlinarith [hΔsq ▸ pow_le_pow_left₀ hs hbig.le 2, Real.pi_lt_four,
        show 0 ≤ L ^ 2 * D ^ 2 by positivity]
    have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp (-(s ^ 2) / (64 * L ^ 2 * D ^ 2)) :=
      calc (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
            rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        _ = Real.exp (-1) := (Real.exp_neg 1).symm
        _ ≤ Real.exp (-(s ^ 2) / (64 * L ^ 2 * D ^ 2)) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    linarith [probReal_le_one (P := Measure.pi μ) {x | s ≤ |f x - μf|}]

/-- **Talagrand's variance bound for convex Euclidean-Lipschitz functions** on a product box of
coordinate diameter at most `D > 0`: `variance f (Measure.pi μ) ≤ 16 * L ^ 2 * D ^ 2`. -/
theorem talagrand_convex_lipschitz_variance_le :
    variance f (Measure.pi μ) ≤ 16 * L ^ 2 * D ^ 2 := by
  obtain ⟨M, hM⟩ := exists_isMedian (Measure.pi μ) hf_meas
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  have h := variance_le_of_gaussian_median_tail hf_meas (C := 4) (by norm_num)
    (v := 4 * L ^ 2 * D ^ 2) (by positivity) fun s hs ↦
      talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hf_meas hf_conv hf_lip
        hL_pos hM1 hM2 hs
  linarith

end ConvexMeanVariance

/-- **Talagrand's shift-free concentration about the expectation on the unit cube `[0, 1]^ι`**. -/
theorem talagrand_convex_lipschitz_unitCube_mean_two_sided
    {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {L s : ℝ} (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (0 : ℝ) 1)
    {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) f)
    (hf_lip : ∀ x ∈ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hL_pos : 0 < L) (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |f x - ∫ y, f y ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(s ^ 2) / (64 * L ^ 2)) := by
  simpa using talagrand_convex_lipschitz_mean_two_sided μ hsupp (D := 1) zero_lt_one
    (fun _ ↦ by norm_num) hf_meas hf_conv hf_lip hL_pos hs

/-- **Sub-critical exponential moment of Talagrand's convex distance**: for `0 < c < 1 / 4` and
measurable `x ↦ talagrandConvexDist x A`,
`(Measure.pi μ).real A * ∫ x, exp (c * d_T(x, A)^2) ∂(Measure.pi μ) ≤ 1 / (1 - 4 * c)`. -/
theorem talagrand_convexDist_exp_moment_le
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    (hd_meas : Measurable (fun x ↦ talagrandConvexDist x A))
    {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 1 / 4) :
    (Measure.pi μ).real A *
        ∫ x, Real.exp (c * (talagrandConvexDist x A).toReal ^ 2) ∂(Measure.pi μ) ≤
      1 / (1 - 4 * c) := by
  set P := Measure.pi μ; have h1c : 0 < 1 - 4 * c := by linarith
  by_cases hA0 : P.real A = 0
  · rw [hA0, zero_mul]; exact div_nonneg zero_le_one h1c.le
  have hA_pos : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
  have hA_ne : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h] at hA_pos; simp at hA_pos
  let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (c * (talagrandConvexDist x A).toReal ^ 2) - 1
  have hg_meas : Measurable g :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hd_meas.ennreal_toReal.pow_const 2))).sub measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))
  set α : ℝ := 1 / (4 * c)
  have hα_gt : 1 < α := by simp only [α]; rw [one_lt_div (by positivity)]; linarith
  have hlin : ∫⁻ x, ENNReal.ofReal (g x) ∂P ≤
      ENNReal.ofReal ((4 * c) / (1 - 4 * c) / P.real A) := by
    rw [lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable]
    have hshift :
        ∫ u in Set.Ioi (0 : ℝ), (u + 1) ^ (-α) = ∫ y in Set.Ioi (1 : ℝ), y ^ (-α) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self
          (fun y : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-α)) y) 1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : (0 : ℝ) < u <;> simp [Set.indicator, hu,
        show (1 : ℝ) < u + 1 ↔ (0 : ℝ) < u by constructor <;> intro h <;> linarith]
    have heval : ∫ u in Set.Ioi (0 : ℝ), (u + 1) ^ (-α) / P.real A =
        (4 * c) / (1 - 4 * c) / P.real A := by
      rw [integral_div, hshift, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
      congr 1
      rw [show -α + 1 = -(1 - 4 * c) / (4 * c) by simp only [α]; field_simp [hc_pos.ne']; ring]
      field_simp [hc_pos.ne', h1c.ne']
    rw [← heval, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_add_rpow_Ioi_of_lt (a := -α) (c := 0) (m := 1) (by linarith)
        (by norm_num)).div_const (P.real A))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        div_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _) hA_pos.le)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu; have hlog_pos : 0 < Real.log (u + 1) := Real.log_pos (by linarith)
    set t : ℝ := Real.sqrt (Real.log (u + 1) / c)
    have hsub : {x | u < g x} ⊆ (talagrandEnlargement A t)ᶜ := fun x hx ↦ by
      have hlog : Real.log (u + 1) < c * (talagrandConvexDist x A).toReal ^ 2 := by
        simpa [Real.log_exp] using Real.log_lt_log (by linarith) (show u + 1 < Real.exp _ by
          dsimp only [Set.mem_ofPred_eq, g] at hx; linarith)
      have hd_pos : 0 < (talagrandConvexDist x A).toReal := by
        nlinarith [div_pos hlog_pos hc_pos, (div_lt_iff₀' hc_pos).mpr hlog,
          ENNReal.toReal_nonneg (a := talagrandConvexDist x A)]
      rw [Set.mem_compl_iff, mem_talagrandEnlargement_iff]
      exact not_le.mpr ((ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _)
        (talagrandConvexDist_ne_top hA_ne)).mpr
        ((Real.sqrt_lt' hd_pos).mpr ((div_lt_iff₀' hc_pos).mpr hlog)))
    have htail : P.real {x | u < g x} ≤ ((u + 1) ^ (-α)) / P.real A := by
      have h1 := (measureReal_mono hsub).trans
        (talagrand_convexDist_measureReal_compl_le μ hA hA_pos (Real.sqrt_nonneg _))
      rwa [show Real.exp (-(t ^ 2) / 4) = (u + 1) ^ (-α) by
        rw [Real.rpow_def_of_pos (by linarith : 0 < u + 1),
          show t ^ 2 = Real.log (u + 1) / c from Real.sq_sqrt (div_nonneg hlog_pos.le hc_pos.le)]
        congr 1; simp only [α]; field_simp [hc_pos.ne']] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal htail
  have hg_int : Integrable g P := ⟨hg_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) from
      funext fun x ↦ Real.eNorm_eq_ofReal (hg_nn x)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_bound : ∫ x, g x ∂P ≤ (4 * c) / (1 - 4 * c) / P.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [show ∫ x, Real.exp (c * (talagrandConvexDist x A).toReal ^ 2) ∂P = 1 + ∫ x, g x ∂P by
      rw [show (fun x ↦ Real.exp (c * (talagrandConvexDist x A).toReal ^ 2)) =
            fun x ↦ 1 + g x from funext fun x ↦ by simp [g],
        integral_add (integrable_const 1) hg_int, integral_const,
        probReal_univ, one_smul],
    mul_add, mul_one]
  have hmul_le : P.real A * ∫ x, g x ∂P ≤ (4 * c) / (1 - 4 * c) :=
    (mul_le_mul_of_nonneg_left hg_bound hA_pos.le).trans_eq (mul_div_cancel₀ _ hA_pos.ne')
  have hsum_eq : 1 + (4 * c) / (1 - 4 * c) = 1 / (1 - 4 * c) := by field_simp [h1c.ne']; ring
  linarith [probReal_le_one (P := P) A]

end QuasiconvexAndMeanCorollaries

/-! ### Talagrand's Certifiable Function Inequalities -/

section CertifiableCorollaries

variable {ι : Type*} [Fintype ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] [∀ i, DecidableEq (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
  {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
  {c : ℝ} (hc : 0 < c) (hf_lip : ∀ x y, |f x - f y| ≤ c * (hammingDist x y : ℝ))
  {ψ : ℝ → ℝ} (hf_cert : IsCertifiable f ψ)

include hf_meas hc hf_lip hf_cert

/-- **Talagrand's certifiable function inequality**: for `m ≤ r` with `0 < ψ r`,
`P(f ≤ m) * P(r ≤ f) ≤ exp (-((r - m) ^ 2) / (4 * c ^ 2 * ψ r))`. -/
theorem talagrand_certifiable_upper_tail {m r : ℝ} (hmr : m ≤ r) (hψ : 0 < ψ r) :
    (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | r ≤ f x} ≤
      Real.exp (-((r - m) ^ 2) / (4 * c ^ 2 * ψ r)) := by
  rcases hmr.eq_or_lt with rfl | hmr_lt
  · simpa using probReal_mul_le_one (P := Measure.pi μ) {x | f x ≤ m} {x | m ≤ f x}
  set A : Set (∀ i, α i) := {y | f y ≤ m}
  have hA_meas : MeasurableSet A := measurableSet_le hf_meas measurable_const
  set t₀ : ℝ := (r - m) / (c * Real.sqrt (ψ r))
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hmr_lt) (mul_pos hc (Real.sqrt_pos.mpr hψ))
  rw [show Real.exp (-((r - m) ^ 2) / (4 * c ^ 2 * ψ r)) = Real.exp (-(t₀ ^ 2) / 4) by
    congr 1; simp only [t₀, div_pow, mul_pow, Real.sq_sqrt hψ.le]; field_simp [hc.ne', hψ.ne']]
  refine le_exp_neg_sq_div_of_forall_lt ht₀_pos fun t ht htt₀ ↦ ?_
  have hsub : {x | r ≤ f x} ⊆ (talagrandEnlargement A t)ᶜ := fun x hx ↦ by
    have hdist := le_talagrandConvexDist_of_isCertifiable hc hf_lip hf_cert (m := m)
      (show r ≤ f x from hx) hψ
    rw [Set.mem_compl_iff, mem_talagrandEnlargement_iff]
    exact not_le.mpr (((ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr htt₀).trans_le hdist)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) measureReal_nonneg).trans
    (talagrand_convexDist_concentration μ hA_meas ht)

/-- **Upper-tail median bound for certifiable Hamming-Lipschitz functions**. -/
theorem talagrand_certifiable_median_upper_tail {M s : ℝ}
    (hM : IsMedian (Measure.pi μ) f M) (hs : 0 ≤ s) (hψ : 0 < ψ (M + s)) :
    (Measure.pi μ).real {x | M + s ≤ f x} ≤
      2 * Real.exp (-(s ^ 2) / (4 * c ^ 2 * ψ (M + s))) := by
  obtain ⟨hM1, _⟩ := (isMedian_iff _ _ _).mp hM
  have h1 := talagrand_certifiable_upper_tail μ hf_meas hc hf_lip hf_cert
    (m := M) (r := M + s) (by linarith) hψ
  rw [add_sub_cancel_left] at h1
  linarith [mul_le_mul_of_nonneg_right hM1
    (measureReal_nonneg (μ := Measure.pi μ) (s := {x | M + s ≤ f x}))]

/-- **Lower-tail median bound for certifiable Hamming-Lipschitz functions**. -/
theorem talagrand_certifiable_median_lower_tail {M s : ℝ}
    (hM : IsMedian (Measure.pi μ) f M) (hs : 0 ≤ s) (hψ : 0 < ψ M) :
    (Measure.pi μ).real {x | f x ≤ M - s} ≤
      2 * Real.exp (-(s ^ 2) / (4 * c ^ 2 * ψ M)) := by
  obtain ⟨_, hM2⟩ := (isMedian_iff _ _ _).mp hM
  have h1 := talagrand_certifiable_upper_tail μ hf_meas hc hf_lip hf_cert
    (m := M - s) (r := M) (by linarith) hψ
  rw [sub_sub_cancel] at h1
  linarith [mul_le_mul_of_nonneg_left hM2
    (measureReal_nonneg (μ := Measure.pi μ) (s := {x | f x ≤ M - s}))]

end CertifiableCorollaries

/-! ### Convex-Set Distance and Random Matrix Concentration -/

section GeometryAndRandomMatrices

private lemma infDist_convex_meas {ι : Type*} [Fintype ι] {K : Set (EuclideanSpace ℝ ι)}
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (a b : ι → ℝ) :
    Measurable (fun x : ι → ℝ ↦ Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K) ∧
    ConvexOn ℝ (Set.univ.pi fun i ↦ Set.Icc (a i) (b i))
      (fun x : ι → ℝ ↦ Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K) :=
  ⟨(Metric.continuous_infDist_pt K).measurable.comp
      (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable,
    (convexOn_infDist_of_convex hK_ne hK_conv).subset (Set.subset_univ _)
      (convex_pi fun _ _ ↦ convex_Icc _ _)⟩

section InfDistConcentration

variable {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  {a b : ι → ℝ} {D : ℝ}
  (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (a i) (b i))
  (hD_pos : 0 < D) (hdiam : ∀ i, b i - a i ≤ D)
  {K : Set (EuclideanSpace ℝ ι)} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)

include hsupp hD_pos hdiam hK_ne hK_conv

/-- **Convex-set distance concentration about a median** on a product box of diameter `≤ D`. -/
theorem talagrand_infDist_convex_median_two_sided {M s : ℝ}
    (hM : IsMedian (Measure.pi μ)
      (fun x : ι → ℝ ↦ Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K) M)
    (hs : 0 ≤ s) :
    (Measure.pi μ).real
        {x : ι → ℝ | s ≤ |Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K - M|} ≤
      4 * Real.exp (-(s ^ 2) / (4 * D ^ 2)) := by
  obtain ⟨hf_meas, hf_conv⟩ := infDist_convex_meas hK_ne hK_conv a b
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  simpa using talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hf_meas hf_conv
    (L := 1) (fun x _ y _ ↦ by simpa using abs_infDist_sub_le_sqrt_sum_sq K x y) zero_lt_one
    hM1 hM2 hs

/-- **Convex-set distance shift-free concentration about the mean** on a product box. -/
theorem talagrand_infDist_convex_mean_two_sided {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x : ι → ℝ |
        s ≤ |Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm x) K -
          ∫ y, Metric.infDist ((EuclideanSpace.equiv ι ℝ).symm y) K ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(s ^ 2) / (64 * D ^ 2)) := by
  obtain ⟨hf_meas, hf_conv⟩ := infDist_convex_meas hK_ne hK_conv a b
  simpa using talagrand_convex_lipschitz_mean_two_sided μ hsupp hD_pos hdiam hf_meas hf_conv
    (L := 1) (fun x _ y _ ↦ by simpa using abs_infDist_sub_le_sqrt_sum_sq K x y) zero_lt_one hs

end InfDistConcentration

open scoped Matrix.Norms.L2Operator in
private lemma matrix_opNorm_convex_lipschitz_meas
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (a b : m × n → ℝ) :
    Measurable (fun x : m × n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) ∧
    ConvexOn ℝ (Set.univ.pi fun p ↦ Set.Icc (a p) (b p))
      (fun x : m × n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) ∧
    (∀ x y : m × n → ℝ,
      |‖Matrix.of fun i j ↦ x (i, j)‖ - ‖Matrix.of fun i j ↦ y (i, j)‖| ≤
        1 * Real.sqrt (∑ p : m × n, (x p - y p) ^ 2)) := by
  have hlip : ∀ x y : m × n → ℝ,
      |‖Matrix.of fun i j ↦ x (i, j)‖ - ‖Matrix.of fun i j ↦ y (i, j)‖| ≤
        1 * Real.sqrt (∑ p : m × n, (x p - y p) ^ 2) := fun x y ↦ by
    rw [one_mul, Fintype.sum_prod_type]
    exact abs_l2_opNorm_sub_le_sqrt_sum_sq (Matrix.of fun i j ↦ x (i, j))
      (Matrix.of fun i j ↦ y (i, j))
  refine ⟨(continuous_of_euclid_lipschitz zero_le_one hlip).measurable,
    ⟨convex_pi fun _ _ ↦ convex_Icc _ _, fun x _ y _ t u ht hu htu ↦ by
      dsimp only
      rw [show (Matrix.of fun i j ↦ (t • x + u • y) (i, j)) =
          t • (Matrix.of fun i j ↦ x (i, j)) + u • (Matrix.of fun i j ↦ y (i, j)) by
        ext i j; simp]
      exact convexOn_l2_opNorm_matrix.2 trivial trivial ht hu htu⟩, hlip⟩

section RectangularRandomMatrix

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  (μ : m × n → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
  {a b : m × n → ℝ} {D : ℝ}
  (hsupp : ∀ p, ∀ᵐ x ∂μ p, x ∈ Set.Icc (a p) (b p))
  (hD_pos : 0 < D) (hdiam : ∀ p, b p - a p ≤ D)

include hsupp hD_pos hdiam

/-- **Shift-free random matrix operator-norm concentration about a median** for independent entries
supported in `[a p, b p]` (`b p - a p ≤ D`, `0 < D`). -/
theorem talagrand_matrix_opNorm_median_two_sided {M s : ℝ}
    (hM : IsMedian (Measure.pi μ)
      (fun x : m × n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) M)
    (hs : 0 ≤ s) :
    (Measure.pi μ).real {x : m × n → ℝ | s ≤ |‖Matrix.of fun i j ↦ x (i, j)‖ - M|} ≤
      4 * Real.exp (-(s ^ 2) / (4 * D ^ 2)) := by
  obtain ⟨hmeas, hconv, hlip⟩ := matrix_opNorm_convex_lipschitz_meas (m := m) (n := n) a b
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  simpa using talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hmeas hconv
    (fun x _ y _ ↦ hlip x y) zero_lt_one hM1 hM2 hs

/-- **Shift-free random matrix operator-norm concentration about the expectation** for independent
entries supported in `[a p, b p]` (`b p - a p ≤ D`, `0 < D`). -/
theorem talagrand_matrix_opNorm_mean_two_sided {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x : m × n → ℝ | s ≤ |‖Matrix.of fun i j ↦ x (i, j)‖ -
        ∫ y, ‖Matrix.of fun i j ↦ y (i, j)‖ ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(s ^ 2) / (64 * D ^ 2)) := by
  obtain ⟨hmeas, hconv, hlip⟩ := matrix_opNorm_convex_lipschitz_meas (m := m) (n := n) a b
  simpa using talagrand_convex_lipschitz_mean_two_sided μ hsupp hD_pos hdiam hmeas hconv
    (fun x _ y _ ↦ hlip x y) zero_lt_one hs

/-- **Dimension-free variance bound for the operator norm of a random matrix** with independent
entries of coordinate diameter at most `D > 0`. -/
theorem talagrand_matrix_opNorm_variance_le :
    variance (fun x : m × n → ℝ ↦ ‖Matrix.of fun i j ↦ x (i, j)‖) (Measure.pi μ) ≤
      16 * D ^ 2 := by
  obtain ⟨hmeas, hconv, hlip⟩ := matrix_opNorm_convex_lipschitz_meas (m := m) (n := n) a b
  simpa using talagrand_convex_lipschitz_variance_le μ hsupp hD_pos hdiam hmeas hconv
    (fun x _ y _ ↦ hlip x y) zero_lt_one

end RectangularRandomMatrix

open scoped Matrix.Norms.L2Operator in
private lemma symmMatrix_convex_meas {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a b : {p : ι × ι // p.1 ≤ p.2} → ℝ) :
    Measurable (fun x : {p : ι × ι // p.1 ≤ p.2} → ℝ ↦ ‖Matrix.symmOfUpperTri x‖) ∧
    ConvexOn ℝ (Set.univ.pi fun p ↦ Set.Icc (a p) (b p))
      (fun x : {p : ι × ι // p.1 ≤ p.2} → ℝ ↦ ‖Matrix.symmOfUpperTri x‖) :=
  ⟨(continuous_of_euclid_lipschitz (Real.sqrt_nonneg 2)
      (abs_l2_opNorm_symmOfUpperTri_sub_le (ι := ι))).measurable,
    (convexOn_l2_opNorm_symmOfUpperTri (ι := ι)).subset (Set.subset_univ _)
      (convex_pi fun _ _ ↦ convex_Icc _ _)⟩

section SymmetricRandomMatrix

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  (μ : {p : ι × ι // p.1 ≤ p.2} → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
  {a b : {p : ι × ι // p.1 ≤ p.2} → ℝ} {D : ℝ}
  (hsupp : ∀ p, ∀ᵐ x ∂μ p, x ∈ Set.Icc (a p) (b p))
  (hD_pos : 0 < D) (hdiam : ∀ p, b p - a p ≤ D)

include hsupp hD_pos hdiam

/-- **Shift-free Wigner-type symmetric random matrix operator-norm concentration about a median**
for independent upper-triangular entries in `[a p, b p]` (`b p - a p ≤ D`, `0 < D`). -/
theorem talagrand_symmMatrix_opNorm_median_two_sided {M s : ℝ}
    (hM : IsMedian (Measure.pi μ) (fun x ↦ ‖Matrix.symmOfUpperTri x‖) M) (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |‖Matrix.symmOfUpperTri x‖ - M|} ≤
      4 * Real.exp (-(s ^ 2) / (8 * D ^ 2)) := by
  obtain ⟨hmeas, hconv⟩ := symmMatrix_convex_meas (ι := ι) a b
  obtain ⟨hM1, hM2⟩ := (isMedian_iff _ _ _).mp hM
  have hbound := talagrand_convex_lipschitz_median_two_sided μ hsupp hD_pos hdiam hmeas hconv
    (fun x _ y _ ↦ abs_l2_opNorm_symmOfUpperTri_sub_le x y) (Real.sqrt_pos.mpr zero_lt_two)
    hM1 hM2 hs
  simpa [Real.sq_sqrt zero_le_two, show (4 : ℝ) * 2 * D ^ 2 = 8 * D ^ 2 by ring] using hbound

/-- **Shift-free Wigner-type symmetric random matrix operator-norm concentration about the mean**
for independent upper-triangular entries in `[a p, b p]` (`b p - a p ≤ D`, `0 < D`). -/
theorem talagrand_symmMatrix_opNorm_mean_two_sided {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |‖Matrix.symmOfUpperTri x‖ -
        ∫ y, ‖Matrix.symmOfUpperTri y‖ ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(s ^ 2) / (128 * D ^ 2)) := by
  obtain ⟨hmeas, hconv⟩ := symmMatrix_convex_meas (ι := ι) a b
  have hbound := talagrand_convex_lipschitz_mean_two_sided μ hsupp hD_pos hdiam hmeas hconv
    (fun x _ y _ ↦ abs_l2_opNorm_symmOfUpperTri_sub_le x y) (Real.sqrt_pos.mpr zero_lt_two) hs
  simpa [Real.sq_sqrt zero_le_two, show (64 : ℝ) * 2 * D ^ 2 = 128 * D ^ 2 by ring] using hbound

end SymmetricRandomMatrix

end GeometryAndRandomMatrices

end ProbabilityTheory
