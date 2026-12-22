module

public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Service-Time Laplace–Stieltjes Calculus and Takács's $M/G/1$ Fixed-Point Transform

This module develops the differential calculus and parameter-regularity theory of the service-time
Laplace–Stieltjes transform `serviceLaplace μS` together with Takács's fixed-point transform
`mg1BusyLaplace` for the single-server $M/G/1$ queue (Takács, *Introduction to the Theory of
Queues*, Oxford University Press, 1962; Asmussen, *Applied Probability and Queues*, 2nd ed.,
Springer, 2003) under standard Lean axioms, built on `PollaczekKhinchin`:

1. **Laplace–Stieltjes derivatives and regularity (`serviceLaplaceDeriv1`,
   `serviceLaplaceDeriv2`)**: positivity, antitonicity, and convexity of `serviceLaplace μS` on
   `[0, ∞)` for probability measures supported on `[0, ∞)`, exact first and second derivatives on
   `(0, ∞)` without moment hypotheses, and global Lipschitz continuity on `[0, ∞)` with constant
   `∫ u, u ∂μS` when `id ∈ L¹(μS)`.
2. **Takács fixed-point transform (`mg1BusyLaplace`, `mg1BusyLaplaceDeriv1`,
   `mg1BusyLaplaceDeriv2`)**: existence and uniqueness of the root in `[0, 1]` of
   `x = φ_S(s + λ(1 - x))` both for all `s > 0, λ ≥ 0` without moment assumptions (by convexity
   and intermediate value) and for all `s ≥ 0, λ ≥ 0` under subcritical traffic intensity
   `ρ = λ E[S] < 1` (by contraction); exact first and second derivatives in `s > 0`; uniform
   Lipschitz continuity in `λ ∈ [0, λ_max]` and `s`; and closed-form $M/M/1$ and $M/D/1$ fixed-point
   specializations and witnesses.

## Main declarations

* `ProbabilityTheory.serviceLaplaceDeriv1`, `ProbabilityTheory.serviceLaplaceDeriv2`,
  `ProbabilityTheory.hasDerivAt_serviceLaplace`,
  `ProbabilityTheory.hasDerivAt_serviceLaplaceDeriv1`,
  `ProbabilityTheory.lipschitzOnWith_serviceLaplace`.
* `ProbabilityTheory.existsUnique_takacsFixedPoint`, `ProbabilityTheory.mg1BusyLaplace`,
  `ProbabilityTheory.mg1BusyLaplace_fixedPoint`, `ProbabilityTheory.mg1BusyLaplaceDeriv1`,
  `ProbabilityTheory.mg1BusyLaplaceDeriv2`, `ProbabilityTheory.hasDerivAt_mg1BusyLaplace`,
  `ProbabilityTheory.hasDerivAt_mg1BusyLaplaceDeriv1`,
  `ProbabilityTheory.lipschitzOnWith_mg1BusyLaplace_left`,
  `ProbabilityTheory.lipschitzOnWith_mg1BusyLaplaceDeriv1_left`,
  `ProbabilityTheory.mg1BusyLaplace_expMeasure_witness`,
  `ProbabilityTheory.mg1BusyLaplace_dirac_zero`.

## References

* Yoshiaki Inoue, Michel Mandjes, Liron Ravner, *Structure-Aware Online Optimization of the Age
  of Information with Unknown System Statistics*, arXiv:2610.13142 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Derivatives and Regularity of the Service-Time Laplace–Stieltjes Transform -/

section ServiceLaplaceCalculus

/-- First derivative candidate $-\int u e^{-\theta u}\,\mu_S(\mathrm{d}u)$ of the Laplace–Stieltjes
transform `serviceLaplace μS`. -/
def serviceLaplaceDeriv1 (μS : Measure ℝ) (θ : ℝ) : ℝ :=
  -∫ u, u * Real.exp (-(θ * u)) ∂μS

/-- Definitional unfolding of `ProbabilityTheory.serviceLaplaceDeriv1`. -/
lemma serviceLaplaceDeriv1_def (μS : Measure ℝ) :
    serviceLaplaceDeriv1 μS = fun θ ↦ -∫ u, u * Real.exp (-(θ * u)) ∂μS := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.serviceLaplaceDeriv1`. -/
@[simp, grind =]
lemma serviceLaplaceDeriv1_apply (μS : Measure ℝ) (θ : ℝ) :
    serviceLaplaceDeriv1 μS θ = -∫ u, u * Real.exp (-(θ * u)) ∂μS := by rfl

/-- Second derivative candidate $\int u^2 e^{-\theta u}\,\mu_S(\mathrm{d}u)$ of the
Laplace–Stieltjes transform `serviceLaplace μS`. -/
def serviceLaplaceDeriv2 (μS : Measure ℝ) (θ : ℝ) : ℝ :=
  ∫ u, u ^ 2 * Real.exp (-(θ * u)) ∂μS

/-- Definitional unfolding of `ProbabilityTheory.serviceLaplaceDeriv2`. -/
lemma serviceLaplaceDeriv2_def (μS : Measure ℝ) :
    serviceLaplaceDeriv2 μS = fun θ ↦ ∫ u, u ^ 2 * Real.exp (-(θ * u)) ∂μS := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.serviceLaplaceDeriv2`. -/
@[simp, grind =]
lemma serviceLaplaceDeriv2_apply (μS : Measure ℝ) (θ : ℝ) :
    serviceLaplaceDeriv2 μS θ = ∫ u, u ^ 2 * Real.exp (-(θ * u)) ∂μS := by rfl

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rw [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]
  exact hsupp

private lemma integrable_exp_neg_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun u ↦ Real.exp (-(θ * u))) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hθ hu)

private lemma mul_exp_neg_mul_le_inv {c θ u : ℝ} (hc : 0 < c) (hcθ : c ≤ θ) (hu : 0 ≤ u) :
    u * Real.exp (-(θ * u)) ≤ 1 / c := by
  have h1 : c * u ≤ Real.exp (c * u) := by linarith [Real.add_one_le_exp (c * u)]
  have h2 : c * u * Real.exp (-(c * u)) ≤ 1 := by
    calc c * u * Real.exp (-(c * u))
        ≤ Real.exp (c * u) * Real.exp (-(c * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ hc]
  calc u * Real.exp (-(θ * u)) * c ≤ u * Real.exp (-(c * u)) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcθ hu))) hu) hc.le
    _ = c * u * Real.exp (-(c * u)) := by ring
    _ ≤ 1 := h2

private lemma sq_mul_exp_neg_mul_le_four_div_sq {c θ u : ℝ} (hc : 0 < c) (hcθ : c ≤ θ)
    (hu : 0 ≤ u) : u ^ 2 * Real.exp (-(θ * u)) ≤ 4 / c ^ 2 := by
  have hsq : (u * Real.exp (-(c / 2 * u))) ^ 2 ≤ (1 / (c / 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu (Real.exp_pos _).le)
      (mul_exp_neg_mul_le_inv (half_pos hc) le_rfl hu) 2
  calc u ^ 2 * Real.exp (-(θ * u))
      ≤ u ^ 2 * Real.exp (-(c * u)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcθ hu))) (sq_nonneg u)
    _ = (u * Real.exp (-(c / 2 * u))) ^ 2 := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    _ ≤ (1 / (c / 2)) ^ 2 := hsq
    _ = 4 / c ^ 2 := by field_simp [hc.ne']; ring

/-- At `θ = 0`, the Laplace–Stieltjes transform of a probability measure equals `1`. -/
theorem serviceLaplace_zero (μS : Measure ℝ) [IsProbabilityMeasure μS] :
    serviceLaplace μS 0 = 1 := by simp

/-- For a probability measure supported on `[0, ∞)` and `θ ≥ 0`, `0 < serviceLaplace μS θ`. -/
theorem serviceLaplace_pos {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < serviceLaplace μS θ := by
  rw [serviceLaplace_apply, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u ↦ (Real.exp_pos _).le) (integrable_exp_neg_mul hsupp hθ),
    show Function.support (fun u : ℝ ↦ Real.exp (-(θ * u))) = Set.univ by
      ext u; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

/-- For a probability measure supported on `[0, ∞)` and `θ ≥ 0`, `serviceLaplace μS θ ≤ 1`. -/
theorem serviceLaplace_le_one {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) : serviceLaplace μS θ ≤ 1 := by
  rw [serviceLaplace_apply, show (1 : ℝ) = ∫ _u : ℝ, (1 : ℝ) ∂μS by simp]
  refine integral_mono_ae (integrable_exp_neg_mul hsupp hθ) (integrable_const 1) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ hu))

/-- `serviceLaplace μS` is antitone on `[0, ∞)` when `μS` is supported on `[0, ∞)`. -/
theorem antitoneOn_serviceLaplace {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) : AntitoneOn (serviceLaplace μS) (Set.Ici 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [serviceLaplace_apply, serviceLaplace_apply]
  refine integral_mono_ae (integrable_exp_neg_mul hsupp hθ₂) (integrable_exp_neg_mul hsupp hθ₁) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hu))

/-- `serviceLaplace μS` is convex on `[0, ∞)` when `μS` is supported on `[0, ∞)`. -/
theorem convexOn_serviceLaplace {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) : ConvexOn ℝ (Set.Ici 0) (serviceLaplace μS) := by
  refine ⟨convex_Ici 0, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, serviceLaplace_apply]
  have h1 := integrable_exp_neg_mul hsupp hθ₁; have h2 := integrable_exp_neg_mul hsupp hθ₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_mono_ae (integrable_exp_neg_mul hsupp
    (add_nonneg (mul_nonneg ha hθ₁) (mul_nonneg hb hθ₂))) ((h1.const_mul a).add (h2.const_mul b)) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u _
  rw [show -((a * θ₁ + b * θ₂) * u) = a * (-(θ₁ * u)) + b * (-(θ₂ * u)) by ring]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Exact first derivative of `serviceLaplace μS` on `(0, ∞)` without moment assumptions. -/
theorem hasDerivAt_serviceLaplace {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (serviceLaplace μS) (serviceLaplaceDeriv1 μS θ) θ := by
  let c : ℝ := θ / 2; have hc : 0 < c := half_pos hθ
  let F : ℝ → ℝ → ℝ := fun t u ↦ Real.exp (-(t * u))
  let F' : ℝ → ℝ → ℝ := fun t u ↦ -(u * Real.exp (-(t * u)))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μS) (F := F) (F' := F')
    (bound := fun _ ↦ 1 / c) (Ioi_mem_nhds (half_lt_self hθ))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    (integrable_exp_neg_mul hsupp hθ.le) (by fun_prop : Continuous (F' θ)).aestronglyMeasurable
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu t ht
        dsimp only [F']; rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hu (Real.exp_pos _).le)]
        exact mul_exp_neg_mul_le_inv hc (Set.mem_Ioi.mp ht).le hu)
    (integrable_const _) (Filter.Eventually.of_forall fun u t _ ↦
      (((hasDerivAt_id t).mul_const u).neg.exp).congr_deriv (by simp [F']; ring))
  rw [serviceLaplace_def, serviceLaplaceDeriv1_apply, ← integral_neg]; exact hres.2

/-- Exact second derivative of `serviceLaplace μS` (`HasDerivAt` of `serviceLaplaceDeriv1 μS`)
on `(0, ∞)` without moment assumptions. -/
theorem hasDerivAt_serviceLaplaceDeriv1 {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (serviceLaplaceDeriv1 μS) (serviceLaplaceDeriv2 μS θ) θ := by
  let c : ℝ := θ / 2; have hc : 0 < c := half_pos hθ
  let G : ℝ → ℝ → ℝ := fun t u ↦ u * Real.exp (-(t * u))
  let G' : ℝ → ℝ → ℝ := fun t u ↦ -(u ^ 2 * Real.exp (-(t * u)))
  have hG_int : Integrable (G θ) μS := Integrable.of_bound (by fun_prop) (1 / θ) (by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg hu (Real.exp_pos _).le)]
    exact mul_exp_neg_mul_le_inv hθ le_rfl hu)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μS) (F := G) (F' := G')
    (bound := fun _ ↦ 4 / c ^ 2) (Ioi_mem_nhds (half_lt_self hθ))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (G t)).aestronglyMeasurable)
    hG_int (by fun_prop : Continuous (G' θ)).aestronglyMeasurable
    (by filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu t ht
        dsimp only [G']
        rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
        exact sq_mul_exp_neg_mul_le_four_div_sq hc (Set.mem_Ioi.mp ht).le hu)
    (integrable_const _) (Filter.Eventually.of_forall fun u t _ ↦
      ((((hasDerivAt_id t).mul_const u).neg.exp).const_mul u).congr_deriv (by simp [G']; ring))
  rw [serviceLaplaceDeriv1_def, serviceLaplaceDeriv2_apply]
  exact hres.2.neg.congr_deriv (by rw [integral_neg, neg_neg])

/-- Nonpositivity of `serviceLaplaceDeriv1 μS θ` when `μS` is supported on `[0, ∞)`. -/
theorem serviceLaplaceDeriv1_nonpos {μS : Measure ℝ} (hsupp : μS (Set.Iio 0) = 0) (θ : ℝ) :
    serviceLaplaceDeriv1 μS θ ≤ 0 := by
  rw [serviceLaplaceDeriv1_apply, neg_nonpos]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
  exact mul_nonneg hu (Real.exp_pos _).le

/-- Nonnegativity of `serviceLaplaceDeriv2 μS θ` for every measure `μS` and `θ : ℝ`. -/
theorem serviceLaplaceDeriv2_nonneg (μS : Measure ℝ) (θ : ℝ) :
    0 ≤ serviceLaplaceDeriv2 μS θ := by
  rw [serviceLaplaceDeriv2_apply]
  exact integral_nonneg fun u ↦ mul_nonneg (sq_nonneg u) (Real.exp_pos _).le

private lemma serviceLaplaceDeriv2_le_four_div_sq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {c θ : ℝ} (hc : 0 < c) (hcθ : c ≤ θ) :
    serviceLaplaceDeriv2 μS θ ≤ 4 / c ^ 2 := by
  rw [serviceLaplaceDeriv2_apply, show (4 / c ^ 2 : ℝ) = ∫ _u : ℝ, (4 / c ^ 2 : ℝ) ∂μS by simp]
  refine integral_mono_ae (Integrable.of_bound (by fun_prop) (4 / c ^ 2) (by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
    exact sq_mul_exp_neg_mul_le_four_div_sq hc hcθ hu)) (integrable_const _) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
  exact sq_mul_exp_neg_mul_le_four_div_sq hc hcθ hu

/-- Under integrable service times `id ∈ L¹(μS)` and `0 ≤ θ`,
`|serviceLaplaceDeriv1 μS θ| ≤ ∫ u, u ∂μS`. -/
theorem abs_serviceLaplaceDeriv1_le {μS : Measure ℝ} (hsupp : μS (Set.Iio 0) = 0)
    (hS : Integrable id μS) {θ : ℝ} (hθ : 0 ≤ θ) :
    |serviceLaplaceDeriv1 μS θ| ≤ ∫ u, u ∂μS := by
  rw [serviceLaplaceDeriv1_apply, abs_neg, abs_of_nonneg (integral_nonneg_of_ae (by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
    exact mul_nonneg hu (Real.exp_pos _).le))]
  refine integral_mono_ae (hS.mono' (by fun_prop) (by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg hu (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ hu)))))
    hS ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
  exact mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ hu)))

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x y]; exact this hy hx (le_of_not_ge hle)
  rw [abs_sub_comm (Real.exp (-x)), abs_of_nonpos (sub_nonpos.mpr
    (Real.exp_le_exp.mpr (neg_le_neg hle))), neg_sub, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1 : Real.exp (-(y - x)) ≥ 1 - (y - x) := by linarith [Real.add_one_le_exp (-(y - x))]
  calc Real.exp (-x) - Real.exp (-y)
      = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
        rw [show Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    _ ≤ Real.exp (-x) * (y - x) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sub_nonneg.mpr hle)
    _ = y - x := one_mul _

/-- Global mean-value / Lipschitz bound for `serviceLaplace μS` on `[0, ∞)` under
`id ∈ L¹(μS)`. -/
theorem abs_serviceLaplace_sub_le {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    |serviceLaplace μS θ₁ - serviceLaplace μS θ₂| ≤ (∫ u, u ∂μS) * |θ₁ - θ₂| := by
  rw [serviceLaplace_apply, serviceLaplace_apply,
    ← integral_sub (integrable_exp_neg_mul hsupp hθ₁) (integrable_exp_neg_mul hsupp hθ₂)]
  calc |∫ u, (Real.exp (-(θ₁ * u)) - Real.exp (-(θ₂ * u))) ∂μS|
      ≤ ∫ u, |Real.exp (-(θ₁ * u)) - Real.exp (-(θ₂ * u))| ∂μS := abs_integral_le_integral_abs
    _ ≤ ∫ u, |θ₁ - θ₂| * u ∂μS := by
        refine integral_mono_ae
          (((integrable_exp_neg_mul hsupp hθ₁).sub (integrable_exp_neg_mul hsupp hθ₂)).norm)
          (hS.const_mul |θ₁ - θ₂|) ?_
        filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
        exact (abs_exp_neg_sub_exp_neg_le (mul_nonneg hθ₁ hu) (mul_nonneg hθ₂ hu)).trans_eq
          (by rw [← sub_mul, abs_mul, abs_of_nonneg hu])
    _ = (∫ u, u ∂μS) * |θ₁ - θ₂| := by rw [integral_const_mul, mul_comm]

/-- `serviceLaplace μS` is `LipschitzOnWith` constant `Real.toNNReal (∫ u, u ∂μS)` on `[0, ∞)`
whenever `μS` is a probability measure supported on `[0, ∞)` with `id ∈ L¹(μS)`. -/
theorem lipschitzOnWith_serviceLaplace {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) :
    LipschitzOnWith (Real.toNNReal (∫ u, u ∂μS)) (serviceLaplace μS) (Set.Ici 0) := by
  have hm_nn : 0 ≤ ∫ u, u ∂μS := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
  refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hm_nn]
  exact abs_serviceLaplace_sub_le hsupp hS hθ₁ hθ₂

end ServiceLaplaceCalculus

/-! ### 2. Takács Fixed-Point Transform `mg1BusyLaplace` and Parameter Regularity -/

section TakacsFixedPoint

private lemma eq_one_of_serviceLaplace_eq_one {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) (heq : serviceLaplace μS s = 1)
    (t : ℝ) : serviceLaplace μS t = 1 := by
  have hint : Integrable (fun u ↦ 1 - Real.exp (-(s * u))) μS :=
    (integrable_const 1).sub (integrable_exp_neg_mul hsupp hs.le)
  have hnn : 0 ≤ᵐ[μS] fun u ↦ 1 - Real.exp (-(s * u)) := by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hsupp] with u hu
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hu)))
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp (by
    rw [integral_sub (integrable_const 1) (integrable_exp_neg_mul hsupp hs.le), integral_const,
      probReal_univ, one_smul, ← serviceLaplace_apply, heq, sub_self])
  rw [serviceLaplace_apply, show (1 : ℝ) = ∫ _u : ℝ, (1 : ℝ) ∂μS by simp]
  refine integral_congr_ae ?_
  filter_upwards [hae0] with u hu
  have hexp : Real.exp (-(s * u)) = 1 := by linarith [show 1 - Real.exp (-(s * u)) = 0 from hu]
  have hu0 : u = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp (by simpa using congrArg Real.log hexp))).resolve_left hs.ne'
  simp [hu0]

/-- **Takács fixed-point existence and uniqueness**: for a probability measure `μS` supported on
`[0, ∞)` and `0 ≤ lam`, `0 ≤ s`, under either `(Integrable id μS ∧ mg1TrafficIntensity lam μS < 1)`
or `0 < s` (with zero moment assumptions), there exists a unique `x ∈ [0, 1]` satisfying
`x = serviceLaplace μS (s + lam * (1 - x))`. -/
theorem existsUnique_takacsFixedPoint {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (hcond : (Integrable id μS ∧ mg1TrafficIntensity lam μS < 1) ∨ 0 < s) :
    ∃! x, x ∈ Set.Icc (0 : ℝ) 1 ∧ x = serviceLaplace μS (s + lam * (1 - x)) := by
  let T : ℝ → ℝ := fun x ↦ serviceLaplace μS (s + lam * (1 - x))
  have harg_nn {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ s + lam * (1 - x) :=
    add_nonneg hs (mul_nonneg hlam (sub_nonneg.mpr hx.2))
  have hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
    ⟨(serviceLaplace_pos hsupp (harg_nn hx)).le, serviceLaplace_le_one hsupp (harg_nn hx)⟩
  rcases hcond with ⟨hS, hrho⟩ | hs_pos
  · have hm_nn : 0 ≤ ∫ u, u ∂μS := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
    have hT_sub {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
        |T x - T y| ≤ mg1TrafficIntensity lam μS * |x - y| :=
      (abs_serviceLaplace_sub_le hsupp hS (harg_nn hx) (harg_nn hy)).trans_eq (by
        rw [show (s + lam * (1 - x)) - (s + lam * (1 - y)) = -(lam * (x - y)) by ring,
          abs_neg, abs_mul, abs_of_nonneg hlam, mg1TrafficIntensity_def]; ring)
    let K : ℝ≥0 := ⟨mg1TrafficIntensity lam μS,
      mg1TrafficIntensity_def lam μS ▸ mul_nonneg hlam hm_nn⟩
    have hcontr : ContractingWith K (hmaps.restrict T (Set.Icc 0 1) (Set.Icc 0 1)) :=
      ⟨by exact_mod_cast hrho, LipschitzWith.of_dist_le_mul fun x y ↦ by
        change dist (T x.val) (T y.val) ≤ (K : ℝ) * dist x.val y.val
        rw [Real.dist_eq, Real.dist_eq]; exact hT_sub x.property y.property⟩
    obtain ⟨x₀, hx₀_mem, hx₀_fp, _⟩ := hcontr.exists_fixedPoint' isClosed_Icc.isComplete hmaps
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) (edist_ne_top _ _)
    refine ⟨x₀, ⟨hx₀_mem, hx₀_fp.symm⟩, fun y ⟨hy_mem, hy_fp⟩ ↦ ?_⟩
    have hd : |y - x₀| ≤ mg1TrafficIntensity lam μS * |y - x₀| := by
      have h1 := hT_sub hy_mem hx₀_mem
      rwa [show T y = y from hy_fp.symm, hx₀_fp.eq] at h1
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by nlinarith) (abs_nonneg _)))
  · by_cases h1 : serviceLaplace μS s = 1
    · refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by rw [sub_self, mul_zero, add_zero, h1]⟩,
        fun y ⟨_, hy_fp⟩ ↦ ?_⟩
      rw [hy_fp, eq_one_of_serviceLaplace_eq_one hsupp hs_pos h1]
    · have hlt1 : serviceLaplace μS s < 1 :=
        lt_of_le_of_ne (serviceLaplace_le_one hsupp hs_pos.le) h1
      let Φ : ℝ → ℝ := fun x ↦ T x - x
      have harg_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < s + lam * (1 - x) :=
        add_pos_of_pos_of_nonneg hs_pos (mul_nonneg hlam (sub_nonneg.mpr hx.2))
      have hT_cont : ContinuousOn T (Set.Icc 0 1) := fun x hx ↦
        (ContinuousAt.comp (g := serviceLaplace μS) (f := fun y : ℝ ↦ s + lam * (1 - y))
          (hasDerivAt_serviceLaplace hsupp (harg_pos hx)).continuousAt
          (by fun_prop : Continuous fun y : ℝ ↦ s + lam * (1 - y)).continuousAt).continuousWithinAt
      have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := hT_cont.sub continuousOn_id
      have hΦ0 : 0 < Φ 0 := by
        dsimp only [Φ, T]; linarith [serviceLaplace_pos hsupp (harg_nn ⟨le_rfl, zero_le_one⟩)]
      have hΦ1 : Φ 1 < 0 := by dsimp only [Φ, T]; simp only [sub_self, mul_zero, add_zero]; linarith
      obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
        intermediate_value_Icc' zero_le_one hΦ_cont ⟨hΦ1.le, hΦ0.le⟩
      have hΦ_conv : ConvexOn ℝ (Set.Icc 0 1) Φ := ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ by
        simp only [smul_eq_mul, Φ, T]
        have hc := (convexOn_serviceLaplace hsupp).2 (harg_nn hx) (harg_nn hy) ha hb hab
        simp only [smul_eq_mul] at hc
        rw [show s + lam * (1 - (a * x + b * y)) =
            a * (s + lam * (1 - x)) + b * (s + lam * (1 - y)) by
          calc s + lam * (1 - (a * x + b * y))
              = (a + b) * s + lam * ((a + b) - (a * x + b * y)) := by rw [hab, one_mul]
            _ = _ := by ring]
        linarith⟩
      have huniq_zero {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
          (hΦu : Φ u = 0) (hΦv : Φ v = 0) (hlt : u < v) : False := by
        have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun hv_eq ↦ by rw [hv_eq] at hΦv; linarith
        have hu1 : 0 < 1 - u := by linarith
        let t : ℝ := (1 - v) / (1 - u)
        have ht0 : 0 < t := div_pos (sub_pos.mpr hv1) hu1
        have ht1 : 0 < 1 - t := by
          rw [show 1 - t = (v - u) / (1 - u) by dsimp [t]; field_simp [hu1.ne']; ring]
          exact div_pos (sub_pos.mpr hlt) hu1
        have hconv_ineq := hΦ_conv.2 hu ⟨zero_le_one, le_rfl⟩ ht0.le ht1.le (by ring)
        have hcomb : t * u + (1 - t) * 1 = v := by dsimp [t]; field_simp [hu1.ne']; ring
        simp only [smul_eq_mul, hcomb, hΦu, hΦv, mul_zero, zero_add] at hconv_ineq
        nlinarith
      refine ⟨x₀, ⟨hx₀_mem, (sub_eq_zero.mp hx₀_zero).symm⟩, fun y ⟨hy_mem, hy_fp⟩ ↦ ?_⟩
      have hΦy : Φ y = 0 := sub_eq_zero.mpr hy_fp.symm
      rcases lt_trichotomy y x₀ with hlt | heq | hgt
      · exact False.elim (huniq_zero hy_mem hx₀_mem hΦy hx₀_zero hlt)
      · exact heq
      · exact False.elim (huniq_zero hx₀_mem hy_mem hx₀_zero hΦy hgt)

/-- Takács fixed-point Laplace–Stieltjes transform $B^*(s) \in [0, 1]$ solving
$x = \varphi_S(s + \lambda(1 - x))$ on $[0, 1]$ (defaulting to `0` when no solution exists). -/
def mg1BusyLaplace (lam : ℝ) (μS : Measure ℝ) (s : ℝ) : ℝ :=
  @dite _ (∃ x ∈ Set.Icc (0 : ℝ) 1, x = serviceLaplace μS (s + lam * (1 - x)))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.mg1BusyLaplace`. -/
lemma mg1BusyLaplace_def (lam : ℝ) (μS : Measure ℝ) (s : ℝ) :
    mg1BusyLaplace lam μS s =
      @dite _ (∃ x ∈ Set.Icc (0 : ℝ) 1, x = serviceLaplace μS (s + lam * (1 - x)))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- `mg1BusyLaplace lam μS s` always lies in `[0, 1]`. -/
theorem mg1BusyLaplace_mem_Icc (lam : ℝ) (μS : Measure ℝ) (s : ℝ) :
    mg1BusyLaplace lam μS s ∈ Set.Icc 0 1 := by
  classical
  rw [mg1BusyLaplace_def]
  by_cases h : ∃ x ∈ Set.Icc (0 : ℝ) 1, x = serviceLaplace μS (s + lam * (1 - x))
  · rw [dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec.1
  · rw [dite_eq_right_iff.mpr fun h' ↦ absurd h' h]; exact ⟨le_rfl, zero_le_one⟩

/-- Fixed-point equation
`mg1BusyLaplace lam μS s = φ_S(s + lam * (1 - mg1BusyLaplace lam μS s))`. -/
theorem mg1BusyLaplace_fixedPoint {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (hcond : (Integrable id μS ∧ mg1TrafficIntensity lam μS < 1) ∨ 0 < s) :
    mg1BusyLaplace lam μS s =
      serviceLaplace μS (s + lam * (1 - mg1BusyLaplace lam μS s)) := by
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_fp⟩, _⟩ := existsUnique_takacsFixedPoint hsupp hlam hs hcond
  have hex : ∃ x ∈ Set.Icc (0 : ℝ) 1, x = serviceLaplace μS (s + lam * (1 - x)) :=
    ⟨x₀, hx₀_mem, hx₀_fp⟩
  rw [mg1BusyLaplace_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

/-- Any solution `x ∈ [0, 1]` of `x = serviceLaplace μS (s + lam * (1 - x))` coincides with
`mg1BusyLaplace lam μS s`. -/
theorem eq_mg1BusyLaplace_of_fixedPoint {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s x : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (hcond : (Integrable id μS ∧ mg1TrafficIntensity lam μS < 1) ∨ 0 < s)
    (hx : x ∈ Set.Icc 0 1) (hfp : x = serviceLaplace μS (s + lam * (1 - x))) :
    x = mg1BusyLaplace lam μS s := by
  obtain ⟨x₀, _, huniq⟩ := existsUnique_takacsFixedPoint hsupp hlam hs hcond
  exact (huniq x ⟨hx, hfp⟩).trans
    (huniq _ ⟨mg1BusyLaplace_mem_Icc lam μS s, mg1BusyLaplace_fixedPoint hsupp hlam hs hcond⟩).symm

/-- Strict positivity `0 < mg1BusyLaplace lam μS s` under the Takács fixed-point hypotheses. -/
theorem mg1BusyLaplace_pos {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (hcond : (Integrable id μS ∧ mg1TrafficIntensity lam μS < 1) ∨ 0 < s) :
    0 < mg1BusyLaplace lam μS s := by
  rw [mg1BusyLaplace_fixedPoint hsupp hlam hs hcond]
  have hmem := mg1BusyLaplace_mem_Icc lam μS s
  exact serviceLaplace_pos hsupp (add_nonneg hs (mul_nonneg hlam (sub_nonneg.mpr hmem.2)))

/-- At arrival rate `lam = 0`, `mg1BusyLaplace 0 μS s` reduces to `serviceLaplace μS s` for
`0 ≤ s`. -/
@[simp, grind =]
theorem mg1BusyLaplace_zero_left {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    mg1BusyLaplace 0 μS s = serviceLaplace μS s := by
  have hex : ∃ x ∈ Set.Icc (0 : ℝ) 1, x = serviceLaplace μS (s + 0 * (1 - x)) :=
    ⟨serviceLaplace μS s,
      ⟨(serviceLaplace_pos hsupp hs).le, serviceLaplace_le_one hsupp hs⟩, by simp⟩
  rw [mg1BusyLaplace_def, dite_eq_left_of_eq_true (eq_true hex)]
  simpa using hex.choose_spec.2

/-- At `s = 0` under subcritical traffic intensity `ρ < 1`, `mg1BusyLaplace lam μS 0 = 1`. -/
theorem mg1BusyLaplace_zero_right {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    mg1BusyLaplace lam μS 0 = 1 :=
  (eq_mg1BusyLaplace_of_fixedPoint hsupp hlam le_rfl (Or.inl ⟨hS, hrho⟩) ⟨zero_le_one, le_rfl⟩
    (by simp)).symm

/-- First `s`-derivative formula for `mg1BusyLaplace`:
$f_H^{*\prime}(a) / (1 + \lambda f_H^{*\prime}(a))$ where $a = s + \lambda(1 - B^*(s))$. -/
def mg1BusyLaplaceDeriv1 (lam : ℝ) (μS : Measure ℝ) (s : ℝ) : ℝ :=
  let a := s + lam * (1 - mg1BusyLaplace lam μS s)
  serviceLaplaceDeriv1 μS a / (1 + lam * serviceLaplaceDeriv1 μS a)

/-- Definitional unfolding of `ProbabilityTheory.mg1BusyLaplaceDeriv1`. -/
lemma mg1BusyLaplaceDeriv1_def (lam : ℝ) (μS : Measure ℝ) :
    mg1BusyLaplaceDeriv1 lam μS = fun s ↦
      let a := s + lam * (1 - mg1BusyLaplace lam μS s)
      serviceLaplaceDeriv1 μS a / (1 + lam * serviceLaplaceDeriv1 μS a) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.mg1BusyLaplaceDeriv1`. -/
@[simp, grind =]
lemma mg1BusyLaplaceDeriv1_apply (lam : ℝ) (μS : Measure ℝ) (s : ℝ) :
    mg1BusyLaplaceDeriv1 lam μS s =
      let a := s + lam * (1 - mg1BusyLaplace lam μS s)
      serviceLaplaceDeriv1 μS a / (1 + lam * serviceLaplaceDeriv1 μS a) := by rfl

/-- Second `s`-derivative formula for `mg1BusyLaplace`:
$f_H^{*\prime\prime}(a)(1 - \lambda B^{*\prime}(s))^2 / (1 + \lambda f_H^{*\prime}(a))$. -/
def mg1BusyLaplaceDeriv2 (lam : ℝ) (μS : Measure ℝ) (s : ℝ) : ℝ :=
  let a := s + lam * (1 - mg1BusyLaplace lam μS s)
  let d1 := mg1BusyLaplaceDeriv1 lam μS s
  serviceLaplaceDeriv2 μS a * (1 - lam * d1) ^ 2 / (1 + lam * serviceLaplaceDeriv1 μS a)

/-- Definitional unfolding of `ProbabilityTheory.mg1BusyLaplaceDeriv2`. -/
lemma mg1BusyLaplaceDeriv2_def (lam : ℝ) (μS : Measure ℝ) :
    mg1BusyLaplaceDeriv2 lam μS = fun s ↦
      let a := s + lam * (1 - mg1BusyLaplace lam μS s)
      let d1 := mg1BusyLaplaceDeriv1 lam μS s
      serviceLaplaceDeriv2 μS a * (1 - lam * d1) ^ 2 /
        (1 + lam * serviceLaplaceDeriv1 μS a) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.mg1BusyLaplaceDeriv2`. -/
@[simp, grind =]
lemma mg1BusyLaplaceDeriv2_apply (lam : ℝ) (μS : Measure ℝ) (s : ℝ) :
    mg1BusyLaplaceDeriv2 lam μS s =
      let a := s + lam * (1 - mg1BusyLaplace lam μS s)
      let d1 := mg1BusyLaplaceDeriv1 lam μS s
      serviceLaplaceDeriv2 μS a * (1 - lam * d1) ^ 2 /
        (1 + lam * serviceLaplaceDeriv1 μS a) := by rfl

private lemma sub_mg1TrafficIntensity_le_one_add_mul_deriv1 {μS : Measure ℝ}
    (hsupp : μS (Set.Iio 0) = 0) {lam a : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (ha : 0 ≤ a) :
    1 - mg1TrafficIntensity lam μS ≤ 1 + lam * serviceLaplaceDeriv1 μS a := by
  have hlow : -(∫ u, u ∂μS) ≤ serviceLaplaceDeriv1 μS a :=
    (abs_le.mp (abs_serviceLaplaceDeriv1_le hsupp hS ha)).1
  rw [mg1TrafficIntensity_def]
  linarith [mul_le_mul_of_nonneg_left hlow hlam]

/-- Strict positivity of the implicit-function denominator
`1 + lam * serviceLaplaceDeriv1 μS a > 0` for `a ≥ 0` under `ρ < 1`. -/
theorem one_add_mul_serviceLaplaceDeriv1_pos {μS : Measure ℝ} (hsupp : μS (Set.Iio 0) = 0)
    {lam a : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS) (hrho : mg1TrafficIntensity lam μS < 1)
    (ha : 0 ≤ a) :
    0 < 1 + lam * serviceLaplaceDeriv1 μS a := by
  linarith [sub_mg1TrafficIntensity_le_one_add_mul_deriv1 hsupp hlam hS ha]

/-- Joint Lipschitz perturbation bound for `mg1BusyLaplace` in `(lam, s)` under subcritical
traffic intensity. -/
theorem abs_mg1BusyLaplace_sub_le {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lam₁ lam₂ s₁ s₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hrho₁ : mg1TrafficIntensity lam₁ μS < 1) (hrho₂ : mg1TrafficIntensity lam₂ μS < 1) :
    |mg1BusyLaplace lam₁ μS s₁ - mg1BusyLaplace lam₂ μS s₂| ≤
      ((∫ u, u ∂μS) / (1 - mg1TrafficIntensity lam₁ μS)) * (|s₁ - s₂| + |lam₁ - lam₂|) := by
  let x₁ := mg1BusyLaplace lam₁ μS s₁; let x₂ := mg1BusyLaplace lam₂ μS s₂
  have hx₁_mem := mg1BusyLaplace_mem_Icc lam₁ μS s₁
  have hx₂_mem := mg1BusyLaplace_mem_Icc lam₂ μS s₂
  let a₁ := s₁ + lam₁ * (1 - x₁); let a₂ := s₂ + lam₂ * (1 - x₂)
  have ha₁ : 0 ≤ a₁ := add_nonneg hs₁ (mul_nonneg hlam₁ (sub_nonneg.mpr hx₁_mem.2))
  have ha₂ : 0 ≤ a₂ := add_nonneg hs₂ (mul_nonneg hlam₂ (sub_nonneg.mpr hx₂_mem.2))
  have hm_nn : 0 ≤ ∫ u, u ∂μS := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
  have ha_diff : |a₁ - a₂| ≤ |s₁ - s₂| + |lam₁ - lam₂| + lam₁ * |x₁ - x₂| := by
    have hprod_le : |(lam₁ - lam₂) * (1 - x₂)| ≤ |lam₁ - lam₂| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx₂_mem.2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hx₂_mem.1])
    have hlam_mul : |lam₁ * (x₁ - x₂)| = lam₁ * |x₁ - x₂| := by rw [abs_mul, abs_of_nonneg hlam₁]
    rw [show a₁ - a₂ = (s₁ - s₂) + (lam₁ - lam₂) * (1 - x₂) - lam₁ * (x₁ - x₂) by
      dsimp [a₁, a₂]; ring]
    linarith [abs_sub ((s₁ - s₂) + (lam₁ - lam₂) * (1 - x₂)) (lam₁ * (x₁ - x₂)),
      abs_add_le (s₁ - s₂) ((lam₁ - lam₂) * (1 - x₂))]
  have hstep : |x₁ - x₂| ≤ (∫ u, u ∂μS) * (|s₁ - s₂| + |lam₁ - lam₂|) +
      mg1TrafficIntensity lam₁ μS * |x₁ - x₂| := by
    calc |x₁ - x₂| = |serviceLaplace μS a₁ - serviceLaplace μS a₂| := by
          change |mg1BusyLaplace lam₁ μS s₁ - mg1BusyLaplace lam₂ μS s₂| = _
          rw [mg1BusyLaplace_fixedPoint hsupp hlam₁ hs₁ (Or.inl ⟨hS, hrho₁⟩),
            mg1BusyLaplace_fixedPoint hsupp hlam₂ hs₂ (Or.inl ⟨hS, hrho₂⟩)]
      _ ≤ (∫ u, u ∂μS) * |a₁ - a₂| := abs_serviceLaplace_sub_le hsupp hS ha₁ ha₂
      _ ≤ (∫ u, u ∂μS) * (|s₁ - s₂| + |lam₁ - lam₂| + lam₁ * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left ha_diff hm_nn
      _ = (∫ u, u ∂μS) * (|s₁ - s₂| + |lam₁ - lam₂|) +
            mg1TrafficIntensity lam₁ μS * |x₁ - x₂| := by rw [mg1TrafficIntensity_def]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hrho₁)]
  linarith

/-- Uniform `LipschitzOnWith` regularity of `lam ↦ mg1BusyLaplace lam μS s` on `[0, lamMax]`
when `mg1TrafficIntensity lamMax μS < 1` and `0 ≤ s`. -/
theorem lipschitzOnWith_mg1BusyLaplace_left {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lamMax s : ℝ}
    (hrhoMax : mg1TrafficIntensity lamMax μS < 1) (hs : 0 ≤ s) :
    LipschitzOnWith
      (Real.toNNReal ((∫ u, u ∂μS) / (1 - mg1TrafficIntensity lamMax μS)))
      (fun lam ↦ mg1BusyLaplace lam μS s) (Set.Icc 0 lamMax) := by
  have hm_nn : 0 ≤ ∫ u, u ∂μS := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
  have hposMax : 0 < 1 - mg1TrafficIntensity lamMax μS := sub_pos.mpr hrhoMax
  refine LipschitzOnWith.of_dist_le_mul fun lam₁ h₁ lam₂ h₂ ↦ ?_
  have hrho_le {l : ℝ} (hl : l ≤ lamMax) :
      mg1TrafficIntensity l μS ≤ mg1TrafficIntensity lamMax μS := by
    rw [mg1TrafficIntensity_def, mg1TrafficIntensity_def]; exact mul_le_mul_of_nonneg_right hl hm_nn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg hm_nn hposMax.le)]
  have hb := abs_mg1BusyLaplace_sub_le hsupp hS h₁.1 h₂.1 hs hs
    ((hrho_le h₁.2).trans_lt hrhoMax) ((hrho_le h₂.2).trans_lt hrhoMax)
  simp only [sub_self, abs_zero, zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hm_nn hposMax (by linarith [hrho_le h₁.2])) (abs_nonneg _))

/-- Continuity of `lam ↦ mg1BusyLaplace lam μS s` on `[0, lamMax]` under subcriticality. -/
theorem continuousOn_mg1BusyLaplace_left {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lamMax s : ℝ}
    (hrhoMax : mg1TrafficIntensity lamMax μS < 1) (hs : 0 ≤ s) :
    ContinuousOn (fun lam ↦ mg1BusyLaplace lam μS s) (Set.Icc 0 lamMax) :=
  (lipschitzOnWith_mg1BusyLaplace_left hsupp hS hrhoMax hs).continuousOn

/-- Global `LipschitzOnWith` regularity of `s ↦ mg1BusyLaplace lam μS s` on `[0, ∞)` under
subcritical traffic intensity. -/
theorem lipschitzOnWith_mg1BusyLaplace_right {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    LipschitzOnWith
      (Real.toNNReal ((∫ u, u ∂μS) / (1 - mg1TrafficIntensity lam μS)))
      (mg1BusyLaplace lam μS) (Set.Ici 0) := by
  have hm_nn : 0 ≤ ∫ u, u ∂μS := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg hm_nn (sub_pos.mpr hrho).le)]
  simpa using abs_mg1BusyLaplace_sub_le hsupp hS hlam hlam hs₁ hs₂ hrho hrho

/-- Continuity of `s ↦ mg1BusyLaplace lam μS s` on `[0, ∞)` under subcriticality. -/
theorem continuousOn_mg1BusyLaplace_right {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    ContinuousOn (mg1BusyLaplace lam μS) (Set.Ici 0) :=
  (lipschitzOnWith_mg1BusyLaplace_right hsupp hS hlam hrho).continuousOn

/-- Exact first derivative of `mg1BusyLaplace lam μS` at `s > 0` under subcritical traffic
intensity `ρ < 1`. -/
theorem hasDerivAt_mg1BusyLaplace {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) (hs : 0 < s) :
    HasDerivAt (mg1BusyLaplace lam μS) (mg1BusyLaplaceDeriv1 lam μS s) s := by
  let g : ℝ → ℝ := mg1BusyLaplace lam μS
  let a : ℝ → ℝ := fun t ↦ t + lam * (1 - g t)
  have ha_pos : 0 < a s :=
    add_pos_of_pos_of_nonneg hs (mul_nonneg hlam (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc _ _ _).2))
  let d₁ : ℝ := serviceLaplaceDeriv1 μS (a s)
  have hd_f : HasDerivAt (serviceLaplace μS) d₁ (a s) := hasDerivAt_serviceLaplace hsupp ha_pos
  let q : ℝ → ℝ := fun y ↦ if y = a s then d₁ else (serviceLaplace μS y - serviceLaplace μS (a s)) /
    (y - a s)
  have hq_eq (y : ℝ) : serviceLaplace μS y - serviceLaplace μS (a s) = q y * (y - a s) := by
    by_cases hy : y = a s
    · simp [hy]
    · simp [q, hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have hq_cont : ContinuousAt q (a s) := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hsl := Metric.tendsto_nhds.mp hd_f.tendsto_slope ε hε
    rw [eventually_nhdsWithin_iff] at hsl
    filter_upwards [hsl] with y hy
    by_cases hya : y = a s
    · simp [q, hya, hε]
    · simpa [q, hya, slope_def_field] using hy hya
  have hg_cont : ContinuousAt g s :=
    (continuousOn_mg1BusyLaplace_right hsupp hS hlam hrho).continuousAt (Ici_mem_nhds hs)
  have ha_cont : ContinuousAt a s :=
    continuousAt_id.add (continuousAt_const.mul (continuousAt_const.sub hg_cont))
  have hqa_lim : Tendsto (fun t ↦ q (a t)) (𝓝 s) (𝓝 d₁) := by
    change Tendsto (q ∘ a) (𝓝 s) (𝓝 d₁)
    have hqs : q (a s) = d₁ := by simp [q]
    rw [← hqs]
    exact hq_cont.tendsto.comp ha_cont
  have hden_pos : 0 < 1 + lam * d₁ :=
    one_add_mul_serviceLaplaceDeriv1_pos hsupp hlam hS hrho ha_pos.le
  have hden_lim : Tendsto (fun t ↦ 1 + lam * q (a t)) (𝓝 s) (𝓝 (1 + lam * d₁)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hqa_lim)
  have hrat_lim : Tendsto (fun t ↦ q (a t) / (1 + lam * q (a t))) (𝓝[≠] s)
      (𝓝 (mg1BusyLaplaceDeriv1 lam μS s)) :=
    (hqa_lim.div hden_lim hden_pos.ne').mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine hrat_lim.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∩ {t | 1 + lam * q (a t) ≠ 0} ∩ {s}ᶜ ∈ 𝓝[≠] s :=
    inter_mem (nhdsWithin_le_nhds
      (inter_mem (Ioi_mem_nhds hs) (hden_lim.eventually_ne hden_pos.ne'))) self_mem_nhdsWithin
  filter_upwards [hmem] with t ⟨⟨ht_pos, ht_den⟩, hts⟩
  have hfp_t : g t = serviceLaplace μS (a t) :=
    mg1BusyLaplace_fixedPoint hsupp hlam ht_pos.le (Or.inl ⟨hS, hrho⟩)
  have hfp_s : g s = serviceLaplace μS (a s) :=
    mg1BusyLaplace_fixedPoint hsupp hlam hs.le (Or.inl ⟨hS, hrho⟩)
  have hlin : (1 + lam * q (a t)) * (g t - g s) = q (a t) * (t - s) := by
    have hdiff : g t - g s = q (a t) * ((t - s) - lam * (g t - g s)) := by
      calc g t - g s
          = serviceLaplace μS (a t) - serviceLaplace μS (a s) := by rw [← hfp_t, ← hfp_s]
        _ = q (a t) * (a t - a s) := hq_eq (a t)
        _ = q (a t) * ((t - s) - lam * (g t - g s)) := by dsimp [a]; ring
    linarith
  rw [slope_def_field]
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hts
  rw [div_eq_div_iff ht_den hne]
  linarith

/-- Exact second derivative of `mg1BusyLaplace lam μS` (`HasDerivAt` of
`mg1BusyLaplaceDeriv1 lam μS`) at `s > 0` under subcritical traffic intensity `ρ < 1`. -/
theorem hasDerivAt_mg1BusyLaplaceDeriv1 {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) (hs : 0 < s) :
    HasDerivAt (mg1BusyLaplaceDeriv1 lam μS) (mg1BusyLaplaceDeriv2 lam μS s) s := by
  let g : ℝ → ℝ := mg1BusyLaplace lam μS
  let a : ℝ → ℝ := fun t ↦ t + lam * (1 - g t)
  have ha_pos : 0 < a s :=
    add_pos_of_pos_of_nonneg hs (mul_nonneg hlam (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc _ _ _).2))
  let d1 : ℝ := mg1BusyLaplaceDeriv1 lam μS s
  have hg_d : HasDerivAt g d1 s := hasDerivAt_mg1BusyLaplace hsupp hlam hS hrho hs
  have ha_d : HasDerivAt a (1 - lam * d1) s := by
    have h1 := (hasDerivAt_id s).add (((hasDerivAt_const s (1 : ℝ)).sub hg_d).const_mul lam)
    exact h1.congr_deriv (by ring)
  let u : ℝ → ℝ := fun t ↦ serviceLaplaceDeriv1 μS (a t)
  have hu_d : HasDerivAt u (serviceLaplaceDeriv2 μS (a s) * (1 - lam * d1)) s :=
    (hasDerivAt_serviceLaplaceDeriv1 hsupp ha_pos).comp s ha_d
  have hden_pos : 0 < 1 + lam * u s :=
    one_add_mul_serviceLaplaceDeriv1_pos hsupp hlam hS hrho ha_pos.le
  have hden_d : HasDerivAt (fun t ↦ 1 + lam * u t)
      (lam * (serviceLaplaceDeriv2 μS (a s) * (1 - lam * d1))) s := by
    simpa using (hu_d.const_mul lam).const_add 1
  have hquot := hu_d.div hden_d hden_pos.ne'
  rw [mg1BusyLaplaceDeriv1_def, mg1BusyLaplaceDeriv2_apply]
  refine hquot.congr_deriv ?_
  have hd1_eq : d1 = u s / (1 + lam * u s) := rfl
  have h1md : 1 - lam * d1 = 1 / (1 + lam * u s) := by
    rw [hd1_eq]; field_simp [hden_pos.ne']; ring
  change (serviceLaplaceDeriv2 μS (a s) * (1 - lam * d1) * (1 + lam * u s) -
      u s * (lam * (serviceLaplaceDeriv2 μS (a s) * (1 - lam * d1)))) / (1 + lam * u s) ^ 2 =
    serviceLaplaceDeriv2 μS (a s) * (1 - lam * d1) ^ 2 / (1 + lam * u s)
  rw [h1md]
  field_simp [hden_pos.ne']
  ring

private lemma abs_serviceLaplaceDeriv1_sub_le_of_ge {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |serviceLaplaceDeriv1 μS x - serviceLaplaceDeriv1 μS y| ≤ (4 / c ^ 2) * |x - y| := by
  have hd_on : ∀ t ∈ Set.Ici c,
      HasDerivWithinAt (serviceLaplaceDeriv1 μS) (serviceLaplaceDeriv2 μS t) (Set.Ici c) t :=
    fun t ht ↦ (hasDerivAt_serviceLaplaceDeriv1 hsupp (hc.trans_le ht)).hasDerivWithinAt
  have hb_on : ∀ t ∈ Set.Ici c, ‖serviceLaplaceDeriv2 μS t‖ ≤ 4 / c ^ 2 := fun t ht ↦ by
    rw [Real.norm_of_nonneg (serviceLaplaceDeriv2_nonneg μS t)]
    exact serviceLaplaceDeriv2_le_four_div_sq hsupp hc ht
  simpa only [Real.norm_eq_abs] using
    (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le hd_on hb_on hy hx

/-- Explicit uniform Lipschitz difference bound for `lam ↦ mg1BusyLaplaceDeriv1 lam μS s` on
`[0, lamMax]` for all `s ≥ sMin > 0` under `mg1TrafficIntensity lamMax μS < 1`. -/
theorem abs_mg1BusyLaplaceDeriv1_sub_le_left {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lamMax sMin s lam₁ lam₂ : ℝ}
    (hrhoMax : mg1TrafficIntensity lamMax μS < 1) (hsMin : 0 < sMin) (hs : sMin ≤ s)
    (h₁ : lam₁ ∈ Set.Icc 0 lamMax) (h₂ : lam₂ ∈ Set.Icc 0 lamMax) :
    |mg1BusyLaplaceDeriv1 lam₁ μS s - mg1BusyLaplaceDeriv1 lam₂ μS s| ≤
      (((4 / sMin ^ 2) / (1 - mg1TrafficIntensity lamMax μS) + (∫ u, u ∂μS) ^ 2) /
        (1 - mg1TrafficIntensity lamMax μS) ^ 2) * |lam₁ - lam₂| := by
  let m₁ : ℝ := ∫ u, u ∂μS
  let δ : ℝ := 1 - mg1TrafficIntensity lamMax μS
  have hm_nn : 0 ≤ m₁ := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
  have hδ_pos : 0 < δ := sub_pos.mpr hrhoMax
  have hrho_le {l : ℝ} (hl : l ≤ lamMax) :
      mg1TrafficIntensity l μS ≤ mg1TrafficIntensity lamMax μS := by
    rw [mg1TrafficIntensity_def, mg1TrafficIntensity_def]; exact mul_le_mul_of_nonneg_right hl hm_nn
  let x₁ := mg1BusyLaplace lam₁ μS s; let x₂ := mg1BusyLaplace lam₂ μS s
  let a₁ := s + lam₁ * (1 - x₁); let a₂ := s + lam₂ * (1 - x₂)
  have ha₁_ge : sMin ≤ a₁ := by
    linarith [mul_nonneg h₁.1 (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc lam₁ μS s).2)]
  have ha₂_ge : sMin ≤ a₂ := by
    linarith [mul_nonneg h₂.1 (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc lam₂ μS s).2)]
  have hx_diff : |x₁ - x₂| ≤ (m₁ / δ) * |lam₁ - lam₂| := by
    have hb := abs_mg1BusyLaplace_sub_le hsupp hS h₁.1 h₂.1 (hsMin.le.trans hs) (hsMin.le.trans hs)
      ((hrho_le h₁.2).trans_lt hrhoMax) ((hrho_le h₂.2).trans_lt hrhoMax)
    simp only [sub_self, abs_zero, zero_add] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hm_nn hδ_pos (by dsimp [δ]; linarith [hrho_le h₁.2]))
      (abs_nonneg _))
  have ha_diff : |a₁ - a₂| ≤ (1 / δ) * |lam₁ - lam₂| := by
    have hx₂ := mg1BusyLaplace_mem_Icc lam₂ μS s
    have h1 : |(lam₁ - lam₂) * (1 - x₂)| ≤ |lam₁ - lam₂| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx₂.2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hx₂.1])
    have h2 : |lam₁ * (x₁ - x₂)| ≤ (mg1TrafficIntensity lamMax μS / δ) * |lam₁ - lam₂| := by
      rw [abs_mul, abs_of_nonneg h₁.1]
      calc lam₁ * |x₁ - x₂| ≤ lamMax * ((m₁ / δ) * |lam₁ - lam₂|) :=
            mul_le_mul h₁.2 hx_diff (abs_nonneg _) (h₁.1.trans h₁.2)
        _ = (mg1TrafficIntensity lamMax μS / δ) * |lam₁ - lam₂| := by
            rw [mg1TrafficIntensity_def]; dsimp [m₁]; ring
    have hsum : 1 + mg1TrafficIntensity lamMax μS / δ = 1 / δ := by
      dsimp [δ]; field_simp [hδ_pos.ne']; ring
    rw [show a₁ - a₂ = (lam₁ - lam₂) * (1 - x₂) - lam₁ * (x₁ - x₂) by dsimp [a₁, a₂]; ring]
    linarith [abs_sub ((lam₁ - lam₂) * (1 - x₂)) (lam₁ * (x₁ - x₂)),
      show (1 + mg1TrafficIntensity lamMax μS / δ) * |lam₁ - lam₂| = (1 / δ) * |lam₁ - lam₂| by
        rw [hsum]]
  let u₁ := serviceLaplaceDeriv1 μS a₁; let u₂ := serviceLaplaceDeriv1 μS a₂
  have hu_diff : |u₁ - u₂| ≤ ((4 / sMin ^ 2) / δ) * |lam₁ - lam₂| := by
    calc |u₁ - u₂| ≤ (4 / sMin ^ 2) * |a₁ - a₂| :=
          abs_serviceLaplaceDeriv1_sub_le_of_ge hsupp hsMin ha₁_ge ha₂_ge
      _ ≤ (4 / sMin ^ 2) * ((1 / δ) * |lam₁ - lam₂|) :=
          mul_le_mul_of_nonneg_left ha_diff (by positivity)
      _ = ((4 / sMin ^ 2) / δ) * |lam₁ - lam₂| := by ring
  have hu₁_le : |u₁| ≤ m₁ := abs_serviceLaplaceDeriv1_le hsupp hS (hsMin.le.trans ha₁_ge)
  have hu₂_le : |u₂| ≤ m₁ := abs_serviceLaplaceDeriv1_le hsupp hS (hsMin.le.trans ha₂_ge)
  have hden₁ : δ ≤ 1 + lam₁ * u₁ := by
    linarith [sub_mg1TrafficIntensity_le_one_add_mul_deriv1 hsupp h₁.1 hS (hsMin.le.trans ha₁_ge),
      hrho_le h₁.2]
  have hden₂ : δ ≤ 1 + lam₂ * u₂ := by
    linarith [sub_mg1TrafficIntensity_le_one_add_mul_deriv1 hsupp h₂.1 hS (hsMin.le.trans ha₂_ge),
      hrho_le h₂.2]
  have hd1_pos : 0 < 1 + lam₁ * u₁ := hδ_pos.trans_le hden₁
  have hd2_pos : 0 < 1 + lam₂ * u₂ := hδ_pos.trans_le hden₂
  rw [mg1BusyLaplaceDeriv1_apply, mg1BusyLaplaceDeriv1_apply]
  change |u₁ / (1 + lam₁ * u₁) - u₂ / (1 + lam₂ * u₂)| ≤ _
  rw [div_sub_div _ _ hd1_pos.ne' hd2_pos.ne',
    show u₁ * (1 + lam₂ * u₂) - (1 + lam₁ * u₁) * u₂ = (u₁ - u₂) - u₁ * u₂ * (lam₁ - lam₂) by ring,
    abs_div, abs_of_pos (mul_pos hd1_pos hd2_pos)]
  have hnum : |(u₁ - u₂) - u₁ * u₂ * (lam₁ - lam₂)| ≤
      ((4 / sMin ^ 2) / δ + m₁ ^ 2) * |lam₁ - lam₂| := by
    have hmul_u : |u₁ * u₂ * (lam₁ - lam₂)| ≤ m₁ ^ 2 * |lam₁ - lam₂| := by
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hu₁_le hu₂_le (abs_nonneg _) hm_nn) (abs_nonneg _)
    linarith [abs_sub (u₁ - u₂) (u₁ * u₂ * (lam₁ - lam₂))]
  calc |(u₁ - u₂) - u₁ * u₂ * (lam₁ - lam₂)| / ((1 + lam₁ * u₁) * (1 + lam₂ * u₂))
      ≤ (((4 / sMin ^ 2) / δ + m₁ ^ 2) * |lam₁ - lam₂|) / ((1 + lam₁ * u₁) * (1 + lam₂ * u₂)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hd1_pos hd2_pos).le
    _ ≤ (((4 / sMin ^ 2) / δ + m₁ ^ 2) * |lam₁ - lam₂|) / δ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hδ_pos 2)
          (by rw [sq]; exact mul_le_mul hden₁ hden₂ hδ_pos.le hd1_pos.le)
    _ = (((4 / sMin ^ 2) / δ + m₁ ^ 2) / δ ^ 2) * |lam₁ - lam₂| := by ring

/-- Uniform `LipschitzOnWith` regularity of `lam ↦ mg1BusyLaplaceDeriv1 lam μS s` on
`[0, lamMax]` when `mg1TrafficIntensity lamMax μS < 1` and `0 < sMin ≤ s`. -/
theorem lipschitzOnWith_mg1BusyLaplaceDeriv1_left {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lamMax sMin s : ℝ}
    (hrhoMax : mg1TrafficIntensity lamMax μS < 1) (hsMin : 0 < sMin) (hs : sMin ≤ s) :
    LipschitzOnWith
      (Real.toNNReal ((((4 / sMin ^ 2) / (1 - mg1TrafficIntensity lamMax μS) +
        (∫ u, u ∂μS) ^ 2) / (1 - mg1TrafficIntensity lamMax μS) ^ 2)))
      (fun lam ↦ mg1BusyLaplaceDeriv1 lam μS s) (Set.Icc 0 lamMax) := by
  have hδ_pos : 0 < 1 - mg1TrafficIntensity lamMax μS := sub_pos.mpr hrhoMax
  have hK_nn : 0 ≤ (((4 / sMin ^ 2) / (1 - mg1TrafficIntensity lamMax μS) +
      (∫ u, u ∂μS) ^ 2) / (1 - mg1TrafficIntensity lamMax μS) ^ 2) := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun lam₁ h₁ lam₂ h₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK_nn]
  exact abs_mg1BusyLaplaceDeriv1_sub_le_left hsupp hS hrhoMax hsMin hs h₁ h₂

/-- Continuity of `lam ↦ mg1BusyLaplaceDeriv1 lam μS s` on `[0, lamMax]` when
`mg1TrafficIntensity lamMax μS < 1` and `0 < s`. -/
theorem continuousOn_mg1BusyLaplaceDeriv1_left {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lamMax s : ℝ}
    (hrhoMax : mg1TrafficIntensity lamMax μS < 1) (hs : 0 < s) :
    ContinuousOn (fun lam ↦ mg1BusyLaplaceDeriv1 lam μS s) (Set.Icc 0 lamMax) :=
  (lipschitzOnWith_mg1BusyLaplaceDeriv1_left hsupp hS hrhoMax hs le_rfl).continuousOn

/-- Joint continuity of `(lam, s) ↦ mg1BusyLaplaceDeriv1 lam μS s` on
`[0, lamMax] × [sMin, sMax]` when `mg1TrafficIntensity lamMax μS < 1` and `0 < sMin`. -/
theorem continuousOn_mg1BusyLaplaceDeriv1_prod {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) {lamMax sMin sMax : ℝ}
    (hrhoMax : mg1TrafficIntensity lamMax μS < 1) (hsMin : 0 < sMin) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mg1BusyLaplaceDeriv1 p.1 μS p.2)
      (Set.Icc 0 lamMax ×ˢ Set.Icc sMin sMax) := by
  have hm_nn : 0 ≤ ∫ u, u ∂μS := integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hsupp)
  have hrho_le {l : ℝ} (hl : l ≤ lamMax) :
      mg1TrafficIntensity l μS ≤ mg1TrafficIntensity lamMax μS := by
    rw [mg1TrafficIntensity_def, mg1TrafficIntensity_def]
    exact mul_le_mul_of_nonneg_right hl hm_nn
  let δ : ℝ := 1 - mg1TrafficIntensity lamMax μS
  have hδ_pos : 0 < δ := sub_pos.mpr hrhoMax
  have hg_lip : LipschitzOnWith (Real.toNNReal (2 * ((∫ u, u ∂μS) / δ)))
      (fun p : ℝ × ℝ ↦ mg1BusyLaplace p.1 μS p.2) (Set.Icc 0 lamMax ×ˢ Set.Icc sMin sMax) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have hb := abs_mg1BusyLaplace_sub_le hsupp hS hp.1.1 hq.1.1 (hsMin.le.trans hp.2.1)
      (hsMin.le.trans hq.2.1) ((hrho_le hp.1.2).trans_lt hrhoMax)
      ((hrho_le hq.1.2).trans_lt hrhoMax)
    have hq_le : (∫ u, u ∂μS) / (1 - mg1TrafficIntensity p.1 μS) ≤ (∫ u, u ∂μS) / δ :=
      div_le_div_of_nonneg_left hm_nn hδ_pos (by dsimp [δ]; linarith [hrho_le hp.1.2])
    have hd_sum : |p.2 - q.2| + |p.1 - q.1| ≤ 2 * dist p q := by
      have h1 : |p.1 - q.1| ≤ dist p q := Real.dist_eq p.1 q.1 ▸ le_max_left _ _
      have h2 : |p.2 - q.2| ≤ dist p q := Real.dist_eq p.2 q.2 ▸ le_max_right _ _
      linarith
    calc |mg1BusyLaplace p.1 μS p.2 - mg1BusyLaplace q.1 μS q.2|
        ≤ ((∫ u, u ∂μS) / δ) * (|p.2 - q.2| + |p.1 - q.1|) :=
          hb.trans (mul_le_mul_of_nonneg_right hq_le (by positivity))
      _ ≤ 2 * ((∫ u, u ∂μS) / δ) * dist p q := by
          nlinarith [div_nonneg hm_nn hδ_pos.le]
  let a : ℝ × ℝ → ℝ := fun p ↦ p.2 + p.1 * (1 - mg1BusyLaplace p.1 μS p.2)
  have ha_cont : ContinuousOn a (Set.Icc 0 lamMax ×ˢ Set.Icc sMin sMax) :=
    continuousOn_snd.add (continuousOn_fst.mul (continuousOn_const.sub hg_lip.continuousOn))
  have ha_pos {p : ℝ × ℝ} (hp : p ∈ Set.Icc 0 lamMax ×ˢ Set.Icc sMin sMax) : 0 < a p :=
    add_pos_of_pos_of_nonneg (hsMin.trans_le hp.2.1)
      (mul_nonneg hp.1.1 (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc p.1 μS p.2).2))
  have hd1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ serviceLaplaceDeriv1 μS (a p))
      (Set.Icc 0 lamMax ×ˢ Set.Icc sMin sMax) := fun p hp ↦
    (hasDerivAt_serviceLaplaceDeriv1 hsupp (ha_pos hp)).continuousAt.comp_continuousWithinAt
      (ha_cont p hp)
  refine hd1_cont.div (continuousOn_const.add (continuousOn_fst.mul hd1_cont)) fun p hp ↦
    (one_add_mul_serviceLaplaceDeriv1_pos hsupp hp.1.1 hS
      ((hrho_le hp.1.2).trans_lt hrhoMax) (ha_pos hp).le).ne'

/-- For zero service time `μS = Measure.dirac 0` and any `0 ≤ lam`, `0 ≤ s`, the Takács
fixed-point transform equals `1`. -/
@[simp, grind =]
theorem mg1BusyLaplace_dirac_zero {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    mg1BusyLaplace lam (Measure.dirac 0) s = 1 := by
  have hsupp : Measure.dirac (0 : ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  have hS : Integrable id (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  have hrho : mg1TrafficIntensity lam (Measure.dirac 0) < 1 := by
    rw [mg1TrafficIntensity_dirac, mul_zero]; exact zero_lt_one
  exact (eq_mg1BusyLaplace_of_fixedPoint hsupp hlam hs (Or.inl ⟨hS, hrho⟩) ⟨zero_le_one, le_rfl⟩
    (by simp [serviceLaplace_apply])).symm

/-- Concrete fixed-point and derivative witness for $M/M/1$ at `lam = 1`, `μS = expMeasure 2`:
`mg1BusyLaplace 1 (expMeasure 2) (2 / 3) = 2 / 3` and
`mg1BusyLaplaceDeriv1 1 (expMeasure 2) (2 / 3) = -2 / 7`. -/
theorem mg1BusyLaplace_expMeasure_witness :
    mg1BusyLaplace 1 (expMeasure 2) (2 / 3) = 2 / 3 ∧
      mg1BusyLaplaceDeriv1 1 (expMeasure 2) (2 / 3) = -2 / 7 := by
  have _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hsupp : expMeasure (2 : ℝ) (Set.Iio 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_pos_expMeasure (2 : ℝ)] with u hu
    simp [hu.le]
  have hfp : mg1BusyLaplace 1 (expMeasure 2) (2 / 3) = 2 / 3 := by
    refine (eq_mg1BusyLaplace_of_fixedPoint hsupp zero_le_one (by positivity)
      (Or.inr (by positivity)) ⟨by norm_num, by norm_num⟩ ?_).symm
    rw [serviceLaplace_expMeasure (by positivity) (by norm_num)]; norm_num
  refine ⟨hfp, ?_⟩
  have hd_exp : HasDerivAt (serviceLaplace (expMeasure 2)) (-2 / 9) 1 := by
    have hev : (fun θ : ℝ ↦ 2 / (2 + θ)) =ᶠ[𝓝 (1 : ℝ)] serviceLaplace (expMeasure 2) := by
      filter_upwards [Ioi_mem_nhds one_pos] with θ hθ
      exact (serviceLaplace_expMeasure (by positivity) hθ.le).symm
    have hd_rat : HasDerivAt (fun θ : ℝ ↦ 2 / (2 + θ)) (-2 / 9) 1 := by
      have h1 := ((hasDerivAt_id (1 : ℝ)).const_add (2 : ℝ)).inv (by norm_num)
      exact (h1.const_mul (2 : ℝ)).congr_deriv (by norm_num)
    exact hd_rat.congr_of_eventuallyEq hev.symm
  have hd1_val : serviceLaplaceDeriv1 (expMeasure 2) 1 = -2 / 9 :=
    (hasDerivAt_serviceLaplace hsupp one_pos).unique hd_exp
  rw [mg1BusyLaplaceDeriv1_apply]; dsimp only
  rw [hfp, show (2 / 3 : ℝ) + 1 * (1 - 2 / 3) = 1 by ring, hd1_val]
  norm_num

end TakacsFixedPoint

end ProbabilityTheory

end
