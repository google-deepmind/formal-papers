module

public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.HeterogeneousSemiCoupling
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Wasserstein–Fisher–Rao Semi-Couplings, Functional, and Distance

Defines the Wasserstein–Fisher–Rao (WFR / Hellinger–Kantorovich) semi-couplings, cosine kernel,
dominating-measure-invariant energy functional, cone-distance bridge, spherical $L^2$ identity at
$\delta = 1/2$, and the WFR distance `MeasureTheory.wfrDist` on general pseudometric spaces.

## Main declarations

- `MeasureTheory.IsSemiCoupling`: semi-coupling predicate
  `γ₀.map Prod.fst = μ ∧ γ₁.map Prod.snd = ν` (specializing `MeasureTheory.IsHeteroSemiCoupling`
  to `X = Y = N`), with `isSemiCoupling_iff`, `isSemiCoupling_self`, `isSemiCoupling_diag`,
  `IsSemiCoupling.swap`, `IsSemiCoupling.isFiniteMeasure_fst`,
  `IsSemiCoupling.isFiniteMeasure_snd`, `isSemiCoupling_zero`, and `IsSemiCoupling.add`.
- `MeasureTheory.wfrKernel`: cosine transport kernel
  `Real.cos (min (dist u v / (2 * δ)) Real.pi)`, with symmetry, diagonal value `1`, `[-1, 1]`
  bounds, continuity, measurability, and cone-angle identification at `δ = 1 / 2`.
- `MeasureTheory.wfrIntegrand`, `MeasureTheory.wfrConePoint`, `MeasureTheory.wfrConeDist_triangle`:
  pointwise nonnegative law-of-cosines integrand, cone-point lift to `Metric.MetricCone`, and the
  rescaled cone-distance triangle inequality proved via `Metric.coneDist_triangle`.
- `MeasureTheory.wfrFunctionalWith`, `MeasureTheory.wfrFunctional`: dominating-measure WFR
  functional, dominating-measure invariance `wfrFunctionalWith_eq_wfrFunctional`, integral
  representation, nonnegativity, symmetry, swap invariance, diagonal vanishing, and the
  `Metric.coneDist` lintegral bridge `wfrFunctional_eq_lintegral_coneDist_sq`.
- `MeasureTheory.wfrFunctional_half_eq_integral_norm_sq`,
  `MeasureTheory.wfrFunctional_half_sphere_three`, `MeasureTheory.cos_min_sphericalDist_pi`:
  ambient squared-norm identity at `δ = 1 / 2` for unit-vector realizations and geodesic spheres.
- `MeasureTheory.wfrDist`: Wasserstein–Fisher–Rao distance, with `wfrDist_def`, `wfrDist_nonneg`,
  `wfrDist_sq_eq_sInf`, `wfrDist_le_sqrt_wfrFunctional`, `wfrDist_comm`, `wfrDist_self`,
  `wfrDist_zero_left`, `wfrDist_zero_right`, and `wfrDist_le_two_mul_abs_delta_mul_sqrt_add`.
- `MeasureTheory.isSemiCoupling_finset_sum`, `MeasureTheory.wfrFunctional_finset_sum`: row/column
  characterization and explicit finite-matrix formula for discrete semi-couplings.

## References

* Emmanuel Hartman, Martin Bauer, Eric Klassen, *Square Root Normal Fields for Lipschitz
  surfaces and the Wasserstein Fisher Rao metric*, arXiv:2301.00284 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Semi-couplings -/

section SemiCoupling

variable {N : Type*} [MeasurableSpace N]

/-- `IsSemiCoupling γ₀ γ₁ μ ν` states that `(γ₀, γ₁)` is a semi-coupling between `μ` and `ν`:
`γ₀` has first marginal `μ` and `γ₁` has second marginal `ν`. Specializes
`MeasureTheory.IsHeteroSemiCoupling` to a common ambient space `N`. -/
@[expose]
def IsSemiCoupling (γ₀ γ₁ : Measure (N × N)) (μ ν : Measure N) : Prop :=
  IsHeteroSemiCoupling γ₀ γ₁ μ ν

/-- Definitional unfolding of `MeasureTheory.IsSemiCoupling`. -/
theorem isSemiCoupling_def (γ₀ γ₁ : Measure (N × N)) (μ ν : Measure N) :
    IsSemiCoupling γ₀ γ₁ μ ν ↔ γ₀.map Prod.fst = μ ∧ γ₁.map Prod.snd = ν :=
  isHeteroSemiCoupling_def γ₀ γ₁ μ ν

/-- Characterization of `MeasureTheory.IsSemiCoupling` by its first and second marginals. -/
@[simp, grind =]
theorem isSemiCoupling_iff {γ₀ γ₁ : Measure (N × N)} {μ ν : Measure N} :
    IsSemiCoupling γ₀ γ₁ μ ν ↔ γ₀.map Prod.fst = μ ∧ γ₁.map Prod.snd = ν :=
  isHeteroSemiCoupling_iff

/-- First-marginal projection of a semi-coupling. -/
protected theorem IsSemiCoupling.fst_eq {γ₀ γ₁ : Measure (N × N)} {μ ν : Measure N}
    (h : IsSemiCoupling γ₀ γ₁ μ ν) : γ₀.map Prod.fst = μ :=
  IsHeteroSemiCoupling.fst_eq h

/-- Second-marginal projection of a semi-coupling. -/
protected theorem IsSemiCoupling.snd_eq {γ₀ γ₁ : Measure (N × N)} {μ ν : Measure N}
    (h : IsSemiCoupling γ₀ γ₁ μ ν) : γ₁.map Prod.snd = ν :=
  IsHeteroSemiCoupling.snd_eq h

/-- The diagonal pushforwards of `μ` and `ν` always form a semi-coupling between `μ` and `ν`. -/
theorem isSemiCoupling_diag (μ ν : Measure N) :
    IsSemiCoupling (μ.map fun x ↦ (x, x)) (ν.map fun x ↦ (x, x)) μ ν := by
  have hdiag : Measurable fun x : N ↦ (x, x) := measurable_id.prodMk measurable_id
  refine ⟨?_, ?_⟩
  · rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id

/-- The diagonal pushforward of `μ` paired with itself is a semi-coupling of `μ` with `μ`. -/
theorem isSemiCoupling_self (μ : Measure N) :
    IsSemiCoupling (μ.map fun x ↦ (x, x)) (μ.map fun x ↦ (x, x)) μ μ :=
  isSemiCoupling_diag μ μ

/-- Swapping both coordinates and both components maps a semi-coupling of `(μ, ν)` to a
semi-coupling of `(ν, μ)`. -/
protected theorem IsSemiCoupling.swap {γ₀ γ₁ : Measure (N × N)} {μ ν : Measure N}
    (h : IsSemiCoupling γ₀ γ₁ μ ν) :
    IsSemiCoupling (γ₁.map Prod.swap) (γ₀.map Prod.swap) ν μ :=
  IsHeteroSemiCoupling.swap h

/-- If `(γ₀, γ₁)` is a semi-coupling of `(μ, ν)` with `μ` finite, then `γ₀` is finite. -/
protected theorem IsSemiCoupling.isFiniteMeasure_fst {γ₀ γ₁ : Measure (N × N)} {μ ν : Measure N}
    (h : IsSemiCoupling γ₀ γ₁ μ ν) [IsFiniteMeasure μ] : IsFiniteMeasure γ₀ :=
  IsHeteroSemiCoupling.isFiniteMeasure_fst h

/-- If `(γ₀, γ₁)` is a semi-coupling of `(μ, ν)` with `ν` finite, then `γ₁` is finite. -/
protected theorem IsSemiCoupling.isFiniteMeasure_snd {γ₀ γ₁ : Measure (N × N)} {μ ν : Measure N}
    (h : IsSemiCoupling γ₀ γ₁ μ ν) [IsFiniteMeasure ν] : IsFiniteMeasure γ₁ :=
  IsHeteroSemiCoupling.isFiniteMeasure_snd h

/-- The zero pair `(0, 0)` is a semi-coupling of `(0, 0)`. -/
theorem isSemiCoupling_zero : IsSemiCoupling (0 : Measure (N × N)) 0 0 0 :=
  isHeteroSemiCoupling_zero

/-- Componentwise sums of semi-couplings are semi-couplings of the summed marginals. -/
protected theorem IsSemiCoupling.add {γ₀ γ₁ σ₀ σ₁ : Measure (N × N)} {μ ν μ' ν' : Measure N}
    (h : IsSemiCoupling γ₀ γ₁ μ ν) (h' : IsSemiCoupling σ₀ σ₁ μ' ν') :
    IsSemiCoupling (γ₀ + σ₀) (γ₁ + σ₁) (μ + μ') (ν + ν') :=
  IsHeteroSemiCoupling.add h h'

-- Positive non-vacuity witness on `ℝ`: unequal-mass Dirac measures admit a nonzero
-- semi-coupling supported on `(0, 1)`.
example :
    ∃ γ₀ γ₁ : Measure (ℝ × ℝ), γ₀ ≠ 0 ∧ γ₁ ≠ 0 ∧
      IsSemiCoupling γ₀ γ₁ (Measure.dirac (0 : ℝ)) ((2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
  refine ⟨Measure.dirac ((0 : ℝ), (1 : ℝ)), (2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)),
    Measure.measure_univ_ne_zero.1 (by simp), Measure.measure_univ_ne_zero.1 (by simp), ?_⟩
  refine ⟨?_, ?_⟩
  · exact Measure.map_dirac' measurable_fst _
  · rw [Measure.map_smul, Measure.map_dirac' measurable_snd ((0 : ℝ), (1 : ℝ))]
    exact measurable_snd.aemeasurable

-- Negative non-tautology witness on `ℝ`: scaling a Dirac measure breaks the semi-coupling
-- marginal identity.
example :
    ∃ γ₀ γ₁ : Measure (ℝ × ℝ),
      ¬ IsSemiCoupling γ₀ γ₁ (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  refine ⟨(2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)),
    Measure.dirac ((0 : ℝ), (0 : ℝ)), fun h ↦ ?_⟩
  have hu := congrArg (fun m : Measure ℝ ↦ m univ) h.1
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hu
  simp at hu

end SemiCoupling

/-! ### 2. WFR cosine kernel -/

section Kernel

variable {N : Type*} [PseudoMetricSpace N]

/-- The Wasserstein–Fisher–Rao cosine transport kernel
$\cos(\min(d(u, v) / (2\delta), \pi))$. -/
@[expose]
def wfrKernel (δ : ℝ) (u v : N) : ℝ :=
  Real.cos (min (dist u v / (2 * δ)) Real.pi)

/-- Definitional unfolding of `MeasureTheory.wfrKernel`. -/
theorem wfrKernel_def (δ : ℝ) (u v : N) :
    wfrKernel δ u v = Real.cos (min (dist u v / (2 * δ)) Real.pi) :=
  rfl

/-- Symmetry of `MeasureTheory.wfrKernel`. -/
theorem wfrKernel_comm (δ : ℝ) (u v : N) : wfrKernel δ u v = wfrKernel δ v u := by
  simp only [wfrKernel_def, dist_comm]

/-- On the diagonal, `MeasureTheory.wfrKernel` equals `1`. -/
@[simp, grind =]
theorem wfrKernel_self (δ : ℝ) (u : N) : wfrKernel δ u u = 1 := by
  simp [wfrKernel_def, Real.pi_nonneg]

/-- `MeasureTheory.wfrKernel` is bounded in absolute value by `1`. -/
theorem abs_wfrKernel_le_one (δ : ℝ) (u v : N) : |wfrKernel δ u v| ≤ 1 :=
  Real.abs_cos_le_one _

/-- Upper bound `wfrKernel δ u v ≤ 1`. -/
theorem wfrKernel_le_one (δ : ℝ) (u v : N) : wfrKernel δ u v ≤ 1 :=
  Real.cos_le_one _

/-- Lower bound `-1 ≤ wfrKernel δ u v`. -/
theorem neg_one_le_wfrKernel (δ : ℝ) (u v : N) : -1 ≤ wfrKernel δ u v :=
  Real.neg_one_le_cos _

/-- `MeasureTheory.wfrKernel` is jointly continuous on `N × N`. -/
theorem continuous_wfrKernel (δ : ℝ) :
    Continuous fun z : N × N ↦ wfrKernel δ z.1 z.2 := by
  unfold wfrKernel
  exact Real.continuous_cos.comp ((continuous_dist.div_const (2 * δ)).min continuous_const)

/-- `MeasureTheory.wfrKernel` is jointly measurable whenever open sets of `N × N` are measurable
(in particular for second-countable Borel spaces). -/
theorem measurable_wfrKernel [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) :
    Measurable fun z : N × N ↦ wfrKernel δ z.1 z.2 :=
  (continuous_wfrKernel δ).measurable

/-- At `δ = 1 / 2`, `MeasureTheory.wfrKernel` is the cosine of `Metric.coneAngle`. -/
theorem wfrKernel_half_eq_cos_coneAngle (u v : N) :
    wfrKernel (1 / 2) u v = Real.cos (Metric.coneAngle u v) := by
  rw [wfrKernel_def, Metric.coneAngle_def]
  norm_num

end Kernel

/-! ### 3. Pointwise integrand, cone-point lift, and rescaled cone triangle inequality -/

section ConeBridge

variable {N : Type*}

/-- Lift a base point `u : N` and radius `r : ℝ` into `Metric.MetricCone N`, mapping positive
radii to `MetricCone.ray` and nonpositive radii to `MetricCone.vertex`. -/
@[expose]
def wfrConePoint (u : N) (r : ℝ) : Metric.MetricCone N :=
  if h : 0 < r then .ray u r h else .vertex

/-- Definitional unfolding of `MeasureTheory.wfrConePoint`. -/
theorem wfrConePoint_def (u : N) (r : ℝ) :
    wfrConePoint u r = if h : 0 < r then .ray u r h else .vertex :=
  rfl

/-- At radius `0`, `wfrConePoint` is the cone vertex. -/
@[simp, grind =]
theorem wfrConePoint_zero (u : N) : wfrConePoint u 0 = .vertex := by
  simp [wfrConePoint_def]

/-- Squared cone distance between lifted cone points matches the law-of-cosines quadratic form
at `δ = 1 / 2`. -/
theorem coneDist_wfrConePoint_sq [PseudoMetricSpace N] {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (u v : N) :
    (Metric.coneDist (wfrConePoint u r₀) (wfrConePoint v r₁)) ^ 2 =
      r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * wfrKernel (1 / 2) u v := by
  rcases hr₀.eq_or_lt with rfl | h₀
  · rcases hr₁.eq_or_lt with rfl | h₁
    · simp [wfrConePoint_def]
    · simp [wfrConePoint_def, h₁]
  · rcases hr₁.eq_or_lt with rfl | h₁
    · simp [wfrConePoint_def, h₀]
    · simp only [wfrConePoint_def, h₀, h₁, ↓reduceDIte, Metric.coneDist_ray_ray,
        ← wfrKernel_half_eq_cos_coneAngle]
      have hrad : 0 ≤ r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * wfrKernel (1 / 2) u v := by
        have hle : wfrKernel (1 / 2) u v ≤ 1 := wfrKernel_le_one (1 / 2) u v
        have hmul : 0 ≤ 2 * r₀ * r₁ := by positivity
        nlinarith [sq_nonneg (r₀ - r₁)]
      exact Real.sq_sqrt hrad

private structure WfrRescaled (N : Type*) where
  val : N

@[instance_reducible]
private def wfrRescaledPseudoMetric [PseudoMetricSpace N] {δ : ℝ} (hδ : 0 < δ) :
    PseudoMetricSpace (WfrRescaled N) where
  dist x y := dist x.val y.val / (2 * δ)
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x.val y.val z.val) (by positivity)

/-- Pointwise triangle inequality for the WFR cone distance
$\sqrt{r_0^2 + r_2^2 - 2 r_0 r_2 \cos(\min(d(u, w)/(2\delta), \pi))}$ for every `0 < δ`,
derived from `Metric.coneDist_triangle` on the `(2 * δ)`-rescaled pseudometric space. -/
theorem wfrConeDist_triangle [PseudoMetricSpace N] {δ : ℝ} (hδ : 0 < δ)
    {r₀ r₁ r₂ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (u v w : N) :
    Real.sqrt (r₀ ^ 2 + r₂ ^ 2 - 2 * r₀ * r₂ * wfrKernel δ u w) ≤
      Real.sqrt (r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * wfrKernel δ u v) +
        Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * wfrKernel δ v w) := by
  let _ : PseudoMetricSpace (WfrRescaled N) := wfrRescaledPseudoMetric hδ
  have hsq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : N) :
      Metric.coneDist (wfrConePoint (⟨x⟩ : WfrRescaled N) a)
        (wfrConePoint (⟨y⟩ : WfrRescaled N) b) =
        Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * wfrKernel δ x y) := by
    have hker : wfrKernel (1 / 2) (⟨x⟩ : WfrRescaled N) ⟨y⟩ = wfrKernel δ x y := by
      simp only [wfrKernel_def]
      congr 2
      change dist x y / (2 * δ) / (2 * (1 / 2)) = dist x y / (2 * δ)
      ring
    have hnonneg : 0 ≤ Metric.coneDist (wfrConePoint (⟨x⟩ : WfrRescaled N) a)
        (wfrConePoint (⟨y⟩ : WfrRescaled N) b) := Metric.coneDist_nonneg _ _
    have hrad : 0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * wfrKernel δ x y := by
      have hle : wfrKernel δ x y ≤ 1 := wfrKernel_le_one δ x y
      have hmul : 0 ≤ 2 * a * b := by positivity
      nlinarith [sq_nonneg (a - b)]
    rw [← Real.sqrt_sq hnonneg, coneDist_wfrConePoint_sq ha hb, hker]
  rw [← hsq r₀ r₂ hr₀ hr₂ u w, ← hsq r₀ r₁ hr₀ hr₁ u v, ← hsq r₁ r₂ hr₁ hr₂ v w]
  exact Metric.coneDist_triangle _ _ _

end ConeBridge

/-! ### 4. WFR functional and dominating-measure invariance -/

section Functional

variable {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N]

/-- Pointwise nonnegative WFR integrand with respect to a dominating measure `γ`. -/
@[expose]
def wfrIntegrand (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N)) (z : N × N) : ℝ :=
  (γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal -
    2 * Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
      wfrKernel δ z.1 z.2

/-- Definitional unfolding of `MeasureTheory.wfrIntegrand`. -/
theorem wfrIntegrand_def (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N)) (z : N × N) :
    wfrIntegrand δ γ₀ γ₁ γ z =
      (γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal -
        2 * Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
          wfrKernel δ z.1 z.2 :=
  rfl

/-- `MeasureTheory.wfrIntegrand` is everywhere nonnegative. -/
theorem wfrIntegrand_nonneg (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N)) (z : N × N) :
    0 ≤ wfrIntegrand δ γ₀ γ₁ γ z := by
  rw [wfrIntegrand_def]
  set a := (γ₀.rnDeriv γ z).toReal
  set b := (γ₁.rnDeriv γ z).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hle : wfrKernel δ z.1 z.2 ≤ 1 := wfrKernel_le_one δ z.1 z.2
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt a * Real.sqrt b := by
    have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    linarith [show (Real.sqrt a - Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 - 2 * Real.sqrt a * Real.sqrt b by ring]
  have hmul : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- Symmetry of `MeasureTheory.wfrIntegrand` in `γ₀` and `γ₁`. -/
theorem wfrIntegrand_comm (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N)) (z : N × N) :
    wfrIntegrand δ γ₀ γ₁ γ z = wfrIntegrand δ γ₁ γ₀ γ z := by
  simp only [wfrIntegrand_def]
  ring

/-- The WFR energy functional computed using an explicit reference measure `γ`. -/
@[expose]
def wfrFunctionalWith (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N)) : ℝ :=
  4 * δ ^ 2 * (γ₀.real univ + γ₁.real univ -
    2 * ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
      wfrKernel δ z.1 z.2 ∂γ)

/-- Definitional unfolding of `MeasureTheory.wfrFunctionalWith`. -/
theorem wfrFunctionalWith_def (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N)) :
    wfrFunctionalWith δ γ₀ γ₁ γ =
      4 * δ ^ 2 * (γ₀.real univ + γ₁.real univ -
        2 * ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
          wfrKernel δ z.1 z.2 ∂γ) :=
  rfl

/-- Canonical WFR energy functional using the canonical dominating measure `γ₀ + γ₁`. -/
@[expose]
def wfrFunctional (δ : ℝ) (γ₀ γ₁ : Measure (N × N)) : ℝ :=
  wfrFunctionalWith δ γ₀ γ₁ (γ₀ + γ₁)

/-- Definitional unfolding of `MeasureTheory.wfrFunctional`. -/
theorem wfrFunctional_def (δ : ℝ) (γ₀ γ₁ : Measure (N × N)) :
    wfrFunctional δ γ₀ γ₁ = wfrFunctionalWith δ γ₀ γ₁ (γ₀ + γ₁) :=
  rfl

omit [PseudoMetricSpace N] in
private lemma ae_rnDeriv_lt_top_of_ne_zero {μ σ γ : Measure (N × N)}
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] [IsFiniteMeasure γ] (hσγ : σ ≪ γ) :
    ∀ᵐ z ∂γ, σ.rnDeriv γ z ≠ 0 → μ.rnDeriv σ z < ∞ := by
  have hzero : σ {z | ¬ μ.rnDeriv σ z < ∞} = 0 := by
    simpa [ae_iff] using Measure.rnDeriv_lt_top μ σ
  have hms : MeasurableSet {z | ¬ μ.rnDeriv σ z < ∞} :=
    (Measure.measurable_rnDeriv μ σ measurableSet_Iio).compl
  have hwd : ∫⁻ z in {z | ¬ μ.rnDeriv σ z < ∞}, σ.rnDeriv γ z ∂γ = 0 := by
    rw [← withDensity_apply _ hms, Measure.withDensity_rnDeriv_eq σ γ hσγ, hzero]
  rw [setLIntegral_eq_zero_iff' hms (Measure.measurable_rnDeriv σ γ).aemeasurable] at hwd
  filter_upwards [hwd] with z hz hne
  by_contra hnot
  exact hne (hz hnot)

/-- **Dominating-measure invariance**: for any finite dominating measure `γ` with `γ₀ ≪ γ` and
`γ₁ ≪ γ`, `wfrFunctionalWith δ γ₀ γ₁ γ` coincides with `wfrFunctional δ γ₀ γ₁`. -/
theorem wfrFunctionalWith_eq_wfrFunctional (δ : ℝ) {γ₀ γ₁ γ : Measure (N × N)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ]
    (h₀ : γ₀ ≪ γ) (h₁ : γ₁ ≪ γ) :
    wfrFunctionalWith δ γ₀ γ₁ γ = wfrFunctional δ γ₀ γ₁ := by
  rw [wfrFunctional_def, wfrFunctionalWith_def, wfrFunctionalWith_def]
  congr 2
  congr 1
  set σ : Measure (N × N) := γ₀ + γ₁
  have hσγ : σ ≪ γ := h₀.add_left h₁
  have hγ₀σ : γ₀ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hγ₁σ : γ₁ ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hchain₀ : γ₀.rnDeriv γ =ᵐ[γ] fun z ↦ γ₀.rnDeriv σ z * σ.rnDeriv γ z :=
    (Measure.rnDeriv_mul_rnDeriv (κ := γ) hγ₀σ).symm
  have hchain₁ : γ₁.rnDeriv γ =ᵐ[γ] fun z ↦ γ₁.rnDeriv σ z * σ.rnDeriv γ z :=
    (Measure.rnDeriv_mul_rnDeriv (κ := γ) hγ₁σ).symm
  have hlt_σ : ∀ᵐ z ∂γ, σ.rnDeriv γ z < ∞ := Measure.rnDeriv_lt_top σ γ
  have hlt₀' := ae_rnDeriv_lt_top_of_ne_zero (μ := γ₀) hσγ
  have hlt₁' := ae_rnDeriv_lt_top_of_ne_zero (μ := γ₁) hσγ
  have hrew : ∫ z, Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal *
      wfrKernel δ z.1 z.2 ∂σ =
      ∫ z, (σ.rnDeriv γ z).toReal * (Real.sqrt (γ₀.rnDeriv σ z).toReal *
        Real.sqrt (γ₁.rnDeriv σ z).toReal * wfrKernel δ z.1 z.2) ∂γ := by
    have h := integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv σ γ) hlt_σ
      (fun z ↦ Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal *
        wfrKernel δ z.1 z.2)
    rwa [Measure.withDensity_rnDeriv_eq σ γ hσγ, show (fun z ↦ (σ.rnDeriv γ z).toReal •
      (Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal *
        wfrKernel δ z.1 z.2)) = fun z ↦ (σ.rnDeriv γ z).toReal *
      (Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal *
        wfrKernel δ z.1 z.2) by rfl] at h
  rw [hrew]
  refine integral_congr_ae ?_
  filter_upwards [hchain₀, hchain₁, hlt_σ, hlt₀', hlt₁'] with z hz₀ hz₁ htop htop₀ htop₁
  by_cases hσ0 : σ.rnDeriv γ z = 0
  · simp [hz₀, hz₁, hσ0]
  · have hne_σ : σ.rnDeriv γ z ≠ ∞ := htop.ne
    have hne₀ : γ₀.rnDeriv σ z ≠ ∞ := (htop₀ hσ0).ne
    have hne₁ : γ₁.rnDeriv σ z ≠ ∞ := (htop₁ hσ0).ne
    rw [hz₀, hz₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
    have hsq : Real.sqrt (σ.rnDeriv γ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal =
        (σ.rnDeriv γ z).toReal := Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal *
          (Real.sqrt (γ₁.rnDeriv σ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal) *
          wfrKernel δ z.1 z.2
        = (Real.sqrt (σ.rnDeriv γ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal) *
            (Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal *
              wfrKernel δ z.1 z.2) := by ring
      _ = (σ.rnDeriv γ z).toReal * (Real.sqrt (γ₀.rnDeriv σ z).toReal *
            Real.sqrt (γ₁.rnDeriv σ z).toReal * wfrKernel δ z.1 z.2) := by rw [hsq]

/-- Integrability of the cross-term integrand under `[OpensMeasurableSpace (N × N)]`. -/
theorem integrable_wfrCross [OpensMeasurableSpace (N × N)] (δ : ℝ)
    (γ₀ γ₁ γ : Measure (N × N)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    Integrable (fun z ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
      wfrKernel δ z.1 z.2) γ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal *
      Real.sqrt (γ₁.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2) γ :=
    (((Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.sqrt.mul
      (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal.sqrt).mul
      (measurable_wfrKernel δ)).aestronglyMeasurable
  have hdom : Integrable (fun z ↦ ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) / 2) γ :=
    (Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  set a := (γ₀.rnDeriv γ z).toReal
  set b := (γ₁.rnDeriv γ z).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : Real.sqrt a * Real.sqrt b * |wfrKernel δ z.1 z.2| ≤ Real.sqrt a * Real.sqrt b :=
    mul_le_of_le_one_right (by positivity) (abs_wfrKernel_le_one δ z.1 z.2)
  have h2 : Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hsq' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  exact h1.trans h2

/-- Integrability of `MeasureTheory.wfrIntegrand` for finite measures. -/
theorem integrable_wfrIntegrand [OpensMeasurableSpace (N × N)] (δ : ℝ)
    (γ₀ γ₁ γ : Measure (N × N)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    Integrable (wfrIntegrand δ γ₀ γ₁ γ) γ := by
  have h : wfrIntegrand δ γ₀ γ₁ γ = fun z ↦ ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) -
      2 * (Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
        wfrKernel δ z.1 z.2) := by
    ext z; simp only [wfrIntegrand_def]; ring
  rw [h]
  exact (Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).sub
    ((integrable_wfrCross δ γ₀ γ₁ γ).const_mul 2)

/-- Integral representation of `wfrFunctionalWith` via `wfrIntegrand` for any finite dominating
measure `γ`. -/
theorem wfrFunctionalWith_eq_integral_wfrIntegrand [OpensMeasurableSpace (N × N)] (δ : ℝ)
    {γ₀ γ₁ γ : Measure (N × N)} [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ]
    (h₀ : γ₀ ≪ γ) (h₁ : γ₁ ≪ γ) :
    wfrFunctionalWith δ γ₀ γ₁ γ = 4 * δ ^ 2 * ∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ := by
  have h0 : ∫ z, (γ₀.rnDeriv γ z).toReal ∂γ = γ₀.real univ := by
    simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₀
  have h1 : ∫ z, (γ₁.rnDeriv γ z).toReal ∂γ = γ₁.real univ := by
    simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₁
  have hsplit : ∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ =
      (∫ z, (γ₀.rnDeriv γ z).toReal ∂γ) + (∫ z, (γ₁.rnDeriv γ z).toReal ∂γ) -
        2 * ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
          wfrKernel δ z.1 z.2 ∂γ := by
    have hfun : ∀ z, wfrIntegrand δ γ₀ γ₁ γ z =
        ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) -
          2 * (Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
            wfrKernel δ z.1 z.2) := fun z ↦ by simp only [wfrIntegrand_def]; ring
    have hint_sum : Integrable (fun z ↦ (γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) γ :=
      Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv
    simp_rw [hfun]
    rw [integral_sub hint_sum ((integrable_wfrCross δ γ₀ γ₁ γ).const_mul 2),
      integral_add Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv,
      integral_const_mul]
  rw [wfrFunctionalWith_def, hsplit, h0, h1]

/-- Integral representation of `wfrFunctional` via `wfrIntegrand`. -/
theorem wfrFunctional_eq_integral_wfrIntegrand [OpensMeasurableSpace (N × N)] (δ : ℝ)
    (γ₀ γ₁ : Measure (N × N)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    wfrFunctional δ γ₀ γ₁ = 4 * δ ^ 2 * ∫ z, wfrIntegrand δ γ₀ γ₁ (γ₀ + γ₁) z ∂(γ₀ + γ₁) :=
  wfrFunctionalWith_eq_integral_wfrIntegrand δ
    (Measure.AbsolutelyContinuous.rfl.trans (Measure.le_add_right le_rfl).absolutelyContinuous)
    (Measure.AbsolutelyContinuous.rfl.trans (Measure.le_add_left le_rfl).absolutelyContinuous)

omit [PseudoMetricSpace N] in
private lemma integral_toReal_rnDeriv_le (μ γ : Measure (N × N))
    [IsFiniteMeasure μ] :
    ∫ z, (μ.rnDeriv γ z).toReal ∂γ ≤ μ.real univ := by
  have h := Measure.withDensity_rnDeriv_le μ γ univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ univ) h
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
    ENNReal.toReal_nonneg) (Measure.measurable_rnDeriv μ γ).ennreal_toReal.aestronglyMeasurable]
  have heq : ∫⁻ z, ENNReal.ofReal (μ.rnDeriv γ z).toReal ∂γ = ∫⁻ z, μ.rnDeriv γ z ∂γ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ γ] with z hz
    exact ENNReal.ofReal_toReal hz.ne
  rw [heq]
  exact htoReal

/-- Nonnegativity of `wfrFunctionalWith` for finite measures (holding without extra measurability
hypotheses on `N × N`). -/
theorem wfrFunctionalWith_nonneg (δ : ℝ) (γ₀ γ₁ γ : Measure (N × N))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    0 ≤ wfrFunctionalWith δ γ₀ γ₁ γ := by
  rw [wfrFunctionalWith_def]
  refine mul_nonneg (by positivity) ?_
  by_cases hint : Integrable (fun z ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal *
      Real.sqrt (γ₁.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2) γ
  · have hdom : Integrable (fun z ↦ ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) / 2) γ :=
      (Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).div_const 2
    have hle_int : ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
        wfrKernel δ z.1 z.2 ∂γ ≤
        ∫ z, ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) / 2 ∂γ := by
      refine integral_mono hint hdom fun z ↦ ?_
      set a := (γ₀.rnDeriv γ z).toReal
      set b := (γ₁.rnDeriv γ z).toReal
      have ha : 0 ≤ a := ENNReal.toReal_nonneg
      have hb : 0 ≤ b := ENNReal.toReal_nonneg
      have hk : wfrKernel δ z.1 z.2 ≤ 1 := wfrKernel_le_one δ z.1 z.2
      have hmul : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
      have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have hsq' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
    have hle₀ := integral_toReal_rnDeriv_le γ₀ γ
    have hle₁ := integral_toReal_rnDeriv_le γ₁ γ
    rw [integral_div, integral_add Measure.integrable_toReal_rnDeriv
      Measure.integrable_toReal_rnDeriv] at hle_int
    linarith
  · rw [integral_undef hint, mul_zero, sub_zero]
    exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- Nonnegativity of `MeasureTheory.wfrFunctional` for finite measures. -/
theorem wfrFunctional_nonneg (δ : ℝ) (γ₀ γ₁ : Measure (N × N))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    0 ≤ wfrFunctional δ γ₀ γ₁ :=
  wfrFunctionalWith_nonneg δ γ₀ γ₁ (γ₀ + γ₁)

/-- Symmetry of `MeasureTheory.wfrFunctional` in `γ₀` and `γ₁`. -/
theorem wfrFunctional_comm (δ : ℝ) (γ₀ γ₁ : Measure (N × N)) :
    wfrFunctional δ γ₀ γ₁ = wfrFunctional δ γ₁ γ₀ := by
  simp only [wfrFunctional_def, wfrFunctionalWith_def]
  rw [add_comm γ₀ γ₁, add_comm (γ₀.real univ) (γ₁.real univ)]
  congr 3
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

omit [PseudoMetricSpace N] in
private lemma rnDeriv_map_swap (μ ν : Measure (N × N)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) :
    (fun z ↦ (μ.map Prod.swap).rnDeriv (ν.map Prod.swap) (Prod.swap z)) =ᵐ[ν] μ.rnDeriv ν := by
  have h1 : μ.map Prod.swap = (ν.map Prod.swap).withDensity (μ.rnDeriv ν ∘ Prod.swap) := by
    ext s hs
    rw [Measure.map_apply measurable_swap hs, withDensity_apply _ hs,
      setLIntegral_map hs ((Measure.measurable_rnDeriv μ ν).comp measurable_swap) measurable_swap]
    have hpre : ∫⁻ z in Prod.swap ⁻¹' s, (μ.rnDeriv ν ∘ Prod.swap) (Prod.swap z) ∂ν =
        ∫⁻ z in Prod.swap ⁻¹' s, μ.rnDeriv ν z ∂ν := by
      simp only [Function.comp_apply, Prod.swap_swap]
    rw [hpre, ← withDensity_apply _ (hs.preimage measurable_swap),
      Measure.withDensity_rnDeriv_eq μ ν h]
  have h2 := Measure.rnDeriv_withDensity (ν.map Prod.swap)
    ((Measure.measurable_rnDeriv μ ν).comp measurable_swap)
  rw [← h1] at h2
  have h3 := ae_of_ae_map measurable_swap.aemeasurable h2
  filter_upwards [h3] with z hz
  simpa only [Function.comp_apply, Prod.swap_swap] using hz

/-- Swapping coordinates and arguments leaves `MeasureTheory.wfrFunctional` invariant. -/
theorem wfrFunctional_map_swap (δ : ℝ) (γ₀ γ₁ : Measure (N × N))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    wfrFunctional δ (γ₁.map Prod.swap) (γ₀.map Prod.swap) = wfrFunctional δ γ₀ γ₁ := by
  rw [wfrFunctional_comm δ (γ₁.map Prod.swap) (γ₀.map Prod.swap),
    wfrFunctional_def, wfrFunctional_def, wfrFunctionalWith_def, wfrFunctionalWith_def]
  have hsum : γ₀.map Prod.swap + γ₁.map Prod.swap = (γ₀ + γ₁).map Prod.swap :=
    (Measure.map_add γ₀ γ₁ measurable_swap).symm
  have hr₀ : (γ₀.map Prod.swap).real univ = γ₀.real univ := by
    simp [Measure.real, Measure.map_apply measurable_swap MeasurableSet.univ]
  have hr₁ : (γ₁.map Prod.swap).real univ = γ₁.real univ := by
    simp [Measure.real, Measure.map_apply measurable_swap MeasurableSet.univ]
  rw [hsum, hr₀, hr₁]
  congr 3
  have hmeas_eq : MeasurableEquiv.prodComm (α := N) (β := N) =
      { toFun := Prod.swap, invFun := Prod.swap, left_inv := Prod.swap_swap,
        right_inv := Prod.swap_swap, measurable_toFun := measurable_swap,
        measurable_invFun := measurable_swap } := rfl
  have hmap_int : ∫ z, Real.sqrt ((γ₀.map Prod.swap).rnDeriv ((γ₀ + γ₁).map Prod.swap) z).toReal *
      Real.sqrt ((γ₁.map Prod.swap).rnDeriv ((γ₀ + γ₁).map Prod.swap) z).toReal *
      wfrKernel δ z.1 z.2 ∂((γ₀ + γ₁).map Prod.swap) =
      ∫ z, Real.sqrt ((γ₀.map Prod.swap).rnDeriv ((γ₀ + γ₁).map Prod.swap) (Prod.swap z)).toReal *
        Real.sqrt ((γ₁.map Prod.swap).rnDeriv ((γ₀ + γ₁).map Prod.swap) (Prod.swap z)).toReal *
        wfrKernel δ (Prod.swap z).1 (Prod.swap z).2 ∂(γ₀ + γ₁) := by
    exact integral_map_equiv (MeasurableEquiv.prodComm (α := N) (β := N)) _
  rw [hmap_int]
  have h₀ : γ₀ ≪ γ₀ + γ₁ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have h₁ : γ₁ ≪ γ₀ + γ₁ := (Measure.le_add_left le_rfl).absolutelyContinuous
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_map_swap γ₀ (γ₀ + γ₁) h₀, rnDeriv_map_swap γ₁ (γ₀ + γ₁) h₁] with z hz₀ hz₁
  rw [hz₀, hz₁]
  simp only [Prod.fst_swap, Prod.snd_swap, wfrKernel_comm δ z.2 z.1]

/-- The WFR functional vanishes on the diagonal pushforward of any finite measure. -/
theorem wfrFunctional_self_diag [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ : Measure N)
    [IsFiniteMeasure μ] :
    wfrFunctional δ (μ.map fun x ↦ (x, x)) (μ.map fun x ↦ (x, x)) = 0 := by
  set Δ : Measure (N × N) := μ.map fun x ↦ (x, x)
  have hdiag : Measurable fun x : N ↦ (x, x) := measurable_id.prodMk measurable_id
  have : IsFiniteMeasure Δ := Measure.isFiniteMeasure_map μ _
  rw [← wfrFunctionalWith_eq_wfrFunctional δ Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl, wfrFunctionalWith_def]
  have hint : ∫ z, Real.sqrt (Δ.rnDeriv Δ z).toReal * Real.sqrt (Δ.rnDeriv Δ z).toReal *
      wfrKernel δ z.1 z.2 ∂Δ = Δ.real univ := by
    have hae : (fun z ↦ Real.sqrt (Δ.rnDeriv Δ z).toReal * Real.sqrt (Δ.rnDeriv Δ z).toReal *
        wfrKernel δ z.1 z.2) =ᵐ[Δ] fun z ↦ wfrKernel δ z.1 z.2 := by
      filter_upwards [Measure.rnDeriv_self Δ] with z hz
      simp [hz]
    rw [integral_congr_ae hae,
      integral_map hdiag.aemeasurable (measurable_wfrKernel δ).aestronglyMeasurable]
    simp [Δ, Measure.real, Measure.map_apply hdiag MeasurableSet.univ]
  rw [hint]
  ring

/-- With zero first measure, `wfrFunctional δ 0 γ₁ = 4 * δ ^ 2 * γ₁.real Set.univ`. -/
theorem wfrFunctional_zero_left (δ : ℝ) (γ₁ : Measure (N × N)) :
    wfrFunctional δ 0 γ₁ = 4 * δ ^ 2 * γ₁.real univ := by
  rw [wfrFunctional_def, wfrFunctionalWith_def, zero_add]
  have hae : (fun z ↦ Real.sqrt ((0 : Measure (N × N)).rnDeriv γ₁ z).toReal *
      Real.sqrt (γ₁.rnDeriv γ₁ z).toReal * wfrKernel δ z.1 z.2) =ᵐ[γ₁] fun _ ↦ 0 := by
    filter_upwards [Measure.rnDeriv_zero γ₁] with z hz
    simp [hz]
  rw [integral_congr_ae hae, integral_zero]
  simp [Measure.real]

/-- With zero second measure, `wfrFunctional δ γ₀ 0 = 4 * δ ^ 2 * γ₀.real Set.univ`. -/
theorem wfrFunctional_zero_right (δ : ℝ) (γ₀ : Measure (N × N)) :
    wfrFunctional δ γ₀ 0 = 4 * δ ^ 2 * γ₀.real univ := by
  rw [wfrFunctional_comm, wfrFunctional_zero_left]

/-- **Metric-cone bridge**: at `δ = 1 / 2`, `ENNReal.ofReal (wfrFunctional (1 / 2) γ₀ γ₁)` is the
Lebesgue integral of the squared `Metric.coneDist` between lifted cone points. -/
theorem wfrFunctional_eq_lintegral_coneDist_sq [OpensMeasurableSpace (N × N)]
    (γ₀ γ₁ : Measure (N × N)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    ENNReal.ofReal (wfrFunctional (1 / 2) γ₀ γ₁) =
      ∫⁻ z, ENNReal.ofReal ((Metric.coneDist
        (wfrConePoint z.1 (Real.sqrt (γ₀.rnDeriv (γ₀ + γ₁) z).toReal))
        (wfrConePoint z.2 (Real.sqrt (γ₁.rnDeriv (γ₀ + γ₁) z).toReal))) ^ 2) ∂(γ₀ + γ₁) := by
  rw [wfrFunctional_eq_integral_wfrIntegrand]
  have hconst : (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 := by norm_num
  rw [hconst, one_mul, ofReal_integral_eq_lintegral_ofReal
    (integrable_wfrIntegrand (1 / 2) γ₀ γ₁ (γ₀ + γ₁))
    (Filter.Eventually.of_forall (wfrIntegrand_nonneg (1 / 2) γ₀ γ₁ (γ₀ + γ₁)))]
  refine lintegral_congr fun z ↦ ?_
  congr 1
  rw [coneDist_wfrConePoint_sq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), wfrIntegrand_def,
    Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]

end Functional

/-! ### 5. Unit-vector and spherical $L^2$ identity at $\delta = 1/2$ -/

section SphereIdentity

/-- For any unit-vector realization `φ : N → E` into a real inner product space satisfying
`cos (min (dist u v) π) = ⟪φ u, φ v⟫`, `wfrFunctional (1 / 2) γ₀ γ₁` equals the squared-norm
Bochner integral `∫ z, ‖√(dγ₀/dγ) • φ z.1 - √(dγ₁/dγ) • φ z.2‖ ^ 2 ∂γ` for any finite dominating
measure `γ`. -/
theorem wfrFunctional_half_eq_integral_norm_sq {N E : Type*}
    [PseudoMetricSpace N] [MeasurableSpace N] [OpensMeasurableSpace (N × N)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : N → E) (hnorm : ∀ u, ‖φ u‖ = 1)
    (hcos : ∀ u v, Real.cos (min (dist u v) Real.pi) = ⟪φ u, φ v⟫)
    {γ₀ γ₁ γ : Measure (N × N)} [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ]
    (h₀ : γ₀ ≪ γ) (h₁ : γ₁ ≪ γ) :
    wfrFunctional (1 / 2) γ₀ γ₁ =
      ∫ z, ‖Real.sqrt (γ₀.rnDeriv γ z).toReal • φ z.1 -
        Real.sqrt (γ₁.rnDeriv γ z).toReal • φ z.2‖ ^ 2 ∂γ := by
  rw [← wfrFunctionalWith_eq_wfrFunctional (1 / 2) h₀ h₁,
    wfrFunctionalWith_eq_integral_wfrIntegrand (1 / 2) h₀ h₁]
  have hconst : (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 := by norm_num
  rw [hconst, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  set a := (γ₀.rnDeriv γ z).toReal
  set b := (γ₁.rnDeriv γ z).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hker : wfrKernel (1 / 2) z.1 z.2 = ⟪φ z.1, φ z.2⟫ := by
    rw [wfrKernel_def]
    simpa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hcos z.1 z.2
  dsimp only
  rw [wfrIntegrand_def, hker, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.norm_of_nonneg (Real.sqrt_nonneg b),
    hnorm z.1, hnorm z.2, mul_one, mul_one, Real.sq_sqrt ha, Real.sq_sqrt hb,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- The intrinsic spherical geodesic distance `Metric.sphericalDist u v = Real.arccos ⟪u, v⟫` on
`Metric.sphere (0 : E) 1` satisfies `cos (min (sphericalDist u v) π) = ⟪u, v⟫`. -/
theorem cos_min_sphericalDist_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) :
    Real.cos (min (Metric.sphericalDist u v) Real.pi) = ⟪(u : E), (v : E)⟫ := by
  rw [min_eq_left (Metric.sphericalDist_le_pi u v), Metric.cos_sphericalDist]

/-- **$S^2$ identity at `δ = 1 / 2`**: for any pseudometric `m` on the unit $2$-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` satisfying
`Real.cos (min (dist u v) Real.pi) = ⟪u.1, v.1⟫`, the WFR functional at `δ = 1 / 2` equals the
ambient Euclidean squared-norm integral. -/
theorem wfrFunctional_half_sphere_three
    (m : PseudoMetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    [@OpensMeasurableSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (@instTopologicalSpaceProd _ _ m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace) _]
    (hcos : ∀ u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.cos (min (@dist _ m.toDist u v) Real.pi) = ⟪u.val, v.val⟫)
    {γ₀ γ₁ γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ]
    (h₀ : γ₀ ≪ γ) (h₁ : γ₁ ≪ γ) :
    @wfrFunctional _ m _ (1 / 2) γ₀ γ₁ =
      ∫ z, ‖Real.sqrt (γ₀.rnDeriv γ z).toReal • z.1.val -
        Real.sqrt (γ₁.rnDeriv γ z).toReal • z.2.val‖ ^ 2 ∂γ :=
  @wfrFunctional_half_eq_integral_norm_sq _ _ m _ _ _ _ Subtype.val
    (fun u ↦ norm_eq_of_mem_sphere u) hcos γ₀ γ₁ γ _ _ _ h₀ h₁

end SphereIdentity

/-! ### 6. Wasserstein–Fisher–Rao distance -/

section WfrDist

variable {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N]

/-- The **Wasserstein–Fisher–Rao (Hellinger–Kantorovich) distance** between measures `μ` and `ν`
at length-scale parameter `δ`. -/
@[expose]
def wfrDist (δ : ℝ) (μ ν : Measure N) : ℝ :=
  Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r})

/-- Definitional unfolding of `MeasureTheory.wfrDist`. -/
theorem wfrDist_def (δ : ℝ) (μ ν : Measure N) :
    wfrDist δ μ ν =
      Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r}) :=
  rfl

/-- `MeasureTheory.wfrDist` is always nonnegative. -/
theorem wfrDist_nonneg (δ : ℝ) (μ ν : Measure N) : 0 ≤ wfrDist δ μ ν :=
  Real.sqrt_nonneg _

/-- The set of WFR functional values over semi-couplings is always nonempty. -/
theorem wfrFunctional_set_nonempty (δ : ℝ) (μ ν : Measure N) :
    {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r}.Nonempty :=
  ⟨wfrFunctional δ (μ.map fun x ↦ (x, x)) (ν.map fun x ↦ (x, x)),
    _, _, isSemiCoupling_diag μ ν, rfl⟩

/-- For finite measures `μ, ν`, the set of WFR functional values over semi-couplings is bounded
below by `0`. -/
theorem wfrFunctional_set_bddBelow (δ : ℝ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddBelow {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ₀, γ₁, hsc, rfl⟩
  have := hsc.isFiniteMeasure_fst
  have := hsc.isFiniteMeasure_snd
  exact wfrFunctional_nonneg δ γ₀ γ₁

/-- For finite measures, `(wfrDist δ μ ν) ^ 2` equals the infimum of `wfrFunctional δ γ₀ γ₁` over
all semi-couplings `(γ₀, γ₁)` of `(μ, ν)`. -/
theorem wfrDist_sq_eq_sInf (δ : ℝ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (wfrDist δ μ ν) ^ 2 =
      sInf {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r} := by
  rw [wfrDist_def]
  refine Real.sq_sqrt (Real.sInf_nonneg ?_)
  rintro r ⟨γ₀, γ₁, hsc, rfl⟩
  have := hsc.isFiniteMeasure_fst
  have := hsc.isFiniteMeasure_snd
  exact wfrFunctional_nonneg δ γ₀ γ₁

/-- Every semi-coupling bounds `(wfrDist δ μ ν) ^ 2` from above. -/
theorem wfrDist_sq_le_wfrFunctional (δ : ℝ) {μ ν : Measure N} {γ₀ γ₁ : Measure (N × N)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : IsSemiCoupling γ₀ γ₁ μ ν) :
    (wfrDist δ μ ν) ^ 2 ≤ wfrFunctional δ γ₀ γ₁ := by
  rw [wfrDist_sq_eq_sInf]
  exact csInf_le (wfrFunctional_set_bddBelow δ μ ν) ⟨γ₀, γ₁, h, rfl⟩

/-- Every semi-coupling bounds `wfrDist δ μ ν` from above by `Real.sqrt (wfrFunctional δ γ₀ γ₁)`. -/
theorem wfrDist_le_sqrt_wfrFunctional (δ : ℝ) {μ ν : Measure N} {γ₀ γ₁ : Measure (N × N)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : IsSemiCoupling γ₀ γ₁ μ ν) :
    wfrDist δ μ ν ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁) := by
  rw [wfrDist_def]
  exact Real.sqrt_le_sqrt (csInf_le (wfrFunctional_set_bddBelow δ μ ν) ⟨γ₀, γ₁, h, rfl⟩)

/-- A uniform lower bound on `wfrFunctional δ` over all semi-couplings bounds `(wfrDist δ μ ν) ^ 2`
from below. -/
theorem le_wfrDist_sq_of_forall (δ : ℝ) {μ ν : Measure N} {a : ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν → a ≤ wfrFunctional δ γ₀ γ₁) :
    a ≤ (wfrDist δ μ ν) ^ 2 := by
  rw [wfrDist_sq_eq_sInf]
  refine le_csInf (wfrFunctional_set_nonempty δ μ ν) ?_
  rintro r ⟨γ₀, γ₁, hsc, rfl⟩
  exact h γ₀ γ₁ hsc

/-- A uniform lower bound `a ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁)` over all semi-couplings bounds
`wfrDist δ μ ν` from below. -/
theorem le_wfrDist_of_forall (δ : ℝ) {μ ν : Measure N} {a : ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν → a ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁)) :
    a ≤ wfrDist δ μ ν := by
  by_cases ha : a ≤ 0
  · exact ha.trans (wfrDist_nonneg δ μ ν)
  · push Not at ha
    have hsq : a ^ 2 ≤ (wfrDist δ μ ν) ^ 2 := by
      refine le_wfrDist_sq_of_forall δ fun γ₀ γ₁ hsc ↦ ?_
      have := hsc.isFiniteMeasure_fst
      have := hsc.isFiniteMeasure_snd
      have h1 := h γ₀ γ₁ hsc
      calc a ^ 2 ≤ (Real.sqrt (wfrFunctional δ γ₀ γ₁)) ^ 2 := by nlinarith
        _ = wfrFunctional δ γ₀ γ₁ := Real.sq_sqrt (wfrFunctional_nonneg δ γ₀ γ₁)
    have hnonneg : 0 ≤ wfrDist δ μ ν := wfrDist_nonneg δ μ ν
    nlinarith

/-- Symmetry of `MeasureTheory.wfrDist` for finite measures. -/
theorem wfrDist_comm (δ : ℝ) (μ ν : Measure N) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    wfrDist δ μ ν = wfrDist δ ν μ := by
  rw [wfrDist_def, wfrDist_def]
  congr 1
  congr 1
  ext r
  constructor
  · rintro ⟨γ₀, γ₁, hsc, rfl⟩
    have := hsc.isFiniteMeasure_fst
    have := hsc.isFiniteMeasure_snd
    exact ⟨γ₁.map Prod.swap, γ₀.map Prod.swap, hsc.swap, wfrFunctional_map_swap δ γ₀ γ₁⟩
  · rintro ⟨γ₀, γ₁, hsc, rfl⟩
    have := hsc.isFiniteMeasure_fst
    have := hsc.isFiniteMeasure_snd
    exact ⟨γ₁.map Prod.swap, γ₀.map Prod.swap, hsc.swap, wfrFunctional_map_swap δ γ₀ γ₁⟩

/-- The WFR distance from a finite measure to itself vanishes. -/
@[simp, grind =]
theorem wfrDist_self [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ : Measure N) [IsFiniteMeasure μ] :
    wfrDist δ μ μ = 0 := by
  refine le_antisymm ?_ (wfrDist_nonneg δ μ μ)
  exact (wfrDist_le_sqrt_wfrFunctional δ (isSemiCoupling_self μ)).trans_eq <| by
    rw [wfrFunctional_self_diag, Real.sqrt_zero]

/-- Distance from the zero measure to a finite measure `ν`:
`wfrDist δ 0 ν = 2 * |δ| * Real.sqrt (ν.real Set.univ)`. -/
theorem wfrDist_zero_left (δ : ℝ) (ν : Measure N) [IsFiniteMeasure ν] :
    wfrDist δ 0 ν = 2 * |δ| * Real.sqrt (ν.real univ) := by
  have hset : {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ 0 ν ∧ wfrFunctional δ γ₀ γ₁ = r} =
      {4 * δ ^ 2 * ν.real univ} := by
    ext r
    constructor
    · rintro ⟨γ₀, γ₁, hsc, rfl⟩
      have hγ₀ : γ₀ = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        have hu := congrArg (fun m : Measure N ↦ m univ) hsc.1
        rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
          FunLike.coe_zero, Pi.zero_apply] at hu
      have := hsc.isFiniteMeasure_snd
      have hγ₁ : γ₁.real univ = ν.real univ := hsc.real_univ_right
      rw [hγ₀, wfrFunctional_zero_left, hγ₁]
      rfl
    · rintro rfl
      refine ⟨0, ν.map fun x ↦ (x, x), ?_, ?_⟩
      · have h := isSemiCoupling_diag (0 : Measure N) ν
        simpa using h
      · have hdiag : Measurable fun x : N ↦ (x, x) := measurable_id.prodMk measurable_id
        have : IsFiniteMeasure (ν.map fun x ↦ (x, x)) := Measure.isFiniteMeasure_map ν _
        rw [wfrFunctional_zero_left]
        simp [Measure.real, Measure.map_apply hdiag MeasurableSet.univ]
  rw [wfrDist_def, hset, csInf_singleton,
    show 4 * δ ^ 2 * ν.real univ = (2 * |δ|) ^ 2 * ν.real univ by rw [mul_pow, sq_abs]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Distance from a finite measure `μ` to the zero measure:
`wfrDist δ μ 0 = 2 * |δ| * Real.sqrt (μ.real Set.univ)`. -/
theorem wfrDist_zero_right (δ : ℝ) (μ : Measure N) [IsFiniteMeasure μ] :
    wfrDist δ μ 0 = 2 * |δ| * Real.sqrt (μ.real univ) := by
  rw [wfrDist_comm, wfrDist_zero_left]

/-- Adding a finite measure `ν` shifts a finite measure `μ` in `wfrDist` by at most
`2 * |δ| * Real.sqrt (ν.real Set.univ)`. -/
theorem wfrDist_le_two_mul_abs_delta_mul_sqrt_add [OpensMeasurableSpace (N × N)]
    (δ : ℝ) (μ ν : Measure N) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    wfrDist δ μ (μ + ν) ≤ 2 * |δ| * Real.sqrt (ν.real univ) := by
  set hdiag : N → N × N := fun x ↦ (x, x)
  have hmeas : Measurable hdiag := measurable_id.prodMk measurable_id
  set γ₀ : Measure (N × N) := μ.map hdiag
  set γ₁ : Measure (N × N) := (μ + ν).map hdiag
  have : IsFiniteMeasure γ₀ := Measure.isFiniteMeasure_map μ hdiag
  have : IsFiniteMeasure γ₁ := Measure.isFiniteMeasure_map (μ + ν) hdiag
  have hle : γ₀ ≤ γ₁ := Measure.map_mono (Measure.le_add_right le_rfl) hmeas
  have hsc : IsSemiCoupling γ₀ γ₁ μ (μ + ν) := isSemiCoupling_diag μ (μ + ν)
  have hfunc : wfrFunctional δ γ₀ γ₁ ≤ 4 * δ ^ 2 * ν.real univ := by
    rw [← wfrFunctionalWith_eq_wfrFunctional δ hle.absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl,
      wfrFunctionalWith_eq_integral_wfrIntegrand δ hle.absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiag_ker : ∀ᵐ z ∂γ₁, wfrKernel δ z.1 z.2 = 1 := by
      have hsub : {z : N × N | wfrKernel δ z.1 z.2 ≠ 1} =
          (fun z : N × N ↦ wfrKernel δ z.1 z.2) ⁻¹' ({1}ᶜ) := rfl
      rw [ae_iff, hsub, Measure.map_apply hmeas ((measurableSet_singleton 1).compl.preimage
        (measurable_wfrKernel δ))]
      have hemp : hdiag ⁻¹' ((fun z : N × N ↦ wfrKernel δ z.1 z.2) ⁻¹' ({1}ᶜ)) = ∅ := by
        ext x; simp [hdiag]
      rw [hemp, measure_empty]
    have hf_le_one : ∀ᵐ z ∂γ₁, (γ₀.rnDeriv γ₁ z).toReal ≤ 1 := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with z hz
      exact ENNReal.toReal_mono ENNReal.one_ne_top hz
    have hpt : wfrIntegrand δ γ₀ γ₁ γ₁ ≤ᵐ[γ₁] fun z ↦ 1 - (γ₀.rnDeriv γ₁ z).toReal := by
      filter_upwards [Measure.rnDeriv_self γ₁, hdiag_ker, hf_le_one] with z hz1 hker hfle
      rw [wfrIntegrand_def, hz1, ENNReal.toReal_one, Real.sqrt_one, hker]
      set f := (γ₀.rnDeriv γ₁ z).toReal
      have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
      have hfle_sqrt : f ≤ Real.sqrt f := by
        have hsq : f ^ 2 ≤ f := by nlinarith
        calc f = Real.sqrt (f ^ 2) := (Real.sqrt_sq hf0).symm
          _ ≤ Real.sqrt f := Real.sqrt_le_sqrt hsq
      linarith
    have hint1 : Integrable (fun z ↦ 1 - (γ₀.rnDeriv γ₁ z).toReal) γ₁ :=
      (integrable_const 1).sub Measure.integrable_toReal_rnDeriv
    calc ∫ z, wfrIntegrand δ γ₀ γ₁ γ₁ z ∂γ₁
        ≤ ∫ z, (1 - (γ₀.rnDeriv γ₁ z).toReal) ∂γ₁ :=
          integral_mono_ae (integrable_wfrIntegrand δ γ₀ γ₁ γ₁) hint1 hpt
      _ = γ₁.real univ - γ₀.real univ := by
          rw [integral_sub (integrable_const 1) Measure.integrable_toReal_rnDeriv,
            integral_const, smul_eq_mul, mul_one,
            show ∫ z, (γ₀.rnDeriv γ₁ z).toReal ∂γ₁ = γ₀.real univ by
              simpa [Measure.real] using Measure.integral_toReal_rnDeriv hle.absolutelyContinuous]
      _ = ν.real univ := by
          have h1 : γ₁.real univ = μ.real univ + ν.real univ := by
            simp [γ₁, Measure.real, Measure.map_apply hmeas MeasurableSet.univ,
              ENNReal.toReal_add (measure_ne_top μ univ) (measure_ne_top ν univ)]
          have h0 : γ₀.real univ = μ.real univ := by
            simp [γ₀, Measure.real, Measure.map_apply hmeas MeasurableSet.univ]
          linarith
  calc wfrDist δ μ (μ + ν)
      ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁) := wfrDist_le_sqrt_wfrFunctional δ hsc
    _ ≤ Real.sqrt (4 * δ ^ 2 * ν.real univ) := Real.sqrt_le_sqrt hfunc
    _ = 2 * |δ| * Real.sqrt (ν.real univ) := by
        rw [show 4 * δ ^ 2 * ν.real univ = (2 * |δ|) ^ 2 * ν.real univ by
          rw [mul_pow, sq_abs]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

-- Concrete nontrivial witness on `ℝ`: `wfrDist 1 0 (Measure.dirac 0) = 2`.
example :
    wfrDist 1 (0 : Measure ℝ) (Measure.dirac (0 : ℝ)) = 2 := by
  rw [wfrDist_zero_left]
  simp [Measure.real]

-- Concrete diagonal witness on `ℝ`: `wfrDist 1 (Measure.dirac 0) (Measure.dirac 0) = 0`.
example :
    wfrDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) = 0 :=
  wfrDist_self 1 (Measure.dirac (0 : ℝ))

end WfrDist

/-! ### 7. Discrete finite-matrix semi-couplings formula -/

section Discrete

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, m i) E = ∑ i ∈ s, m i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma measure_map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (s : Finset ι) (m : ι → Measure α) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma restrict_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, m i).restrict E = ∑ i ∈ s, (m i).restrict E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma integral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable f (m a) := hf a (Finset.mem_insert_self a t)
    have hft : Integrable f (∑ i ∈ t, m i) := by
      have hsub : ∀ i ∈ t, Integrable f (m i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih hf hfa ha
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hb ihu =>
        rw [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b u)).add_measure
          (ihu fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hfa hft,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma isFiniteMeasure_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (h : ∀ i ∈ s, IsFiniteMeasure (m i)) :
    IsFiniteMeasure (∑ i ∈ s, m i) :=
  ⟨by
    rw [measure_finset_sum_apply]
    exact ENNReal.sum_lt_top.2 fun i hi ↦ (h i hi).measure_univ_lt_top⟩

/-- Row-sum and column-sum characterization of discrete finite-matrix semi-couplings. -/
theorem isSemiCoupling_finset_sum {N ι κ : Type*} [MeasurableSpace N]
    {s : Finset ι} {t : Finset κ} (u : ι → N) (v : κ → N)
    {A B : ι → κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hA : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ A i j) (hB : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ B i j)
    (hrow : ∀ i ∈ s, ∑ j ∈ t, A i j = a i) (hcol : ∀ j ∈ t, ∑ i ∈ s, B i j = b j) :
    IsSemiCoupling
      (∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (A i j) • Measure.dirac (u i, v j))
      (∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (B i j) • Measure.dirac (u i, v j))
      (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i))
      (∑ j ∈ t, ENNReal.ofReal (b j) • Measure.dirac (v j)) := by
  refine ⟨?_, ?_⟩
  · rw [measure_map_finset_sum measurable_fst]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [measure_map_finset_sum measurable_fst]
    have hterm : ∀ j, ((ENNReal.ofReal (A i j) • Measure.dirac (u i, v j)).map Prod.fst) =
        ENNReal.ofReal (A i j) • Measure.dirac (u i) := fun j ↦ by
      rw [Measure.map_smul, Measure.map_dirac' measurable_fst (u i, v j)]
      exact measurable_fst.aemeasurable
    simp_rw [hterm]
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ hA i hi j hj), hrow i hi]
  · rw [measure_map_finset_sum measurable_snd]
    have hterm : ∀ i j, ((ENNReal.ofReal (B i j) • Measure.dirac (u i, v j)).map Prod.snd) =
        ENNReal.ofReal (B i j) • Measure.dirac (v j) := fun i j ↦ by
      rw [Measure.map_smul, Measure.map_dirac' measurable_snd (u i, v j)]
      exact measurable_snd.aemeasurable
    simp_rw [measure_map_finset_sum measurable_snd, hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ hB i hi j hj), hcol j hj]

/-- **Discrete finite-matrix WFR functional formula**: for distinct support points `(u i, v j)`
on `s ×ˢ t` and nonnegative weight matrices `A, B`, `wfrFunctional δ` evaluates to the explicit
double sum over `s` and `t`. -/
theorem wfrFunctional_finset_sum {N ι κ : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    [MeasurableSingletonClass N] (δ : ℝ) {s : Finset ι} {t : Finset κ}
    (u : ι → N) (v : κ → N)
    (hinj : Set.InjOn (fun p : ι × κ ↦ (u p.1, v p.2)) (s ×ˢ t : Set (ι × κ)))
    {A B : ι → κ → ℝ}
    (hA : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ A i j) (hB : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ B i j) :
    wfrFunctional δ
      (∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (A i j) • Measure.dirac (u i, v j))
      (∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (B i j) • Measure.dirac (u i, v j)) =
    4 * δ ^ 2 * ∑ i ∈ s, ∑ j ∈ t,
      (A i j + B i j - 2 * Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) := by
  classical
  set γ₀ := ∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (A i j) • Measure.dirac (u i, v j)
  set γ₁ := ∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (B i j) • Measure.dirac (u i, v j)
  set γ : Measure (N × N) := ∑ p ∈ s ×ˢ t, Measure.dirac (u p.1, v p.2)
  have : IsFiniteMeasure γ₀ := isFiniteMeasure_finset_sum s _ fun i _ ↦
    isFiniteMeasure_finset_sum t _ fun j _ ↦ ⟨by simp⟩
  have : IsFiniteMeasure γ₁ := isFiniteMeasure_finset_sum s _ fun i _ ↦
    isFiniteMeasure_finset_sum t _ fun j _ ↦ ⟨by simp⟩
  have : IsFiniteMeasure γ := isFiniteMeasure_finset_sum (s ×ˢ t) _ fun _ _ ↦ inferInstance
  have hwd_val (W : ι → κ → ℝ) (p : ι × κ) (hp : p ∈ s ×ˢ t) :
      (∑ q ∈ s ×ˢ t,
        ({(u q.1, v q.2)} : Set (N × N)).indicator (fun _ ↦ ENNReal.ofReal (W q.1 q.2))
          (u p.1, v p.2)) = ENNReal.ofReal (W p.1 p.2) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hqp
      have hp' : p ∈ (s ×ˢ t : Set (ι × κ)) := by simpa using hp
      have hq' : q ∈ (s ×ˢ t : Set (ι × κ)) := by simpa using hq
      have hne : (u p.1, v p.2) ≠ (u q.1, v q.2) := fun heq ↦ hqp (hinj hq' hp' heq.symm)
      simp [indicator_of_notMem (show (u p.1, v p.2) ∉ ({(u q.1, v q.2)} : Set (N × N)) from hne)]
    · intro hnot; exact absurd hp hnot
  have hwd (W : ι → κ → ℝ) :
      (∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (W i j) • Measure.dirac (u i, v j)) =
        γ.withDensity (fun z ↦ ∑ p ∈ s ×ˢ t,
          ({(u p.1, v p.2)} : Set (N × N)).indicator (fun _ ↦ ENNReal.ofReal (W p.1 p.2)) z) := by
    set f : N × N → ℝ≥0∞ := fun z ↦ ∑ p ∈ s ×ˢ t,
      ({(u p.1, v p.2)} : Set (N × N)).indicator (fun _ ↦ ENNReal.ofReal (W p.1 p.2)) z
    have hf : Measurable f := Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator (measurableSet_singleton _)
    ext E hE
    rw [withDensity_apply _ hE, ← Finset.sum_product', measure_finset_sum_apply,
      restrict_finset_sum_meas, lintegral_finset_sum_meas]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [setLIntegral_dirac' hf hE, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
    by_cases hmem : (u p.1, v p.2) ∈ E
    · simp only [indicator_of_mem hmem, ite_eq_left hmem, Pi.one_apply, mul_one]
      exact (hwd_val W p hp).symm
    · simp [indicator_of_notMem hmem, ite_eq_right hmem]
  set f₀ : N × N → ℝ≥0∞ := fun z ↦ ∑ p ∈ s ×ˢ t,
    ({(u p.1, v p.2)} : Set (N × N)).indicator (fun _ ↦ ENNReal.ofReal (A p.1 p.2)) z
  set f₁ : N × N → ℝ≥0∞ := fun z ↦ ∑ p ∈ s ×ˢ t,
    ({(u p.1, v p.2)} : Set (N × N)).indicator (fun _ ↦ ENNReal.ofReal (B p.1 p.2)) z
  have hf₀ : Measurable f₀ := Finset.measurable_sum _ fun _ _ ↦
    measurable_const.indicator (measurableSet_singleton _)
  have hf₁ : Measurable f₁ := Finset.measurable_sum _ fun _ _ ↦
    measurable_const.indicator (measurableSet_singleton _)
  have hγ₀_eq : γ₀ = γ.withDensity f₀ := hwd A
  have hγ₁_eq : γ₁ = γ.withDensity f₁ := hwd B
  rw [← wfrFunctionalWith_eq_wfrFunctional δ (hγ₀_eq ▸ withDensity_absolutelyContinuous γ f₀)
    (hγ₁_eq ▸ withDensity_absolutelyContinuous γ f₁), wfrFunctionalWith_def]
  have hr₀ : γ₀.rnDeriv γ =ᵐ[γ] f₀ := by rw [hγ₀_eq]; exact Measure.rnDeriv_withDensity γ hf₀
  have hr₁ : γ₁.rnDeriv γ =ᵐ[γ] f₁ := by rw [hγ₁_eq]; exact Measure.rnDeriv_withDensity γ hf₁
  have hint : ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
      wfrKernel δ z.1 z.2 ∂γ =
      ∑ i ∈ s, ∑ j ∈ t, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) := by
    have hcongr : ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
        wfrKernel δ z.1 z.2 ∂γ =
        ∫ z, Real.sqrt (f₀ z).toReal * Real.sqrt (f₁ z).toReal * wfrKernel δ z.1 z.2 ∂γ :=
      integral_congr_ae (by filter_upwards [hr₀, hr₁] with z hz0 hz1; rw [hz0, hz1])
    rw [hcongr, integral_finset_sum_meas (s ×ˢ t) _ (fun p _ ↦
      ⟨aestronglyMeasurable_dirac, by
        rw [hasFiniteIntegral_def, lintegral_dirac]
        exact eNorm_lt_top⟩), Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_dirac]
    have hmem : (i, j) ∈ s ×ˢ t := Finset.mem_product.2 ⟨hi, hj⟩
    rw [show f₀ (u i, v j) = ENNReal.ofReal (A i j) from hwd_val A (i, j) hmem,
      show f₁ (u i, v j) = ENNReal.ofReal (B i j) from hwd_val B (i, j) hmem,
      ENNReal.toReal_ofReal (hA i hi j hj), ENNReal.toReal_ofReal (hB i hi j hj)]
  have hmass (W : ι → κ → ℝ) (hW : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ W i j) :
      (∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal (W i j) • Measure.dirac (u i, v j)).real univ =
        ∑ i ∈ s, ∑ j ∈ t, W i j := by
    rw [Measure.real, measure_finset_sum_apply]
    simp_rw [measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.toReal_sum (fun j _ ↦ ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun j hj ↦ ENNReal.toReal_ofReal (hW i hi j hj)
  rw [hmass A hA, hmass B hB, hint]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Discrete

end MeasureTheory
