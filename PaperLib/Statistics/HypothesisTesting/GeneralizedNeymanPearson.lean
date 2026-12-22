module

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.CDF

/-!
# The Generalized Neyman–Pearson Lemma for Convex Moment Images

This module establishes the generalized Neyman–Pearson theorem of Dantzig–Wald and
Lehmann–Romano (Theorem 3.6.1(ii),(iv)) for an arbitrary collection $\mathcal{F}$ of
randomized tests whose $(h_1, \dots, h_m, g)$-moment image is closed and convex, together
with topological compactness and closedness/convexity theorems for the moment images of
all randomized tests and all monotone randomized tests on $\mathbb{R}$.

## Main declarations

- `ProbabilityTheory.IsMonotoneRandomizedTest`: measurable nondecreasing functions taking
  values in $[0, 1]$, together with `isMonotoneRandomizedTest_def`,
  `isMonotoneRandomizedTest_iff`, `.isRandomizedTest`, `.monotone`, and
  `isMonotoneRandomizedTest_const`.
- `ProbabilityTheory.momentVec`, `ProbabilityTheory.momentImage`,
  `ProbabilityTheory.momentGraph`: linear moment maps $\varphi \mapsto
  (\int \varphi h_i\,d\mu)_{i=1}^m$ and their graphs $(c, \int \varphi g\,d\mu)$ over a
  test class $\mathcal{F}$.
- `ProbabilityTheory.generalizedNeymanPearson_exists`,
  `ProbabilityTheory.isMaxOn_momentObjective_iff_exists_multipliers`,
  `ProbabilityTheory.generalizedNeymanPearson_sufficiency`: existence and undetermined-multiplier
  characterization of optimal tests in $\mathcal{F}_c$ whenever $S'$ is closed and convex
  and $c \in \mathrm{int}(S)$.
- `ProbabilityTheory.isMaxOn_integral_mul_isRandomizedTest_iff`: pointwise characterization of
  unconstrained maximizers among all randomized tests.
- `ProbabilityTheory.convex_momentGraph_of_convex`,
  `ProbabilityTheory.convex_isRandomizedTest`,
  `ProbabilityTheory.convex_isMonotoneRandomizedTest`,
  `ProbabilityTheory.isClosed_momentGraph_isRandomizedTest`,
  `ProbabilityTheory.isClosed_momentGraph_isMonotoneRandomizedTest`: convexity and closedness
  of moment graphs for arbitrary randomized tests (via Helly selection, Stieltjes measures,
  Radon–Nikodym derivatives, and $\pi$-$\lambda$ approximation) and monotone randomized tests
  on $\mathbb{R}$ (via Helly selection and dominated convergence).

## References

* Harrison H. Li, Art B. Owen, *A general characterization of optimal tie-breaker designs*,
  arXiv:2202.12511 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Monotone Randomized Tests and Moment Graph Definitions -/

section Definitions

/-- A function `φ : X → ℝ` is a monotone randomized test if it is a randomized test (measurable
with values in `[0, 1]`) and monotone nondecreasing. -/
def IsMonotoneRandomizedTest {X : Type*} [Preorder X] [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  IsRandomizedTest φ ∧ Monotone φ

/-- Definitional unfolding of `ProbabilityTheory.IsMonotoneRandomizedTest`. -/
lemma isMonotoneRandomizedTest_def {X : Type*} [Preorder X] [MeasurableSpace X] (φ : X → ℝ) :
    IsMonotoneRandomizedTest φ = (IsRandomizedTest φ ∧ Monotone φ) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsMonotoneRandomizedTest`. -/
@[simp, grind =]
lemma isMonotoneRandomizedTest_iff {X : Type*} [Preorder X] [MeasurableSpace X] {φ : X → ℝ} :
    IsMonotoneRandomizedTest φ ↔ IsRandomizedTest φ ∧ Monotone φ := by
  rfl

/-- Underlying randomized test property of a monotone randomized test. -/
lemma IsMonotoneRandomizedTest.isRandomizedTest {X : Type*} [Preorder X] [MeasurableSpace X]
    {φ : X → ℝ} (hφ : IsMonotoneRandomizedTest φ) : IsRandomizedTest φ :=
  hφ.1

/-- Monotonicity of a monotone randomized test. -/
lemma IsMonotoneRandomizedTest.monotone {X : Type*} [Preorder X] [MeasurableSpace X]
    {φ : X → ℝ} (hφ : IsMonotoneRandomizedTest φ) : Monotone φ :=
  hφ.2

/-- Constant functions taking values in `[0, 1]` are monotone randomized tests. -/
lemma isMonotoneRandomizedTest_const {X : Type*} [Preorder X] [MeasurableSpace X] {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : IsMonotoneRandomizedTest (fun _ : X ↦ c) :=
  isMonotoneRandomizedTest_iff.mpr ⟨isRandomizedTest_const hc, monotone_const⟩

/-- The vector of moments `(∫ x, φ x * h i x ∂μ)_{i : Fin m}` of a function `φ : X → ℝ` with
respect to measurable functions `h : Fin m → X → ℝ` under a measure `μ`. -/
noncomputable def momentVec {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (h : Fin m → X → ℝ) (φ : X → ℝ) : Fin m → ℝ :=
  fun i ↦ ∫ x, φ x * h i x ∂μ

/-- Definitional unfolding of `ProbabilityTheory.momentVec`. -/
lemma momentVec_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (h : Fin m → X → ℝ) (φ : X → ℝ) :
    momentVec μ h φ = fun i ↦ ∫ x, φ x * h i x ∂μ := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.momentVec`. -/
@[simp, grind =]
lemma momentVec_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (h : Fin m → X → ℝ) (φ : X → ℝ) (i : Fin m) :
    momentVec μ h φ i = ∫ x, φ x * h i x ∂μ := by
  rfl

/-- The set `S ⊆ ℝ^m` of feasible constraint moment vectors `(momentVec μ h) '' F` attainable by
tests `φ ∈ F`. -/
noncomputable def momentImage {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (F : Set (X → ℝ)) (h : Fin m → X → ℝ) : Set (Fin m → ℝ) :=
  momentVec μ h '' F

/-- Definitional unfolding of `ProbabilityTheory.momentImage`. -/
lemma momentImage_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (F : Set (X → ℝ)) (h : Fin m → X → ℝ) :
    momentImage μ F h = momentVec μ h '' F := by
  rfl

/-- Membership characterization for `ProbabilityTheory.momentImage`. -/
@[simp, grind =]
lemma mem_momentImage_iff {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {c : Fin m → ℝ} :
    c ∈ momentImage μ F h ↔ ∃ φ ∈ F, momentVec μ h φ = c := by
  rfl

/-- The joint moment graph `S' ⊆ ℝ^m × ℝ` of `(momentVec μ h φ, ∫ x, φ x * g x ∂μ)` as `φ`
varies over `F`. -/
noncomputable def momentGraph {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (F : Set (X → ℝ)) (h : Fin m → X → ℝ) (g : X → ℝ) :
    Set ((Fin m → ℝ) × ℝ) :=
  (fun φ ↦ (momentVec μ h φ, ∫ x, φ x * g x ∂μ)) '' F

/-- Definitional unfolding of `ProbabilityTheory.momentGraph`. -/
lemma momentGraph_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (F : Set (X → ℝ)) (h : Fin m → X → ℝ) (g : X → ℝ) :
    momentGraph μ F h g = (fun φ ↦ (momentVec μ h φ, ∫ x, φ x * g x ∂μ)) '' F := by
  rfl

/-- Membership characterization for `ProbabilityTheory.momentGraph`. -/
@[simp, grind =]
lemma mem_momentGraph_iff {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {g : X → ℝ}
    {p : (Fin m → ℝ) × ℝ} :
    p ∈ momentGraph μ F h g ↔
      ∃ φ ∈ F, momentVec μ h φ = p.1 ∧ ∫ x, φ x * g x ∂μ = p.2 := by
  simp [momentGraph_def, Prod.ext_iff]

end Definitions

/-! ### Integrability & Linearity Helpers for Randomized Tests -/

section Helpers

private lemma integrable_randomized_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ f : X → ℝ} (hφ : IsRandomizedTest φ) (hf : Integrable f μ) :
    Integrable (fun x ↦ φ x * f x) μ := by
  refine hf.norm.mono' (hφ.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have h1 : |φ x| ≤ 1 := abs_le.mpr ⟨by linarith [hφ.nonneg x], hφ.le_one x⟩
  exact mul_le_of_le_one_left (abs_nonneg (f x)) h1

private lemma integral_randomized_mul_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ f : X → ℝ} (hφ : IsRandomizedTest φ) (hf : Integrable f μ) :
    |∫ x, φ x * f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  calc |∫ x, φ x * f x ∂μ|
      ≤ ∫ x, |φ x * f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x| ∂μ := by
        refine integral_mono (integrable_randomized_mul hφ hf).abs hf.abs fun x ↦ ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hφ.nonneg x], hφ.le_one x⟩)

private lemma integrable_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hf' : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert has] using hf'

private lemma integral_mul_sub_sum_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {h : Fin m → X → ℝ} {g φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) (k : Fin m → ℝ) :
    ∫ x, φ x * (g x - ∑ i, k i * h i x) ∂μ =
      ∫ x, φ x * g x ∂μ - ∑ i, k i * momentVec μ h φ i := by
  have hint_g : Integrable (fun x ↦ φ x * g x) μ := integrable_randomized_mul hφ hg
  have hint_kh : ∀ i : Fin m, Integrable (fun x ↦ k i * (φ x * h i x)) μ :=
    fun i ↦ (integrable_randomized_mul hφ (hh i)).const_mul (k i)
  have hrew : (fun x ↦ φ x * (g x - ∑ i, k i * h i x)) =
      (fun x ↦ φ x * g x - ∑ i, k i * (φ x * h i x)) := by
    ext x
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, integral_sub hint_g (integrable_finset_sum_fun Finset.univ fun i _ ↦ hint_kh i),
    integral_finsetSum Finset.univ fun i _ ↦ hint_kh i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, momentVec_apply]

end Helpers

/-! ### Generalized Neyman–Pearson Theorem (Undetermined Multipliers) -/

section GeneralizedNeymanPearson

/-- **Sufficiency of Undetermined Multipliers**: any `φStar ∈ F` satisfying `momentVec μ h φStar
= c` that maximizes `∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ` over `F` also maximizes
`∫ x, q x * g x ∂μ` over `{q ∈ F | momentVec μ h q = c}`. -/
theorem generalizedNeymanPearson_sufficiency {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {g : X → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    {c : Fin m → ℝ} {φStar : X → ℝ} (hφStar : φStar ∈ F) (hφc : momentVec μ h φStar = c)
    (k : Fin m → ℝ)
    (hmax : ∀ q ∈ F,
      ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
        ∫ x, φStar x * (g x - ∑ i, k i * h i x) ∂μ) :
    ∀ q ∈ F, momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, φStar x * g x ∂μ := by
  intro q hq hqc
  have h1 := hmax q hq
  rw [integral_mul_sub_sum_eq (hF q hq) hh hg k,
    integral_mul_sub_sum_eq (hF φStar hφStar) hh hg k, hqc, hφc] at h1
  linarith

private lemma exists_multipliers_of_isMaxOn_slice {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {g : X → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    (hconv : Convex ℝ (momentGraph μ F h g))
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ F h))
    {φStar : X → ℝ} (hφStar : φStar ∈ F) (hφc : momentVec μ h φStar = c)
    (hmax : ∀ q ∈ F, momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, φStar x * g x ∂μ) :
    ∃ k : Fin m → ℝ, ∀ q ∈ F,
      ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
        ∫ x, φStar x * (g x - ∑ i, k i * h i x) ∂μ := by
  classical
  let S' := momentGraph μ F h g
  let yStar : ℝ := ∫ x, φStar x * g x ∂μ
  let A : Set ((Fin m → ℝ) × ℝ) :=
    {p : (Fin m → ℝ) × ℝ | ∃ q ∈ S', q.1 = p.1 ∧ p.2 ≤ q.2}
  have hS'_sub_A : S' ⊆ A := fun p hp ↦ ⟨p, hp, rfl, le_rfl⟩
  have hA_conv : Convex ℝ A := by
    rintro ⟨u₁, z₁⟩ ⟨q₁, hq₁, rfl, hz₁⟩ ⟨u₂, z₂⟩ ⟨q₂, hq₂, rfl, hz₂⟩ a b ha hb hab
    refine ⟨a • q₁ + b • q₂, hconv hq₁ hq₂ ha hb hab, ?_, ?_⟩
    · simp [Prod.smul_fst, Prod.fst_add]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let B : ℝ := ∫ x, |g x| ∂μ + 1
  have hU_sub_A : (Metric.ball c r) ×ˢ (Iio (-B)) ⊆ A := by
    rintro ⟨u, z⟩ ⟨hu_ball, hz_lt⟩
    obtain ⟨φ, hφF, hφu⟩ := hr_sub hu_ball
    refine ⟨(u, ∫ x, φ x * g x ∂μ), mem_momentGraph_iff.mpr ⟨φ, hφF, hφu, rfl⟩, rfl, ?_⟩
    have hbd := (abs_le.mp (integral_randomized_mul_abs_le (hF φ hφF) hg)).1
    linarith [hz_lt.le]
  have hA_int_ne : (interior A).Nonempty := by
    refine ⟨(c, -B - 1), ?_⟩
    exact interior_mono hU_sub_A
      (mem_interior_iff_mem_nhds.mpr
        ((Metric.isOpen_ball.prod isOpen_Iio).mem_nhds
          ⟨Metric.mem_ball_self hr_pos, by simp only [mem_Iio]; linarith⟩))
  have hc_not_int : (c, yStar) ∉ interior A := by
    intro hmem
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
    have hpt : (c, yStar + ε / 2) ∈ Metric.ball (c, yStar) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      simp [abs_of_pos (half_pos hε_pos), half_lt_self hε_pos, hε_pos]
    obtain ⟨⟨u', y'⟩, hmem', hu', hy'⟩ := hε_sub hpt
    obtain ⟨φ, hφF, hφu, hφy⟩ := mem_momentGraph_iff.mp hmem'
    dsimp only at hu' hy' hφu hφy
    rw [hu'] at hφu
    have hle := hmax φ hφF hφu
    linarith
  obtain ⟨L, hL_ne, hL_max⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hA_conv hc_not_int hA_int_ne
  let α : Fin m → ℝ := fun i ↦ L (Pi.single i 1, 0)
  let β : ℝ := L (0, 1)
  have hL_eval : ∀ (u : Fin m → ℝ) (y : ℝ), L (u, y) = ∑ i, u i * α i + β * y := by
    intro u y
    have hdec : (u, y) = ∑ i, u i • (Pi.single i (1 : ℝ), (0 : ℝ)) + y • ((0 : Fin m → ℝ), 1) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
      · simp [Prod.snd_sum, smul_eq_mul]
    conv_lhs => rw [hdec, map_add, map_sum, map_smul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    · rw [smul_eq_mul, mul_comm]
  have hβ_nonneg : 0 ≤ β := by
    have hpt : (c, yStar - 1) ∈ A :=
      ⟨(c, yStar), mem_momentGraph_iff.mpr ⟨φStar, hφStar, hφc, rfl⟩, rfl, by linarith⟩
    have hle := hL_max (c, yStar - 1) hpt
    rw [hL_eval, hL_eval] at hle
    linarith
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβ_nonneg fun hβ0 ↦ ?_
    have hα_ne : ∃ i, α i ≠ 0 := by
      by_contra! hzero
      apply hL_ne
      refine ContinuousLinearMap.ext fun p ↦ ?_
      have h0 := hL_eval p.1 p.2
      simp only [hzero, mul_zero, Finset.sum_const_zero, ← hβ0, zero_mul, add_zero] at h0
      exact h0
    obtain ⟨i₀, hi₀⟩ := hα_ne
    have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr (fun h ↦ hi₀ (congrFun h i₀))
    let ε : ℝ := r / (2 * ‖α‖)
    have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
    have hu_mem : c + ε • α ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        hε_pos.le]
      calc ε * ‖α‖ = r / 2 := by simp [ε]; field_simp
        _ < r := half_lt_self hr_pos
    obtain ⟨φ, hφF, hφu⟩ := hr_sub hu_mem
    have hpt_A : (c + ε • α, ∫ x, φ x * g x ∂μ) ∈ A :=
      hS'_sub_A (mem_momentGraph_iff.mpr ⟨φ, hφF, hφu, rfl⟩)
    have hle := hL_max _ hpt_A
    rw [hL_eval, hL_eval, ← hβ0] at hle
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at hle
    have hsum : ∑ i, (c i + ε * α i) * α i = (∑ i, c i * α i) + ε * ∑ i, (α i) ^ 2 := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum] at hle
    have hsq_pos : 0 < ∑ i, (α i) ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg (α i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    linarith [mul_pos hε_pos hsq_pos]
  let k : Fin m → ℝ := fun i ↦ -(α i) / β
  refine ⟨k, fun q hqF ↦ ?_⟩
  have hpt_A : (momentVec μ h q, ∫ x, q x * g x ∂μ) ∈ A :=
    hS'_sub_A (mem_momentGraph_iff.mpr ⟨q, hqF, rfl, rfl⟩)
  have hle := hL_max _ hpt_A
  rw [hL_eval, hL_eval, ← hφc] at hle
  have hdiv : (∑ i, momentVec μ h q i * α i + β * ∫ x, q x * g x ∂μ) / β ≤
      (∑ i, momentVec μ h φStar i * α i + β * yStar) / β :=
    div_le_div_of_nonneg_right hle hβ_pos.le
  have hrew : ∀ (u : Fin m → ℝ) (y : ℝ),
      (∑ i, u i * α i + β * y) / β = y - ∑ i, k i * u i := fun u y ↦ by
    rw [add_div, mul_div_cancel_left₀ _ hβ_pos.ne', Finset.sum_div, add_comm, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [k, neg_div, mul_div_assoc, mul_comm]
  rw [hrew, hrew] at hdiv
  rw [integral_mul_sub_sum_eq (hF q hqF) hh hg k,
    integral_mul_sub_sum_eq (hF φStar hφStar) hh hg k]
  exact hdiv

/-- **Generalized Neyman–Pearson Existence Theorem (Lehmann–Romano 2005, Theorem 3.6.1(iv))**:
if `F` is a set of randomized tests whose `(h, g)`-moment graph `momentGraph μ F h g` is closed
and convex, and `c ∈ interior (momentImage μ F h)`, then there exist a test `φStar ∈ F`
satisfying `momentVec μ h φStar = c` and multipliers `k : Fin m → ℝ` such that `φStar`
maximizes `∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ` over all `q ∈ F`. -/
theorem generalizedNeymanPearson_exists {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {g : X → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    (hclosed : IsClosed (momentGraph μ F h g)) (hconv : Convex ℝ (momentGraph μ F h g))
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ F h)) :
    ∃ φStar ∈ F, ∃ k : Fin m → ℝ, momentVec μ h φStar = c ∧
      ∀ q ∈ F, ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
        ∫ x, φStar x * (g x - ∑ i, k i * h i x) ∂μ := by
  let S' := momentGraph μ F h g
  let slice : Set ℝ := {y : ℝ | (c, y) ∈ S'}
  have hslice_ne : slice.Nonempty := by
    obtain ⟨φ, hφF, hφc⟩ := interior_subset hc
    exact ⟨∫ x, φ x * g x ∂μ, mem_momentGraph_iff.mpr ⟨φ, hφF, hφc, rfl⟩⟩
  have hslice_closed : IsClosed slice :=
    hclosed.preimage (continuous_const.prodMk continuous_id)
  have hslice_bdd : slice ⊆ Icc (-(∫ x, |g x| ∂μ)) (∫ x, |g x| ∂μ) := by
    intro y hy
    obtain ⟨φ, hφF, -, hφy⟩ := mem_momentGraph_iff.mp hy
    dsimp only at hφy
    rw [← hφy]
    exact abs_le.mp (integral_randomized_mul_abs_le (hF φ hφF) hg)
  have hslice_compact : IsCompact slice :=
    isCompact_Icc.of_isClosed_subset hslice_closed hslice_bdd
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := hslice_compact.exists_isMaxOn hslice_ne continuousOn_id
  obtain ⟨φStar, hφStar, hφc, hφy⟩ := mem_momentGraph_iff.mp hyStar_mem
  dsimp only at hφy
  have hmax_slice : ∀ q ∈ F, momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, φStar x * g x ∂μ := by
    intro q hq hqc
    have hmem : ∫ x, q x * g x ∂μ ∈ slice := mem_momentGraph_iff.mpr ⟨q, hq, hqc, rfl⟩
    have hle : id (∫ x, q x * g x ∂μ) ≤ id yStar := hyStar_max hmem
    simpa only [id_eq, hφy] using hle
  obtain ⟨k, hk⟩ :=
    exists_multipliers_of_isMaxOn_slice hF hh hg hconv hc hφStar hφc hmax_slice
  exact ⟨φStar, hφStar, k, hφc, hk⟩

/-- **Generalized Neyman–Pearson Multiplier Characterization (Lehmann–Romano 2005, Theorem
3.6.1(ii),(iv))**: when `momentGraph μ F h g` is convex and `c ∈ interior (momentImage μ F h)`,
a feasible test `φStar ∈ F` with `momentVec μ h φStar = c` maximizes `∫ x, q x * g x ∂μ` over
`{q ∈ F | momentVec μ h q = c}` if and only if there exist multipliers `k : Fin m → ℝ` such that
`φStar` maximizes `∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ` over all `q ∈ F`. -/
theorem isMaxOn_momentObjective_iff_exists_multipliers {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {g : X → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    (hconv : Convex ℝ (momentGraph μ F h g))
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ F h))
    {φStar : X → ℝ} (hφStar : φStar ∈ F) (hφc : momentVec μ h φStar = c) :
    (∀ q ∈ F, momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, φStar x * g x ∂μ) ↔
      ∃ k : Fin m → ℝ, ∀ q ∈ F,
        ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
          ∫ x, φStar x * (g x - ∑ i, k i * h i x) ∂μ := by
  constructor
  · exact exists_multipliers_of_isMaxOn_slice hF hh hg hconv hc hφStar hφc
  · rintro ⟨k, hk⟩
    exact generalizedNeymanPearson_sufficiency hF hh hg hφStar hφc k hk

/-- **Pointwise Optimality Over All Randomized Tests**: for an integrable weight `w : X → ℝ`, a
randomized test `φStar` maximizes `∫ x, q x * w x ∂μ` over all randomized tests if and only if
for `μ`-almost every `x`, `w x > 0 → φStar x = 1` and `w x < 0 → φStar x = 0`. -/
theorem isMaxOn_integral_mul_isRandomizedTest_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w φStar : X → ℝ} (hw : Integrable w μ) (hφ : IsRandomizedTest φStar) :
    (∀ q : X → ℝ, IsRandomizedTest q → ∫ x, q x * w x ∂μ ≤ ∫ x, φStar x * w x ∂μ) ↔
      ∀ᵐ x ∂μ, (0 < w x → φStar x = 1) ∧ (w x < 0 → φStar x = 0) := by
  constructor
  · intro hmax
    let w' : X → ℝ := hw.aestronglyMeasurable.mk w
    have hw_ae : w =ᵐ[μ] w' := hw.aestronglyMeasurable.ae_eq_mk
    have hw'_meas : Measurable w' := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let qUp : X → ℝ := fun x ↦ if 0 < w' x then 1 else φStar x
    let qDn : X → ℝ := fun x ↦ if w' x < 0 then 0 else φStar x
    have hqUp : IsRandomizedTest qUp := by
      refine isRandomizedTest_iff.mpr ⟨Measurable.ite (measurableSet_lt measurable_const hw'_meas)
        measurable_const hφ.measurable, fun x ↦ ?_⟩
      dsimp only [qUp]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hφ.mem_Icc x
    have hqDn : IsRandomizedTest qDn := by
      refine isRandomizedTest_iff.mpr ⟨Measurable.ite (measurableSet_lt hw'_meas measurable_const)
        measurable_const hφ.measurable, fun x ↦ ?_⟩
      dsimp only [qDn]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hφ.mem_Icc x
    have hint_diffUp : Integrable (fun x ↦ (qUp x - φStar x) * w x) μ :=
      ((integrable_randomized_mul hqUp hw).sub (integrable_randomized_mul hφ hw)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hnonneg_Up : ∀ᵐ x ∂μ, 0 ≤ (qUp x - φStar x) * w x := by
      filter_upwards [hw_ae] with x hwx
      dsimp only [qUp]
      split_ifs with hp
      · have hpos : 0 < w x := by rw [hwx]; exact hp
        exact mul_nonneg (sub_nonneg.mpr (hφ.le_one x)) hpos.le
      · simp
    have hle_Up : ∫ x, (qUp x - φStar x) * w x ∂μ ≤ 0 := by
      have h1 := hmax qUp hqUp
      rw [show (fun x ↦ (qUp x - φStar x) * w x) = (fun x ↦ qUp x * w x - φStar x * w x) by
        ext x; ring, integral_sub (integrable_randomized_mul hqUp hw)
        (integrable_randomized_mul hφ hw)]
      linarith
    have hzero_Up : (fun x ↦ (qUp x - φStar x) * w x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_Up hint_diffUp).mp
        (le_antisymm hle_Up (integral_nonneg_of_ae hnonneg_Up))
    have hint_diffDn : Integrable (fun x ↦ (qDn x - φStar x) * w x) μ :=
      ((integrable_randomized_mul hqDn hw).sub (integrable_randomized_mul hφ hw)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hnonneg_Dn : ∀ᵐ x ∂μ, 0 ≤ (qDn x - φStar x) * w x := by
      filter_upwards [hw_ae] with x hwx
      dsimp only [qDn]
      split_ifs with hn
      · have hneg : w x < 0 := by rw [hwx]; exact hn
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hφ.nonneg x]) hneg.le
      · simp
    have hle_Dn : ∫ x, (qDn x - φStar x) * w x ∂μ ≤ 0 := by
      have h1 := hmax qDn hqDn
      rw [show (fun x ↦ (qDn x - φStar x) * w x) = (fun x ↦ qDn x * w x - φStar x * w x) by
        ext x; ring, integral_sub (integrable_randomized_mul hqDn hw)
        (integrable_randomized_mul hφ hw)]
      linarith
    have hzero_Dn : (fun x ↦ (qDn x - φStar x) * w x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_Dn hint_diffDn).mp
        (le_antisymm hle_Dn (integral_nonneg_of_ae hnonneg_Dn))
    filter_upwards [hw_ae, hzero_Up, hzero_Dn] with x hwx hzUp hzDn
    dsimp only [Pi.zero_apply] at hzUp hzDn
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have hp' : 0 < w' x := hwx ▸ hpos
      simp only [qUp, ite_eq_left, hp'] at hzUp
      rcases mul_eq_zero.mp hzUp with hsub | hw0
      · linarith
      · exact absurd hw0 hpos.ne'
    · have hn' : w' x < 0 := hwx ▸ hneg
      simp only [qDn, ite_eq_left, hn'] at hzDn
      rcases mul_eq_zero.mp hzDn with hsub | hw0
      · linarith
      · exact absurd hw0 hneg.ne
  · intro hae q hq
    refine integral_mono_ae (integrable_randomized_mul hq hw) (integrable_randomized_mul hφ hw) ?_
    filter_upwards [hae] with x ⟨hxpos, hxneg⟩
    rcases lt_trichotomy (w x) 0 with hneg | hz | hpos
    · rw [hxneg hneg]
      exact mul_le_mul_of_nonpos_right (hq.nonneg x) hneg.le
    · simp [hz]
    · rw [hxpos hpos]
      exact mul_le_mul_of_nonneg_right (hq.le_one x) hpos.le

end GeneralizedNeymanPearson

/-! ### Convexity and Closedness of Moment Graphs -/

section MomentGraphProperties

/-- Convexity of the collection of all randomized tests `{φ : X → ℝ | IsRandomizedTest φ}`. -/
theorem convex_isRandomizedTest {X : Type*} [MeasurableSpace X] :
    Convex ℝ {φ : X → ℝ | IsRandomizedTest φ} := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine isRandomizedTest_iff.mpr
    ⟨(hφ₁.measurable.const_smul a).add (hφ₂.measurable.const_smul b), fun x ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hφ₁.nonneg x)) (mul_nonneg hb (hφ₂.nonneg x)), ?_⟩
  calc a * φ₁ x + b * φ₂ x ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hφ₁.le_one x) ha)
          (mul_le_mul_of_nonneg_left (hφ₂.le_one x) hb)
    _ = 1 := by linarith

/-- Convexity of the collection of all monotone randomized tests
`{φ : X → ℝ | IsMonotoneRandomizedTest φ}`. -/
theorem convex_isMonotoneRandomizedTest {X : Type*} [Preorder X] [MeasurableSpace X] :
    Convex ℝ {φ : X → ℝ | IsMonotoneRandomizedTest φ} := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine isMonotoneRandomizedTest_iff.mpr
    ⟨convex_isRandomizedTest hφ₁.isRandomizedTest hφ₂.isRandomizedTest ha hb hab, ?_⟩
  exact (hφ₁.monotone.const_mul ha).add (hφ₂.monotone.const_mul hb)

/-- Whenever `F` is a convex set of randomized tests, the moment graph `momentGraph μ F h g` is
convex. -/
theorem convex_momentGraph_of_convex {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {F : Set (X → ℝ)} {h : Fin m → X → ℝ} {g : X → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hF_conv : Convex ℝ F)
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    Convex ℝ (momentGraph μ F h g) := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  obtain ⟨φ₁, hφ₁, rfl⟩ := hp₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := hp₂
  let φ := a • φ₁ + b • φ₂
  have hφF : φ ∈ F := hF_conv hφ₁ hφ₂ ha hb hab
  refine ⟨φ, hφF, Prod.ext ?_ ?_⟩
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, momentVec_apply, smul_eq_mul, φ,
      Prod.fst_add, Prod.smul_fst]
    have hrew : (fun x ↦ (a * φ₁ x + b * φ₂ x) * h i x) =
        (fun x ↦ a * (φ₁ x * h i x) + b * (φ₂ x * h i x)) := by ext x; ring
    rw [hrew, integral_add ((integrable_randomized_mul (hF φ₁ hφ₁) (hh i)).const_mul a)
      ((integrable_randomized_mul (hF φ₂ hφ₂) (hh i)).const_mul b),
      integral_const_mul, integral_const_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ, Prod.snd_add, Prod.smul_snd]
    have hrew : (fun x ↦ (a * φ₁ x + b * φ₂ x) * g x) =
        (fun x ↦ a * (φ₁ x * g x) + b * (φ₂ x * g x)) := by ext x; ring
    rw [hrew, integral_add ((integrable_randomized_mul (hF φ₁ hφ₁) hg).const_mul a)
      ((integrable_randomized_mul (hF φ₂ hφ₂) hg).const_mul b),
      integral_const_mul, integral_const_mul]

/-- Closedness of the moment graph `momentGraph μ {φ | IsMonotoneRandomizedTest φ} h g` for
any Borel measure `μ` on `ℝ`. -/
theorem isClosed_momentGraph_isMonotoneRandomizedTest {m : ℕ}
    {μ : Measure ℝ} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    IsClosed (momentGraph μ {φ : ℝ → ℝ | IsMonotoneRandomizedTest φ} h g) := by
  refine isSeqClosed_iff_isClosed.mp fun s p hs hlim ↦ ?_
  have hmem : ∀ n, ∃ φ : ℝ → ℝ, IsMonotoneRandomizedTest φ ∧
      momentVec μ h φ = (s n).1 ∧ ∫ x, φ x * g x ∂μ = (s n).2 :=
    fun n ↦ mem_momentGraph_iff.mp (hs n)
  choose φ hφ_mem hφ_mom hφ_g using hmem
  obtain ⟨ψ, φ_lim, hψ_mono, hφ_lim_mono, hφ_lim_maps, hconv⟩ :=
    Monotone.exists_subseq_tendsto_of_mapsTo (fun n ↦ (hφ_mem n).monotone)
      (fun n x _ ↦ (hφ_mem n).isRandomizedTest.mem_Icc x)
  have hφ_lim_rand : IsMonotoneRandomizedTest φ_lim :=
    isMonotoneRandomizedTest_iff.mpr
      ⟨isRandomizedTest_iff.mpr ⟨hφ_lim_mono.measurable, fun x ↦ hφ_lim_maps (mem_univ x)⟩,
        hφ_lim_mono⟩
  have hlim_sub : Tendsto (fun k ↦ s (ψ k)) atTop (𝓝 p) := hlim.comp hψ_mono.tendsto_atTop
  have hconv_mom : ∀ i : Fin m,
      Tendsto (fun k ↦ ∫ x, φ (ψ k) x * h i x ∂μ) atTop
        (𝓝 (∫ x, φ_lim x * h i x ∂μ)) := fun i ↦ by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |h i x|)
      (fun k ↦ (integrable_randomized_mul
        (hφ_mem (ψ k)).isRandomizedTest (hh i)).aestronglyMeasurable)
      (hh i).abs (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [(hφ_mem (ψ k)).isRandomizedTest.nonneg x],
          (hφ_mem (ψ k)).isRandomizedTest.le_one x⟩)
    · exact (hconv x).mul_const (h i x)
  have hconv_g : Tendsto (fun k ↦ ∫ x, φ (ψ k) x * g x ∂μ) atTop
      (𝓝 (∫ x, φ_lim x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |g x|)
      (fun k ↦ (integrable_randomized_mul (hφ_mem (ψ k)).isRandomizedTest hg).aestronglyMeasurable)
      hg.abs (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [(hφ_mem (ψ k)).isRandomizedTest.nonneg x],
          (hφ_mem (ψ k)).isRandomizedTest.le_one x⟩)
    · exact (hconv x).mul_const (g x)
  refine mem_momentGraph_iff.mpr ⟨φ_lim, hφ_lim_rand, ?_, ?_⟩
  · ext i
    have h1i : Tendsto (fun k ↦ (s (ψ k)).1 i) atTop (𝓝 (p.1 i)) :=
      ((continuous_apply i).tendsto p.1).comp ((continuous_fst.tendsto p).comp hlim_sub)
    have h2i : Tendsto (fun k ↦ (s (ψ k)).1 i) atTop (𝓝 (∫ x, φ_lim x * h i x ∂μ)) := by
      simpa only [← fun k ↦ hφ_mom (ψ k), momentVec_apply] using hconv_mom i
    exact tendsto_nhds_unique h2i h1i
  · have h1 : Tendsto (fun k ↦ (s (ψ k)).2) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hlim_sub
    have h2 : Tendsto (fun k ↦ (s (ψ k)).2) atTop (𝓝 (∫ x, φ_lim x * g x ∂μ)) := by
      simpa only [← fun k ↦ hφ_g (ψ k)] using hconv_g
    exact tendsto_nhds_unique h2 h1

private lemma measurableSpace_real_eq_generateFrom_Iic_rat :
    (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range fun q : ℚ ↦ Iic (q : ℝ)) := by
  rw [BorelSpace.measurable_eq (α := ℝ)]
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [Real.borel_eq_generateFrom_Ioo_rat]
    refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
    simp only [mem_iUnion, mem_singleton_iff] at hS
    rcases hS with ⟨a, b, _, rfl⟩
    have hrew : Ioo (a : ℝ) (b : ℝ) =
        (⋃ q : {q : ℚ // q < b}, Iic (q.val : ℝ)) \ Iic (a : ℝ) := by
      ext x
      simp only [mem_Ioo, Set.mem_sdiff, mem_iUnion, mem_Iic, Subtype.exists, not_le]
      constructor
      · rintro ⟨hax, hxb⟩
        obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
        exact ⟨⟨q, Rat.cast_lt.mp hqb, hxq.le⟩, hax⟩
      · rintro ⟨⟨q, hqb, hxq⟩, hax⟩
        exact ⟨hax, hxq.trans_lt (Rat.cast_lt.mpr hqb)⟩
    rw [hrew]
    refine MeasurableSet.diff (MeasurableSet.iUnion fun q ↦ ?_) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨q.val, rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩
  · rintro _ ⟨q, rfl⟩
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact measurableSet_Iic

private lemma isPiSystem_range_Iic_rat :
    IsPiSystem (Set.range fun q : ℚ ↦ Iic (q : ℝ)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
  refine ⟨min a b, ?_⟩
  dsimp only
  rw [Iic_inter_Iic, Rat.cast_min]

private lemma integrableOn_randomized {μ : Measure ℝ} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : IsRandomizedTest φ) (s : Set ℝ) : IntegrableOn φ s μ :=
  (hφ.integrable μ).integrableOn

private lemma tendsto_integral_mul_of_set_tendsto {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (hu : ∀ k, IsRandomizedTest (u k)) (hv : IsRandomizedTest v)
    (hset : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun k ↦ ∫ x in s, u k x ∂μ) atTop (𝓝 (∫ x in s, v x ∂μ)))
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k ↦ ∫ x, u k x * f x ∂μ) atTop (𝓝 (∫ x, v x * f x ∂μ)) := by
  have hsimple : ∀ s : SimpleFunc ℝ ℝ,
      Tendsto (fun k ↦ ∫ x, u k x * s x ∂μ) atTop (𝓝 (∫ x, v x * s x ∂μ)) := by
    intro s
    have hformula : ∀ φ : ℝ → ℝ, IsRandomizedTest φ →
        ∫ x, φ x * s x ∂μ = ∑ y ∈ s.range, y * ∫ x in s ⁻¹' {y}, φ x ∂μ := by
      intro φ hφ
      have hdecomp : (fun x ↦ φ x * s x) =
          fun x ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun x ↦ y * φ x) x := by
        ext x
        rw [Finset.sum_eq_single (s x)]
        · simp [mul_comm]
        · intro y _ hy
          simp [hy.symm]
        · intro hx
          exact absurd (SimpleFunc.mem_range_self s x) hx
      rw [hdecomp, integral_finsetSum]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [integral_indicator (s.measurableSet_fiber y), integral_const_mul]
      · intro y _
        exact ((hφ.integrable μ).const_mul y).indicator (s.measurableSet_fiber y)
    have hsum : Tendsto (fun k ↦ ∑ y ∈ s.range, y * ∫ x in s ⁻¹' {y}, u k x ∂μ) atTop
        (𝓝 (∑ y ∈ s.range, y * ∫ x in s ⁻¹' {y}, v x ∂μ)) :=
      tendsto_finsetSum _ fun y _ ↦ tendsto_const_nhds.mul (hset _ (s.measurableSet_fiber y))
    simpa only [← fun k ↦ hformula (u k) (hu k), ← hformula v hv] using hsum
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmemLp : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  obtain ⟨s, hs_norm, hs_memLp⟩ :=
    hmemLp.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 3)).ne'
  have hs_int : Integrable (s : ℝ → ℝ) μ := memLp_one_iff_integrable.mp hs_memLp
  have hdiff_int : Integrable (fun x ↦ |f x - s x|) μ := (hf.sub hs_int).abs
  have heLp_eq : eLpNorm (f - ⇑s) 1 μ = ENNReal.ofReal (∫ x, |f x - s x| ∂μ) := by
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm (hf.sub hs_int).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun x ↦ abs_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    simp [Real.eNorm_eq_ofReal_abs]
  have hint_sub : ∫ x, |f x - s x| ∂μ < ε / 3 := by
    rw [heLp_eq] at hs_norm
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs_norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsimple s) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hbound : ∀ φ : ℝ → ℝ, IsRandomizedTest φ →
      |∫ x, φ x * f x ∂μ - ∫ x, φ x * s x ∂μ| ≤ ∫ x, |f x - s x| ∂μ := by
    intro φ hφ
    rw [← integral_sub (integrable_randomized_mul hφ hf) (integrable_randomized_mul hφ hs_int)]
    calc |∫ x, (φ x * f x - φ x * s x) ∂μ|
        ≤ ∫ x, |φ x * f x - φ x * s x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, |f x - s x| ∂μ := by
          refine integral_mono ((integrable_randomized_mul hφ hf).sub
            (integrable_randomized_mul hφ hs_int)).abs hdiff_int fun x ↦ ?_
          rw [show φ x * f x - φ x * s x = φ x * (f x - s x) by ring, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hφ.nonneg x], hφ.le_one x⟩)
  have h1 := hbound (u k) (hu k)
  have h2 := hbound v hv
  have h3 : |∫ x, u k x * s x ∂μ - ∫ x, v x * s x ∂μ| < ε / 3 := by
    simpa only [Real.dist_eq] using hN k hk
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ x, u k x * f x ∂μ) (∫ x, u k x * s x ∂μ) (∫ x, v x * f x ∂μ),
    abs_sub_le (∫ x, u k x * s x ∂μ) (∫ x, v x * s x ∂μ) (∫ x, v x * f x ∂μ),
    abs_sub_comm (∫ x, v x * s x ∂μ) (∫ x, v x * f x ∂μ)]

/-- Closedness of the moment graph `momentGraph μ {φ | IsRandomizedTest φ} h g` for any finite
measure `μ` on `ℝ`. -/
theorem isClosed_momentGraph_isRandomizedTest {m : ℕ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    IsClosed (momentGraph μ {φ : ℝ → ℝ | IsRandomizedTest φ} h g) := by
  refine isSeqClosed_iff_isClosed.mp fun s p hs hlim ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hs0 : ∀ n, s n = (0, 0) := fun n ↦ by
      obtain ⟨φ, -, h1, h2⟩ := mem_momentGraph_iff.mp (hs n)
      ext i <;> simp [← h1, ← h2]
    have hp0 : p = (0, 0) :=
      tendsto_nhds_unique hlim
        ((tendsto_const_nhds (x := ((0 : Fin m → ℝ), (0 : ℝ)))).congr fun n ↦ (hs0 n).symm)
    refine mem_momentGraph_iff.mpr ⟨0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · ext i; simp [hp0]
    · simp [hp0]
  have hμ_ne0 : μ univ ≠ 0 := fun h0 ↦ hμ0 (Measure.measure_univ_eq_zero.mp h0)
  have hM_pos : 0 < μ.real univ := ENNReal.toReal_pos hμ_ne0 (measure_ne_top μ univ)
  let M : ℝ := μ.real univ
  let ν : Measure ℝ := (μ univ)⁻¹ • μ
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, ENNReal.inv_mul_cancel hμ_ne0 (measure_ne_top μ univ)]
  have hFμ_eq : ∀ t : ℝ, μ.real (Iic t) = M * cdf ν t := fun t ↦ by
    have hM_ne : (μ univ).toReal ≠ 0 := hM_pos.ne'
    rw [cdf_eq_real]
    simp only [M, ν, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    field_simp [hM_ne]
  have hmem : ∀ n, ∃ φ : ℝ → ℝ, IsRandomizedTest φ ∧
      momentVec μ h φ = (s n).1 ∧ ∫ x, φ x * g x ∂μ = (s n).2 :=
    fun n ↦ mem_momentGraph_iff.mp (hs n)
  choose φ hφ_mem hφ_mom hφ_g using hmem
  let G : ℕ → ℝ → ℝ := fun n t ↦ ∫ x in Iic t, φ n x ∂μ
  have hG_mono : ∀ n, Monotone (G n) := fun n a b hab ↦
    setIntegral_mono_set (integrableOn_randomized (hφ_mem n) _)
      (ae_of_all _ fun x ↦ (hφ_mem n).nonneg x) (Eventually.of_forall (Iic_subset_Iic.mpr hab))
  have hG_maps : ∀ n, MapsTo (G n) univ (Icc 0 M) := fun n t _ ↦ by
    refine ⟨setIntegral_nonneg measurableSet_Iic fun x _ ↦ (hφ_mem n).nonneg x, ?_⟩
    calc ∫ x in Iic t, φ n x ∂μ
        ≤ ∫ _ in Iic t, (1 : ℝ) ∂μ :=
          setIntegral_mono_on (integrableOn_randomized (hφ_mem n) _)
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iic
            fun x _ ↦ (hφ_mem n).le_one x
      _ = μ.real (Iic t) := by simp
      _ ≤ M := measureReal_mono (subset_univ _)
  obtain ⟨ψ, G_lim, hψ_mono, hG_lim_mono, hG_lim_maps, hG_conv⟩ :=
    Monotone.exists_subseq_tendsto_of_mapsTo hG_mono hG_maps
  have hG_diff_le : ∀ (n : ℕ) {a b : ℝ}, a ≤ b →
      G n b - G n a ≤ μ.real (Iic b) - μ.real (Iic a) := fun n {a b} hab ↦ by
    have hunion : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
    have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
    have hsplit : G n b = G n a + ∫ x in Ioc a b, φ n x ∂μ := by
      dsimp only [G]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (integrableOn_randomized (hφ_mem n) _) (integrableOn_randomized (hφ_mem n) _)]
    have hm_split : μ.real (Iic b) = μ.real (Iic a) + μ.real (Ioc a b) := by
      rw [hunion, measureReal_union hdisj measurableSet_Ioc]
    have hint_le : ∫ x in Ioc a b, φ n x ∂μ ≤ μ.real (Ioc a b) := by
      calc ∫ x in Ioc a b, φ n x ∂μ
          ≤ ∫ _ in Ioc a b, (1 : ℝ) ∂μ :=
            setIntegral_mono_on (integrableOn_randomized (hφ_mem n) _)
              (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioc
              fun x _ ↦ (hφ_mem n).le_one x
        _ = μ.real (Ioc a b) := by simp
    linarith
  have hG_lim_diff_le : ∀ {a b : ℝ}, a ≤ b →
      G_lim b - G_lim a ≤ μ.real (Iic b) - μ.real (Iic a) := fun {a b} hab ↦
    le_of_tendsto ((hG_conv b).sub (hG_conv a))
      (Eventually.of_forall fun k ↦ hG_diff_le (ψ k) hab)
  have hG_lim_le_F : ∀ t : ℝ, 0 ≤ G_lim t ∧ G_lim t ≤ μ.real (Iic t) := fun t ↦ by
    refine ⟨(hG_lim_maps (mem_univ t)).1,
      le_of_tendsto (hG_conv t) (Eventually.of_forall fun k ↦ ?_)⟩
    calc G (ψ k) t ≤ ∫ _ in Iic t, (1 : ℝ) ∂μ :=
          setIntegral_mono_on (integrableOn_randomized (hφ_mem (ψ k)) _)
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iic
            fun x _ ↦ (hφ_mem (ψ k)).le_one x
      _ = μ.real (Iic t) := by simp
  have hFμ_rc : ∀ t : ℝ, ContinuousWithinAt (fun x ↦ μ.real (Iic x)) (Ici t) t := fun t ↦ by
    have heq : (fun x ↦ μ.real (Iic x)) = fun x ↦ M * cdf ν x := funext hFμ_eq
    rw [heq]
    exact continuousWithinAt_const.mul ((cdf ν).right_continuous t)
  let G_sf : StieltjesFunction ℝ :=
    { toFun := G_lim
      mono' := hG_lim_mono
      right_continuous' := fun t ↦ by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ G_lim t)
          (h := fun x ↦ μ.real (Iic x) - μ.real (Iic t) + G_lim t)
          tendsto_const_nhds ?_ ?_ ?_
        · simpa only [sub_self, zero_add] using
            ((hFμ_rc t).tendsto.sub (tendsto_const_nhds (x := μ.real (Iic t)))).add_const
              (G_lim t)
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact hG_lim_mono hx
        · filter_upwards [self_mem_nhdsWithin] with x hx
          linarith [hG_lim_diff_le hx] }
  let H_sf : StieltjesFunction ℝ :=
    { toFun := fun t ↦ μ.real (Iic t) - G_lim t
      mono' := fun a b hab ↦ by linarith [hG_lim_diff_le hab]
      right_continuous' := fun t ↦ (hFμ_rc t).sub (G_sf.right_continuous t) }
  have hadd_sf : G_sf + H_sf = M.toNNReal • cdf ν := by
    ext t
    rw [add_apply, smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal M hM_pos.le,
      ← hFμ_eq t]
    change G_lim t + (μ.real (Iic t) - G_lim t) = μ.real (Iic t)
    ring
  have hmeas_add : G_sf.measure + H_sf.measure = μ := by
    have h1 : (G_sf + H_sf).measure = (M.toNNReal • cdf ν).measure := by rw [hadd_sf]
    rw [StieltjesFunction.measure_add, StieltjesFunction.measure_smul, measure_cdf] at h1
    rw [h1]
    ext s _
    simp only [smul_apply, ν, ENNReal.smul_def, smul_eq_mul]
    rw [← mul_assoc]
    have hcoe : (M.toNNReal : ℝ≥0∞) = μ univ := by
      rw [← ENNReal.coe_toNNReal (measure_ne_top μ univ)]
      congr 1
      ext
      simp [M, measureReal_def]
    rw [hcoe, ENNReal.mul_inv_cancel hμ_ne0 (measure_ne_top μ univ), one_mul]
  have hG_le_μ : G_sf.measure ≤ μ := by
    rw [← hmeas_add]
    exact Measure.le_add_right le_rfl
  have hG_ac : G_sf.measure ≪ μ := Measure.absolutelyContinuous_of_le hG_le_μ
  have hG_fin : IsFiniteMeasure G_sf.measure := isFiniteMeasure_of_le μ hG_le_μ
  have hG_bot : Tendsto G_sf atBot (𝓝 0) := by
    have hF_bot : Tendsto (fun t ↦ μ.real (Iic t)) atBot (𝓝 0) := by
      rw [show (fun t ↦ μ.real (Iic t)) = fun t ↦ M * cdf ν t from funext hFμ_eq]
      simpa using tendsto_const_nhds.mul (tendsto_cdf_atBot (μ := ν))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_bot
      (fun t ↦ (hG_lim_le_F t).1) (fun t ↦ (hG_lim_le_F t).2)
  have hG_meas_Iic : ∀ t : ℝ, G_sf.measure.real (Iic t) = G_lim t := fun t ↦ by
    rw [Measure.real, G_sf.measure_Iic hG_bot t, sub_zero]
    dsimp only [G_sf]
    exact ENNReal.toReal_ofReal (hG_lim_le_F t).1
  let φ_lim : ℝ → ℝ := fun x ↦ min 1 (G_sf.measure.rnDeriv μ x).toReal
  have hφ_lim_rand : IsRandomizedTest φ_lim := by
    refine isRandomizedTest_iff.mpr
      ⟨measurable_const.min (Measure.measurable_rnDeriv G_sf.measure μ).ennreal_toReal,
        fun x ↦ ?_⟩
    exact ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
  have hφ_lim_ae : φ_lim =ᵐ[μ] fun x ↦ (G_sf.measure.rnDeriv μ x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hG_le_μ] with x hx
    have hto : (G_sf.measure.rnDeriv μ x).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top hx |>.trans_eq ENNReal.toReal_one
    exact min_eq_right hto
  have hφ_lim_set : ∀ s : Set ℝ, MeasurableSet s →
      ∫ x in s, φ_lim x ∂μ = G_sf.measure.real s := fun s hs_meas ↦ by
    calc ∫ x in s, φ_lim x ∂μ
        = ∫ x in s, (G_sf.measure.rnDeriv μ x).toReal ∂μ :=
          setIntegral_congr_ae hs_meas (hφ_lim_ae.mono fun x hx _ ↦ hx)
      _ = ∫ x, s.indicator (fun x ↦ (G_sf.measure.rnDeriv μ x).toReal) x ∂μ :=
          (integral_indicator hs_meas).symm
      _ = ∫ x, (G_sf.measure.rnDeriv μ x).toReal * s.indicator (1 : ℝ → ℝ) x ∂μ := by
          congr 1 with x
          by_cases hx : x ∈ s <;> simp [hx]
      _ = ∫ x, s.indicator (1 : ℝ → ℝ) x ∂G_sf.measure :=
          integral_toReal_rnDeriv_mul hG_ac
      _ = G_sf.measure.real s := integral_indicator_one hs_meas
  have hIic_conv : ∀ t : ℝ,
      Tendsto (fun k ↦ ∫ x in Iic t, φ (ψ k) x ∂μ) atTop (𝓝 (∫ x in Iic t, φ_lim x ∂μ)) :=
    fun t ↦ by
      rw [hφ_lim_set (Iic t) measurableSet_Iic, hG_meas_Iic t]
      exact hG_conv t
  have huniv_conv :
      Tendsto (fun k ↦ ∫ x, φ (ψ k) x ∂μ) atTop (𝓝 (∫ x, φ_lim x ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hF_top : Tendsto (fun t ↦ M - μ.real (Iic t)) atTop (𝓝 0) := by
      have heq : (fun t ↦ M - μ.real (Iic t)) = fun t ↦ M * (1 - cdf ν t) := by
        ext t; rw [hFμ_eq t]; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := M)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (μ := ν)))
    obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hF_top (ε / 3) (by positivity)
    have hIoi_lt : μ.real (Ioi t) < ε / 3 := by
      have hreal : μ.real (Ioi t) = M - μ.real (Iic t) := by
        rw [← compl_Iic, measureReal_compl measurableSet_Iic]
      rw [hreal]
      have hnonneg : 0 ≤ M - μ.real (Iic t) := hreal ▸ measureReal_nonneg
      have := ht t le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at this
      exact this
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hIic_conv t) (ε / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsplit : ∀ u : ℝ → ℝ, IsRandomizedTest u →
        ∫ x, u x ∂μ = (∫ x in Iic t, u x ∂μ) + ∫ x in Ioi t, u x ∂μ := fun u hu ↦ by
      rw [← compl_Iic]
      exact (integral_add_compl measurableSet_Iic (hu.integrable μ)).symm
    have hIoi_bound : ∀ u : ℝ → ℝ, IsRandomizedTest u →
        |∫ x in Ioi t, u x ∂μ| ≤ μ.real (Ioi t) := fun u hu ↦ by
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hu.nonneg x)]
      calc ∫ x in Ioi t, u x ∂μ
          ≤ ∫ _ in Ioi t, (1 : ℝ) ∂μ :=
            setIntegral_mono_on (integrableOn_randomized hu _)
              (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioi
              fun x _ ↦ hu.le_one x
        _ = μ.real (Ioi t) := by simp
    rw [Real.dist_eq, hsplit (φ (ψ k)) (hφ_mem (ψ k)), hsplit φ_lim hφ_lim_rand]
    rw [show (∫ x in Iic t, φ (ψ k) x ∂μ) + ∫ x in Ioi t, φ (ψ k) x ∂μ -
        ((∫ x in Iic t, φ_lim x ∂μ) + ∫ x in Ioi t, φ_lim x ∂μ) =
        (∫ x in Iic t, φ (ψ k) x ∂μ - ∫ x in Iic t, φ_lim x ∂μ) +
        (∫ x in Ioi t, φ (ψ k) x ∂μ - ∫ x in Ioi t, φ_lim x ∂μ) by ring]
    have h1 := hN k hk
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_le (∫ x in Ioi t, φ (ψ k) x ∂μ) 0 (∫ x in Ioi t, φ_lim x ∂μ)
    simp only [sub_zero, zero_sub, abs_neg] at h2
    linarith [abs_add_le (∫ x in Iic t, φ (ψ k) x ∂μ - ∫ x in Iic t, φ_lim x ∂μ)
        (∫ x in Ioi t, φ (ψ k) x ∂μ - ∫ x in Ioi t, φ_lim x ∂μ),
      hIoi_bound (φ (ψ k)) (hφ_mem (ψ k)), hIoi_bound φ_lim hφ_lim_rand]
  have hset_conv : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun k ↦ ∫ x in s, φ (ψ k) x ∂μ) atTop (𝓝 (∫ x in s, φ_lim x ∂μ)) := by
    intro s hs_meas
    refine MeasurableSpace.induction_on_inter measurableSpace_real_eq_generateFrom_Iic_rat
      isPiSystem_range_Iic_rat (C := fun s _ ↦
        Tendsto (fun k ↦ ∫ x in s, φ (ψ k) x ∂μ) atTop (𝓝 (∫ x in s, φ_lim x ∂μ)))
      ?_ ?_ ?_ ?_ s hs_meas
    · simp
    · rintro _ ⟨q, rfl⟩
      exact hIic_conv q
    · intro A hA ihA
      have hsub : ∀ u : ℝ → ℝ, IsRandomizedTest u →
          ∫ x in Aᶜ, u x ∂μ = (∫ x, u x ∂μ) - ∫ x in A, u x ∂μ := fun u hu ↦ by
        linarith [integral_add_compl hA (hu.integrable μ)]
      simp only [fun k ↦ hsub (φ (ψ k)) (hφ_mem (ψ k)), hsub φ_lim hφ_lim_rand]
      exact huniv_conv.sub ihA
    · intro f hf_disj hf_meas ihf
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcov : Tendsto (fun N : ℕ ↦ μ.real (⋃ i ∈ Finset.range N, f i)) atTop
          (𝓝 (μ.real (⋃ i, f i))) := by
        have ht1 := tendsto_measure_iUnion_atTop (μ := μ)
          (s := fun N : ℕ ↦ ⋃ i ∈ Finset.range N, f i) fun a b hab ↦
            biUnion_subset_biUnion_left (Finset.range_mono hab)
        have hbi : ⋃ N : ℕ, ⋃ i ∈ Finset.range N, f i = ⋃ i, f i := by
          ext x
          simp only [mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
        rw [hbi] at ht1
        exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht1
      obtain ⟨N, hN_meas⟩ := Metric.tendsto_atTop.mp hcov (ε / 3) (by positivity)
      let B : Set ℝ := ⋃ i ∈ Finset.range N, f i
      let T : Set ℝ := (⋃ i, f i) \ B
      have hB_meas : MeasurableSet B := Finset.measurableSet_biUnion _ fun i _ ↦ hf_meas i
      have hT_meas : MeasurableSet T := (MeasurableSet.iUnion hf_meas).diff hB_meas
      have hB_sub : B ⊆ ⋃ i, f i := iUnion₂_subset fun i _ ↦ subset_iUnion f i
      have hdisj_BT : Disjoint B T := disjoint_sdiff_self_right
      have hunion_BT : B ∪ T = ⋃ i, f i := union_sdiff_cancel hB_sub
      have hT_lt : μ.real T < ε / 3 := by
        have hm : μ.real (⋃ i, f i) = μ.real B + μ.real T := by
          rw [← hunion_BT, measureReal_union hdisj_BT hT_meas
            (measure_ne_top μ B) (measure_ne_top μ T)]
        have h1 : |μ.real (⋃ i, f i) - μ.real B| < ε / 3 := by
          simpa only [Real.dist_eq, abs_sub_comm] using hN_meas N le_rfl
        have hnonneg : 0 ≤ μ.real (⋃ i, f i) - μ.real B := by
          linarith [measureReal_nonneg (μ := μ) (s := T)]
        rw [abs_of_nonneg hnonneg] at h1
        linarith
      have hB_conv :
          Tendsto (fun k ↦ ∫ x in B, φ (ψ k) x ∂μ) atTop (𝓝 (∫ x in B, φ_lim x ∂μ)) := by
        have hintB : ∀ u : ℝ → ℝ, IsRandomizedTest u →
            ∫ x in B, u x ∂μ = ∑ i ∈ Finset.range N, ∫ x in f i, u x ∂μ := fun u hu ↦
          integral_biUnion_finset (Finset.range N) (fun i _ ↦ hf_meas i)
            (fun i _ j _ hij ↦ hf_disj hij) (fun i _ ↦ integrableOn_randomized hu _)
        simp only [fun k ↦ hintB (φ (ψ k)) (hφ_mem (ψ k)), hintB φ_lim hφ_lim_rand]
        exact tendsto_finsetSum _ fun i _ ↦ ihf i
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hB_conv (ε / 3) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hsplit : ∀ u : ℝ → ℝ, IsRandomizedTest u →
          ∫ x in ⋃ i, f i, u x ∂μ = (∫ x in B, u x ∂μ) + ∫ x in T, u x ∂μ := fun u hu ↦ by
        rw [← hunion_BT, setIntegral_union hdisj_BT hT_meas
          (integrableOn_randomized hu _) (integrableOn_randomized hu _)]
      have hT_bound : ∀ u : ℝ → ℝ, IsRandomizedTest u →
          |∫ x in T, u x ∂μ| ≤ μ.real T := fun u hu ↦ by
        rw [abs_of_nonneg (setIntegral_nonneg hT_meas fun x _ ↦ hu.nonneg x)]
        calc ∫ x in T, u x ∂μ
            ≤ ∫ _ in T, (1 : ℝ) ∂μ :=
              setIntegral_mono_on (integrableOn_randomized hu _)
                (integrableOn_const (hs := measure_ne_top _ _)) hT_meas fun x _ ↦ hu.le_one x
          _ = μ.real T := by simp
      rw [Real.dist_eq, hsplit (φ (ψ k)) (hφ_mem (ψ k)), hsplit φ_lim hφ_lim_rand]
      rw [show (∫ x in B, φ (ψ k) x ∂μ) + ∫ x in T, φ (ψ k) x ∂μ -
          ((∫ x in B, φ_lim x ∂μ) + ∫ x in T, φ_lim x ∂μ) =
          (∫ x in B, φ (ψ k) x ∂μ - ∫ x in B, φ_lim x ∂μ) +
          (∫ x in T, φ (ψ k) x ∂μ - ∫ x in T, φ_lim x ∂μ) by ring]
      have h1 := hK k hk
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_le (∫ x in T, φ (ψ k) x ∂μ) 0 (∫ x in T, φ_lim x ∂μ)
      simp only [sub_zero, zero_sub, abs_neg] at h2
      linarith [abs_add_le (∫ x in B, φ (ψ k) x ∂μ - ∫ x in B, φ_lim x ∂μ)
          (∫ x in T, φ (ψ k) x ∂μ - ∫ x in T, φ_lim x ∂μ),
        hT_bound (φ (ψ k)) (hφ_mem (ψ k)), hT_bound φ_lim hφ_lim_rand]
  have hlim_sub : Tendsto (fun k ↦ s (ψ k)) atTop (𝓝 p) := hlim.comp hψ_mono.tendsto_atTop
  have hconv_mom : ∀ i : Fin m,
      Tendsto (fun k ↦ ∫ x, φ (ψ k) x * h i x ∂μ) atTop
        (𝓝 (∫ x, φ_lim x * h i x ∂μ)) := fun i ↦
    tendsto_integral_mul_of_set_tendsto (fun k ↦ hφ_mem (ψ k)) hφ_lim_rand hset_conv (hh i)
  have hconv_g :
      Tendsto (fun k ↦ ∫ x, φ (ψ k) x * g x ∂μ) atTop (𝓝 (∫ x, φ_lim x * g x ∂μ)) :=
    tendsto_integral_mul_of_set_tendsto (fun k ↦ hφ_mem (ψ k)) hφ_lim_rand hset_conv hg
  refine mem_momentGraph_iff.mpr ⟨φ_lim, hφ_lim_rand, ?_, ?_⟩
  · ext i
    have h1i : Tendsto (fun k ↦ (s (ψ k)).1 i) atTop (𝓝 (p.1 i)) :=
      ((continuous_apply i).tendsto p.1).comp ((continuous_fst.tendsto p).comp hlim_sub)
    have h2i : Tendsto (fun k ↦ (s (ψ k)).1 i) atTop (𝓝 (∫ x, φ_lim x * h i x ∂μ)) := by
      simpa only [← fun k ↦ hφ_mom (ψ k), momentVec_apply] using hconv_mom i
    exact tendsto_nhds_unique h2i h1i
  · have h1 : Tendsto (fun k ↦ (s (ψ k)).2) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hlim_sub
    have h2 : Tendsto (fun k ↦ (s (ψ k)).2) atTop (𝓝 (∫ x, φ_lim x * g x ∂μ)) := by
      simpa only [← fun k ↦ hφ_g (ψ k)] using hconv_g
    exact tendsto_nhds_unique h2 h1

end MomentGraphProperties

end ProbabilityTheory
