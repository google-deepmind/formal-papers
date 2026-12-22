module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.Moments.SubexponentialTails
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gauss-Divisible Probability Measures and Four-Moment Matching

Formalizes Gauss-divisible real probability measures, finite-order real and complex moment
matching, the strict fourth-moment gap under `≥ 3`-point support, the four-moment matching theorem
for Gauss-divisible laws with log-subexponential and stretched-exponential tails, the sharp
two-point support obstruction, quantitative short-time Ornstein–Uhlenbeck moment approximation, and
non-vacuity and sharpness witnesses.

## Main declarations

- Gauss-divisible laws & positivity: `ProbabilityTheory.IsGaussDivisibleMeasure`,
  `ProbabilityTheory.shortTimeGaussDivisibleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_shortTimeGaussDivisibleMeasure`,
  `ProbabilityTheory.isGaussDivisibleMeasure_shortTimeGaussDivisibleMeasure`,
  `ProbabilityTheory.IsGaussDivisibleMeasure.measure_pos_of_isOpen`,
  `ProbabilityTheory.IsGaussDivisibleMeasure.integral_pos_of_continuous_nonneg`,
  `ProbabilityTheory.IsGaussDivisibleMeasure.integral_sq_mul_sq_pos`.
- Real & complex moment matching: `ProbabilityTheory.MatchesRealMomentsUpTo`,
  `ProbabilityTheory.MatchesComplexMomentsUpTo`,
  `ProbabilityTheory.not_matchesComplexMomentsUpTo_zero_one`,
  `ProbabilityTheory.matchesComplexMomentsUpTo_iff_re_im_of_indepFun`.
- Support & fourth-moment gap: `ProbabilityTheory.HasSupportAtLeastThreePoints`,
  `ProbabilityTheory.one_add_sq_integral_cube_le_integral_pow_four`,
  `ProbabilityTheory.one_add_sq_integral_cube_lt_integral_pow_four`.
- Four-moment matching, obstruction & short-time approximation:
  `ProbabilityTheory.exists_gaussDivisible_matchesRealMomentsUpTo_four`,
  `ProbabilityTheory.not_matchesRealMomentsUpTo_four_of_isGaussDivisibleMeasure_of_ae_eq_or`,
  `ProbabilityTheory.matchesRealMomentsUpTo_two_shortTimeGaussDivisibleMeasure`,
  `ProbabilityTheory.exists_shortTimeGaussDivisibleMeasure_moment_approx_four`.
- Witnesses: `ProbabilityTheory.symmetricThreePointMeasure`,
  `ProbabilityTheory.hasSupportAtLeastThreePoints_symmetricThreePointMeasure`,
  `ProbabilityTheory.not_isGaussDivisibleMeasure_symmetricThreePointMeasure`,
  `ProbabilityTheory.not_hasSupportAtLeastThreePoints_rademacherMeasure`,
  `ProbabilityTheory.not_matchesRealMomentsUpTo_four_rademacherMeasure_of_isGaussDivisibleMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Internal moment and Gaussian mixture helpers -/

private lemma integrable_pow_le_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun x : ℝ ↦ x ^ j) μ := by
  refine ((integrable_const (1 : ℝ)).add h4).mono'
    (continuous_pow j).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, show (0 : ℝ) ≤ x ^ 4 by positivity]
  · have hpow : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    linarith [pow_le_pow_right₀ hx.le hj]

private lemma integral_poly4 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) μ ∧
      ∫ x, (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) ∂μ =
        c₄ * (∫ x, x ^ 4 ∂μ) + c₃ * (∫ x, x ^ 3 ∂μ) +
          c₂ * (∫ x, x ^ 2 ∂μ) + c₁ * (∫ x, x ∂μ) + c₀ := by
  have h0 : Integrable (fun _ : ℝ ↦ c₀) μ := integrable_const c₀
  have h1 : Integrable (fun x : ℝ ↦ c₁ * x) μ := by
    simpa [pow_one] using (integrable_pow_le_four h4 (j := 1) (by decide)).const_mul c₁
  have h2 := (integrable_pow_le_four h4 (j := 2) (by decide)).const_mul c₂
  have h3 := (integrable_pow_le_four h4 (j := 3) (by decide)).const_mul c₃
  have h4c := h4.const_mul c₄
  have ha : Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3) μ := h4c.add h3
  have hb : Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2) μ := ha.add h2
  have hc : Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x) μ := hb.add h1
  refine ⟨hc.add h0, ?_⟩
  rw [integral_add hc h0, integral_add hb h1, integral_add ha h2, integral_add h4c h3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp

private lemma isProbabilityMeasure_mix3 {μ₀ μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p₀ • μ₀ + ENNReal.ofReal p₁ • μ₁ + ENNReal.ofReal p₂ • μ₂) := ⟨by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp₀ hp₁, ← ENNReal.ofReal_add (by linarith) hp₂, hsum,
    ENNReal.ofReal_one]⟩

private lemma integral_mix3 {μ₀ μ₁ μ₂ : Measure ℝ} {f : ℝ → ℝ}
    (hf₀ : Integrable f μ₀) (hf₁ : Integrable f μ₁) (hf₂ : Integrable f μ₂)
    {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    Integrable f (ENNReal.ofReal p₀ • μ₀ + ENNReal.ofReal p₁ • μ₁ + ENNReal.ofReal p₂ • μ₂) ∧
      ∫ x, f x ∂(ENNReal.ofReal p₀ • μ₀ + ENNReal.ofReal p₁ • μ₁ + ENNReal.ofReal p₂ • μ₂) =
        p₀ * (∫ x, f x ∂μ₀) + p₁ * (∫ x, f x ∂μ₁) + p₂ * (∫ x, f x ∂μ₂) := by
  have hi0 := hf₀.smul_measure (c := ENNReal.ofReal p₀) ENNReal.ofReal_ne_top
  have hi1 := hf₁.smul_measure (c := ENNReal.ofReal p₁) ENNReal.ofReal_ne_top
  have hi2 := hf₂.smul_measure (c := ENNReal.ofReal p₂) ENNReal.ofReal_ne_top
  refine ⟨(hi0.add_measure hi1).add_measure hi2, ?_⟩
  simp [integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂]

private lemma measureReal_mix3 {μ₀ μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (s : Set ℝ) :
    (ENNReal.ofReal p₀ • μ₀ + ENNReal.ofReal p₁ • μ₁ + ENNReal.ofReal p₂ • μ₂).real s =
      p₀ * μ₀.real s + p₁ * μ₁.real s + p₂ * μ₂.real s := by
  have hf : ∀ (r : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν], ENNReal.ofReal r * ν s ≠ ⊤ :=
    fun _ _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simp only [Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf p₀ μ₀, hf p₁ μ₁⟩) (hf p₂ μ₂),
    ENNReal.toReal_add (hf p₀ μ₀) (hf p₁ μ₁), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal hp₂]

private lemma map_add_dirac_prod_gaussianReal (c : ℝ) (v : ℝ≥0) :
    ((Measure.dirac c).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gaussianReal c v := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((by fun_prop : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2)) hs),
    lintegral_dirac]
  change gaussianReal 0 v ((fun y : ℝ ↦ c + y) ⁻¹' s) = gaussianReal c v s
  rw [← Measure.map_apply (by fun_prop) hs, gaussianReal_map_const_add, zero_add]

private lemma integral_pow_three_gaussianReal (c : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 3 ∂gaussianReal c v = c ^ 3 + 3 * c * (v : ℝ) := by
  have h3 : ∫ x, (x - c) ^ 3 ∂gaussianReal c v = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      centralMoment_id_two_mul_add_one_gaussianReal c v 1
  rw [show (fun x : ℝ ↦ (x - c) ^ 3) =
      fun x ↦ 0 * x ^ 4 + 1 * x ^ 3 + (-3 * c) * x ^ 2 + (3 * c ^ 2) * x + (-c ^ 3) by
        ext x; ring,
    (integral_poly4 (integrable_pow_gaussianReal c v 4) _ _ _ _ _).2,
    integral_sq_gaussianReal, integral_id_gaussianReal] at h3
  linarith

private lemma integral_pow_four_gaussianReal (c : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal c v = c ^ 4 + 6 * c ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
  have h4 := integral_sub_pow_four_gaussianReal c v
  rw [show (fun x : ℝ ↦ (x - c) ^ 4) =
      fun x ↦ 1 * x ^ 4 + (-4 * c) * x ^ 3 + (6 * c ^ 2) * x ^ 2 + (-4 * c ^ 3) * x + c ^ 4 by
        ext x; ring,
    (integral_poly4 (integrable_pow_gaussianReal c v 4) _ _ _ _ _).2,
    integral_pow_three_gaussianReal, integral_sq_gaussianReal, integral_id_gaussianReal] at h4
  linarith

private lemma gaussianReal_tail_abs_le (c : ℝ) (v : ℝ≥0) (u : ℝ) :
    (gaussianReal c v).real {x : ℝ | u ≤ |x|} ≤ 2 * exp (|c| + (v : ℝ) / 2) * exp (-u) := by
  have hside : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      (gaussianReal c v).real {x : ℝ | u ≤ sgn * x} ≤ exp (|c| + (v : ℝ) / 2) * exp (-u) := by
    intro sgn hsgn
    have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal c v) (X := fun x ↦ sgn * x) (t := 1) u
      zero_le_one (by simpa [one_mul] using integrable_exp_mul_gaussianReal (μ := c) (v := v) sgn)
    have hmgf : mgf (fun x ↦ sgn * x) (gaussianReal c v) 1 = exp (sgn * c + (v : ℝ) / 2) := by
      have hsq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      simpa [mgf, one_mul, hsq, mul_comm sgn c] using
        congrFun (mgf_id_gaussianReal (μ := c) (v := v)) sgn
    rw [hmgf] at h1
    refine h1.trans (by
      rw [← exp_add, ← exp_add]; refine exp_le_exp.mpr ?_
      rcases hsgn with rfl | rfl <;> linarith [le_abs_self c, neg_le_abs c])
  have hsub : {x : ℝ | u ≤ |x|} ⊆ {x : ℝ | u ≤ 1 * x} ∪ {x : ℝ | u ≤ (-1) * x} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, one_mul, neg_mul] at hx ⊢
    rcases le_total 0 x with h | h
    · left; rwa [abs_of_nonneg h] at hx
    · right; rwa [abs_of_nonpos h] at hx
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)])

/-! ### 1. Gauss-divisible real probability measures -/

section GaussDivisible

/-- A real measure `μ` is **Gauss-divisible** if it is the additive convolution of a real
probability measure `ν` with a nondegenerate centered Gaussian law `gaussianReal 0 v` (`v > 0`). -/
@[expose] def IsGaussDivisibleMeasure (μ : Measure ℝ) : Prop :=
  ∃ (v : ℝ≥0) (ν : Measure ℝ), 0 < v ∧ IsProbabilityMeasure ν ∧
    μ = (ν.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Definitional expansion of `IsGaussDivisibleMeasure`. -/
theorem isGaussDivisibleMeasure_def (μ : Measure ℝ) :
    IsGaussDivisibleMeasure μ = (∃ (v : ℝ≥0) (ν : Measure ℝ), 0 < v ∧ IsProbabilityMeasure ν ∧
      μ = (ν.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) := rfl

/-- Equivalence unfolding `IsGaussDivisibleMeasure`. -/
theorem isGaussDivisibleMeasure_iff (μ : Measure ℝ) :
    IsGaussDivisibleMeasure μ ↔ ∃ (v : ℝ≥0) (ν : Measure ℝ), 0 < v ∧ IsProbabilityMeasure ν ∧
      μ = (ν.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := Iff.rfl

/-- Every Gauss-divisible measure is a probability measure. -/
theorem IsGaussDivisibleMeasure.isProbabilityMeasure {μ : Measure ℝ}
    (hμ : IsGaussDivisibleMeasure μ) : IsProbabilityMeasure μ := by
  rcases hμ with ⟨v, ν, _, hν, rfl⟩
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Every nondegenerate real Gaussian law `gaussianReal m v` (`v > 0`) is Gauss-divisible. -/
theorem isGaussDivisibleMeasure_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    IsGaussDivisibleMeasure (gaussianReal m v) :=
  ⟨v, Measure.dirac m, hv, inferInstance, (map_add_dirac_prod_gaussianReal m v).symm⟩

/-- Ornstein–Uhlenbeck short-time Gaussian smoothing of `μ` at time `t ≥ 0`: the law of
`e^{-t/2} X + √(1 - e^{-t}) G` for independent `X ∼ μ` and `G ∼ N(0, 1)`. -/
@[expose] def shortTimeGaussDivisibleMeasure (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (μ.prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦ Real.exp (-t / 2) * p.1 + Real.sqrt (1 - Real.exp (-t)) * p.2)

/-- Definitional expansion of `shortTimeGaussDivisibleMeasure`. -/
theorem shortTimeGaussDivisibleMeasure_def (μ : Measure ℝ) (t : ℝ) :
    shortTimeGaussDivisibleMeasure μ t = (μ.prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ Real.exp (-t / 2) * p.1 + Real.sqrt (1 - Real.exp (-t)) * p.2) := rfl

/-- `shortTimeGaussDivisibleMeasure μ t` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_shortTimeGaussDivisibleMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (shortTimeGaussDivisibleMeasure μ t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- For `t > 0` and any probability measure `μ`, `shortTimeGaussDivisibleMeasure μ t` is
Gauss-divisible. -/
theorem isGaussDivisibleMeasure_shortTimeGaussDivisibleMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    IsGaussDivisibleMeasure (shortTimeGaussDivisibleMeasure μ t) := by
  have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  set v : ℝ≥0 := ⟨1 - Real.exp (-t), h1.le⟩
  refine ⟨v, μ.map (Real.exp (-t / 2) * ·), NNReal.coe_pos.mp h1,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance, ?_⟩
  have hg : (gaussianReal 0 1).map (Real.sqrt (1 - Real.exp (-t)) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; exact Real.sq_sqrt h1.le
  rw [shortTimeGaussDivisibleMeasure_def, ← hg,
    Measure.map_prod_map μ (gaussianReal 0 1) (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Every Gauss-divisible measure charges every nonempty open subset of `ℝ`. -/
theorem IsGaussDivisibleMeasure.measure_pos_of_isOpen {μ : Measure ℝ}
    (hμ : IsGaussDivisibleMeasure μ) {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < μ U := by
  rcases hμ with ⟨v, ν, hv, hν, rfl⟩
  have hpre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' U) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2)) hU.measurableSet
  rw [Measure.map_apply (by fun_prop) hU.measurableSet, Measure.prod_apply hpre]
  have hpos : ∀ x : ℝ,
      0 < gaussianReal 0 v (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' U)) := fun x ↦ by
    rcases hne with ⟨u, hu⟩
    have hvol : 0 < volume (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' U)) :=
      (hU.preimage (continuous_const.add continuous_id)).measure_pos volume
        ⟨u - x, by simpa [Set.mem_preimage, add_sub_cancel] using hu⟩
    by_contra h0
    exact hvol.ne' (gaussianReal_absolutelyContinuous' (μ := 0) hv.ne'
      (le_antisymm (not_lt.mp h0) bot_le))
  have hsupp : Function.support (fun x : ℝ ↦
      gaussianReal 0 v (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' U))) = Set.univ := by
    ext x; simp [(hpos x).ne']
  rw [lintegral_pos_iff_support (measurable_measure_prodMk_left hpre), hsupp, measure_univ]
  exact zero_lt_one

/-- Every nonzero nonnegative continuous integrable function has strictly positive integral against
any Gauss-divisible measure. -/
theorem IsGaussDivisibleMeasure.integral_pos_of_continuous_nonneg {μ : Measure ℝ}
    (hμ : IsGaussDivisibleMeasure μ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) {x₀ : ℝ} (hx₀ : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg hf_nonneg hf_int]
  exact (hμ.measure_pos_of_isOpen (isOpen_lt continuous_const hf_cont) ⟨x₀, hx₀⟩).trans_le
    (measure_mono fun _ hx ↦ ne_of_gt hx)

/-- Every Gauss-divisible measure with finite fourth moment integrates `(x - a)^2 (x - b)^2`
strictly positively for all `a, b ∈ ℝ`. -/
theorem IsGaussDivisibleMeasure.integral_sq_mul_sq_pos {μ : Measure ℝ}
    (hμ : IsGaussDivisibleMeasure μ) (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (a b : ℝ) :
    0 < ∫ x, (x - a) ^ 2 * (x - b) ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have heq : (fun x : ℝ ↦ (x - a) ^ 2 * (x - b) ^ 2) = fun x : ℝ ↦
      1 * x ^ 4 + (-2 * (a + b)) * x ^ 3 + (a ^ 2 + 4 * a * b + b ^ 2) * x ^ 2 +
        (-2 * a * b * (a + b)) * x + (a * b) ^ 2 := by ext x; ring
  refine hμ.integral_pos_of_continuous_nonneg (by fun_prop) (fun _ ↦ by positivity)
    (heq ▸ (integral_poly4 h4 _ _ _ _ _).1) (x₀ := max a b + 1) ?_
  have ha : 0 < max a b + 1 - a := by linarith [le_max_left a b]
  have hb : 0 < max a b + 1 - b := by linarith [le_max_right a b]
  positivity

end GaussDivisible

/-! ### 2. Real and complex moment matching up to order `k` -/

section MomentMatching

/-- Real measures `μ` and `ν` **match real moments up to order `k`** if `∫ x^j dμ = ∫ x^j dν`
for all `j ≤ k`. Moment integrability is not included in this predicate (non-integrable Bochner
integrals default to `0`) and should be assumed separately by consumers. -/
@[expose] def MatchesRealMomentsUpTo (k : ℕ) (μ ν : Measure ℝ) : Prop :=
  ∀ j ≤ k, ∫ x, x ^ j ∂μ = ∫ x, x ^ j ∂ν

/-- Definitional expansion of `MatchesRealMomentsUpTo`. -/
theorem matchesRealMomentsUpTo_def (k : ℕ) (μ ν : Measure ℝ) :
    MatchesRealMomentsUpTo k μ ν = (∀ j ≤ k, ∫ x, x ^ j ∂μ = ∫ x, x ^ j ∂ν) := rfl

/-- Equivalence unfolding `MatchesRealMomentsUpTo`. -/
theorem matchesRealMomentsUpTo_iff (k : ℕ) (μ ν : Measure ℝ) :
    MatchesRealMomentsUpTo k μ ν ↔ ∀ j ≤ k, ∫ x, x ^ j ∂μ = ∫ x, x ^ j ∂ν := Iff.rfl

/-- Reflexivity of `MatchesRealMomentsUpTo`. -/
theorem MatchesRealMomentsUpTo.refl (k : ℕ) (μ : Measure ℝ) :
    MatchesRealMomentsUpTo k μ μ := fun _ _ ↦ rfl

/-- Symmetry of `MatchesRealMomentsUpTo`. -/
theorem MatchesRealMomentsUpTo.symm {k : ℕ} {μ ν : Measure ℝ}
    (h : MatchesRealMomentsUpTo k μ ν) : MatchesRealMomentsUpTo k ν μ := fun j hj ↦ (h j hj).symm

/-- Transitivity of `MatchesRealMomentsUpTo`. -/
theorem MatchesRealMomentsUpTo.trans {k : ℕ} {μ ν ρ : Measure ℝ}
    (h₁ : MatchesRealMomentsUpTo k μ ν) (h₂ : MatchesRealMomentsUpTo k ν ρ) :
    MatchesRealMomentsUpTo k μ ρ := fun j hj ↦ (h₁ j hj).trans (h₂ j hj)

/-- Monotonicity of `MatchesRealMomentsUpTo` in the order `k`. -/
theorem MatchesRealMomentsUpTo.mono {k₁ k₂ : ℕ} {μ ν : Measure ℝ} (hk : k₁ ≤ k₂)
    (h : MatchesRealMomentsUpTo k₂ μ ν) : MatchesRealMomentsUpTo k₁ μ ν :=
  fun j hj ↦ h j (hj.trans hk)

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']

/-- Complex random variables `X` (under `P`) and `Y` (under `P'`) **match complex moments up
to order `k`** if `∫ (Re X)^a (Im X)^b dP = ∫ (Re Y)^a (Im Y)^b dP'` for all `a + b ≤ k`.
Moment integrability is not included in this predicate (non-integrable Bochner integrals default
to `0`) and should be assumed separately by consumers. -/
@[expose] def MatchesComplexMomentsUpTo (k : ℕ) (X : Ω → ℂ) (P : Measure Ω)
    (Y : Ω' → ℂ) (P' : Measure Ω') : Prop :=
  ∀ a b : ℕ, a + b ≤ k →
    ∫ ω, (X ω).re ^ a * (X ω).im ^ b ∂P = ∫ ω', (Y ω').re ^ a * (Y ω').im ^ b ∂P'

/-- Definitional expansion of `MatchesComplexMomentsUpTo`. -/
theorem matchesComplexMomentsUpTo_def (k : ℕ) (X : Ω → ℂ) (P : Measure Ω)
    (Y : Ω' → ℂ) (P' : Measure Ω') :
    MatchesComplexMomentsUpTo k X P Y P' = (∀ a b : ℕ, a + b ≤ k →
      ∫ ω, (X ω).re ^ a * (X ω).im ^ b ∂P = ∫ ω', (Y ω').re ^ a * (Y ω').im ^ b ∂P') := rfl

/-- Equivalence unfolding `MatchesComplexMomentsUpTo`. -/
theorem matchesComplexMomentsUpTo_iff (k : ℕ) (X : Ω → ℂ) (P : Measure Ω)
    (Y : Ω' → ℂ) (P' : Measure Ω') :
    MatchesComplexMomentsUpTo k X P Y P' ↔ ∀ a b : ℕ, a + b ≤ k →
      ∫ ω, (X ω).re ^ a * (X ω).im ^ b ∂P = ∫ ω', (Y ω').re ^ a * (Y ω').im ^ b ∂P' := Iff.rfl

/-- Reflexivity of `MatchesComplexMomentsUpTo`. -/
theorem MatchesComplexMomentsUpTo.refl (k : ℕ) (X : Ω → ℂ) (P : Measure Ω) :
    MatchesComplexMomentsUpTo k X P X P := fun _ _ _ ↦ rfl

/-- Symmetry of `MatchesComplexMomentsUpTo`. -/
theorem MatchesComplexMomentsUpTo.symm {k : ℕ} {X : Ω → ℂ} {P : Measure Ω} {Y : Ω' → ℂ}
    {P' : Measure Ω'} (h : MatchesComplexMomentsUpTo k X P Y P') :
    MatchesComplexMomentsUpTo k Y P' X P := fun a b hab ↦ (h a b hab).symm

/-- Transitivity of `MatchesComplexMomentsUpTo`. -/
theorem MatchesComplexMomentsUpTo.trans {k : ℕ} {X : Ω → ℂ} {P : Measure Ω} {Y : Ω' → ℂ}
    {P' : Measure Ω'} {Z : Ω'' → ℂ} {P'' : Measure Ω''} (h₁ : MatchesComplexMomentsUpTo k X P Y P')
    (h₂ : MatchesComplexMomentsUpTo k Y P' Z P'') : MatchesComplexMomentsUpTo k X P Z P'' :=
  fun a b hab ↦ (h₁ a b hab).trans (h₂ a b hab)

/-- Monotonicity of `MatchesComplexMomentsUpTo` in the order `k`. -/
theorem MatchesComplexMomentsUpTo.mono {k₁ k₂ : ℕ} {X : Ω → ℂ} {P : Measure Ω} {Y : Ω' → ℂ}
    {P' : Measure Ω'} (hk : k₁ ≤ k₂) (h : MatchesComplexMomentsUpTo k₂ X P Y P') :
    MatchesComplexMomentsUpTo k₁ X P Y P' := fun a b hab ↦ h a b (hab.trans hk)

/-- Non-tautology witness: constant `0` and constant `1` under `Measure.dirac 0` on `ℝ` fail
`MatchesComplexMomentsUpTo k` for every `k ≥ 1`. -/
theorem not_matchesComplexMomentsUpTo_zero_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ MatchesComplexMomentsUpTo k (fun _ : ℝ ↦ (0 : ℂ)) (Measure.dirac 0)
      (fun _ : ℝ ↦ (1 : ℂ)) (Measure.dirac 0) := by
  intro h
  have h10 := h 1 0 (by omega)
  simp at h10

/-- For complex random variables with independent real and imaginary parts, complex moment
matching up to order `k` is equivalent to real moment matching of both marginals up to `k`. -/
theorem matchesComplexMomentsUpTo_iff_re_im_of_indepFun {k : ℕ}
    {X : Ω → ℂ} {P : Measure Ω} {Y : Ω' → ℂ} {P' : Measure Ω'}
    (hXre : AEMeasurable (fun ω ↦ (X ω).re) P) (hXim : AEMeasurable (fun ω ↦ (X ω).im) P)
    (hYre : AEMeasurable (fun ω' ↦ (Y ω').re) P') (hYim : AEMeasurable (fun ω' ↦ (Y ω').im) P')
    (hXind : IndepFun (fun ω ↦ (X ω).re) (fun ω ↦ (X ω).im) P)
    (hYind : IndepFun (fun ω' ↦ (Y ω').re) (fun ω' ↦ (Y ω').im) P') :
    MatchesComplexMomentsUpTo k X P Y P' ↔
      MatchesRealMomentsUpTo k (P.map (fun ω ↦ (X ω).re)) (P'.map (fun ω' ↦ (Y ω').re)) ∧
      MatchesRealMomentsUpTo k (P.map (fun ω ↦ (X ω).im)) (P'.map (fun ω' ↦ (Y ω').im)) := by
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hre, him⟩ a b hab ↦ ?_⟩
  · rw [integral_map hXre (continuous_pow j).aestronglyMeasurable,
      integral_map hYre (continuous_pow j).aestronglyMeasurable]
    simpa using h j 0 (by omega)
  · rw [integral_map hXim (continuous_pow j).aestronglyMeasurable,
      integral_map hYim (continuous_pow j).aestronglyMeasurable]
    simpa using h 0 j (by omega)
  · rw [hXind.integral_fun_comp_mul_comp hXre hXim
        (continuous_pow a).aestronglyMeasurable (continuous_pow b).aestronglyMeasurable,
      hYind.integral_fun_comp_mul_comp hYre hYim
        (continuous_pow a).aestronglyMeasurable (continuous_pow b).aestronglyMeasurable,
      ← integral_map hXre (continuous_pow a).aestronglyMeasurable,
      ← integral_map hYre (continuous_pow a).aestronglyMeasurable,
      ← integral_map hXim (continuous_pow b).aestronglyMeasurable,
      ← integral_map hYim (continuous_pow b).aestronglyMeasurable,
      hre a (by omega), him b (by omega)]

end MomentMatching

/-! ### 3. Three-point support and strict fourth-moment gap -/

section FourthMomentGap

/-- A real measure `μ` **has support of at least three points** if it is not almost everywhere
concentrated on any two-point set `{a, b}`. -/
@[expose] def HasSupportAtLeastThreePoints (μ : Measure ℝ) : Prop :=
  ∀ a b : ℝ, ¬ (∀ᵐ x ∂μ, x = a ∨ x = b)

/-- Definitional expansion of `HasSupportAtLeastThreePoints`. -/
theorem hasSupportAtLeastThreePoints_def (μ : Measure ℝ) :
    HasSupportAtLeastThreePoints μ = (∀ a b : ℝ, ¬ (∀ᵐ x ∂μ, x = a ∨ x = b)) := rfl

/-- Equivalence unfolding `HasSupportAtLeastThreePoints`. -/
theorem hasSupportAtLeastThreePoints_iff (μ : Measure ℝ) :
    HasSupportAtLeastThreePoints μ ↔ ∀ a b : ℝ, ¬ (∀ᵐ x ∂μ, x = a ∨ x = b) := Iff.rfl

/-- Every Gauss-divisible measure has support of at least three points. -/
theorem IsGaussDivisibleMeasure.hasSupportAtLeastThreePoints {μ : Measure ℝ}
    (hμ : IsGaussDivisibleMeasure μ) : HasSupportAtLeastThreePoints μ := by
  intro a b h2
  have hopen : IsOpen ({a, b}ᶜ : Set ℝ) :=
    ((isClosed_singleton (x := a)).union (isClosed_singleton (x := b))).isOpen_compl
  have hne : ({a, b}ᶜ : Set ℝ).Nonempty := ⟨max a b + 1, by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩⟩
  have hzero : μ ({a, b}ᶜ : Set ℝ) = 0 := by rw [ae_iff] at h2; convert h2 using 2; ext x; simp
  exact (hμ.measure_pos_of_isOpen hopen hne).ne' hzero

private lemma integral_sq_quad_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    Integrable (fun x : ℝ ↦ (x ^ 2 - (∫ y, y ^ 3 ∂μ) * x - 1) ^ 2) μ ∧
      ∫ x, (x ^ 2 - (∫ y, y ^ 3 ∂μ) * x - 1) ^ 2 ∂μ =
        (∫ x, x ^ 4 ∂μ) - 1 - (∫ x, x ^ 3 ∂μ) ^ 2 := by
  set m₃ : ℝ := ∫ x, x ^ 3 ∂μ
  have heq : (fun x : ℝ ↦ (x ^ 2 - m₃ * x - 1) ^ 2) =
      fun x : ℝ ↦ 1 * x ^ 4 + (-2 * m₃) * x ^ 3 + (m₃ ^ 2 - 2) * x ^ 2 + (2 * m₃) * x + 1 := by
    ext x; ring
  have hpoly := integral_poly4 h4 1 (-2 * m₃) (m₃ ^ 2 - 2) (2 * m₃) 1
  exact ⟨heq ▸ hpoly.1, by rw [heq, hpoly.2, hm1, hm2]; ring⟩

/-- Non-strict fourth-moment inequality: `1 + (∫ x^3 dμ)^2 ≤ ∫ x^4 dμ` for any centered
unit-variance `L⁴` probability measure `μ`. -/
theorem one_add_sq_integral_cube_le_integral_pow_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    1 + (∫ x, x ^ 3 ∂μ) ^ 2 ≤ ∫ x, x ^ 4 ∂μ := by
  have hnn : 0 ≤ ∫ x, (x ^ 2 - (∫ y, y ^ 3 ∂μ) * x - 1) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [(integral_sq_quad_eq h4 hm1 hm2).2]

/-- Strict fourth-moment gap: if a centered unit-variance `L⁴` probability measure `μ` satisfies
`HasSupportAtLeastThreePoints μ`, then `1 + (∫ x^3 dμ)^2 < ∫ x^4 dμ`. -/
theorem one_add_sq_integral_cube_lt_integral_pow_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    (h3pt : HasSupportAtLeastThreePoints μ) :
    1 + (∫ x, x ^ 3 ∂μ) ^ 2 < ∫ x, x ^ 4 ∂μ := by
  set m₃ : ℝ := ∫ x, x ^ 3 ∂μ
  by_contra hnot
  have hq := integral_sq_quad_eq h4 hm1 hm2
  have hzero : ∫ x, (x ^ 2 - m₃ * x - 1) ^ 2 ∂μ = 0 := by
    linarith [hq.2, not_lt.mp hnot, one_add_sq_integral_cube_le_integral_pow_four h4 hm1 hm2]
  have hae : (fun x : ℝ ↦ (x ^ 2 - m₃ * x - 1) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hq.1).mp hzero
  set a : ℝ := (m₃ - Real.sqrt (m₃ ^ 2 + 4)) / 2
  set b : ℝ := (m₃ + Real.sqrt (m₃ ^ 2 + 4)) / 2
  have hsqrt : Real.sqrt (m₃ ^ 2 + 4) ^ 2 = m₃ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  refine h3pt a b ?_
  filter_upwards [hae] with x hx
  have hfac : (x - a) * (x - b) = 0 := by
    rw [show (x - a) * (x - b) = x ^ 2 - m₃ * x - 1 by dsimp only [a, b]; nlinarith [hsqrt],
      sq_eq_zero_iff.mp hx]
  exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp

end FourthMomentGap

/-! ### 4. Four-moment matching by a Gauss-divisible law -/

section FourMomentMatching

private lemma tail_consequences_of_exp_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A : ℝ} (hA : 0 < A) (htail : ∀ u : ℝ, μ.real {x : ℝ | u ≤ |x|} ≤ A * exp (-u)) :
    HasLogSubexponentialTail id μ ∧
      ∃ C C' : ℝ, 0 < C ∧ ∀ t ≥ C', μ.real {x : ℝ | t ^ C ≤ |x|} ≤ exp (-t) := by
  refine ⟨?_, ⟨2, max 2 (log A + 1), by norm_num, fun t ht ↦ ?_⟩⟩
  · rw [hasLogSubexponentialTail_iff_measureReal]
    refine ⟨A, 1 / 4, 2, hA, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    have hlog_le : log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
      have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos (zero_lt_one.trans_le ht) (1 / 2 : ℝ))
      rw [log_rpow (zero_lt_one.trans_le ht)] at h1; linarith
    have hsq : (log t) ^ (2 : ℝ) ≤ 4 * t := by
      rw [rpow_two]
      have h2 := pow_le_pow_left₀ (log_nonneg ht) hlog_le 2
      calc (log t) ^ 2 ≤ 4 * (t ^ (1 / 2 : ℝ)) ^ 2 := by linarith
        _ = 4 * t := by rw [← rpow_two, ← rpow_mul (zero_le_one.trans ht)]; norm_num
    exact (htail t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA.le)
  · have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have htA : log A + 1 ≤ t := le_trans (le_max_right _ _) ht
    rw [rpow_two]
    calc μ.real {x : ℝ | t ^ 2 ≤ |x|} ≤ A * exp (-(t ^ 2)) := htail (t ^ 2)
      _ = exp (log A + -(t ^ 2)) := by rw [exp_add, exp_log hA]
      _ ≤ exp (-t) := exp_le_exp.mpr (by nlinarith)

private lemma exists_three_point_moment_weights {m₃ m₄ : ℝ} (hgap : 1 + m₃ ^ 2 < m₄) :
    ∃ (v p₀ p₁ p₂ x₁ x₂ : ℝ),
      0 < v ∧ 0 < p₀ ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₀ + p₁ + p₂ = 1 ∧
      p₁ * x₁ + p₂ * x₂ = 0 ∧ p₁ * x₁ ^ 2 + p₂ * x₂ ^ 2 = 1 - v ∧
      p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 = m₃ ∧
      p₁ * x₁ ^ 4 + p₂ * x₂ ^ 4 = m₄ - 6 * v * (1 - v) - 3 * v ^ 2 := by
  set F : ℝ → ℝ := fun v ↦ (m₄ - 6 * v * (1 - v) - 3 * v ^ 2) * (1 - v) - (1 - v) ^ 3 - m₃ ^ 2
  have hF0 : (0 : ℝ) ∈ F ⁻¹' Set.Ioi 0 := by change 0 < F 0; simp only [F]; linarith
  rcases Metric.isOpen_iff.mp (isOpen_Ioi.preimage (by fun_prop : Continuous F)) 0 hF0 with
    ⟨δ, hδ, hδF⟩
  set v : ℝ := min (1 / 4) (δ / 2)
  have hv_pos : 0 < v := lt_min (by norm_num) (by linarith)
  have hFv : 0 < F v := hδF (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  set m₂' : ℝ := 1 - v; set m₄' : ℝ := m₄ - 6 * v * m₂' - 3 * v ^ 2
  have hm₂'_pos : 0 < m₂' := by linarith [min_le_left (1 / 4 : ℝ) (δ / 2)]
  set s : ℝ := m₃ / m₂'; set q : ℝ := (m₄' * m₂' - m₃ ^ 2) / m₂' ^ 2
  have hq_gt : m₂' < q := by
    rw [lt_div_iff₀ (sq_pos_of_pos hm₂'_pos)]; dsimp only [F, m₂', m₄'] at hFv ⊢; linarith
  have hq_pos : 0 < q := hm₂'_pos.trans hq_gt
  set D : ℝ := Real.sqrt (s ^ 2 + 4 * q)
  have hD_sq : D ^ 2 = s ^ 2 + 4 * q := Real.sq_sqrt (by positivity)
  have hD_gt_abs : |s| < D :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [sq_abs, hD_sq]; linarith)
  set x₁ : ℝ := (s - D) / 2; set x₂ : ℝ := (s + D) / 2
  have hx₁_neg : x₁ < 0 := by dsimp only [x₁]; linarith [le_abs_self s, hD_gt_abs]
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; linarith [neg_le_abs s, hD_gt_abs]
  have hsum_x : x₁ + x₂ = s := by dsimp only [x₁, x₂]; ring
  have hprod_x : x₁ * x₂ = -q := by dsimp only [x₁, x₂]; nlinarith [hD_sq]
  set p₁ : ℝ := m₂' / (x₁ * (x₁ - x₂)); set p₂ : ℝ := m₂' / (x₂ * (x₂ - x₁))
  set p₀ : ℝ := 1 - m₂' / q
  have hne₁ : x₁ ≠ 0 := hx₁_neg.ne
  have hne₂ : x₂ ≠ 0 := hx₂_pos.ne'
  have hne_d : x₁ - x₂ ≠ 0 := by linarith
  have hne_d' : x₂ - x₁ ≠ 0 := by linarith
  have hp_sum12 : p₁ + p₂ = m₂' / q := by
    dsimp only [p₁, p₂]; field_simp [hne₁, hne₂, hne_d, hne_d', hq_pos.ne']
    rw [show x₂ * (x₂ - x₁) + x₁ * (x₁ - x₂) = -(x₁ - x₂) * (x₂ - x₁) by ring]
    linear_combination -((x₁ - x₂) * (x₂ - x₁)) * hprod_x
  refine ⟨v, p₀, p₁, p₂, x₁, x₂, hv_pos, sub_pos.mpr ((div_lt_one hq_pos).mpr hq_gt),
    div_pos hm₂'_pos (mul_pos_of_neg_of_neg hx₁_neg (by linarith)),
    div_pos hm₂'_pos (mul_pos hx₂_pos (by linarith)), by linarith, ?_, ?_, ?_, ?_⟩
  · dsimp only [p₁, p₂]; field_simp [hne₁, hne₂, hne_d, hne_d']; ring
  · dsimp only [p₁, p₂]; field_simp [hne₁, hne₂, hne_d, hne_d']; ring
  · rw [show p₁ * x₁ ^ 3 + p₂ * x₂ ^ 3 = m₂' * (x₁ + x₂) by
      dsimp only [p₁, p₂]; field_simp [hne₁, hne₂, hne_d, hne_d']; ring, hsum_x]
    exact mul_div_cancel₀ m₃ hm₂'_pos.ne'
  · rw [show p₁ * x₁ ^ 4 + p₂ * x₂ ^ 4 = m₂' * ((x₁ + x₂) ^ 2 - x₁ * x₂) by
      dsimp only [p₁, p₂]; field_simp [hne₁, hne₂, hne_d, hne_d']; ring, hsum_x, hprod_x]
    dsimp only [s, q]; field_simp [hm₂'_pos.ne']; ring

/-- **Four-Moment Matching Lemma (Tao–Vu)**: every centered unit-variance real
probability measure `μ` with finite fourth moment and `HasSupportAtLeastThreePoints μ` is matched
through fourth order by a Gauss-divisible probability measure `μ'` (an explicit three-component
Gaussian mixture) having finite moments of all orders, log-subexponential tails, and exponential
tail decay `μ'.real {x | t ^ C ≤ |x|} ≤ exp (-t)` for all sufficiently large `t`. -/
theorem exists_gaussDivisible_matchesRealMomentsUpTo_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    (h3pt : HasSupportAtLeastThreePoints μ) :
    ∃ μ' : Measure ℝ,
      IsProbabilityMeasure μ' ∧
      IsGaussDivisibleMeasure μ' ∧
      HasLogSubexponentialTail id μ' ∧
      (∃ C C' : ℝ, 0 < C ∧ ∀ t ≥ C', μ'.real {x : ℝ | t ^ C ≤ |x|} ≤ exp (-t)) ∧
      (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ') ∧
      MatchesRealMomentsUpTo 4 μ μ' := by
  rcases exists_three_point_moment_weights
      (one_add_sq_integral_cube_lt_integral_pow_four h4 hm1 hm2 h3pt) with
    ⟨v, p₀, p₁, p₂, x₁, x₂, hv_pos, hp₀_pos, hp₁_pos, hp₂_pos,
      hp_sum, hm_base1, hm_base2, hm_base3, hm_base4⟩
  set ν : Measure ℝ := ENNReal.ofReal p₀ • Measure.dirac 0 +
    ENNReal.ofReal p₁ • Measure.dirac x₁ + ENNReal.ofReal p₂ • Measure.dirac x₂
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_mix3 hp₀_pos.le hp₁_pos.le hp₂_pos.le hp_sum
  set v_nn : ℝ≥0 := ⟨v, hv_pos.le⟩
  set μ' : Measure ℝ := (ν.prod (gaussianReal 0 v_nn)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)
  have hμ'_gd : IsGaussDivisibleMeasure μ' := ⟨v_nn, ν, NNReal.coe_pos.mp hv_pos, hν_prob, rfl⟩
  have hμ'_prob : IsProbabilityMeasure μ' := hμ'_gd.isProbabilityMeasure
  have hμ'_mix : μ' = ENNReal.ofReal p₀ • gaussianReal 0 v_nn +
      ENNReal.ofReal p₁ • gaussianReal x₁ v_nn + ENNReal.ofReal p₂ • gaussianReal x₂ v_nn := by
    dsimp only [μ', ν]
    rw [Measure.add_prod, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
      Measure.prod_smul_left, Measure.map_add _ _ (by fun_prop), Measure.map_add _ _ (by fun_prop),
      Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
      Measure.map_smul _ (by fun_prop), map_add_dirac_prod_gaussianReal,
      map_add_dirac_prod_gaussianReal, map_add_dirac_prod_gaussianReal]
  have hmix := fun m : ℕ ↦ integral_mix3 (integrable_pow_gaussianReal 0 v_nn m)
    (integrable_pow_gaussianReal x₁ v_nn m) (integrable_pow_gaussianReal x₂ v_nn m)
    hp₀_pos.le hp₁_pos.le hp₂_pos.le
  have hint_mix : ∀ m : ℕ, ∫ x, x ^ m ∂μ' = p₀ * (∫ x, x ^ m ∂gaussianReal 0 v_nn) +
      p₁ * (∫ x, x ^ m ∂gaussianReal x₁ v_nn) + p₂ * (∫ x, x ^ m ∂gaussianReal x₂ v_nn) :=
    fun m ↦ hμ'_mix ▸ (hmix m).2
  have hv_coe : (v_nn : ℝ) = v := rfl
  have hmatch : MatchesRealMomentsUpTo 4 μ μ' := by
    intro j hj; interval_cases j
    · simp
    · rw [hint_mix 1]; simp only [pow_one, hm1, integral_id_gaussianReal, mul_zero, zero_add]
      exact hm_base1.symm
    · rw [hm2, hint_mix 2, integral_sq_gaussianReal, integral_sq_gaussianReal,
        integral_sq_gaussianReal, hv_coe]
      linear_combination -hm_base2 - v * hp_sum
    · rw [hint_mix 3, integral_pow_three_gaussianReal, integral_pow_three_gaussianReal,
        integral_pow_three_gaussianReal, hv_coe]
      linear_combination -hm_base3 - 3 * v * hm_base1
    · rw [hint_mix 4, integral_pow_four_gaussianReal, integral_pow_four_gaussianReal,
        integral_pow_four_gaussianReal, hv_coe]
      linear_combination -hm_base4 - 6 * v * hm_base2 - 3 * v ^ 2 * hp_sum
  set B : ℝ := 2 * exp (max |x₁| |x₂| + (v_nn : ℝ) / 2)
  have hexp_tail : ∀ u : ℝ, μ'.real {x : ℝ | u ≤ |x|} ≤ B * exp (-u) := fun u ↦ by
    have hcomp : ∀ c : ℝ, |c| ≤ max |x₁| |x₂| →
        (gaussianReal c v_nn).real {x : ℝ | u ≤ |x|} ≤ B * exp (-u) := fun c hc ↦
      (gaussianReal_tail_abs_le c v_nn u).trans (by dsimp only [B]; gcongr)
    rw [hμ'_mix, measureReal_mix3 hp₀_pos.le hp₁_pos.le hp₂_pos.le]
    have ht0 := hcomp 0 (by rw [abs_zero]; exact (abs_nonneg x₁).trans (le_max_left _ _))
    have ht1 := hcomp x₁ (le_max_left _ _)
    have ht2 := hcomp x₂ (le_max_right _ _)
    have hsum_le : p₀ * (gaussianReal 0 v_nn).real {x : ℝ | u ≤ |x|} +
        p₁ * (gaussianReal x₁ v_nn).real {x : ℝ | u ≤ |x|} +
        p₂ * (gaussianReal x₂ v_nn).real {x : ℝ | u ≤ |x|} ≤
        (p₀ + p₁ + p₂) * (B * exp (-u)) := by
      linarith [mul_le_mul_of_nonneg_left ht0 hp₀_pos.le,
        mul_le_mul_of_nonneg_left ht1 hp₁_pos.le, mul_le_mul_of_nonneg_left ht2 hp₂_pos.le]
    simpa [hp_sum] using hsum_le
  rcases tail_consequences_of_exp_decay (by positivity) hexp_tail with ⟨hlog_tail, hexp_pow⟩
  exact ⟨μ', hμ'_prob, hμ'_gd, hlog_tail, hexp_pow, fun m ↦ hμ'_mix ▸ (hmix m).1, hmatch⟩

end FourMomentMatching

/-! ### 5. Two-point support obstruction -/

section TwoPointObstruction

/-- Sharpness of the three-point support hypothesis: no real probability measure `μ` supported
almost surely on a two-point set `{a, b}` can match moments through order `4` with any
Gauss-divisible measure `μ'` having finite fourth moment. -/
theorem not_matchesRealMomentsUpTo_four_of_isGaussDivisibleMeasure_of_ae_eq_or
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h2pt : ∀ᵐ x ∂μ, x = a ∨ x = b)
    (hμ' : IsGaussDivisibleMeasure μ') (h4' : Integrable (fun x : ℝ ↦ x ^ 4) μ') :
    ¬ MatchesRealMomentsUpTo 4 μ μ' := by
  intro hmatch
  have : IsProbabilityMeasure μ' := hμ'.isProbabilityMeasure
  have h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := by
    refine (integrable_const ((max |a| |b|) ^ 4)).mono'
      (continuous_pow 4).aestronglyMeasurable ?_
    filter_upwards [h2pt] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    rcases hx with rfl | rfl
    · exact pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) 4
    · exact pow_le_pow_left₀ (abs_nonneg x) (le_max_right _ _) 4
  have heq_fun : (fun x : ℝ ↦ (x - a) ^ 2 * (x - b) ^ 2) = fun x : ℝ ↦
      1 * x ^ 4 + (-2 * (a + b)) * x ^ 3 + (a ^ 2 + 4 * a * b + b ^ 2) * x ^ 2 +
        (-2 * a * b * (a + b)) * x + (a * b) ^ 2 := by ext x; ring
  have hzero : ∫ x, (x - a) ^ 2 * (x - b) ^ 2 ∂μ = 0 := by
    have hae : (fun x : ℝ ↦ (x - a) ^ 2 * (x - b) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h2pt] with x hx; rcases hx with rfl | rfl <;> simp
    rw [integral_congr_ae hae, integral_zero]
  have hm1_eq : ∫ x, x ∂μ = ∫ x, x ∂μ' := by simpa using hmatch 1 (by decide)
  have heq : ∫ x, (x - a) ^ 2 * (x - b) ^ 2 ∂μ = ∫ x, (x - a) ^ 2 * (x - b) ^ 2 ∂μ' := by
    rw [heq_fun, (integral_poly4 h4 _ _ _ _ _).2, (integral_poly4 h4' _ _ _ _ _).2,
      hmatch 4 (by decide), hmatch 3 (by decide), hmatch 2 (by decide), hm1_eq]
  linarith [hμ'.integral_sq_mul_sq_pos h4' a b]

end TwoPointObstruction

/-! ### 6. Short-time Gauss-divisible approximate matching -/

section ShortTimeApprox

private lemma integral_pow_linear_comb_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ) (a b : ℝ) {n : ℕ} (hn : n ≤ 4) :
    ∫ x, x ^ n ∂((μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * a ^ k * b ^ (n - k) *
          (∫ x, x ^ k ∂μ) * (∫ y, y ^ (n - k) ∂gaussianReal 0 1) := by
  rw [integral_map (by fun_prop) (continuous_pow n).aestronglyMeasurable]
  have hfun : (fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2) ^ n) =
      fun p ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) * (p.1 ^ k * p.2 ^ (n - k)) := by
    ext p; rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_pow, mul_pow]; ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_prod_mul (fun x : ℝ ↦ x ^ k) (fun y : ℝ ↦ y ^ (n - k))]; ring
  · intro k hk
    have hk4 : k ≤ 4 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hn
    exact ((integrable_pow_le_four h4 hk4).mul_prod
      (integrable_pow_gaussianReal 0 1 (n - k))).const_mul _

/-- For any centered unit-variance `L⁴` probability measure `μ` and any `t ≥ 0`,
`shortTimeGaussDivisibleMeasure μ t` matches the moments of `μ` exactly through order `2`. -/
theorem matchesRealMomentsUpTo_two_shortTimeGaussDivisibleMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) {t : ℝ} (ht : 0 ≤ t) :
    MatchesRealMomentsUpTo 2 (shortTimeGaussDivisibleMeasure μ t) μ := by
  have ha2 : exp (-t / 2) ^ 2 = exp (-t) := by rw [← exp_natCast_mul]; congr 1; ring
  have hb2 : Real.sqrt (1 - exp (-t)) ^ 2 = 1 - exp (-t) :=
    Real.sq_sqrt (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have hg2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by rw [integral_sq_gaussianReal]; norm_num
  intro j hj
  rw [shortTimeGaussDivisibleMeasure_def, integral_pow_linear_comb_prod h4 _ _ (by omega)]
  interval_cases j
  · simp
  · simp [Finset.sum_range_succ, hm1]
  · simp [Finset.sum_range_succ, hm1, hm2, hg2, ha2, hb2]

/-- Quantitative short-time moment approximation: for any centered unit-variance `L⁴` probability
measure `μ`, there exists `C > 0` such that for every `t ∈ (0, 1)` and every `j ≤ 4`,
`|∫ x^j d(shortTimeGaussDivisibleMeasure μ t) - ∫ x^j dμ| ≤ C * t`. -/
theorem exists_shortTimeGaussDivisibleMeasure_moment_approx_four {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    ∃ C > 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ j ≤ 4,
      |∫ x, x ^ j ∂shortTimeGaussDivisibleMeasure μ t - ∫ x, x ^ j ∂μ| ≤ C * t := by
  set m₃ : ℝ := ∫ x, x ^ 3 ∂μ; set m₄ : ℝ := ∫ x, x ^ 4 ∂μ
  have hg2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by simp [integral_sq_gaussianReal]
  have hg3 : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 := by simp [integral_pow_three_gaussianReal]
  have hg4 : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := by simp [integral_pow_four_gaussianReal]
  refine ⟨2 * |m₃| + 2 * |m₄| + 10, by positivity, fun t ⟨ht0, _⟩ j hj ↦ ?_⟩
  have h1 : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h1_le : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  have ha2 : exp (-t / 2) ^ 2 = exp (-t) := by rw [← exp_natCast_mul]; congr 1; ring
  have ha3 : exp (-t / 2) ^ 3 = exp (-(3 / 2 * t)) := by rw [← exp_natCast_mul]; congr 1; ring
  have ha4 : exp (-t / 2) ^ 4 = exp (-(2 * t)) := by rw [← exp_natCast_mul]; congr 1; ring
  have hb2 : Real.sqrt (1 - exp (-t)) ^ 2 = 1 - exp (-t) := Real.sq_sqrt h1
  have hmatch2 := matchesRealMomentsUpTo_two_shortTimeGaussDivisibleMeasure h4 hm1 hm2 ht0.le
  interval_cases j
  · rw [hmatch2 0 (by decide), sub_self, abs_zero]; positivity
  · rw [hmatch2 1 (by decide), sub_self, abs_zero]; positivity
  · rw [hmatch2 2 (by decide), sub_self, abs_zero]; positivity
  · rw [shortTimeGaussDivisibleMeasure_def, integral_pow_linear_comb_prod h4 _ _ (by decide)]
    have hsum3 : ∑ k ∈ Finset.range 4, ((3 : ℕ).choose k : ℝ) * exp (-t / 2) ^ k *
        Real.sqrt (1 - exp (-t)) ^ (3 - k) * (∫ x, x ^ k ∂μ) *
          (∫ y, y ^ (3 - k) ∂gaussianReal 0 1) = exp (-(3 / 2 * t)) * m₃ := by
      simp [Finset.sum_range_succ, hm1, hm2, hg2, hg3, ha3]; rfl
    rw [hsum3, show ∫ x, x ^ 3 ∂μ = m₃ from rfl,
      show exp (-(3 / 2 * t)) * m₃ - m₃ = -(1 - exp (-(3 / 2 * t))) * m₃ by ring, abs_mul,
      abs_neg, abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))]
    have he2 : 1 - exp (-(3 / 2 * t)) ≤ 3 / 2 * t := by linarith [add_one_le_exp (-(3 / 2 * t))]
    nlinarith [mul_le_mul_of_nonneg_right he2 (abs_nonneg m₃), abs_nonneg m₃, abs_nonneg m₄]
  · rw [shortTimeGaussDivisibleMeasure_def, integral_pow_linear_comb_prod h4 _ _ (by decide)]
    have hb4 : Real.sqrt (1 - exp (-t)) ^ 4 = (1 - exp (-t)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2]
    have hsum4 : ∑ k ∈ Finset.range 5, ((4 : ℕ).choose k : ℝ) * exp (-t / 2) ^ k *
        Real.sqrt (1 - exp (-t)) ^ (4 - k) * (∫ x, x ^ k ∂μ) *
          (∫ y, y ^ (4 - k) ∂gaussianReal 0 1) =
        exp (-(2 * t)) * m₄ + 6 * exp (-t) * (1 - exp (-t)) + 3 * (1 - exp (-t)) ^ 2 := by
      simp [Finset.sum_range_succ, hm1, hm2, hg2, hg3, hg4, ha2, ha4, hb2, hb4, m₄]
      norm_num [Nat.choose]; ring
    rw [hsum4, show ∫ x, x ^ 4 ∂μ = m₄ from rfl,
      show exp (-(2 * t)) * m₄ + 6 * exp (-t) * (1 - exp (-t)) + 3 * (1 - exp (-t)) ^ 2 - m₄ =
        (-(1 - exp (-(2 * t)))) * m₄ + (6 * exp (-t) + 3 * (1 - exp (-t))) * (1 - exp (-t)) by
        ring]
    have he1 : 0 ≤ 1 - exp (-(2 * t)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have he2 : 1 - exp (-(2 * t)) ≤ 2 * t := by linarith [add_one_le_exp (-(2 * t))]
    have hnn2 : 0 ≤ (6 * exp (-t) + 3 * (1 - exp (-t))) * (1 - exp (-t)) := by
      nlinarith [exp_pos (-t), h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg he1, abs_of_nonneg hnn2]
    have hB : 6 * exp (-t) + 3 * (1 - exp (-t)) ≤ 9 := by
      nlinarith [exp_pos (-t), exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    nlinarith [h1, h1_le, mul_le_mul_of_nonneg_right he2 (abs_nonneg m₄), hB,
      abs_nonneg m₃, abs_nonneg m₄]

end ShortTimeApprox

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Symmetric centered unit-variance three-point probability measure
`(1 / 6) δ_{-√3} + (2 / 3) δ_0 + (1 / 6) δ_{√3}` on `ℝ`. -/
@[expose] def symmetricThreePointMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 6) • Measure.dirac (-Real.sqrt 3) +
    ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 6) • Measure.dirac (Real.sqrt 3)

/-- Definitional expansion of `symmetricThreePointMeasure`. -/
theorem symmetricThreePointMeasure_def :
    symmetricThreePointMeasure = ENNReal.ofReal (1 / 6) • Measure.dirac (-Real.sqrt 3) +
      ENNReal.ofReal (2 / 3) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 6) • Measure.dirac (Real.sqrt 3) := rfl

/-- `symmetricThreePointMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symmetricThreePointMeasure :
    IsProbabilityMeasure symmetricThreePointMeasure :=
  isProbabilityMeasure_mix3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every monomial `x ↦ x ^ m` is integrable against `symmetricThreePointMeasure`. -/
theorem integrable_pow_symmetricThreePointMeasure (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) symmetricThreePointMeasure :=
  (integral_mix3 (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (integrable_dirac (by simp)) (by norm_num) (by norm_num) (by norm_num)).1

private lemma integral_symmetricThreePointMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂symmetricThreePointMeasure =
      (1 / 6 : ℝ) * f (-Real.sqrt 3) + (2 / 3 : ℝ) * f 0 + (1 / 6 : ℝ) * f (Real.sqrt 3) := by
  simpa [symmetricThreePointMeasure_def, integral_dirac] using
    (integral_mix3 (integrable_dirac (f := f) (a := -Real.sqrt 3) (by simp))
      (integrable_dirac (f := f) (a := 0) (by simp))
      (integrable_dirac (f := f) (a := Real.sqrt 3) (by simp))
      (p₀ := 1 / 6) (p₁ := 2 / 3) (p₂ := 1 / 6) (by norm_num) (by norm_num) (by norm_num)).2

/-- `symmetricThreePointMeasure` has mean `0`. -/
theorem integral_id_symmetricThreePointMeasure :
    ∫ x, x ∂symmetricThreePointMeasure = 0 := by rw [integral_symmetricThreePointMeasure]; ring

/-- `symmetricThreePointMeasure` has second moment `1`. -/
theorem integral_sq_symmetricThreePointMeasure :
    ∫ x, x ^ 2 ∂symmetricThreePointMeasure = 1 := by
  rw [integral_symmetricThreePointMeasure, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num

/-- `symmetricThreePointMeasure` has support of at least three points (witnessing non-vacuity of
`exists_gaussDivisible_matchesRealMomentsUpTo_four`). -/
theorem hasSupportAtLeastThreePoints_symmetricThreePointMeasure :
    HasSupportAtLeastThreePoints symmetricThreePointMeasure := by
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro a b h2
  have hzero : symmetricThreePointMeasure ({a, b}ᶜ : Set ℝ) = 0 := by
    rw [ae_iff] at h2; convert h2 using 2; ext x; simp
  have hpos_of_mem : ∀ c : ℝ, c ∈ ({-Real.sqrt 3, 0, Real.sqrt 3} : Set ℝ) →
      c ≠ a → c ≠ b → False := fun c hc hca hcb ↦ by
    have hsub : ({c} : Set ℝ) ⊆ ({a, b}ᶜ : Set ℝ) :=
      Set.singleton_subset_iff.mpr (by simp [hca, hcb])
    have hle : symmetricThreePointMeasure {c} = 0 :=
      nonpos_iff_eq_zero.mp (hzero ▸ measure_mono hsub)
    rcases hc with rfl | rfl | rfl <;>
      simp [symmetricThreePointMeasure_def, Measure.dirac_apply' _ (measurableSet_singleton _),
        add_eq_zero] at hle
    norm_num at hle
  by_cases h1 : -Real.sqrt 3 = a ∨ -Real.sqrt 3 = b
  · by_cases h2' : (0 : ℝ) = a ∨ (0 : ℝ) = b
    · refine hpos_of_mem (Real.sqrt 3) (by simp) ?_ ?_ <;>
        rcases h1 with ha | hb <;> rcases h2' with ha' | hb' <;> linarith
    · push Not at h2'; exact hpos_of_mem 0 (by simp) h2'.1 h2'.2
  · push Not at h1; exact hpos_of_mem (-Real.sqrt 3) (by simp) h1.1 h1.2

/-- `symmetricThreePointMeasure` is not Gauss-divisible (negative witness for
`IsGaussDivisibleMeasure`). -/
theorem not_isGaussDivisibleMeasure_symmetricThreePointMeasure :
    ¬ IsGaussDivisibleMeasure symmetricThreePointMeasure := by
  intro hgd
  have hpos := hgd.measure_pos_of_isOpen isOpen_Ioo (⟨1 / 2, by norm_num, by norm_num⟩ :
    (Set.Ioo (0 : ℝ) 1).Nonempty)
  have h1lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hzero : symmetricThreePointMeasure (Set.Ioo (0 : ℝ) 1) = 0 := by
    simp [symmetricThreePointMeasure_def, Measure.dirac_apply' _ measurableSet_Ioo,
      show -Real.sqrt 3 ∉ Set.Ioo (0 : ℝ) 1 from fun h ↦ by linarith [h.1],
      show (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 from fun h ↦ by linarith [h.1],
      show Real.sqrt 3 ∉ Set.Ioo (0 : ℝ) 1 from fun h ↦ by linarith [h.2]]
  exact hpos.ne' hzero

private lemma rademacherMeasure_ae_eq_or : ∀ᵐ x ∂rademacherMeasure, x = -1 ∨ x = 1 := by
  rw [ae_iff, show {x : ℝ | ¬ (x = -1 ∨ x = 1)} = ({(-1 : ℝ), 1}ᶜ : Set ℝ) by ext x; simp,
    rademacherMeasure_eq]; simp

/-- The symmetric Rademacher law `rademacherMeasure` fails `HasSupportAtLeastThreePoints`. -/
theorem not_hasSupportAtLeastThreePoints_rademacherMeasure :
    ¬ HasSupportAtLeastThreePoints rademacherMeasure :=
  fun h3 ↦ h3 (-1) 1 rademacherMeasure_ae_eq_or

/-- The Rademacher law `rademacherMeasure` cannot match moments through order `4` with any
`L⁴` Gauss-divisible measure. -/
theorem not_matchesRealMomentsUpTo_four_rademacherMeasure_of_isGaussDivisibleMeasure
    {μ' : Measure ℝ} (hμ' : IsGaussDivisibleMeasure μ')
    (h4' : Integrable (fun x : ℝ ↦ x ^ 4) μ') :
    ¬ MatchesRealMomentsUpTo 4 rademacherMeasure μ' :=
  not_matchesRealMomentsUpTo_four_of_isGaussDivisibleMeasure_of_ae_eq_or
    rademacherMeasure_ae_eq_or hμ' h4'

end Witnesses

end ProbabilityTheory

end
