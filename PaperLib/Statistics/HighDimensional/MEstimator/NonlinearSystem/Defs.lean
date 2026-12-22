module

public import PaperLib.Statistics.HighDimensional.MEstimator.ScalarProx
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Nonlinear M-Estimation Systems: Definitions, Regularity, and Scaling

Foundational definitions and standard-axiom regularity results for high-dimensional
proportional-asymptotic M-estimation systems:

1. **Nonlinear system, quantiles, and subdifferential distance (`IsMEstimatorSystemSol`,
   `absQuantile`, `subdiffDistSq`)**: measurable closed forms via one-sided convex derivatives,
   product integrability, and differentiable-point reduction.
2. **Regularity verification and perspective scaling**: atomless convolution lemmas
   (`nullSingletonClass_conv_withDensity`), differentiable bounded-score verification
   (`system_conditions_of_differentiable_bounded_deriv`), and uniform perspective-scaling
   coercivity (`scaledLoss`, `scaledLoss_regularity_and_coercivity`).

## Main declarations

* `ProbabilityTheory.IsMEstimatorSystemSol`, `ProbabilityTheory.absQuantile`,
  `ProbabilityTheory.subdiffDistSq`, `ProbabilityTheory.subdiffDistSq_eq_of_convexOn`,
  `ProbabilityTheory.subdiffDistSq_eq_of_differentiableAt`,
  `ProbabilityTheory.integrable_subdiffDistSq`.
* `ProbabilityTheory.nullSingletonClass_conv_withDensity`,
  `ProbabilityTheory.nullSingletonClass_withDensity_conv`,
  `ProbabilityTheory.system_conditions_of_differentiable_bounded_deriv`.
* `ProbabilityTheory.scaledLoss`, `ProbabilityTheory.scaledLoss_regularity_and_coercivity`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

private lemma convexOn_tangent_le {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) {x f' : ℝ}
    (hd : HasDerivAt f f' x) (u : ℝ) :
    f x + f' * (u - x) ≤ f u := by
  rcases lt_trichotomy u x with hlt | rfl | hgt
  · have hsl := ConvexOn.slope_le_of_hasDerivAt hconv (mem_univ u) (mem_univ x) hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl
    linarith
  · simp
  · have hsl := ConvexOn.deriv_le_slope hconv (mem_univ x) (mem_univ u) hgt hd.differentiableAt
    rw [hd.deriv, slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hsl
    linarith

/-! ### 1. Nonlinear M-estimator system, absolute quantiles, and subdifferential distance -/

section SystemDefs

/-- A pair `(α, κ)` is a positive solution of the high-dimensional proportional-asymptotic
M-estimator system for loss `ρ`, noise law `F`, and aspect ratio `γ` if `0 < α`, `0 < κ`, and
`α ^ 2 * γ = 𝔼[((α Z + W) - prox_{κ ρ}(α Z + W)) ^ 2]`,
`α * γ = 𝔼[((α Z + W) - prox_{κ ρ}(α Z + W)) * Z]` under `(Z, W) ~ N(0, 1) ⊗ F`. -/
def IsMEstimatorSystemSol (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α κ : ℝ) : Prop :=
  0 < α ∧ 0 < κ ∧
    α ^ 2 * γ = ∫ p : ℝ × ℝ,
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) ^ 2
        ∂((gaussianReal 0 1).prod F) ∧
    α * γ = ∫ p : ℝ × ℝ,
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) * p.1
        ∂((gaussianReal 0 1).prod F)

/-- Definitional unfolding of `IsMEstimatorSystemSol`. -/
theorem isMEstimatorSystemSol_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α κ : ℝ) :
    IsMEstimatorSystemSol ρ F γ α κ ↔
      0 < α ∧ 0 < κ ∧
        α ^ 2 * γ = ∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) ^ 2
            ∂((gaussianReal 0 1).prod F) ∧
        α * γ = ∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) * p.1
            ∂((gaussianReal 0 1).prod F) := by rfl

@[simp, grind =]
theorem isMEstimatorSystemSol_iff {ρ : ℝ → ℝ} {F : Measure ℝ} {γ α κ : ℝ} :
    IsMEstimatorSystemSol ρ F γ α κ ↔
      0 < α ∧ 0 < κ ∧
        α ^ 2 * γ = ∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) ^ 2
            ∂((gaussianReal 0 1).prod F) ∧
        α * γ = ∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) * p.1
            ∂((gaussianReal 0 1).prod F) := by rfl

/-- Upper absolute tail quantile `Q_F(x) = inf {q > 0 : F {w : q ≤ |w|} ≤ x}` of a measure `F`
on `ℝ`. -/
def absQuantile (F : Measure ℝ) (x : ℝ) : ℝ :=
  sInf {q : ℝ | 0 < q ∧ (F {w : ℝ | q ≤ |w|}).toReal ≤ x}

/-- Definitional unfolding of `absQuantile`. -/
theorem absQuantile_def (F : Measure ℝ) (x : ℝ) :
    absQuantile F x = sInf {q : ℝ | 0 < q ∧ (F {w : ℝ | q ≤ |w|}).toReal ≤ x} := by rfl

/-- For any finite measure `F` and `0 < x`, the admissible threshold set for `absQuantile F x`
is nonempty. -/
theorem nonempty_absQuantile_set (F : Measure ℝ) [IsFiniteMeasure F] {x : ℝ} (hx : 0 < x) :
    {q : ℝ | 0 < q ∧ (F {w : ℝ | q ≤ |w|}).toReal ≤ x}.Nonempty := by
  let S : ℕ → Set ℝ := fun n ↦ {w : ℝ | (n + 1 : ℝ) ≤ |w|}
  have hmeas (n : ℕ) : NullMeasurableSet (S n) F :=
    (isClosed_le continuous_const continuous_abs).measurableSet.nullMeasurableSet
  have hanti : Antitone S := fun m n hmn w hw ↦
    le_trans (show (m + 1 : ℝ) ≤ (n + 1 : ℝ) by exact_mod_cast Nat.add_le_add_right hmn 1) hw
  have hinter : (⋂ n : ℕ, S n) = ∅ := by
    ext w; simp only [mem_iInter, mem_empty_iff_false, iff_false]; push Not
    obtain ⟨n, hn⟩ := exists_nat_gt |w|
    exact ⟨n, fun hw ↦ by change (n + 1 : ℝ) ≤ |w| at hw; linarith⟩
  have htend : Tendsto (fun n : ℕ ↦ F (S n)) atTop (𝓝 0) := by
    have h0 := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top F _⟩
    rwa [hinter, measure_empty] at h0
  have htend_real : Tendsto (fun n : ℕ ↦ (F (S n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨n, hn⟩ := (htend_real.eventually (Iio_mem_nhds hx)).exists
  exact ⟨(n + 1 : ℝ), by positivity, le_of_lt hn⟩

/-- `absQuantile F x` is always nonnegative. -/
theorem absQuantile_nonneg (F : Measure ℝ) (x : ℝ) : 0 ≤ absQuantile F x := by
  rw [absQuantile_def]; exact Real.sInf_nonneg fun q hq ↦ hq.1.le

/-- `absQuantile F` is antitone on `(0, ∞)` for any finite measure `F`. -/
theorem absQuantile_antitone_on (F : Measure ℝ) [IsFiniteMeasure F] {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : absQuantile F y ≤ absQuantile F x := by
  rw [absQuantile_def, absQuantile_def]
  exact csInf_le_csInf ⟨0, fun q hq ↦ hq.1.le⟩ (nonempty_absQuantile_set F hx)
    fun q hq ↦ ⟨hq.1, hq.2.trans hxy⟩

/-- Squared Euclidean distance `inf_{s ∈ ∂ρ(w)} (g - λ s)^2` from `g` to the scaled scalar
subdifferential `λ ∂ρ(w)`. -/
def subdiffDistSq (ρ : ℝ → ℝ) (g w lam : ℝ) : ℝ :=
  sInf ((fun s : ℝ ↦ (g - lam * s) ^ 2) '' {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ w + s * (u - w)})

/-- Definitional unfolding of `subdiffDistSq`. -/
theorem subdiffDistSq_def (ρ : ℝ → ℝ) (g w lam : ℝ) :
    subdiffDistSq ρ g w lam =
      sInf ((fun s : ℝ ↦ (g - lam * s) ^ 2) ''
        {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ w + s * (u - w)}) := by rfl

/-- `subdiffDistSq` is always nonnegative. -/
theorem subdiffDistSq_nonneg (ρ : ℝ → ℝ) (g w lam : ℝ) : 0 ≤ subdiffDistSq ρ g w lam := by
  rw [subdiffDistSq_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨s, -, rfl⟩; exact sq_nonneg _

/-- Every convex function `ρ : ℝ → ℝ` has a nonempty scalar subdifferential at every `w : ℝ`. -/
theorem nonempty_scalar_subdifferential {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) (w : ℝ) :
    {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ w + s * (u - w)}.Nonempty := by
  obtain ⟨p, hp⟩ := ConvexOn.exists_forall_add_inner_le isOpen_univ hconv (mem_univ w)
  refine ⟨p, fun u ↦ ?_⟩
  have hu := hp u (mem_univ u); simp only [RCLike.inner_apply, conj_trivial] at hu; linarith

/-- If `ρ` is convex and `L`-Lipschitz, every subgradient `s` at `w` satisfies `|s| ≤ L`. -/
theorem abs_le_of_mem_scalar_subdifferential {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : LipschitzWith ⟨L, hL⟩ ρ) {w s : ℝ}
    (hs : ∀ u : ℝ, ρ u ≥ ρ w + s * (u - w)) : |s| ≤ L := by
  have hpos : s ≤ L := by
    have h2 : |ρ (w + 1) - ρ w| ≤ L * |(w + 1) - w| := by
      have h0 := hLip.dist_le_mul (w + 1) w; rwa [Real.dist_eq, Real.dist_eq] at h0
    rw [show (w + 1) - w = 1 by ring, abs_one, mul_one] at h2
    linarith [hs (w + 1), (le_abs_self _).trans h2]
  have hneg : -L ≤ s := by
    have h2 : |ρ (w - 1) - ρ w| ≤ L * |(w - 1) - w| := by
      have h0 := hLip.dist_le_mul (w - 1) w; rwa [Real.dist_eq, Real.dist_eq] at h0
    rw [show (w - 1) - w = -1 by ring, abs_neg, abs_one, mul_one] at h2
    linarith [hs (w - 1), (le_abs_self _).trans h2]
  exact abs_le.2 ⟨hneg, hpos⟩

/-- When `ρ` is convex on `ℝ`, its scalar subdifferential at `w` equals the closed interval
`[derivWithin ρ (Iio w) w, derivWithin ρ (Ioi w) w]` of left and right derivatives. -/
theorem scalar_subdifferential_eq_Icc {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) (w : ℝ) :
    {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ w + s * (u - w)} =
      Icc (derivWithin ρ (Iio w) w) (derivWithin ρ (Ioi w) w) := by
  have hw_int : w ∈ interior (univ : Set ℝ) := by simp
  ext s; simp only [Set.mem_ofPred_eq, mem_Icc]
  constructor
  · intro hs; refine ⟨?_, ?_⟩
    · rw [hconv.leftDeriv_eq_sSup_slope_of_mem_interior hw_int]
      refine csSup_le ⟨slope ρ w (w - 1), mem_image_of_mem _ ⟨mem_univ _, by linarith⟩⟩ ?_
      rintro _ ⟨u, ⟨-, hlt⟩, rfl⟩
      rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.2 hlt)]; linarith [hs u]
    · rw [hconv.rightDeriv_eq_sInf_slope_of_mem_interior hw_int]
      refine le_csInf ⟨slope ρ w (w + 1), mem_image_of_mem _ ⟨mem_univ _, by linarith⟩⟩ ?_
      rintro _ ⟨u, ⟨-, hgt⟩, rfl⟩
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)]; linarith [hs u]
  · rintro ⟨hlo, hhi⟩ u
    rcases lt_trichotomy u w with hlt | rfl | hgt
    · have hle := (hconv.slope_le_leftDeriv_of_mem_interior (mem_univ u) hw_int hlt).trans hlo
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hle; linarith
    · simp
    · have hle := hhi.trans (hconv.rightDeriv_le_slope_of_mem_interior hw_int (mem_univ u) hgt)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hle; linarith

/-- Closed-form formula for `subdiffDistSq ρ g w lam` when `ρ` is convex on `ℝ` and `0 ≤ lam`:
`(g - max (lam * derivWithin ρ (Iio w) w) (min (lam * derivWithin ρ (Ioi w) w) g)) ^ 2`. -/
theorem subdiffDistSq_eq_of_convexOn {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) {lam : ℝ}
    (hlam : 0 ≤ lam) (g w : ℝ) :
    subdiffDistSq ρ g w lam =
      (g - max (lam * derivWithin ρ (Iio w) w) (min (lam * derivWithin ρ (Ioi w) w) g)) ^ 2 := by
  have hlr : derivWithin ρ (Iio w) w ≤ derivWithin ρ (Ioi w) w :=
    hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
  set a := derivWithin ρ (Iio w) w; set b := derivWithin ρ (Ioi w) w
  set c := max (lam * a) (min (lam * b) g)
  rw [subdiffDistSq_def, scalar_subdifferential_eq_Icc hconv w]
  have hab_lam : lam * a ≤ lam * b := mul_le_mul_of_nonneg_left hlr hlam
  obtain ⟨s₀, hs₀, hcs₀⟩ : ∃ s₀ ∈ Icc a b, lam * s₀ = c := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · exact ⟨a, ⟨le_rfl, hlr⟩, by simp [c]⟩
    · refine ⟨c / lam, ⟨?_, ?_⟩, mul_div_cancel₀ c hlam_pos.ne'⟩
      · rw [le_div_iff₀ hlam_pos, mul_comm]; exact le_max_left _ _
      · rw [div_le_iff₀ hlam_pos, mul_comm]; exact max_le hab_lam (min_le_left _ _)
  refine le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact sq_nonneg _⟩ ⟨s₀, hs₀, by dsimp only; rw [hcs₀]⟩)
    (le_csInf ⟨(g - c) ^ 2, s₀, hs₀, by dsimp only; rw [hcs₀]⟩ ?_)
  rintro _ ⟨s, ⟨hsa, hsb⟩, rfl⟩
  have hslam : lam * a ≤ lam * s := mul_le_mul_of_nonneg_left hsa hlam
  have hsblam : lam * s ≤ lam * b := mul_le_mul_of_nonneg_left hsb hlam
  rcases le_total g (lam * a) with hg1 | hg1
  · rw [show c = lam * a by simp only [c, min_eq_right (hg1.trans hab_lam), max_eq_left hg1]]
    nlinarith
  · rcases le_total g (lam * b) with hg2 | hg2
    · rw [show c = g by simp only [c, min_eq_right hg2, max_eq_right hg1], sub_self,
        zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [show c = lam * b by simp only [c, min_eq_left hg2, max_eq_right hab_lam]]; nlinarith

/-- For convex `ρ` and `0 ≤ lam`, `p ↦ subdiffDistSq ρ p.1 p.2 lam` is Borel measurable on
`ℝ × ℝ`. -/
theorem measurable_subdiffDistSq {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    Measurable (fun p : ℝ × ℝ ↦ subdiffDistSq ρ p.1 p.2 lam) := by
  have hm_l : Measurable (fun w : ℝ ↦ derivWithin ρ (Iio w) w) :=
    Monotone.measurable fun x y hxy ↦ hconv.monotoneOn_leftDeriv (by simp) (by simp) hxy
  have hm_r : Measurable (fun w : ℝ ↦ derivWithin ρ (Ioi w) w) :=
    Monotone.measurable fun x y hxy ↦ hconv.monotoneOn_rightDeriv (by simp) (by simp) hxy
  rw [funext fun p : ℝ × ℝ ↦ subdiffDistSq_eq_of_convexOn hconv hlam p.1 p.2]
  exact (measurable_fst.sub ((measurable_const.mul (hm_l.comp measurable_snd)).max
    ((measurable_const.mul (hm_r.comp measurable_snd)).min measurable_fst))).pow_const 2

/-- For convex `L`-Lipschitz `ρ`, `0 ≤ lam`, and any finite measure `F`, `subdiffDistSq` is
integrable under `(gaussianReal 0 1).prod F`. -/
theorem integrable_subdiffDistSq {ρ : ℝ → ℝ} {L lam : ℝ} (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    Integrable (fun p : ℝ × ℝ ↦ subdiffDistSq ρ p.1 p.2 lam) ((gaussianReal 0 1).prod F) := by
  have hsq_gauss : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hdom : Integrable (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * (lam * L) ^ 2)
      ((gaussianReal 0 1).prod F) :=
    ((hsq_gauss.comp_fst F).const_mul 2).add (integrable_const _)
  refine hdom.mono' (measurable_subdiffDistSq hconv hlam).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (subdiffDistSq_nonneg ρ p.1 p.2 lam)]
  obtain ⟨s, hs⟩ := nonempty_scalar_subdifferential hconv p.2
  have hsL : |s| ≤ L := abs_le_of_mem_scalar_subdifferential hL hLip hs
  have hle : subdiffDistSq ρ p.1 p.2 lam ≤ (p.1 - lam * s) ^ 2 := by
    rw [subdiffDistSq_def]
    exact csInf_le ⟨0, by rintro _ ⟨s', -, rfl⟩; exact sq_nonneg _⟩ ⟨s, hs, rfl⟩
  have hslam : |lam * s| ≤ lam * L := by
    rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left hsL hlam
  have hslam_sq : (lam * s) ^ 2 ≤ (lam * L) ^ 2 := by
    rw [← sq_abs (lam * s), ← sq_abs (lam * L)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hslam.trans (le_abs_self _)) 2
  nlinarith [sq_nonneg (p.1 + lam * s)]

/-- When `ρ` is convex on `ℝ` and differentiable at `w`, its scalar subdifferential at `w` is
the singleton `{deriv ρ w}`, so `subdiffDistSq ρ g w lam = (g - lam * deriv ρ w) ^ 2`. -/
theorem subdiffDistSq_eq_of_differentiableAt {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) {w : ℝ}
    (hd : DifferentiableAt ℝ ρ w) (g lam : ℝ) :
    subdiffDistSq ρ g w lam = (g - lam * deriv ρ w) ^ 2 := by
  have hset : {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ w + s * (u - w)} = {deriv ρ w} := by
    ext s; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; constructor
    · intro hs
      have hmem : s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ (ρ x : EReal)) w := by
        rw [TauCeti.mem_subdifferential_coe_iff]; intro u
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]; linarith [hs u]
      have hfderiv : HasFDerivAt (fun x' : ℝ ↦ ((ρ x' : EReal)).toReal)
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv ρ w)) w := by
        simpa [EReal.toReal_coe] using hd.hasDerivAt.hasFDerivAt
      simpa [innerₗ_apply_apply] using (TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential
        (innerₗ ℝ) hmem (Eventually.of_forall fun x' ↦ EReal.coe_ne_top (ρ x')) hfderiv 1).symm
    · rintro rfl u; exact convexOn_tangent_le hconv hd.hasDerivAt u
  rw [subdiffDistSq_def, hset, image_singleton, csInf_singleton]

end SystemDefs

/-! ### 2. Regularity verification and perspective-scaling coercivity -/

section SystemRegularityAndScaling

/-- Convolving an arbitrary measure `F₂` on `ℝ` with a measure `F₁` that has a density with
respect to Lebesgue `volume` produces an atomless (`NullSingletonClass`) measure. -/
theorem nullSingletonClass_conv_withDensity (F₂ : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    NullSingletonClass (F₂ ∗ volume.withDensity f) where
  measure_singleton x :=
    Measure.conv_absolutelyContinuous (withDensity_absolutelyContinuous volume f)
      (measure_singleton x)

/-- Symmetrically, `(volume.withDensity f) ∗ F₂` has no atoms for any `SFinite` measure `F₂`. -/
theorem nullSingletonClass_withDensity_conv (f : ℝ → ℝ≥0∞) (F₂ : Measure ℝ) [SFinite F₂] :
    NullSingletonClass (volume.withDensity f ∗ F₂) := by
  rw [Measure.conv_comm]; exact nullSingletonClass_conv_withDensity F₂ f

/-- If `F : Measure ℝ` is a probability measure with `(F {0}).toReal = 0`, then
`(F {w : ℝ | w ≠ 0}).toReal = 1` (in particular, `0 < (F {w : ℝ | w ≠ 0}).toReal`). -/
theorem toReal_measure_ne_zero_eq_one (F : Measure ℝ) [IsProbabilityMeasure F]
    (h0 : (F {0}).toReal = 0) : (F {w : ℝ | w ≠ 0}).toReal = 1 := by
  have hF0 : F {0} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top F _)
  rw [show {w : ℝ | w ≠ 0} = ({0} : Set ℝ)ᶜ by ext w; simp,
    prob_compl_eq_one_sub (measurableSet_singleton 0), hF0, tsub_zero, ENNReal.toReal_one]

/-- In particular, any atomless (`NullSingletonClass`) probability measure on `ℝ` assigns unit
mass to `{w : ℝ | w ≠ 0}`. -/
theorem toReal_measure_ne_zero_of_nullSingletonClass (F : Measure ℝ) [IsProbabilityMeasure F]
    [NullSingletonClass F] : (F {w : ℝ | w ≠ 0}).toReal = 1 :=
  toReal_measure_ne_zero_eq_one F (by simp)

/-- **Verification of the system regularity conditions.**
If `ρ : ℝ → ℝ` is convex, differentiable, uniquely minimized at `0`, and has bounded derivative
`|deriv ρ x| ≤ M`, then:
1. `0 < M` and `ρ` is `M`-Lipschitz;
2. for every probability measure `F` on `ℝ` and every `lam ≥ 0`,
   `1 ≤ ∫ p, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F)`;
3. consequently, if `0 < γ < 1` and `(F {0}).toReal = 0`, all hypotheses of the nonlinear
   M-estimator system theorem hold with `δ = γ`. -/
theorem system_conditions_of_differentiable_bounded_deriv
    {ρ : ℝ → ℝ} {M γ : ℝ} (hconv : ConvexOn ℝ univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) (hbdd : ∀ x : ℝ, |deriv ρ x| ≤ M)
    (hγ0 : 0 < γ) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF0 : (F {0}).toReal = 0) :
    0 < M ∧
      LipschitzWith ⟨M, (abs_nonneg (deriv ρ 0)).trans (hbdd 0)⟩ ρ ∧
      0 < (F {w : ℝ | w ≠ 0}).toReal ∧
      (∀ lam : ℝ, 1 ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F)) ∧
      (∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
        1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (deriv ρ 0)).trans (hbdd 0)
  have hM_pos : 0 < M := by
    have hlt1 : ρ 0 < ρ 1 := hmin 1 one_ne_zero
    have hsl := ConvexOn.slope_le_deriv hconv (mem_univ 0) (mem_univ 1) zero_lt_one (hdiff 1)
    rw [slope_def_field, sub_zero, div_one] at hsl
    have hd1 : 0 < deriv ρ 1 := sub_pos.2 hlt1 |>.trans_le hsl
    exact hd1.trans_le ((le_abs_self _).trans (hbdd 1))
  have hLip : LipschitzWith ⟨M, hM0⟩ ρ := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
    change |deriv ρ x| ≤ M
    exact hbdd x
  have hW : 0 < (F {w : ℝ | w ≠ 0}).toReal := by
    rw [toReal_measure_ne_zero_eq_one F hF0]; exact zero_lt_one
  have hint_one : ∀ lam : ℝ,
      1 ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F) := by
    intro lam
    have heq : (fun p : ℝ × ℝ ↦ subdiffDistSq ρ p.1 p.2 lam) =
        fun p : ℝ × ℝ ↦ (p.1 - lam * deriv ρ p.2) ^ 2 :=
      funext fun p ↦ subdiffDistSq_eq_of_differentiableAt hconv (hdiff p.2) p.1 lam
    rw [heq]
    have hmeas_d : Measurable (deriv ρ) := measurable_deriv ρ
    have hsq_g : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have hid_g : Integrable (fun g : ℝ ↦ g) (gaussianReal 0 1) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
        (ae_of_all _ fun g ↦ by simp)
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - lam * deriv ρ p.2) ^ 2)
        ((gaussianReal 0 1).prod F) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * (lam * M) ^ 2)
          ((gaussianReal 0 1).prod F) :=
        ((hsq_g.comp_fst F).const_mul 2).add (integrable_const _)
      refine hdom.mono'
        ((measurable_fst.sub (measurable_const.mul (hmeas_d.comp measurable_snd))).pow_const
          2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |lam * deriv ρ p.2| ≤ |lam| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd p.2) (abs_nonneg lam)
      have h2 : (lam * deriv ρ p.2) ^ 2 ≤ (lam * M) ^ 2 := by
        rw [← sq_abs (lam * deriv ρ p.2), ← sq_abs (lam * M), abs_mul lam M, abs_of_pos hM_pos]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (p.1 + lam * deriv ρ p.2)]
    rw [MeasureTheory.integral_prod_symm _ hprod_int]
    have hslice (w : ℝ) :
        1 ≤ ∫ g : ℝ, (g - lam * deriv ρ w) ^ 2 ∂(gaussianReal 0 1) := by
      set c := lam * deriv ρ w
      have hexp : ∀ g : ℝ, (g - c) ^ 2 = g ^ 2 + (-2 * c * g + c ^ 2) := fun g ↦ by ring
      simp_rw [hexp]
      have hint2 : Integrable (fun g : ℝ ↦ -2 * c * g + c ^ 2) (gaussianReal 0 1) :=
        (hid_g.const_mul (-2 * c)).add (integrable_const (c ^ 2))
      rw [integral_add hsq_g hint2, integral_add (hid_g.const_mul (-2 * c))
        (integrable_const (c ^ 2)), TauCeti.Probability.integral_sq_gaussianReal 0 1,
        integral_const_mul, integral_id_gaussianReal, integral_const]
      simp only [zero_pow two_ne_zero, NNReal.coe_one, zero_add, mul_zero, add_zero, probReal_univ,
        one_smul]
      linarith [sq_nonneg c]
    have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂F := by simp
    rw [h1]
    exact integral_mono_ae (integrable_const 1) hprod_int.integral_prod_right (ae_of_all F hslice)
  refine ⟨hM_pos, hLip, hW, hint_one, ⟨γ, hγ0, fun lam _ ↦ ?_⟩⟩
  linarith [hint_one lam]

/-- Perspective-rescaled loss `ρ_λ(x) = λ^2 ρ(x / λ)` used in adaptive scale tuning. -/
def scaledLoss (ρ : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  lam ^ 2 * ρ (x / lam)

/-- Definitional unfolding of `scaledLoss`. -/
theorem scaledLoss_def (ρ : ℝ → ℝ) (lam x : ℝ) :
    scaledLoss ρ lam x = lam ^ 2 * ρ (x / lam) := by
  rfl

/-- **Coercivity and regularity of `scaledLoss`.**
Suppose `ρ : ℝ → ℝ` is convex, differentiable, uniquely minimized at `0`, and `L`-Lipschitz
(`0 < L`). Then there exist `r ∈ (0, 1]` and `b₀ ≥ 0` depending *only* on `(ρ, L)` such that for
every `lam > 0`:
1. `scaledLoss ρ lam` is convex, differentiable, uniquely minimized at `0`, and
   `(lam * L)`-Lipschitz;
2. `deriv (scaledLoss ρ lam) x = lam * deriv ρ (x / lam)` for all `x`;
3. `r * (|x| - lam * b₀) ≤ (scaledLoss ρ lam x - scaledLoss ρ lam 0) / (lam * L)` for all `x`. -/
theorem scaledLoss_regularity_and_coercivity
    {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hconv : ConvexOn ℝ univ ρ)
    (hdiff : Differentiable ℝ ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (hLip : LipschitzWith ⟨L, hL.le⟩ ρ) :
    ∃ r > (0 : ℝ), r ≤ 1 ∧ ∃ b₀ ≥ (0 : ℝ),
      ∀ {lam : ℝ} (hlam : 0 < lam),
        ConvexOn ℝ univ (scaledLoss ρ lam) ∧
        Differentiable ℝ (scaledLoss ρ lam) ∧
        (∀ x : ℝ, deriv (scaledLoss ρ lam) x = lam * deriv ρ (x / lam)) ∧
        (∀ x : ℝ, x ≠ 0 → scaledLoss ρ lam 0 < scaledLoss ρ lam x) ∧
        LipschitzWith ⟨lam * L, mul_nonneg hlam.le hL.le⟩ (scaledLoss ρ lam) ∧
        (∀ x : ℝ, r * (|x| - lam * b₀) ≤
          (scaledLoss ρ lam x - scaledLoss ρ lam 0) / (lam * L)) := by
  have hd_pos : 0 < deriv ρ 1 := by
    have hsl := ConvexOn.slope_le_deriv hconv (mem_univ 0) (mem_univ 1) zero_lt_one (hdiff 1)
    rw [slope_def_field, sub_zero, div_one] at hsl
    exact (sub_pos.2 (hmin 1 one_ne_zero)).trans_le hsl
  have hd_neg : deriv ρ (-1) < 0 := by
    have hsl := ConvexOn.deriv_le_slope hconv (mem_univ (-1)) (mem_univ 0)
      (by norm_num : (-1 : ℝ) < 0) (hdiff (-1))
    rw [slope_def_field, show (0 : ℝ) - (-1) = 1 by ring, div_one] at hsl
    have hlt := hmin (-1) (by norm_num)
    linarith
  have hd1_le : deriv ρ 1 ≤ L := by
    have hs := fun u ↦ convexOn_tangent_le hconv (hdiff 1).hasDerivAt u
    exact (abs_le.1 (abs_le_of_mem_scalar_subdifferential hL.le hLip hs)).2
  set m := min (deriv ρ 1) (-deriv ρ (-1))
  have hm_pos : 0 < m := lt_min hd_pos (neg_pos.2 hd_neg)
  have hm_le_L : m ≤ L := (min_le_left _ _).trans hd1_le
  set r := m / L
  have hr_pos : 0 < r := div_pos hm_pos hL
  have hr_le : r ≤ 1 := (div_le_one hL).2 hm_le_L
  set M₀ := max |deriv ρ 1 - ρ 1 + ρ 0| |-deriv ρ (-1) - ρ (-1) + ρ 0|
  have hM₀_nonneg : 0 ≤ M₀ := (abs_nonneg _).trans (le_max_left _ _)
  set b₀ := M₀ / m
  have hb₀_nonneg : 0 ≤ b₀ := div_nonneg hM₀_nonneg hm_pos.le
  refine ⟨r, hr_pos, hr_le, b₀, hb₀_nonneg, fun {lam} hlam ↦ ?_⟩
  have hconv_lam : ConvexOn ℝ univ (scaledLoss ρ lam) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [scaledLoss_def, smul_eq_mul]
    have hlin : (a * x + b * y) / lam = a * (x / lam) + b * (y / lam) := by ring
    have hc := hconv.2 (mem_univ (x / lam)) (mem_univ (y / lam)) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [hlin]
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg lam)]
  have hhasDeriv : ∀ x : ℝ, HasDerivAt (scaledLoss ρ lam) (lam * deriv ρ (x / lam)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ u / lam) (1 / lam) x := by
      simpa using (hasDerivAt_id x).div_const lam
    have h2 := ((hdiff (x / lam)).hasDerivAt.comp x h1).const_mul (lam ^ 2)
    have halg : lam ^ 2 * (deriv ρ (x / lam) * (1 / lam)) = lam * deriv ρ (x / lam) := by
      field_simp [hlam.ne']
    exact halg ▸ h2
  have hdiff_lam : Differentiable ℝ (scaledLoss ρ lam) :=
    fun x ↦ (hhasDeriv x).differentiableAt
  have hderiv_lam : ∀ x : ℝ, deriv (scaledLoss ρ lam) x = lam * deriv ρ (x / lam) :=
    fun x ↦ (hhasDeriv x).deriv
  have hmin_lam : ∀ x : ℝ, x ≠ 0 → scaledLoss ρ lam 0 < scaledLoss ρ lam x := by
    intro x hx
    simp only [scaledLoss_def, zero_div]
    exact mul_lt_mul_of_pos_left (hmin (x / lam) (div_ne_zero hx hlam.ne')) (sq_pos_of_pos hlam)
  have hLip_lam : LipschitzWith ⟨lam * L, mul_nonneg hlam.le hL.le⟩ (scaledLoss ρ lam) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, scaledLoss_def, ← mul_sub, abs_mul, abs_pow, abs_of_pos hlam]
    have hxy : |ρ (x / lam) - ρ (y / lam)| ≤ L * |x / lam - y / lam| := by
      have h0 := hLip.dist_le_mul (x / lam) (y / lam)
      rwa [Real.dist_eq, Real.dist_eq] at h0
    have hdiv : |x / lam - y / lam| = |x - y| / lam := by
      rw [← sub_div, abs_div, abs_of_pos hlam]
    calc lam ^ 2 * |ρ (x / lam) - ρ (y / lam)|
        ≤ lam ^ 2 * (L * (|x - y| / lam)) :=
          mul_le_mul_of_nonneg_left (hdiv ▸ hxy) (sq_nonneg lam)
      _ = (⟨lam * L, mul_nonneg hlam.le hL.le⟩ : ℝ≥0) * |x - y| := by
          change _ = (lam * L) * |x - y|
          field_simp [hlam.ne']
  refine ⟨hconv_lam, hdiff_lam, hderiv_lam, hmin_lam, hLip_lam, fun x ↦ ?_⟩
  have htan_pos := convexOn_tangent_le hconv (hdiff 1).hasDerivAt (x / lam)
  have htan_neg := convexOn_tangent_le hconv (hdiff (-1)).hasDerivAt (x / lam)
  have hlo : m * (|x| / lam) - M₀ ≤ ρ (x / lam) - ρ 0 := by
    rcases le_total 0 x with hx0 | hx0
    · have habs : |x| / lam = x / lam := by rw [abs_of_nonneg hx0]
      have hm1 : m * (x / lam) ≤ deriv ρ 1 * (x / lam) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg hx0 hlam.le)
      have hM1 : deriv ρ 1 - ρ 1 + ρ 0 ≤ M₀ :=
        (le_abs_self _).trans (le_max_left _ _)
      rw [habs]; linarith
    · have habs : |x| / lam = -(x / lam) := by rw [abs_of_nonpos hx0, neg_div]
      have hm2 : m * (-(x / lam)) ≤ (-deriv ρ (-1)) * (-(x / lam)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _)
          (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hx0 hlam.le))
      have hM2 : -deriv ρ (-1) - ρ (-1) + ρ 0 ≤ M₀ :=
        (le_abs_self _).trans (le_max_right _ _)
      rw [habs]; linarith
  have hscaled : lam * m * |x| - lam ^ 2 * M₀ ≤ scaledLoss ρ lam x - scaledLoss ρ lam 0 := by
    simp only [scaledLoss_def, zero_div]
    have hmul := mul_le_mul_of_nonneg_left hlo (sq_nonneg lam)
    have hid : lam ^ 2 * (m * (|x| / lam) - M₀) = lam * m * |x| - lam ^ 2 * M₀ := by
      field_simp [hlam.ne']
    linarith
  have hden_pos : 0 < lam * L := mul_pos hlam hL
  rw [le_div_iff₀ hden_pos]
  have hr_eq : r * (|x| - lam * b₀) * (lam * L) = lam * m * |x| - lam ^ 2 * M₀ := by
    simp only [r, b₀]
    field_simp [hL.ne', hm_pos.ne']
  linarith

end SystemRegularityAndScaling

end ProbabilityTheory

end

end
