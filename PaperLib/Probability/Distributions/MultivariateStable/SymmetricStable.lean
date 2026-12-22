module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Stable.Exponent
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Moments

/-!
# Multivariate Symmetric $\alpha$-Stable Laws and Spectral Measures

This module develops foundational theory under standard Lean axioms for scalar signed powers,
antipodal symmetry and symmetric finite spectral measures on the Euclidean unit sphere, spectral
scale exponents, multivariate symmetric $\alpha$-stable ($S\alpha S$) random vectors, and
constructive discrete realizations via independent scalar symmetric stable coordinates.

## Main definitions

- `PaperLib.ProbabilityTheory.signedPower`: scalar signed power `|x| ^ a * Real.sign x`.
- `PaperLib.ProbabilityTheory.unitSphereNeg`: antipodal involution on the Euclidean unit sphere.
- `PaperLib.ProbabilityTheory.IsSymmetricSpectralMeasure`,
  `PaperLib.ProbabilityTheory.symmDiracSpectralMeasure`: symmetric finite spectral measures and
  finite symmetric Dirac combinations.
- `PaperLib.ProbabilityTheory.spectralScaleExponent`: spectral scale exponent
  $\int_{S} |\langle \theta, s \rangle|^\alpha \, \Gamma(\mathrm{d}s)$.
- `PaperLib.ProbabilityTheory.IsMultivariateSAS`: multivariate $S\alpha S$ random vectors.
- `PaperLib.ProbabilityTheory.symmDiracStableProductMeasure`,
  `PaperLib.ProbabilityTheory.symmDiracStableVector`: discrete spectral-measure realization.

## Main results

- `PaperLib.ProbabilityTheory.charFun_stableMeasure_zero_zero`: full complex characteristic
  function of centered symmetric scalar $\alpha$-stable laws.
- `PaperLib.ProbabilityTheory.signedPower_mul`, `PaperLib.ProbabilityTheory.signedPower_pow`,
  `PaperLib.ProbabilityTheory.mul_signedPower_sub_one`,
  `PaperLib.ProbabilityTheory.measurable_signedPower`,
  `PaperLib.ProbabilityTheory.continuous_signedPower`,
  `PaperLib.ProbabilityTheory.hasDerivAt_abs_rpow`: algebraic, regularity, and derivative
  identities for signed powers.
- `PaperLib.ProbabilityTheory.isSymmetricSpectralMeasure_symmDiracSpectralMeasure`,
  `PaperLib.ProbabilityTheory.integral_symmDiracSpectralMeasure`: symmetry and integration
  formulas for finite symmetric Dirac spectral measures.
- `PaperLib.ProbabilityTheory.spectralScaleExponent_smul`,
  `PaperLib.ProbabilityTheory.spectralScaleExponent_add_le`,
  `PaperLib.ProbabilityTheory.spectralScaleExponent_rpow_inv_add_le`,
  `PaperLib.ProbabilityTheory.spectralScaleExponent_symmDiracSpectralMeasure`: homogeneity and
  triangle bounds for the spectral scale exponent.
- `PaperLib.ProbabilityTheory.IsMultivariateSAS.hasLaw_inner`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.hasLaw_apply`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.integrable_abs_rpow_inner_iff`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.integrable_inner`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.integrable_norm`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.integral_inner_eq_zero`: one-dimensional
  projections, fractional moments, and first-moment integrability.
- `PaperLib.ProbabilityTheory.isMultivariateSAS_symmDirac`,
  `PaperLib.ProbabilityTheory.isMultivariateSAS_zero`,
  `PaperLib.ProbabilityTheory.not_isMultivariateSAS_const_nonzero`: discrete spectral-measure
  realization and zero / non-constant witnesses.

## References

- G. Samorodnitsky and M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall/CRC,
  2017. DOI: 10.1201/9780203738818.
- S. J. Press, *Multivariate Stable Distributions*, J. Multivariate Anal. 2 (1972), 444–462.
  DOI: 10.1016/0047-259x(72)90038-3.
- G. Miller, *Properties of Certain Symmetric Stable Distributions*, J. Multivariate Anal. 8
  (1978), 346–360. DOI: 10.1016/0047-259x(78)90058-1.
* Prashant Giri, Aleksandra Grzesiek, Wojciech Żuławiński, S. Sundar, Agnieszka Wyłomańska, *The
  modified Yule-Walker method for multidimensional infinite-variance periodic autoregressive
  model of order 1*, arXiv:2308.11293 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-- Full complex characteristic function of a centered symmetric scalar $\alpha$-stable law
`TauCeti.Probability.stableMeasure α 0 s 0` for `α ∈ Set.Ioc 0 2`. -/
theorem charFun_stableMeasure_zero_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (s : ℝ≥0) (t : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 s 0) t =
      ((Real.exp (-|(s : ℝ) * t| ^ α) : ℝ) : ℂ) := by
  have hψ : TauCeti.Probability.stableCharacteristicExponent α 0 ((s : ℝ) * t) =
      ((-|(s : ℝ) * t| ^ α : ℝ) : ℂ) :=
    Complex.ext (by simp [hα.1.ne'])
      (by rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp)
  rw [TauCeti.Probability.charFun_stableMeasure hα (by simp), hψ]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, Complex.ofReal_exp]

/-! ### Signed Powers on `ℝ` -/

section SignedPower

/-- The signed power `x ^⟨a⟩ = |x| ^ a * Real.sign x` on `ℝ`. -/
def signedPower (x a : ℝ) : ℝ :=
  |x| ^ a * Real.sign x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.signedPower`. -/
theorem signedPower_def (x a : ℝ) : signedPower x a = |x| ^ a * Real.sign x :=
  by rfl

/-- The signed power vanishes when the base is `0`. -/
@[simp, grind =]
theorem signedPower_zero_left (a : ℝ) : signedPower 0 a = 0 := by
  simp [signedPower]

/-- At exponent `0`, the signed power reduces to `Real.sign`. -/
@[simp, grind =]
theorem signedPower_zero_right (x : ℝ) : signedPower x 0 = Real.sign x := by
  simp [signedPower]

private lemma abs_mul_sign (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx]; ring
  · simp
  · rw [abs_of_pos hx, Real.sign_of_pos hx]; ring

/-- At exponent `1`, the signed power is the identity on `ℝ`. -/
@[simp, grind =]
theorem signedPower_one_right (x : ℝ) : signedPower x 1 = x := by
  simpa [signedPower] using abs_mul_sign x

/-- Negating the base negates `signedPower`. -/
@[simp]
theorem signedPower_neg_left (x a : ℝ) : signedPower (-x) a = -signedPower x a := by
  simp [signedPower, Real.sign_neg]

/-- For nonnegative `x` and nonzero exponent `a`, `signedPower x a = x ^ a`. -/
theorem signedPower_of_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0) :
    signedPower x a = x ^ a := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow ha]
  · simp [signedPower, abs_of_pos hx_pos, Real.sign_of_pos hx_pos]

/-- For strictly positive `x` and any exponent `a`, `signedPower x a = x ^ a`. -/
theorem signedPower_of_pos {x : ℝ} (hx : 0 < x) (a : ℝ) : signedPower x a = x ^ a := by
  simp [signedPower, abs_of_pos hx, Real.sign_of_pos hx]

/-- For strictly negative `x` and any exponent `a`, `signedPower x a = -((-x) ^ a)`. -/
theorem signedPower_of_neg {x : ℝ} (hx : x < 0) (a : ℝ) : signedPower x a = -((-x) ^ a) := by
  simp [signedPower, abs_of_neg hx, Real.sign_of_neg hx]

private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, *]

/-- `signedPower (·) a` is multiplicative on `ℝ`. -/
theorem signedPower_mul (x y a : ℝ) :
    signedPower (x * y) a = signedPower x a * signedPower y a := by
  rcases eq_or_ne x 0 with rfl | _
  · simp
  rcases eq_or_ne y 0 with rfl | _
  · simp
  simp only [signedPower, abs_mul, real_sign_mul,
    Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
  ring

/-- `signedPower (·) a` commutes with natural-number powers. -/
theorem signedPower_pow (x a : ℝ) (n : ℕ) :
    signedPower (x ^ n) a = (signedPower x a) ^ n := by
  induction n with
  | zero => simp [signedPower]
  | succ n ih => rw [pow_succ, pow_succ, signedPower_mul, ih]

/-- For `0 < q`, multiplying `x` by `signedPower x (q - 1)` yields `|x| ^ q`. -/
theorem mul_signedPower_sub_one {q : ℝ} (hq : 0 < q) (x : ℝ) :
    x * signedPower x (q - 1) = |x| ^ q := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hq.ne']
  have h1 : x * Real.sign x = |x| := by
    rcases hx.lt_or_gt with hx' | hx'
    · rw [Real.sign_of_neg hx', abs_of_neg hx']; ring
    · rw [Real.sign_of_pos hx', abs_of_pos hx']; ring
  calc
    x * signedPower x (q - 1) = |x| ^ (q - 1) * (x * Real.sign x) := by
      rw [signedPower_def]; ring
    _ = |x| ^ (q - 1) * |x| ^ (1 : ℝ) := by rw [h1, Real.rpow_one]
    _ = |x| ^ q := by
      rw [← Real.rpow_add (abs_pos.mpr hx)]
      ring_nf

/-- For `0 < a`, `|signedPower x a| = |x| ^ a`. -/
theorem abs_signedPower_of_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |signedPower x a| = |x| ^ a := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow ha.ne']
  have hs : |Real.sign x| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]
  rw [signedPower_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), hs, mul_one]

/-- For `0 ≤ a`, `|signedPower x a| ≤ |x| ^ a`. -/
theorem abs_signedPower_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |signedPower x a| ≤ |x| ^ a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [signedPower_zero_right, Real.rpow_zero]
    rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  · exact (abs_signedPower_of_pos ha_pos x).le

private lemma measurable_real_sign : Measurable Real.sign := by
  change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const

/-- For every real exponent `a`, `x ↦ signedPower x a` is measurable. -/
@[fun_prop]
theorem measurable_signedPower (a : ℝ) : Measurable (fun x ↦ signedPower x a) := by
  change Measurable fun x : ℝ ↦ |x| ^ a * Real.sign x
  exact (continuous_abs.measurable.pow_const a).mul measurable_real_sign

/-- For `0 < a`, `x ↦ signedPower x a` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_signedPower {a : ℝ} (ha : 0 < a) :
    Continuous (fun x ↦ signedPower x a) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcont : ContinuousAt (fun t : ℝ ↦ -((-t) ^ a)) x :=
      ((continuousAt_id.neg).rpow_const (Or.inl (neg_pos.mpr hx).ne')).neg
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    exact signedPower_of_neg ht a
  · have hlim : Tendsto (fun t : ℝ ↦ |t| ^ a) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow ha.ne'] using
        ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const (Or.inr ha.le)).tendsto
    have hzero : Tendsto (fun t : ℝ ↦ signedPower t a) (𝓝 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun t ↦ ?_) hlim)
      rw [Real.norm_eq_abs, abs_signedPower_of_pos ha t]
    simpa [ContinuousAt] using hzero
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ a) x :=
      continuousAt_id.rpow_const (Or.inl hx.ne')
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with t ht
    exact signedPower_of_pos ht a

/-- For `1 < α`, `t ↦ |t| ^ α` is differentiable everywhere on `ℝ` with derivative
`α * signedPower x (α - 1)`. -/
theorem hasDerivAt_abs_rpow {α : ℝ} (hα : 1 < α) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α) (α * signedPower x (α - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ α) =ᶠ[𝓝 x] (fun t : ℝ ↦ (-t) ^ α) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ (-t) ^ α) (α * (-x) ^ (α - 1) * (-1)) x := by
      have h := ((hasDerivAt_id x).neg).rpow_const (p := α) (Or.inl (neg_pos.mpr hx).ne')
      exact h.congr_deriv (by simp)
    refine (hneg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPower_of_neg hx (α - 1)]
    ring
  · have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    rw [signedPower_zero_left, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα1.ne'] using
        ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const (Or.inr hα1.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_compl_singleton_iff] at ht
    have ht0 : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow hα0, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      |t|⁻¹ * |t| ^ α = |t|⁻¹ * (|t| ^ (α - 1) * |t|) := by
        rw [← Real.rpow_add_one ht0.ne']
        ring_nf
      _ ≤ |t| ^ (α - 1) := by
        rw [mul_comm |t|⁻¹ _, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
  · have hev : (fun t : ℝ ↦ |t| ^ α) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ α) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    have hpos : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    refine (hpos.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPower_of_pos hx (α - 1)]

end SignedPower

/-! ### Unit Sphere Symmetry and Symmetric Spectral Measures -/

section SpectralMeasure

variable {ι : Type*} [Fintype ι]

/-- Antipodal negation on the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`. -/
def unitSphereNeg (s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
  ⟨-s.val, by simp⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.unitSphereNeg`. -/
theorem unitSphereNeg_def (s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    unitSphereNeg s = ⟨-s.val, by simp⟩ :=
  by rfl

/-- Coercion of `unitSphereNeg s` to `EuclideanSpace ℝ ι` is `-s.1`. -/
@[simp]
theorem unitSphereNeg_coe (s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    (unitSphereNeg s : EuclideanSpace ℝ ι) = -s.val :=
  by rfl

/-- Applying `unitSphereNeg` twice returns the original point on the sphere. -/
@[simp, grind =]
theorem unitSphereNeg_unitSphereNeg (s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    unitSphereNeg (unitSphereNeg s) = s := by
  ext i
  simp

/-- `unitSphereNeg` is an involution on the unit sphere. -/
theorem unitSphereNeg_involutive : Function.Involutive (unitSphereNeg (ι := ι)) :=
  unitSphereNeg_unitSphereNeg

/-- `unitSphereNeg` is continuous on the unit sphere. -/
@[fun_prop]
theorem continuous_unitSphereNeg : Continuous (unitSphereNeg (ι := ι)) :=
  continuous_subtypeVal.neg.subtype_mk _

/-- `unitSphereNeg` is measurable on the unit sphere. -/
@[fun_prop]
theorem measurable_unitSphereNeg : Measurable (unitSphereNeg (ι := ι)) :=
  continuous_unitSphereNeg.measurable

/-- A measure on the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ ι) 1` is a symmetric
spectral measure if it is finite and invariant under antipodal negation `unitSphereNeg`. -/
def IsSymmetricSpectralMeasure (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) : Prop :=
  IsFiniteMeasure Γ ∧ Γ.map unitSphereNeg = Γ

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsSymmetricSpectralMeasure`. -/
theorem isSymmetricSpectralMeasure_def
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) :
    IsSymmetricSpectralMeasure Γ = (IsFiniteMeasure Γ ∧ Γ.map unitSphereNeg = Γ) :=
  by rfl

/-- Equivalence characterizing `PaperLib.ProbabilityTheory.IsSymmetricSpectralMeasure`. -/
@[simp, grind =]
theorem isSymmetricSpectralMeasure_iff
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} :
    IsSymmetricSpectralMeasure Γ ↔ IsFiniteMeasure Γ ∧ Γ.map unitSphereNeg = Γ :=
  Iff.rfl

namespace IsSymmetricSpectralMeasure

/-- A symmetric spectral measure is finite. -/
theorem isFiniteMeasure {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    (hΓ : IsSymmetricSpectralMeasure Γ) : IsFiniteMeasure Γ :=
  hΓ.1

/-- A symmetric spectral measure is invariant under pushforward by `unitSphereNeg`. -/
theorem map_neg {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    (hΓ : IsSymmetricSpectralMeasure Γ) : Γ.map unitSphereNeg = Γ :=
  hΓ.2

end IsSymmetricSpectralMeasure

/-- The zero measure on the unit sphere is a symmetric spectral measure. -/
theorem isSymmetricSpectralMeasure_zero :
    IsSymmetricSpectralMeasure (0 : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  ⟨inferInstance, Measure.map_zero _⟩

/-- Finite symmetric Dirac spectral measure on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`
associated with nonnegative weights `w` and directions `d`. -/
def symmDiracSpectralMeasure {κ : Type*} [Fintype κ] (w : κ → ℝ≥0)
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
  ∑ k, (w k : ℝ≥0∞) • (Measure.dirac (d k) + Measure.dirac (unitSphereNeg (d k)))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.symmDiracSpectralMeasure`. -/
theorem symmDiracSpectralMeasure_def {κ : Type*} [Fintype κ] (w : κ → ℝ≥0)
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    symmDiracSpectralMeasure w d =
      ∑ k, (w k : ℝ≥0∞) • (Measure.dirac (d k) + Measure.dirac (unitSphereNeg (d k))) :=
  by rfl

private lemma measure_map_finset_sum {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (s : Finset κ) (μ : κ → Measure α) :
    (∑ k ∈ s, μ k).map f = ∑ k ∈ s, (μ k).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

/-- Every `symmDiracSpectralMeasure w d` is a symmetric finite spectral measure. -/
theorem isSymmetricSpectralMeasure_symmDiracSpectralMeasure {κ : Type*} [Fintype κ]
    (w : κ → ℝ≥0) (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    IsSymmetricSpectralMeasure (symmDiracSpectralMeasure w d) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [symmDiracSpectralMeasure, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, add_apply, measure_univ, ENNReal.sum_lt_top]
    intro k _
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (by norm_num)
  · rw [symmDiracSpectralMeasure_def, measure_map_finset_sum measurable_unitSphereNeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.map_smul _ measurable_unitSphereNeg.aemeasurable,
      Measure.map_add _ _ measurable_unitSphereNeg,
      Measure.map_dirac' measurable_unitSphereNeg, Measure.map_dirac' measurable_unitSphereNeg,
      unitSphereNeg_unitSphereNeg, add_comm]

/-- Integration against `symmDiracSpectralMeasure w d` equals the `w`-weighted sum over
antipodal pairs `d k` and `unitSphereNeg (d k)`. -/
theorem integral_symmDiracSpectralMeasure {κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : κ → ℝ≥0) (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → E) :
    ∫ s, f s ∂symmDiracSpectralMeasure w d =
      ∑ k, (w k : ℝ) • (f (d k) + f (unitSphereNeg (d k))) := by
  rw [symmDiracSpectralMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by finiteness))
      (integrable_dirac (by finiteness)), integral_dirac, integral_dirac,
      ENNReal.coe_toReal]
  · intro k _
    exact ((integrable_dirac (by finiteness)).add_measure
      (integrable_dirac (by finiteness))).smul_measure ENNReal.coe_ne_top

end SpectralMeasure

/-! ### Spectral Scale Exponent and Multivariate $S\alpha S$ Laws -/

section MultivariateSAS

variable {ι : Type*} [Fintype ι]

/-- Spectral scale exponent `∫ s, |⟪θ, s.1⟫| ^ α ∂Γ` of a spectral measure `Γ` on the Euclidean
unit sphere in direction `θ`. -/
def spectralScaleExponent (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∫ s, |⟪θ, s.val⟫| ^ α ∂Γ

/-- Definitional expansion of `PaperLib.ProbabilityTheory.spectralScaleExponent`. -/
theorem spectralScaleExponent_def (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (θ : EuclideanSpace ℝ ι) :
    spectralScaleExponent α Γ θ = ∫ s, |⟪θ, s.val⟫| ^ α ∂Γ :=
  by rfl

/-- `spectralScaleExponent` is always nonnegative. -/
theorem spectralScaleExponent_nonneg (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (θ : EuclideanSpace ℝ ι) :
    0 ≤ spectralScaleExponent α Γ θ :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- At `θ = 0` and nonzero exponent `α ≠ 0`, `spectralScaleExponent α Γ 0 = 0`. -/
@[simp]
theorem spectralScaleExponent_zero {α : ℝ} (hα : α ≠ 0)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) :
    spectralScaleExponent α Γ 0 = 0 := by
  simp [spectralScaleExponent, Real.zero_rpow hα]

/-- Negating the frequency vector leaves `spectralScaleExponent` unchanged. -/
@[simp]
theorem spectralScaleExponent_neg (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (θ : EuclideanSpace ℝ ι) :
    spectralScaleExponent α Γ (-θ) = spectralScaleExponent α Γ θ := by
  simp [spectralScaleExponent, inner_neg_left]

/-- Scaling the frequency vector by `c : ℝ` scales `spectralScaleExponent` by `|c| ^ α`. -/
theorem spectralScaleExponent_smul (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    spectralScaleExponent α Γ (c • θ) = |c| ^ α * spectralScaleExponent α Γ θ := by
  rw [spectralScaleExponent_def, spectralScaleExponent_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all Γ fun s ↦ ?_)
  dsimp only
  rw [inner_smul_left, RCLike.conj_to_real, abs_mul]
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rcases eq_or_ne c 0 with rfl | _
    · simp [Real.zero_rpow hα]
    · rcases eq_or_ne ⟪θ, s.val⟫ 0 with h0 | _
      · simp [h0, Real.zero_rpow hα]
      · exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)

private lemma integrable_abs_inner_rpow {α : ℝ} (hα : 0 ≤ α)
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} [IsFiniteMeasure Γ]
    (θ : EuclideanSpace ℝ ι) :
    Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ |⟪θ, s.val⟫| ^ α) Γ := by
  have hmeas : AEStronglyMeasurable
      (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ |⟪θ, s.val⟫| ^ α) Γ :=
    (((continuous_const.inner continuous_subtypeVal).abs).rpow_const
      (fun _ ↦ Or.inr hα)).aestronglyMeasurable
  refine (integrable_const (‖θ‖ ^ α)).mono' hmeas (ae_of_all Γ fun s ↦ ?_)
  have hs1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [hs1] using abs_real_inner_le_norm θ s.val) hα

/-- Subadditivity of `spectralScaleExponent` for exponents `0 ≤ α ≤ 1` and finite `Γ`. -/
theorem spectralScaleExponent_add_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} [IsFiniteMeasure Γ]
    (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    spectralScaleExponent α Γ (θ₁ + θ₂) ≤
      spectralScaleExponent α Γ θ₁ + spectralScaleExponent α Γ θ₂ := by
  have h1 := integrable_abs_inner_rpow hα0 (Γ := Γ) θ₁
  have h2 := integrable_abs_inner_rpow hα0 (Γ := Γ) θ₂
  have h12 := integrable_abs_inner_rpow hα0 (Γ := Γ) (θ₁ + θ₂)
  rw [spectralScaleExponent_def, spectralScaleExponent_def, spectralScaleExponent_def,
    ← integral_add h1 h2]
  refine integral_mono h12 (h1.add h2) fun s ↦ ?_
  rw [inner_add_left]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hα0).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα0 hα1)

/-- Minkowski triangle inequality for `(spectralScaleExponent α Γ ·) ^ α⁻¹` when `1 ≤ α` and
`Γ` is finite. -/
theorem spectralScaleExponent_rpow_inv_add_le {α : ℝ} (hα1 : 1 ≤ α)
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} [IsFiniteMeasure Γ]
    (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    (spectralScaleExponent α Γ (θ₁ + θ₂)) ^ α⁻¹ ≤
      (spectralScaleExponent α Γ θ₁) ^ α⁻¹ + (spectralScaleExponent α Γ θ₂) ^ α⁻¹ := by
  let p : ℝ≥0∞ := ENNReal.ofReal α
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hα1
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpto : p.toReal = α := ENNReal.toReal_ofReal hα0.le
  let f₁ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun s ↦ ⟪θ₁, s.val⟫
  let f₂ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun s ↦ ⟪θ₂, s.val⟫
  have hf₁_cont : Continuous f₁ := continuous_const.inner continuous_subtypeVal
  have hf₂_cont : Continuous f₂ := continuous_const.inner continuous_subtypeVal
  have hf₁_mem : MemLp f₁ p Γ :=
    MemLp.of_bound hf₁_cont.aestronglyMeasurable ‖θ₁‖ (ae_of_all Γ fun s ↦ by
      have hs1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
      simpa [f₁, hs1] using abs_real_inner_le_norm θ₁ s.val)
  have hsum : f₁ + f₂ = fun s ↦ ⟪θ₁ + θ₂, s.val⟫ := by
    ext s
    exact (inner_add_left θ₁ θ₂ s.val).symm
  have hlp₁ : lpNorm f₁ p Γ = (spectralScaleExponent α Γ θ₁) ^ α⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hf₁_cont.aestronglyMeasurable, hpto]
    rfl
  have hlp₂ : lpNorm f₂ p Γ = (spectralScaleExponent α Γ θ₂) ^ α⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hf₂_cont.aestronglyMeasurable, hpto]
    rfl
  have hlp₁₂ : lpNorm (f₁ + f₂) p Γ = (spectralScaleExponent α Γ (θ₁ + θ₂)) ^ α⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop
        (hf₁_cont.add hf₂_cont).aestronglyMeasurable, hpto, hsum]
    rfl
  rw [← hlp₁₂, ← hlp₁, ← hlp₂]
  exact lpNorm_add_le hf₁_mem hp1

/-- Spectral scale exponent of a finite symmetric Dirac spectral measure
`symmDiracSpectralMeasure w d`. -/
theorem spectralScaleExponent_symmDiracSpectralMeasure {κ : Type*} [Fintype κ]
    (α : ℝ) (w : κ → ℝ≥0) (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (θ : EuclideanSpace ℝ ι) :
    spectralScaleExponent α (symmDiracSpectralMeasure w d) θ =
      ∑ k, (2 * (w k : ℝ)) * |⟪θ, (d k).val⟫| ^ α := by
  rw [spectralScaleExponent_def, integral_symmDiracSpectralMeasure]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [unitSphereNeg_coe, inner_neg_right, abs_neg, smul_eq_mul]
  ring

/-- A random vector `Z : Ω → EuclideanSpace ℝ ι` has a multivariate symmetric `α`-stable
(`SαS`) law with spectral measure `Γ` under `P` when `P` is a probability measure, `0 < α ≤ 2`,
`Γ` is a symmetric finite spectral measure on the unit sphere, `Z` is `P`-a.e. measurable, and
`charFun (P.map Z) θ = exp (-spectralScaleExponent α Γ θ)` for all `θ`. -/
def IsMultivariateSAS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (Z : Ω → EuclideanSpace ℝ ι) : Prop :=
  IsProbabilityMeasure P ∧ 0 < α ∧ α ≤ 2 ∧ IsSymmetricSpectralMeasure Γ ∧
    AEMeasurable Z P ∧
    ∀ θ : EuclideanSpace ℝ ι,
      charFun (P.map Z) θ = ((Real.exp (-spectralScaleExponent α Γ θ) : ℝ) : ℂ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsMultivariateSAS`. -/
theorem isMultivariateSAS_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (Z : Ω → EuclideanSpace ℝ ι) :
    IsMultivariateSAS P α Γ Z =
      (IsProbabilityMeasure P ∧ 0 < α ∧ α ≤ 2 ∧ IsSymmetricSpectralMeasure Γ ∧
        AEMeasurable Z P ∧
        ∀ θ : EuclideanSpace ℝ ι,
          charFun (P.map Z) θ = ((Real.exp (-spectralScaleExponent α Γ θ) : ℝ) : ℂ)) :=
  by rfl

/-- Logical equivalence characterizing `PaperLib.ProbabilityTheory.IsMultivariateSAS`. -/
@[grind =]
theorem isMultivariateSAS_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} :
    IsMultivariateSAS P α Γ Z ↔
      IsProbabilityMeasure P ∧ 0 < α ∧ α ≤ 2 ∧ IsSymmetricSpectralMeasure Γ ∧
        AEMeasurable Z P ∧
        ∀ θ : EuclideanSpace ℝ ι,
          charFun (P.map Z) θ = ((Real.exp (-spectralScaleExponent α Γ θ) : ℝ) : ℂ) :=
  Iff.rfl

namespace IsMultivariateSAS

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ}
  {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} {Z : Ω → EuclideanSpace ℝ ι}

/-- Underlying probability-measure instance of a multivariate `SαS` law. -/
theorem isProbabilityMeasure (h : IsMultivariateSAS P α Γ Z) : IsProbabilityMeasure P :=
  h.1

/-- Strict positivity of the stability index `α`. -/
theorem alpha_pos (h : IsMultivariateSAS P α Γ Z) : 0 < α :=
  h.2.1

/-- Upper bound `α ≤ 2` on the stability index `α`. -/
theorem alpha_le_two (h : IsMultivariateSAS P α Γ Z) : α ≤ 2 :=
  h.2.2.1

/-- Membership `α ∈ Set.Ioc 0 2` of the stability index. -/
theorem alpha_mem_Ioc (h : IsMultivariateSAS P α Γ Z) : α ∈ Set.Ioc 0 2 :=
  ⟨h.alpha_pos, h.alpha_le_two⟩

/-- Symmetry and finiteness of the spectral measure `Γ`. -/
theorem isSymmetricSpectralMeasure (h : IsMultivariateSAS P α Γ Z) :
    IsSymmetricSpectralMeasure Γ :=
  h.2.2.2.1

/-- Almost-everywhere measurability of `Z` under `P`. -/
theorem aemeasurable (h : IsMultivariateSAS P α Γ Z) : AEMeasurable Z P :=
  h.2.2.2.2.1

/-- Characteristic function identity for a multivariate `SαS` random vector. -/
theorem charFun_eq (h : IsMultivariateSAS P α Γ Z) (θ : EuclideanSpace ℝ ι) :
    charFun (P.map Z) θ = ((Real.exp (-spectralScaleExponent α Γ θ) : ℝ) : ℂ) :=
  h.2.2.2.2.2 θ

/-- Invariance of `IsMultivariateSAS` under `P`-almost-everywhere equality of random vectors. -/
theorem congr_ae (h : IsMultivariateSAS P α Γ Z) {W : Ω → EuclideanSpace ℝ ι}
    (hZW : Z =ᵐ[P] W) : IsMultivariateSAS P α Γ W := by
  refine ⟨h.isProbabilityMeasure, h.alpha_pos, h.alpha_le_two, h.isSymmetricSpectralMeasure,
    h.aemeasurable.congr hZW, fun θ ↦ ?_⟩
  rw [Measure.map_congr hZW.symm]
  exact h.charFun_eq θ

/-- Characteristic function of the one-dimensional linear projection `ω ↦ ⟪u, Z ω⟫`. -/
theorem charFun_inner (h : IsMultivariateSAS P α Γ Z) (u : EuclideanSpace ℝ ι) (t : ℝ) :
    charFun (P.map fun ω ↦ ⟪u, Z ω⟫) t =
      ((Real.exp (-(|t| ^ α * spectralScaleExponent α Γ u)) : ℝ) : ℂ) := by
  have hmeas : AEMeasurable (fun ω ↦ ⟪u, Z ω⟫) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
  have h_eq : charFun (P.map fun ω ↦ ⟪u, Z ω⟫) t = charFun (P.map Z) (t • u) := by
    rw [charFun_apply_real, charFun_apply,
      integral_map hmeas (by fun_prop),
      integral_map h.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [inner_smul_right, real_inner_comm]
    simp [mul_comm]
  rw [h_eq, h.charFun_eq, spectralScaleExponent_smul]

/-- Every one-dimensional linear projection `ω ↦ ⟪u, Z ω⟫` has a centered symmetric scalar
`α`-stable law with scale `(spectralScaleExponent α Γ u) ^ α⁻¹`. -/
theorem hasLaw_inner (h : IsMultivariateSAS P α Γ Z) (u : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪u, Z ω⟫)
      (TauCeti.Probability.stableMeasure α 0 ((spectralScaleExponent α Γ u) ^ α⁻¹).toNNReal 0)
      P := by
  let _ := h.isProbabilityMeasure
  let s : ℝ≥0 := ((spectralScaleExponent α Γ u) ^ α⁻¹).toNNReal
  have hs_nonneg : 0 ≤ (spectralScaleExponent α Γ u) ^ α⁻¹ :=
    Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ u) _
  have hs_coe : (s : ℝ) = (spectralScaleExponent α Γ u) ^ α⁻¹ :=
    Real.coe_toNNReal _ hs_nonneg
  have hmeas : AEMeasurable (fun ω ↦ ⟪u, Z ω⟫) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0)
    h.alpha_mem_Ioc (by simp) s 0
  refine ⟨hmeas, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [h.charFun_inner u t, charFun_stableMeasure_zero_zero h.alpha_mem_Ioc s t]
  congr 2
  have hpow : |(s : ℝ) * t| ^ α = |t| ^ α * spectralScaleExponent α Γ u := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg s), hs_coe]
    rcases eq_or_ne (spectralScaleExponent α Γ u) 0 with h0 | _
    · simp [h0, Real.zero_rpow (inv_ne_zero h.alpha_pos.ne'), Real.zero_rpow h.alpha_pos.ne']
    · rcases eq_or_ne t 0 with rfl | _
      · simp [Real.zero_rpow h.alpha_pos.ne']
      · rw [Real.mul_rpow hs_nonneg (abs_nonneg t), ← Real.rpow_mul
            (spectralScaleExponent_nonneg α Γ u), inv_mul_cancel₀ h.alpha_pos.ne',
          Real.rpow_one, mul_comm]
  rw [hpow]

/-- Every coordinate `ω ↦ Z ω i` of a multivariate `SαS` random vector has a centered symmetric
scalar `α`-stable law with scale `(spectralScaleExponent α Γ (EuclideanSpace.single i 1)) ^ α⁻¹`.
-/
theorem hasLaw_apply (h : IsMultivariateSAS P α Γ Z) (i : ι) :
    HasLaw (fun ω ↦ Z ω i)
      (TauCeti.Probability.stableMeasure α 0
        ((spectralScaleExponent α Γ
          (by classical exact EuclideanSpace.single i 1)) ^ α⁻¹).toNNReal 0)
      P := by
  classical
  have hinner := h.hasLaw_inner (EuclideanSpace.single i 1)
  refine hinner.congr (.of_forall fun ω ↦ ?_)
  simp [EuclideanSpace.inner_single_left]

/-- Exact fractional absolute moment threshold for projections `ω ↦ ⟪u, Z ω⟫`: for `0 < q`,
`|⟪u, Z ω⟫| ^ q` is `P`-integrable if and only if `spectralScaleExponent α Γ u = 0`, `α = 2`,
or `q < α`. -/
theorem integrable_abs_rpow_inner_iff (h : IsMultivariateSAS P α Γ Z)
    (u : EuclideanSpace ℝ ι) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ |⟪u, Z ω⟫| ^ q) P ↔
      spectralScaleExponent α Γ u = 0 ∨ α = 2 ∨ q < α := by
  have hlaw := h.hasLaw_inner u
  rw [HasLaw.integrable_abs_rpow_iff_stableMeasure hlaw h.alpha_mem_Ioc (by simp) hq]
  have hs_zero : ((spectralScaleExponent α Γ u) ^ α⁻¹).toNNReal = 0 ↔
      spectralScaleExponent α Γ u = 0 := by
    have hnonneg : 0 ≤ (spectralScaleExponent α Γ u) ^ α⁻¹ :=
      Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ u) _
    have hle : (spectralScaleExponent α Γ u) ^ α⁻¹ ≤ 0 ↔
        (spectralScaleExponent α Γ u) ^ α⁻¹ = 0 :=
      ⟨fun hle ↦ le_antisymm hle hnonneg, le_of_eq⟩
    rw [Real.toNNReal_eq_zero, hle,
      Real.rpow_eq_zero (spectralScaleExponent_nonneg α Γ u) (inv_ne_zero h.alpha_pos.ne')]
  rw [hs_zero]

/-- For `1 < α`, every one-dimensional linear projection `ω ↦ ⟪u, Z ω⟫` is `P`-integrable. -/
theorem integrable_inner (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪u, Z ω⟫) P := by
  have habs : Integrable (fun ω ↦ |⟪u, Z ω⟫| ^ (1 : ℝ)) P :=
    (h.integrable_abs_rpow_inner_iff u one_pos).mpr (Or.inr (Or.inr hα))
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪u, Z ω⟫) P :=
    ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
      h.aemeasurable).aestronglyMeasurable
  exact (integrable_norm_iff hmeas).mp (by simpa [Real.norm_eq_abs] using habs)

/-- For `1 < α`, the Euclidean norm `ω ↦ ‖Z ω‖` is `P`-integrable. -/
theorem integrable_norm (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α) :
    Integrable (fun ω ↦ ‖Z ω‖) P := by
  classical
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖Z ω‖) P :=
    h.aemeasurable.aestronglyMeasurable.norm
  have hsum_int : Integrable (fun ω ↦ ∑ i : ι, |⟪EuclideanSpace.single i 1, Z ω⟫|) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (h.integrable_inner hα (EuclideanSpace.single i 1)).norm
  refine hsum_int.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  have hdecomp : Z ω = ∑ i : ι, (Z ω i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖Z ω‖ = ‖∑ i : ι, (Z ω i) • EuclideanSpace.single i (1 : ℝ)‖ := congrArg norm hdecomp
    _ ≤ ∑ i : ι, ‖(Z ω i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, |⟪EuclideanSpace.single i 1, Z ω⟫| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

/-- For `1 < α`, every one-dimensional linear projection `ω ↦ ⟪u, Z ω⟫` has mean `0`. -/
theorem integral_inner_eq_zero (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪u, Z ω⟫ ∂P = 0 := by
  rw [TauCeti.Probability.integral_of_hasLaw_stableMeasure ⟨hα, h.alpha_le_two⟩ (by simp)
    (h.hasLaw_inner u), TauCeti.Probability.stableS1Location_of_ne_one hα.ne']
  ring

end Projections

end IsMultivariateSAS

/-! ### Constructive Discrete Realization and Witnesses -/

section DiscreteRealization

/-- Product probability measure on `κ → ℝ` whose `k`-th marginal is a centered symmetric
`α`-stable law with scale `(2 * w k) ^ α⁻¹`. -/
def symmDiracStableProductMeasure {κ : Type*} [Fintype κ] (α : ℝ) (w : κ → ℝ≥0) :
    Measure (κ → ℝ) :=
  Measure.pi fun k ↦ TauCeti.Probability.stableMeasure α 0 ((2 * w k : ℝ≥0) ^ α⁻¹) 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.symmDiracStableProductMeasure`. -/
theorem symmDiracStableProductMeasure_def {κ : Type*} [Fintype κ] (α : ℝ) (w : κ → ℝ≥0) :
    symmDiracStableProductMeasure α w =
      Measure.pi fun k ↦ TauCeti.Probability.stableMeasure α 0 ((2 * w k : ℝ≥0) ^ α⁻¹) 0 :=
  by rfl

/-- `symmDiracStableProductMeasure α w` is a probability measure whenever `0 < α ≤ 2`. -/
theorem isProbabilityMeasure_symmDiracStableProductMeasure {κ : Type*} [Fintype κ]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (w : κ → ℝ≥0) :
    IsProbabilityMeasure (symmDiracStableProductMeasure α w) := by
  let _ (k : κ) : IsProbabilityMeasure
      (TauCeti.Probability.stableMeasure α 0 ((2 * w k : ℝ≥0) ^ α⁻¹) 0) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα2⟩ (by simp) _ _
  change IsProbabilityMeasure (Measure.pi _)
  infer_instance

/-- Linear combination `x ↦ ∑ k, x k • (d k).1` mapping independent scalar stable coordinates
to a multivariate `SαS` random vector in `EuclideanSpace ℝ ι`. -/
def symmDiracStableVector {κ : Type*} [Fintype κ]
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (x : κ → ℝ) : EuclideanSpace ℝ ι :=
  ∑ k, x k • (d k).val

/-- Definitional expansion of `PaperLib.ProbabilityTheory.symmDiracStableVector`. -/
theorem symmDiracStableVector_def {κ : Type*} [Fintype κ]
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (x : κ → ℝ) :
    symmDiracStableVector d x = ∑ k, x k • (d k).val :=
  by rfl

/-- `symmDiracStableVector d` is continuous on `κ → ℝ`. -/
@[fun_prop]
theorem continuous_symmDiracStableVector {κ : Type*} [Fintype κ]
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Continuous (symmDiracStableVector d) :=
  continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).smul continuous_const

/-- `symmDiracStableVector d` is measurable on `κ → ℝ`. -/
@[fun_prop]
theorem measurable_symmDiracStableVector {κ : Type*} [Fintype κ]
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Measurable (symmDiracStableVector d) :=
  Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).smul_const (d k).val

/-- For `0 < α ≤ 2`, `symmDiracStableVector d` under `symmDiracStableProductMeasure α w` is
a multivariate `SαS` random vector with spectral measure `symmDiracSpectralMeasure w d`. -/
theorem isMultivariateSAS_symmDirac {κ : Type*} [Fintype κ]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (w : κ → ℝ≥0)
    (d : κ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    IsMultivariateSAS (symmDiracStableProductMeasure α w) α (symmDiracSpectralMeasure w d)
      (symmDiracStableVector d) := by
  let _ := isProbabilityMeasure_symmDiracStableProductMeasure hα0 hα2 w
  refine ⟨inferInstance, hα0, hα2, isSymmetricSpectralMeasure_symmDiracSpectralMeasure w d,
    (measurable_symmDiracStableVector d).aemeasurable, fun θ ↦ ?_⟩
  rw [charFun_apply, integral_map (measurable_symmDiracStableVector d).aemeasurable (by fun_prop)]
  have hexp_prod :
      (fun x : κ → ℝ ↦ Complex.exp ((⟪symmDiracStableVector d x, θ⟫ : ℝ) * Complex.I)) =
      fun x : κ → ℝ ↦ ∏ k : κ, Complex.exp ((⟪θ, (d k).val⟫ * x k : ℝ) * Complex.I) := by
    ext x
    rw [← Complex.exp_sum, symmDiracStableVector_def, sum_inner]
    congr 1
    have hsum_eq : ∑ k : κ, ⟪x k • (d k).val, θ⟫ = ∑ k : κ, ⟪θ, (d k).val⟫ * x k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    rw [hsum_eq, Complex.ofReal_sum, Finset.sum_mul]
  rw [hexp_prod, symmDiracStableProductMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : κ ↦ ℝ)
      (fun k y ↦ Complex.exp ((⟪θ, (d k).val⟫ * y : ℝ) * Complex.I))]
  have hprod_cf :
      (∏ k : κ, ∫ y : ℝ, Complex.exp ((⟪θ, (d k).val⟫ * y : ℝ) * Complex.I)
        ∂TauCeti.Probability.stableMeasure α 0 ((2 * w k : ℝ≥0) ^ α⁻¹) 0) =
      ∏ k : κ, ((Real.exp (-(2 * (w k : ℝ) * |⟪θ, (d k).val⟫| ^ α)) : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp_rw [Complex.ofReal_mul]
    rw [← charFun_apply_real,
      charFun_stableMeasure_zero_zero ⟨hα0, hα2⟩ _ _]
    congr 2
    have hk_nonneg : 0 ≤ (((2 * w k : ℝ≥0) ^ α⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [abs_mul, abs_of_nonneg hk_nonneg, NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_ofNat]
    rcases eq_or_ne (w k) 0 with hk0 | hk0
    · simp [hk0, Real.zero_rpow (inv_ne_zero hα0.ne'), Real.zero_rpow hα0.ne']
    · rcases eq_or_ne ⟪θ, (d k).val⟫ 0 with hθ0 | _
      · simp [hθ0, Real.zero_rpow hα0.ne']
      · rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (abs_nonneg _),
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [hprod_cf, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib,
    spectralScaleExponent_symmDiracSpectralMeasure]

/-- Under any probability measure `P`, the zero random vector is multivariate `SαS` with the
zero spectral measure for every `0 < α ≤ 2`. -/
theorem isMultivariateSAS_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    IsMultivariateSAS P α (0 : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
      (0 : Ω → EuclideanSpace ℝ ι) := by
  refine ⟨inferInstance, hα0, hα2, isSymmetricSpectralMeasure_zero, aemeasurable_const,
    fun θ ↦ ?_⟩
  have hmap : P.map (0 : Ω → EuclideanSpace ℝ ι) = Measure.dirac 0 := by
    change P.map (fun _ ↦ (0 : EuclideanSpace ℝ ι)) = _
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hmap, charFun_dirac]
  simp [spectralScaleExponent]

/-- No nonzero constant vector `v ≠ 0` can be multivariate `SαS` for any probability measure,
stability index, or spectral measure. -/
theorem not_isMultivariateSAS_const_nonzero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ¬ IsMultivariateSAS P α Γ (fun _ : Ω ↦ v) := by
  intro h
  let _ := h.isProbabilityMeasure
  let θ : EuclideanSpace ℝ ι := (Real.pi / (2 * ‖v‖ ^ 2)) • v
  have hv_norm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hmap : P.map (fun _ : Ω ↦ v) = Measure.dirac v := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hinner : ⟪v, θ⟫ = Real.pi / 2 := by
    dsimp only [θ]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_norm]
  have hcf := h.charFun_eq θ
  rw [hmap, charFun_dirac, hinner] at hcf
  have him := congrArg Complex.im hcf
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_im] at him
  simp at him

end DiscreteRealization

end MultivariateSAS

end PaperLib.ProbabilityTheory
