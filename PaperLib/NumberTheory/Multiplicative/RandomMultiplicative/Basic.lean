module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Steinhaus and Rademacher Random Multiplicative Functions

This module defines the Steinhaus probability distribution on `ℂ` and the canonical predicates
`PaperLib.RandomMultiplicative.IsSteinhausRMF` and `PaperLib.RandomMultiplicative.IsRademacherRMF`
for Steinhaus and Rademacher random multiplicative functions on any probability space `(Ω, P)`,
together with canonical existence constructions, negative witnesses, measurability, orthogonality,
prime-cutoff independence, and the `2k`-th moment bound for prime linear combinations.

## Main definitions

- `PaperLib.RandomMultiplicative.steinhausMeasure`: the uniform probability distribution on the
  unit circle in `ℂ`, defined as the pushforward of Lebesgue measure on `[0, 1)` under
  `CircleMethod.stdExp`.
- `PaperLib.RandomMultiplicative.IsSteinhausRMF`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF`: canonical predicates for Steinhaus and
  Rademacher random multiplicative functions on `(Ω, P)`.

## Main results

- `PaperLib.RandomMultiplicative.isProbabilityMeasure_steinhausMeasure`,
  `PaperLib.RandomMultiplicative.ae_norm_eq_one_steinhausMeasure`,
  `PaperLib.RandomMultiplicative.map_conj_steinhausMeasure`,
  `PaperLib.RandomMultiplicative.integral_pow_mul_conj_pow_steinhausMeasure`,
  `PaperLib.RandomMultiplicative.integral_norm_pow_steinhausMeasure`,
  `PaperLib.RandomMultiplicative.integral_re_mul_re_steinhausMeasure`: probability measure,
  unit-modulus a.e., conjugation invariance, character orthogonality, norm moments, and real-part
  covariance under `steinhausMeasure`.
- `PaperLib.RandomMultiplicative.ae_mem_rademacherComplex`,
  `PaperLib.RandomMultiplicative.ae_norm_eq_one_rademacherComplex`,
  `PaperLib.RandomMultiplicative.integral_pow_mul_conj_pow_rademacherComplex`,
  `PaperLib.RandomMultiplicative.integral_norm_pow_rademacherComplex`,
  `PaperLib.RandomMultiplicative.integral_re_mul_re_rademacherComplex`: support, unit-modulus
  a.e., moments, and real-part covariance for complexified Rademacher random variables.
- `PaperLib.RandomMultiplicative.exists_isSteinhausRMF`,
  `PaperLib.RandomMultiplicative.exists_isRademacherRMF`: existence on the infinite product space
  `Nat.Primes → ℂ` via `Measure.infinitePi`.
- `PaperLib.RandomMultiplicative.not_isSteinhausRMF_const_one`,
  `PaperLib.RandomMultiplicative.not_isRademacherRMF_const_one`: negative witnesses ruling out
  constant `1`.
- `PaperLib.RandomMultiplicative.IsSteinhausRMF.conj`,
  `PaperLib.RandomMultiplicative.IsSteinhausRMF.hasLaw_finset_primes`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.hasLaw_finset_primes`: conjugation invariance and
  joint product law on finite sets of primes.
- `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_prime`,
  `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_norm_pow_prime`,
  `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_re_mul_re_prime`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.integral_prime`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.integral_norm_pow_prime`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.integral_re_mul_re_prime`: mean-zero, norm
  moments, and real-part covariance at primes.
- `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_mul_conj`,
  `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_four_prod`,
  `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_norm_sq_sum`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.integral_mul_conj`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.integral_norm_sq_sum`: orthogonality and Parseval
  identities.
- `PaperLib.RandomMultiplicative.IsSteinhausRMF.indepFun_finset_primes`,
  `PaperLib.RandomMultiplicative.IsRademacherRMF.indepFun_finset_primes`: prime-cutoff
  independence for disjoint finite sets of primes.
- `PaperLib.RandomMultiplicative.IsSteinhausRMF.integral_norm_sum_primes_pow_two_mul_le`: exact
  `2k`-th moment bound `≤ k! * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k` for Steinhaus prime linear combinations.

## References

- A. Wintner, *Random factorizations and Riemann's hypothesis*, Duke Math. J. 11 (1944),
  267–275, `doi:10.1215/s0012-7094-44-01122-1`.
- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than
  squareroot cancellation, and critical multiplicative chaos*, Forum Math. Pi 8 (2020), e1,
  `doi:10.1017/fmp.2019.7`.
* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace PaperLib.RandomMultiplicative

/-! ### Steinhaus distribution on `ℂ` -/

/-- The Steinhaus probability distribution on `ℂ`, defined as the pushforward of Lebesgue measure
on `[0, 1)` under the standard $1$-periodic character `CircleMethod.stdExp`. -/
noncomputable def steinhausMeasure : Measure ℂ :=
  (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun t : ℝ ↦ CircleMethod.stdExp t)

/-- Definitional unfolding of `PaperLib.RandomMultiplicative.steinhausMeasure`. -/
theorem steinhausMeasure_def :
    steinhausMeasure =
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map
        (fun t : ℝ ↦ CircleMethod.stdExp t) := by
  unfold steinhausMeasure; rfl

/-- `PaperLib.RandomMultiplicative.steinhausMeasure` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_steinhausMeasure : IsProbabilityMeasure steinhausMeasure := by
  rw [steinhausMeasure_def]
  have hprob : IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    constructor
    simp [Real.volume_Ico]
  infer_instance

/-- Almost every point with respect to `steinhausMeasure` lies on the unit circle `‖z‖ = 1`. -/
theorem ae_norm_eq_one_steinhausMeasure : ∀ᵐ z ∂steinhausMeasure, ‖z‖ = 1 := by
  rw [steinhausMeasure_def, ae_map_iff CircleMethod.continuous_stdExp.measurable.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  filter_upwards with t
  exact CircleMethod.norm_stdExp t

/-- `steinhausMeasure` is invariant under complex conjugation. -/
theorem map_conj_steinhausMeasure :
    steinhausMeasure.map (starRingEnd ℂ) = steinhausMeasure := by
  have hcomp : (starRingEnd ℂ) ∘ CircleMethod.stdExp =
      CircleMethod.stdExp ∘ (fun t : ℝ ↦ 1 - t) := by
    ext t
    simp only [Function.comp_apply]
    have hstar : starRingEnd ℂ (CircleMethod.stdExp t) = CircleMethod.stdExp (-t) := by
      simpa [Complex.star_def] using CircleMethod.star_stdExp t
    have hshift : CircleMethod.stdExp (1 - t) = CircleMethod.stdExp (-t) := by
      rw [show (1 - t : ℝ) = -t + 1 by ring, CircleMethod.stdExp_add_one]
    exact hstar.trans hshift.symm
  have hsub_meas : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  have hmp_sub :
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ 1 - t) =
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    ext s hs
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [Measure.map_apply hsub_meas hs, Measure.restrict_apply (hsub_meas hs),
      Measure.restrict_apply hs]
    conv_lhs => rw [← hpre, ← Set.preimage_inter]
    rw [← Measure.map_apply hsub_meas (hs.inter measurableSet_Ioo),
      (MeasureTheory.volume.measurePreserving_sub_left 1).map_eq]
  rw [steinhausMeasure_def,
    Measure.map_map Complex.continuous_conj.measurable CircleMethod.continuous_stdExp.measurable,
    hcomp, ← Measure.map_map CircleMethod.continuous_stdExp.measurable hsub_meas,
    ← restrict_Ioo_eq_restrict_Ico, hmp_sub, restrict_Ioo_eq_restrict_Ico]

private lemma integral_steinhausMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℂ → E} (hg : AEStronglyMeasurable g steinhausMeasure) :
    ∫ z, g z ∂steinhausMeasure = ∫ t in (0 : ℝ)..1, g (CircleMethod.stdExp t) := by
  rw [steinhausMeasure_def, integral_map CircleMethod.continuous_stdExp.measurable.aemeasurable
    (by simpa [steinhausMeasure_def] using hg),
    intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Ico_eq_integral_Ioc]

private lemma integral_stdExp_int_mul_zero_one (k : ℤ) :
    ∫ t in (0 : ℝ)..1, CircleMethod.stdExp ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    set c : ℂ := 2 * Real.pi * Complex.I * k
    have hc : c ≠ 0 := by
      dsimp [c]
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ c⁻¹ * CircleMethod.stdExp ((k : ℝ) * s))
          (CircleMethod.stdExp ((k : ℝ) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have h2 := ((CircleMethod.hasDerivAt_stdExp ((k : ℝ) * t)).scomp t h1).const_mul c⁻¹
      have hval :
          c⁻¹ * ((k : ℝ) • (2 * Real.pi * Complex.I * CircleMethod.stdExp ((k : ℝ) * t))) =
            CircleMethod.stdExp ((k : ℝ) * t) := by
        rw [Complex.real_smul,
          show ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I * CircleMethod.stdExp ((k : ℝ) * t)) =
            c * CircleMethod.stdExp ((k : ℝ) * t) by dsimp [c]; ring,
          inv_mul_cancel_left₀ hc]
      rwa [hval] at h2
    have hint : IntervalIntegrable (fun t : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * t)) volume 0 1 :=
      (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [CircleMethod.stdExp_intCast]

/-- Orthogonality of monomials $z^a \overline{z}^b$ under `steinhausMeasure`. -/
theorem integral_pow_mul_conj_pow_steinhausMeasure (a b : ℕ) :
    ∫ z, z ^ a * (starRingEnd ℂ z) ^ b ∂steinhausMeasure = if a = b then 1 else 0 := by
  have hcont : Continuous (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) := by fun_prop
  rw [integral_steinhausMeasure_eq_intervalIntegral hcont.aestronglyMeasurable]
  have heq : ∀ t : ℝ,
      CircleMethod.stdExp t ^ a * (starRingEnd ℂ (CircleMethod.stdExp t)) ^ b =
        CircleMethod.stdExp ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t) := fun t ↦ by
    have hconj : starRingEnd ℂ (CircleMethod.stdExp t) = CircleMethod.stdExp (-t) := by
      simpa [Complex.star_def] using CircleMethod.star_stdExp t
    rw [hconj, ← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_nat_mul,
      ← CircleMethod.stdExp_add]
    congr 1
    push_cast
    ring
  simp_rw [heq]
  rw [integral_stdExp_int_mul_zero_one ((a : ℤ) - (b : ℤ))]
  simp [sub_eq_zero]

/-- The mean of a Steinhaus random variable vanishes. -/
@[simp, grind =]
theorem integral_id_steinhausMeasure : ∫ z, z ∂steinhausMeasure = 0 := by
  simpa using integral_pow_mul_conj_pow_steinhausMeasure 1 0

/-- The second holomorphic moment of a Steinhaus random variable vanishes. -/
@[simp, grind =]
theorem integral_sq_steinhausMeasure : ∫ z, z ^ 2 ∂steinhausMeasure = 0 := by
  simpa using integral_pow_mul_conj_pow_steinhausMeasure 2 0

/-- Every natural-number power of the modulus of a Steinhaus variable has expectation `1`. -/
theorem integral_norm_pow_steinhausMeasure (k : ℕ) :
    ∫ z, ‖z‖ ^ k ∂steinhausMeasure = 1 := by
  have hae : (fun z : ℂ ↦ ‖z‖ ^ k) =ᵐ[steinhausMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_norm_eq_one_steinhausMeasure] with z hz
    simp [hz]
  rw [integral_congr_ae hae]
  simp

/-- The second $L^2$-moment of a Steinhaus random variable equals $1$. -/
@[simp, grind =]
theorem integral_norm_sq_steinhausMeasure : ∫ z, ‖z‖ ^ 2 ∂steinhausMeasure = 1 :=
  integral_norm_pow_steinhausMeasure 2

/-- The identity random variable on `(ℂ, steinhausMeasure)` lies in `L^p` for every `p`. -/
theorem memLp_id_steinhausMeasure (p : ℝ≥0∞) : MemLp id p steinhausMeasure := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_norm_eq_one_steinhausMeasure] with z hz
  simp [hz]

/-- Real-part covariance formula under `steinhausMeasure`. -/
theorem integral_re_mul_re_steinhausMeasure (u v : ℂ) :
    ∫ z, (u * z).re * (v * z).re ∂steinhausMeasure = (u * starRingEnd ℂ v).re / 2 := by
  have h1 : ∀ z : ℂ,
      (((u * z).re * (v * z).re : ℝ) : ℂ) =
        (u * v * z ^ 2 + u * starRingEnd ℂ v * (z * starRingEnd ℂ z) +
          starRingEnd ℂ u * v * (starRingEnd ℂ z * z) +
          starRingEnd ℂ u * starRingEnd ℂ v * (starRingEnd ℂ z) ^ 2) / 4 := fun z ↦ by
    have hre (w : ℂ) : (w.re : ℂ) = (w + starRingEnd ℂ w) / 2 := by
      have h := Complex.add_conj w
      push_cast at h
      linear_combination -h / 2
    rw [Complex.ofReal_mul, hre (u * z), hre (v * z)]
    simp only [map_mul]
    ring
  have hcont_pow (a b : ℕ) :
      Integrable (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) steinhausMeasure := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b)
        steinhausMeasure := by fun_prop
    refine Integrable.of_bound hmeas 1 ?_
    filter_upwards [ae_norm_eq_one_steinhausMeasure] with z hz
    simp [hz]
  have hint_z2 : Integrable (fun z : ℂ ↦ u * v * z ^ 2) steinhausMeasure := by
    simpa using (hcont_pow 2 0).const_mul (u * v)
  have hint_zzb : Integrable (fun z : ℂ ↦ u * starRingEnd ℂ v * (z * starRingEnd ℂ z))
      steinhausMeasure := by
    simpa using (hcont_pow 1 1).const_mul (u * starRingEnd ℂ v)
  have hint_zbz : Integrable (fun z : ℂ ↦ starRingEnd ℂ u * v * (starRingEnd ℂ z * z))
      steinhausMeasure := by
    have h := (hcont_pow 1 1).const_mul (starRingEnd ℂ u * v)
    simpa [mul_comm] using h
  have hint_zb2 :
      Integrable (fun z : ℂ ↦ starRingEnd ℂ u * starRingEnd ℂ v * (starRingEnd ℂ z) ^ 2)
        steinhausMeasure := by
    simpa using (hcont_pow 0 2).const_mul (starRingEnd ℂ u * starRingEnd ℂ v)
  have hint_12 :
      Integrable (fun z : ℂ ↦ u * v * z ^ 2 + u * starRingEnd ℂ v * (z * starRingEnd ℂ z))
        steinhausMeasure := hint_z2.add hint_zzb
  have hint_123 :
      Integrable
        (fun z : ℂ ↦ u * v * z ^ 2 + u * starRingEnd ℂ v * (z * starRingEnd ℂ z) +
          starRingEnd ℂ u * v * (starRingEnd ℂ z * z)) steinhausMeasure := hint_12.add hint_zbz
  have hcast :
      ((∫ z, (u * z).re * (v * z).re ∂steinhausMeasure : ℝ) : ℂ) =
        ((u * starRingEnd ℂ v).re / 2 : ℝ) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_div,
      integral_add hint_123 hint_zb2,
      integral_add hint_12 hint_zbz,
      integral_add hint_z2 hint_zzb,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have h20 : ∫ z, z ^ 2 ∂steinhausMeasure = 0 := integral_sq_steinhausMeasure
    have h11 : ∫ z, z * starRingEnd ℂ z ∂steinhausMeasure = 1 := by
      simpa using integral_pow_mul_conj_pow_steinhausMeasure 1 1
    have h11' : ∫ z, starRingEnd ℂ z * z ∂steinhausMeasure = 1 := by
      simpa [mul_comm] using h11
    have h02 : ∫ z, (starRingEnd ℂ z) ^ 2 ∂steinhausMeasure = 0 := by
      simpa using integral_pow_mul_conj_pow_steinhausMeasure 0 2
    rw [h20, h11, h11', h02]
    have hsum :
        u * starRingEnd ℂ v + starRingEnd ℂ u * v =
          ((2 * (u * starRingEnd ℂ v).re : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ (u * starRingEnd ℂ v) = starRingEnd ℂ u * v := by simp
      rw [← hconj, Complex.add_conj]
    simp only [mul_zero, mul_one, zero_add, add_zero]
    rw [hsum]
    push_cast
    ring
  exact Complex.ofReal_injective hcast

/-! ### Complexified Rademacher distribution on `ℂ` -/

/-- Almost every point with respect to the complexified Rademacher measure lies in `{1, -1}`. -/
theorem ae_mem_rademacherComplex :
    ∀ᵐ z ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)),
      z = 1 ∨ z = -1 := by
  have hmeas : MeasurableSet {z : ℂ | z = 1 ∨ z = -1} :=
    (measurableSet_singleton (1 : ℂ)).union (measurableSet_singleton (-1 : ℂ))
  rw [ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable hmeas]
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure))] with x hx
  rcases hx with rfl | rfl <;> simp

/-- Almost every point under the complexified Rademacher measure has modulus `1`. -/
theorem ae_norm_eq_one_rademacherComplex :
    ∀ᵐ z ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)), ‖z‖ = 1 := by
  filter_upwards [ae_mem_rademacherComplex] with z hz
  rcases hz with rfl | rfl <;> simp

/-- Raw mixed conjugate moments $z^a \overline{z}^b$ under the complexified Rademacher law. -/
theorem integral_pow_mul_conj_pow_rademacherComplex (a b : ℕ) :
    ∫ z, z ^ a * (starRingEnd ℂ z) ^ b
        ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) =
      if Even (a + b) then 1 else 0 := by
  have hcont : Continuous (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) := by fun_prop
  rw [integral_map Complex.continuous_ofReal.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hrew : ∀ x : ℝ, (x : ℂ) ^ a * (starRingEnd ℂ (x : ℂ)) ^ b = ((x ^ (a + b) : ℝ) : ℂ) :=
    fun x ↦ by
      rw [Complex.conj_ofReal, ← pow_add]
      push_cast
      rfl
  simp_rw [hrew]
  rw [integral_complex_ofReal, TauCeti.Probability.integral_pow_rademacherMeasure]
  split_ifs <;> simp

/-- The mean of a complexified Rademacher random variable vanishes. -/
@[simp, grind =]
theorem integral_id_rademacherComplex :
    ∫ z, z ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) = 0 := by
  simpa using integral_pow_mul_conj_pow_rademacherComplex 1 0

/-- The second holomorphic moment of a complexified Rademacher variable equals `1`. -/
@[simp, grind =]
theorem integral_sq_rademacherComplex :
    ∫ z, z ^ 2 ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) = 1 := by
  simpa using integral_pow_mul_conj_pow_rademacherComplex 2 0

/-- Every natural-number power of the modulus of a complexified Rademacher variable has mean `1`. -/
theorem integral_norm_pow_rademacherComplex (k : ℕ) :
    ∫ z, ‖z‖ ^ k ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) = 1 := by
  have hae :
      (fun z : ℂ ↦ ‖z‖ ^ k) =ᵐ[TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_norm_eq_one_rademacherComplex] with z hz
    simp [hz]
  rw [integral_congr_ae hae]
  simp

/-- The second $L^2$-moment of a complexified Rademacher random variable equals $1$. -/
@[simp, grind =]
theorem integral_norm_sq_rademacherComplex :
    ∫ z, ‖z‖ ^ 2 ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) = 1 :=
  integral_norm_pow_rademacherComplex 2

/-- The identity random variable on `(ℂ, rademacherComplex)` lies in `L^p` for every `p`. -/
theorem memLp_id_rademacherComplex (p : ℝ≥0∞) :
    MemLp id p (TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_norm_eq_one_rademacherComplex] with z hz
  simp [hz]

/-- Real-part covariance formula under the complexified Rademacher measure. -/
theorem integral_re_mul_re_rademacherComplex (u v : ℂ) :
    ∫ z, (u * z).re * (v * z).re
        ∂(TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) =
      u.re * v.re := by
  have hae :
      (fun z : ℂ ↦ (u * z).re * (v * z).re)
        =ᵐ[TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)]
        fun _ ↦ u.re * v.re := by
    filter_upwards [ae_mem_rademacherComplex] with z hz
    rcases hz with rfl | rfl <;> simp
  rw [integral_congr_ae hae]
  simp

/-! ### Private arithmetic, measure, and integration helpers -/

private lemma factorization_eq_zero_of_not_mem_primeFactors {n p : ℕ}
    (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · rw [Nat.mem_primeFactors] at hp
    push Not at hp
    by_cases hprime : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hn0 (hp hprime hdvd)
    · exact Nat.factorization_eq_zero_of_not_prime n hprime

private lemma norm_mul_conj_le_one {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * starRingEnd ℂ y‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_mul_conj_of_ae_norm_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ}
    (hmeas : ∀ n, AEMeasurable (f n) P) (hbound : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1)
    (a : ℕ → ℂ) (m n : ℕ) :
    Integrable (fun ω ↦ a m * starRingEnd ℂ (a n) * (f m ω * starRingEnd ℂ (f n ω))) P := by
  have hm : AEStronglyMeasurable (f m) P := (hmeas m).aestronglyMeasurable
  have hn : AEStronglyMeasurable (fun ω ↦ starRingEnd ℂ (f n ω)) P :=
    (Complex.continuous_conj.measurable.comp_aemeasurable (hmeas n)).aestronglyMeasurable
  refine Integrable.of_bound (aestronglyMeasurable_const.mul (hm.mul hn)) (‖a m‖ * ‖a n‖) ?_
  filter_upwards [hbound m, hbound n] with ω hωm hωn
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc ‖a m‖ * ‖a n‖ * ‖f m ω * starRingEnd ℂ (f n ω)‖
      ≤ ‖a m‖ * ‖a n‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_mul_conj_le_one hωm hωn)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖a m‖ * ‖a n‖ := mul_one _

private lemma norm_sum_sq_eq_double_sum (s : Finset ℕ) (a : ℕ → ℂ) (g : ℕ → ℂ) :
    ((‖∑ n ∈ s, a n * g n‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * starRingEnd ℂ (a n) * (g m * starRingEnd ℂ (g n)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul]
  ring

/-! ### Steinhaus and Rademacher random multiplicative functions -/

/-- A family `f : ℕ → Ω → ℂ` is a Steinhaus random multiplicative function under `P` if the prime
values `f p` are independent Steinhaus random variables, `f 0 = 0`, and `f n` is extended
completely multiplicatively from the primes. -/
def IsSteinhausRMF {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (P : Measure Ω) : Prop :=
  iIndepFun (fun p : Nat.Primes ↦ f p.val) P ∧
    (∀ p : Nat.Primes, HasLaw (f p.val) steinhausMeasure P) ∧
    (∀ ω, f 0 ω = 0) ∧
    (∀ ω, ∀ n : ℕ, n ≠ 0 → f n ω = ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p))

/-- Definitional unfolding of `PaperLib.RandomMultiplicative.IsSteinhausRMF`. -/
theorem isSteinhausRMF_def {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (P : Measure Ω) :
    IsSteinhausRMF f P =
      (iIndepFun (fun p : Nat.Primes ↦ f p.val) P ∧
        (∀ p : Nat.Primes, HasLaw (f p.val) steinhausMeasure P) ∧
        (∀ ω, f 0 ω = 0) ∧
        (∀ ω, ∀ n : ℕ, n ≠ 0 →
          f n ω = ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p))) := by
  unfold IsSteinhausRMF; rfl

/-- Characterization of `PaperLib.RandomMultiplicative.IsSteinhausRMF`. -/
theorem isSteinhausRMF_iff {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ} {P : Measure Ω} :
    IsSteinhausRMF f P ↔
      iIndepFun (fun p : Nat.Primes ↦ f p.val) P ∧
        (∀ p : Nat.Primes, HasLaw (f p.val) steinhausMeasure P) ∧
        (∀ ω, f 0 ω = 0) ∧
        (∀ ω, ∀ n : ℕ, n ≠ 0 →
          f n ω = ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p)) := Iff.rfl

/-- A family `f : ℕ → Ω → ℂ` is a Rademacher random multiplicative function under `P` if the prime
values `f p` are independent complexified Rademacher random variables, `f 0 = 0`, and `f n` is
supported on squarefree integers as the product of `f p` over prime factors `p ∣ n`. -/
def IsRademacherRMF {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (P : Measure Ω) : Prop :=
  iIndepFun (fun p : Nat.Primes ↦ f p.val) P ∧
    (∀ p : Nat.Primes,
      HasLaw (f p.val) (TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) P) ∧
    (∀ ω, f 0 ω = 0) ∧
    (∀ ω, ∀ n : ℕ, n ≠ 0 → f n ω = if Squarefree n then ∏ p ∈ n.primeFactors, f p ω else 0)

/-- Definitional unfolding of `PaperLib.RandomMultiplicative.IsRademacherRMF`. -/
theorem isRademacherRMF_def {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (P : Measure Ω) :
    IsRademacherRMF f P =
      (iIndepFun (fun p : Nat.Primes ↦ f p.val) P ∧
        (∀ p : Nat.Primes,
          HasLaw (f p.val)
            (TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) P) ∧
        (∀ ω, f 0 ω = 0) ∧
        (∀ ω, ∀ n : ℕ, n ≠ 0 →
          f n ω = if Squarefree n then ∏ p ∈ n.primeFactors, f p ω else 0)) := by
  unfold IsRademacherRMF; rfl

/-- Characterization of `PaperLib.RandomMultiplicative.IsRademacherRMF`. -/
theorem isRademacherRMF_iff {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ} {P : Measure Ω} :
    IsRademacherRMF f P ↔
      iIndepFun (fun p : Nat.Primes ↦ f p.val) P ∧
        (∀ p : Nat.Primes,
          HasLaw (f p.val)
            (TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) P) ∧
        (∀ ω, f 0 ω = 0) ∧
        (∀ ω, ∀ n : ℕ, n ≠ 0 →
          f n ω = if Squarefree n then ∏ p ∈ n.primeFactors, f p ω else 0) := Iff.rfl

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ} {P : Measure Ω}

/-- The prime coordinates of a Steinhaus RMF are mutually independent. -/
theorem IsSteinhausRMF.iIndepFun_primes (hf : IsSteinhausRMF f P) :
    iIndepFun (fun p : Nat.Primes ↦ f p.val) P := hf.1

/-- Every prime coordinate of a Steinhaus RMF has Steinhaus distribution. -/
theorem IsSteinhausRMF.hasLaw_prime (hf : IsSteinhausRMF f P) (p : Nat.Primes) :
    HasLaw (f p.val) steinhausMeasure P := hf.2.1 p

/-- A Steinhaus RMF vanishes identically at `0`. -/
theorem IsSteinhausRMF.map_zero (hf : IsSteinhausRMF f P) (ω : Ω) : f 0 ω = 0 := hf.2.2.1 ω

/-- Prime-power factorization formula for a Steinhaus RMF at nonzero `n`. -/
theorem IsSteinhausRMF.eq_prod_primeFactors (hf : IsSteinhausRMF f P) (ω : Ω) {n : ℕ}
    (hn : n ≠ 0) :
    f n ω = ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p) := hf.2.2.2 ω n hn

/-- The prime coordinates of a Rademacher RMF are mutually independent. -/
theorem IsRademacherRMF.iIndepFun_primes (hf : IsRademacherRMF f P) :
    iIndepFun (fun p : Nat.Primes ↦ f p.val) P := hf.1

/-- Every prime coordinate of a Rademacher RMF has complexified Rademacher distribution. -/
theorem IsRademacherRMF.hasLaw_prime (hf : IsRademacherRMF f P) (p : Nat.Primes) :
    HasLaw (f p.val) (TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)) P :=
  hf.2.1 p

/-- A Rademacher RMF vanishes identically at `0`. -/
theorem IsRademacherRMF.map_zero (hf : IsRademacherRMF f P) (ω : Ω) : f 0 ω = 0 := hf.2.2.1 ω

/-- Squarefree prime-product formula for a Rademacher RMF at nonzero `n`. -/
theorem IsRademacherRMF.eq_ite_prod_primeFactors (hf : IsRademacherRMF f P) (ω : Ω) {n : ℕ}
    (hn : n ≠ 0) :
    f n ω = if Squarefree n then ∏ p ∈ n.primeFactors, f p ω else 0 := hf.2.2.2 ω n hn

end Projections

/-! ### Canonical existence and negative witnesses -/

/-- Canonical existence of a Steinhaus random multiplicative function on the infinite product
space `Nat.Primes → ℂ` equipped with `Measure.infinitePi`. -/
theorem exists_isSteinhausRMF :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsSteinhausRMF f P := by
  let P : Measure (Nat.Primes → ℂ) := Measure.infinitePi (fun _ : Nat.Primes ↦ steinhausMeasure)
  let f : ℕ → (Nat.Primes → ℂ) → ℂ := fun n ω ↦
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (if hp : p.Prime then ω ⟨p, hp⟩ else 0) ^ (n.factorization p)
  have hf_prime (p : Nat.Primes) (ω : Nat.Primes → ℂ) : f p.val ω = ω p := by
    have hne : p.val ≠ 0 := p.prop.ne_zero
    simp only [f, hne, ↓reduceIte, p.prop.primeFactors, prod_singleton,
      p.prop.factorization_self, pow_one, p.prop, ↓reduceDIte]
    exact congrArg ω (Subtype.ext rfl)
  refine ⟨f, P, inferInstance, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun p : Nat.Primes ↦ f p.val) = fun p ω ↦ (id : ℂ → ℂ) (ω p) := by
      ext p ω
      exact hf_prime p ω
    rw [hfun]
    exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  · intro p
    have hfun : f p.val = fun ω ↦ ω p := funext (hf_prime p)
    rw [hfun]
    exact (measurePreserving_eval_infinitePi
      (fun _ : Nat.Primes ↦ steinhausMeasure) p).hasLaw
  · intro ω
    simp [f]
  · intro ω n hn
    simp only [f, hn, ↓reduceIte]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [dite_eq_left hprime, ← hf_prime ⟨p, hprime⟩ ω]

/-- Canonical existence of a Rademacher random multiplicative function on the infinite product
space `Nat.Primes → ℂ` equipped with `Measure.infinitePi`. -/
theorem exists_isRademacherRMF :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsRademacherRMF f P := by
  let μ : Measure ℂ := TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ)
  let P : Measure (Nat.Primes → ℂ) := Measure.infinitePi (fun _ : Nat.Primes ↦ μ)
  let f : ℕ → (Nat.Primes → ℂ) → ℂ := fun n ω ↦
    if n = 0 then 0
    else if Squarefree n then
      ∏ p ∈ n.primeFactors, (if hp : p.Prime then ω ⟨p, hp⟩ else 0)
    else 0
  have hf_prime (p : Nat.Primes) (ω : Nat.Primes → ℂ) : f p.val ω = ω p := by
    have hne : p.val ≠ 0 := p.prop.ne_zero
    have hsq : Squarefree p.val := p.prop.squarefree
    simp only [f, hne, ↓reduceIte, hsq, p.prop.primeFactors, prod_singleton, p.prop, ↓reduceDIte]
    exact congrArg ω (Subtype.ext rfl)
  refine ⟨f, P, inferInstance, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun p : Nat.Primes ↦ f p.val) = fun p ω ↦ (id : ℂ → ℂ) (ω p) := by
      ext p ω
      exact hf_prime p ω
    rw [hfun]
    exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  · intro p
    have hfun : f p.val = fun ω ↦ ω p := funext (hf_prime p)
    rw [hfun]
    exact (measurePreserving_eval_infinitePi (fun _ : Nat.Primes ↦ μ) p).hasLaw
  · intro ω
    simp [f]
  · intro ω n hn
    simp only [f, hn, ↓reduceIte]
    split_ifs with hsq
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [dite_eq_left hprime, ← hf_prime ⟨p, hprime⟩ ω]
    · rfl

/-- Negative witness: the constant function `1` fails
`PaperLib.RandomMultiplicative.IsSteinhausRMF` on any nonempty measurable space. -/
theorem not_isSteinhausRMF_const_one {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (P : Measure Ω) : ¬ IsSteinhausRMF (fun _ _ ↦ (1 : ℂ)) P := by
  intro hf
  have h0 := hf.map_zero (Classical.arbitrary Ω)
  norm_num at h0

/-- Negative witness: the constant function `1` fails
`PaperLib.RandomMultiplicative.IsRademacherRMF` on any nonempty measurable space. -/
theorem not_isRademacherRMF_const_one {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (P : Measure Ω) : ¬ IsRademacherRMF (fun _ _ ↦ (1 : ℂ)) P := by
  intro hf
  have h0 := hf.map_zero (Classical.arbitrary Ω)
  norm_num at h0

/-! ### Prime-cutoff independence -/

/-- General prime-cutoff independence helper: if `f` has mutually independent a.e.-measurable prime
values, then the restrictions of `f` to any two disjoint finite sets of primes are independent. -/
theorem iIndepFun_primes_indepFun_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hindep : iIndepFun (fun p : Nat.Primes ↦ f p.val) P)
    (hmeas : ∀ p : Nat.Primes, AEMeasurable (f p.val) P)
    {S₁ S₂ : Finset ℕ} (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime)
    (hdisj : Disjoint S₁ S₂) :
    IndepFun (fun ω (p : S₁) ↦ f p.val ω) (fun ω (p : S₂) ↦ f p.val ω) P := by
  classical
  let emb₁ : S₁ → Nat.Primes := fun p ↦ ⟨p.val, hS₁ p.val p.property⟩
  let emb₂ : S₂ → Nat.Primes := fun p ↦ ⟨p.val, hS₂ p.val p.property⟩
  let T₁ : Finset Nat.Primes := S₁.attach.image emb₁
  let T₂ : Finset Nat.Primes := S₂.attach.image emb₂
  have hdisjT : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [T₁, T₂] at hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨a, _, rfl⟩
    rcases hp₂ with ⟨b, _, hba⟩
    have hab : b.val = a.val := congrArg (fun x : Nat.Primes ↦ x.val) hba
    exact Finset.disjoint_left.mp hdisj a.property (hab ▸ b.property)
  have hindT := hindep.indepFun_finset₀ T₁ T₂ hdisjT hmeas
  let φ₁ : (T₁ → ℂ) → (S₁ → ℂ) := fun g p ↦
    g ⟨emb₁ p, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩⟩
  let φ₂ : (T₂ → ℂ) → (S₂ → ℂ) := fun g p ↦
    g ⟨emb₂ p, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩⟩
  have hφ₁ : Measurable φ₁ := Measurable.of_eval fun p ↦ measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := Measurable.of_eval fun p ↦ measurable_pi_apply _
  simpa [φ₁, φ₂, Function.comp_def] using hindT.comp hφ₁ hφ₂

private lemma iIndepFun_primes_hasLaw_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} {μ : Measure ℂ}
    (hindep : iIndepFun (fun p : Nat.Primes ↦ f p.val) P)
    (hlaw : ∀ p : Nat.Primes, HasLaw (f p.val) μ P)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasLaw (fun ω (p : S) ↦ f p.val ω) (Measure.pi fun _ : S ↦ μ) P := by
  let emb : S → Nat.Primes := fun p ↦ ⟨p.val, hS p.val p.property⟩
  have hemb : Function.Injective emb := fun p q h ↦
    Subtype.ext (congrArg (fun x : Nat.Primes ↦ x.val) h)
  have hind : iIndepFun (fun p : S ↦ f p.val) P := hindep.precomp hemb
  have hmeas : ∀ p : S, AEMeasurable (f p.val) P := fun p ↦ (hlaw (emb p)).aemeasurable
  refine ⟨AEMeasurable.of_eval hmeas, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind]
  congr 1
  funext p
  exact (hlaw (emb p)).map_eq

/-! ### Algebraic, measurability, orthogonality, and moment API for Steinhaus RMFs -/

section SteinhausAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℂ}

/-- A Steinhaus RMF takes value `1` at `1`. -/
theorem IsSteinhausRMF.map_one (hf : IsSteinhausRMF f P) (ω : Ω) : f 1 ω = 1 := by
  rw [hf.eq_prod_primeFactors ω one_ne_zero]
  simp

/-- Complete multiplicativity of a Steinhaus RMF on positive integers. -/
theorem IsSteinhausRMF.map_mul (hf : IsSteinhausRMF f P) (ω : Ω) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    f (m * n) ω = f m ω * f n ω := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [hf.eq_prod_primeFactors ω hmn0, hf.eq_prod_primeFactors ω hm0,
    hf.eq_prod_primeFactors ω hn0, Nat.primeFactors_mul hm0 hn0]
  have h1 : ∏ p ∈ m.primeFactors ∪ n.primeFactors, (f p ω) ^ ((m * n).factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors,
        ((f p ω) ^ (m.factorization p) * (f p ω) ^ (n.factorization p)) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.factorization_mul hm0 hn0, add_apply, pow_add]
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  · refine (Finset.prod_subset Finset.subset_union_left ?_).symm
    intro p _ hp
    rw [factorization_eq_zero_of_not_mem_primeFactors hp, pow_zero]
  · refine (Finset.prod_subset Finset.subset_union_right ?_).symm
    intro p _ hp
    rw [factorization_eq_zero_of_not_mem_primeFactors hp, pow_zero]

/-- Every value `f n` of a Steinhaus RMF is almost-everywhere measurable. -/
theorem IsSteinhausRMF.aemeasurable (hf : IsSteinhausRMF f P) (n : ℕ) :
    AEMeasurable (f n) P := by
  by_cases hn : n = 0
  · subst hn
    have h0 : f 0 = fun _ ↦ (0 : ℂ) := funext hf.map_zero
    rw [h0]
    exact aemeasurable_const
  · have hfn : f n = fun ω ↦ ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p) :=
      funext fun ω ↦ hf.eq_prod_primeFactors ω hn
    rw [hfn]
    refine Finset.aemeasurable_fun_prod n.primeFactors fun p hp ↦ ?_
    exact (hf.hasLaw_prime ⟨p, Nat.prime_of_mem_primeFactors hp⟩).aemeasurable.pow_const _

/-- For every positive integer `n`, `‖f n ω‖ = 1` almost surely under a Steinhaus RMF. -/
theorem IsSteinhausRMF.ae_norm_eq_one (hf : IsSteinhausRMF f P) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, ‖f n ω‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hprimes : ∀ p ∈ n.primeFactors, ∀ᵐ ω ∂P, ‖f p ω‖ = 1 := fun p hp ↦ by
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlaw := hf.hasLaw_prime ⟨p, hp'⟩
    have hmeas : Measurable (fun z : ℂ ↦ ‖z‖ = 1) :=
      continuous_norm.measurable.eq measurable_const
    exact (hlaw.ae_iff hmeas).mpr ae_norm_eq_one_steinhausMeasure
  have hall : ∀ᵐ ω ∂P, ∀ p ∈ n.primeFactors, ‖f p ω‖ = 1 :=
    (ae_ball_iff n.primeFactors.countable_toSet).mpr hprimes
  filter_upwards [hall] with ω hω
  rw [hf.eq_prod_primeFactors ω hn0, norm_prod]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [norm_pow, hω p hp, one_pow]

/-- For every `n`, `‖f n ω‖ ≤ 1` almost surely under a Steinhaus RMF. -/
theorem IsSteinhausRMF.ae_norm_le_one (hf : IsSteinhausRMF f P) (n : ℕ) :
    ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · filter_upwards with ω
    simp [hf.map_zero ω]
  · filter_upwards [hf.ae_norm_eq_one hn] with ω hω
    exact hω.le

/-- Complex conjugation preserves the Steinhaus random multiplicative function property. -/
theorem IsSteinhausRMF.conj (hf : IsSteinhausRMF f P) :
    IsSteinhausRMF (fun n ω ↦ starRingEnd ℂ (f n ω)) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.iIndepFun_primes.comp (fun _ ↦ starRingEnd ℂ)
      (fun _ ↦ Complex.continuous_conj.measurable)
  · intro p
    have hmp : MeasurePreserving (starRingEnd ℂ) steinhausMeasure steinhausMeasure :=
      ⟨Complex.continuous_conj.measurable, map_conj_steinhausMeasure⟩
    exact hmp.fun_comp_hasLaw (hf.hasLaw_prime p)
  · intro ω
    dsimp only
    rw [hf.map_zero ω, _root_.map_zero]
  · intro ω n hn
    dsimp only
    rw [hf.eq_prod_primeFactors ω hn, map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ map_pow _ _ _

/-- Prime-cutoff independence for Steinhaus random multiplicative functions. -/
theorem IsSteinhausRMF.indepFun_finset_primes (hf : IsSteinhausRMF f P)
    {S₁ S₂ : Finset ℕ} (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime)
    (hdisj : Disjoint S₁ S₂) :
    IndepFun (fun ω (p : S₁) ↦ f p.val ω) (fun ω (p : S₂) ↦ f p.val ω) P :=
  iIndepFun_primes_indepFun_finset hf.iIndepFun_primes
    (fun p ↦ (hf.hasLaw_prime p).aemeasurable) hS₁ hS₂ hdisj

/-- Joint product law of a Steinhaus RMF restricted to any finite set of primes. -/
theorem IsSteinhausRMF.hasLaw_finset_primes (hf : IsSteinhausRMF f P) [IsProbabilityMeasure P]
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasLaw (fun ω (p : S) ↦ f p.val ω) (Measure.pi fun _ : S ↦ steinhausMeasure) P :=
  iIndepFun_primes_hasLaw_finset hf.iIndepFun_primes hf.hasLaw_prime hS

/-- Mutual independence of an injectively indexed family of prime values of a Steinhaus RMF. -/
theorem IsSteinhausRMF.iIndepFun_of_injective {ι : Type*} (hf : IsSteinhausRMF f P)
    {g : ι → ℕ} (hg : Function.Injective g) (hgp : ∀ i, (g i).Prime) :
    iIndepFun (fun i ↦ f (g i)) P :=
  hf.iIndepFun_primes.precomp (g := fun i ↦ ⟨g i, hgp i⟩) fun _ _ h ↦
    hg (congrArg (fun x : Nat.Primes ↦ x.val) h)

/-- Every value `f n` of a Steinhaus RMF belongs to `L^q(P)` for every `q : ℝ≥0∞`. -/
theorem IsSteinhausRMF.memLp (hf : IsSteinhausRMF f P) [IsProbabilityMeasure P]
    (n : ℕ) (q : ℝ≥0∞) : MemLp (f n) q P :=
  MemLp.of_bound (hf.aemeasurable n).aestronglyMeasurable 1 (hf.ae_norm_le_one n)

/-- Every prime value `f p` of a Steinhaus RMF has mean zero. -/
theorem IsSteinhausRMF.integral_prime (hf : IsSteinhausRMF f P)
    {p : ℕ} (hp : p.Prime) : ∫ ω, f p ω ∂P = 0 :=
  (hf.hasLaw_prime ⟨p, hp⟩).integral_eq.trans integral_id_steinhausMeasure

/-- Every `k`-th norm moment `E[‖f n‖ ^ k]` of a Steinhaus RMF at positive `n` equals `1`. -/
theorem IsSteinhausRMF.integral_norm_pow [IsProbabilityMeasure P] (hf : IsSteinhausRMF f P)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : ∫ ω, ‖f n ω‖ ^ k ∂P = 1 := by
  have hae : (fun ω ↦ ‖f n ω‖ ^ k) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hf.ae_norm_eq_one hn] with ω hω
    simp [hω]
  rw [integral_congr_ae hae]
  simp

/-- Every `k`-th norm moment `E[‖f p‖ ^ k]` of a Steinhaus RMF at a prime `p` equals `1`. -/
theorem IsSteinhausRMF.integral_norm_pow_prime [IsProbabilityMeasure P] (hf : IsSteinhausRMF f P)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : ∫ ω, ‖f p ω‖ ^ k ∂P = 1 :=
  hf.integral_norm_pow hp.one_le k

/-- Real-part covariance of a Steinhaus RMF at a prime `p`. -/
theorem IsSteinhausRMF.integral_re_mul_re_prime (hf : IsSteinhausRMF f P)
    {p : ℕ} (hp : p.Prime) (c₁ c₂ : ℂ) :
    ∫ ω, (c₁ * f p ω).re * (c₂ * f p ω).re ∂P = (c₁ * starRingEnd ℂ c₂).re / 2 := by
  have hcont : Continuous (fun z : ℂ ↦ (c₁ * z).re * (c₂ * z).re) := by fun_prop
  exact ((hf.hasLaw_prime ⟨p, hp⟩).integral_comp hcont.aestronglyMeasurable).trans
    (integral_re_mul_re_steinhausMeasure c₁ c₂)

private lemma IsSteinhausRMF.integral_prod_prime_pow_mul_conj_pow
    (hf : IsSteinhausRMF f P) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a b : ℕ → ℕ) :
    ∫ ω, (∏ p ∈ S, (f p ω) ^ (a p) * (starRingEnd ℂ (f p ω)) ^ (b p)) ∂P =
      if ∀ p ∈ S, a p = b p then 1 else 0 := by
  classical
  let ι := S
  let emb : ι → Nat.Primes := fun p ↦ ⟨p.val, hS p.val p.property⟩
  have hemb : Function.Injective emb := fun p q h ↦
    Subtype.ext (congrArg (fun x : Nat.Primes ↦ x.val) h)
  have hind : iIndepFun (fun p : ι ↦ f (emb p).val) P := hf.iIndepFun_primes.precomp hemb
  let g : ι → ℂ → ℂ := fun p z ↦ z ^ (a p.val) * (starRingEnd ℂ z) ^ (b p.val)
  have hprod_eq : ∀ ω,
      (∏ p ∈ S, (f p ω) ^ (a p) * (starRingEnd ℂ (f p ω)) ^ (b p)) =
        ∏ p : ι, g p (f (emb p).val ω) := fun ω ↦ by
    rw [← Finset.prod_coe_sort S]
  simp_rw [hprod_eq]
  rw [hind.integral_fun_prod_comp
    (fun p ↦ (hf.hasLaw_prime (emb p)).aemeasurable)
    (fun p ↦ (by fun_prop : Continuous (g p)).aestronglyMeasurable)]
  have hfactor : ∀ p : ι,
      ∫ ω, g p (f (emb p).val ω) ∂P = if a p.val = b p.val then 1 else 0 := fun p ↦ by
    have hlaw := hf.hasLaw_prime (emb p)
    have hcomp := hlaw.integral_comp (by fun_prop : Continuous (g p)).aestronglyMeasurable
    simpa [g, Function.comp_def] using hcomp.trans (integral_pow_mul_conj_pow_steinhausMeasure _ _)
  simp_rw [hfactor]
  by_cases hall : ∀ p ∈ S, a p = b p
  · rw [ite_eq_left hall]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [ite_eq_left (hall p.val p.property)]
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨p, hp, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨p, hp⟩ : ι)) ?_
    rw [ite_eq_right hne]

/-- Orthogonality of a Steinhaus RMF: `E[f(m) * conj(f(n))] = 1_{m = n}` for positive `m, n`. -/
theorem IsSteinhausRMF.integral_mul_conj
    (hf : IsSteinhausRMF f P) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ ω, f m ω * starRingEnd ℂ (f n ω) ∂P = if m = n then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  let S : Finset ℕ := m.primeFactors ∪ n.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  have hrew : ∀ ω, f m ω * starRingEnd ℂ (f n ω) =
      ∏ p ∈ S, (f p ω) ^ (m.factorization p) *
        (starRingEnd ℂ (f p ω)) ^ (n.factorization p) := fun ω ↦ by
    rw [hf.eq_prod_primeFactors ω hm0, hf.eq_prod_primeFactors ω hn0, map_prod]
    have h1 : ∏ p ∈ m.primeFactors, (f p ω) ^ (m.factorization p) =
        ∏ p ∈ S, (f p ω) ^ (m.factorization p) := by
      refine Finset.prod_subset Finset.subset_union_left ?_
      intro p _ hp
      rw [factorization_eq_zero_of_not_mem_primeFactors hp, pow_zero]
    have h2 : ∏ p ∈ n.primeFactors, starRingEnd ℂ ((f p ω) ^ (n.factorization p)) =
        ∏ p ∈ S, (starRingEnd ℂ (f p ω)) ^ (n.factorization p) := by
      simp_rw [map_pow]
      refine Finset.prod_subset Finset.subset_union_right ?_
      intro p _ hp
      rw [factorization_eq_zero_of_not_mem_primeFactors hp, pow_zero]
    rw [h1, h2, ← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [hf.integral_prod_prime_pow_mul_conj_pow hS m.factorization n.factorization]
  have hiff : (∀ p ∈ S, m.factorization p = n.factorization p) ↔ m = n := by
    constructor
    · intro h
      refine Nat.eq_of_factorization_eq hm0 hn0 fun p ↦ ?_
      by_cases hp : p ∈ S
      · exact h p hp
      · have hpm : p ∉ m.primeFactors := fun h' ↦ hp (Finset.mem_union_left _ h')
        have hpn : p ∉ n.primeFactors := fun h' ↦ hp (Finset.mem_union_right _ h')
        rw [factorization_eq_zero_of_not_mem_primeFactors hpm,
          factorization_eq_zero_of_not_mem_primeFactors hpn]
    · rintro rfl _ _
      rfl
  by_cases h : m = n
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]

/-- Fourth-moment orthogonality for a Steinhaus RMF:
`E[f(m₁) * conj(f(m₂)) * conj(f(m₃)) * f(m₄)] = 1_{m₁ * m₄ = m₂ * m₃}`. -/
theorem IsSteinhausRMF.integral_four_prod
    (hf : IsSteinhausRMF f P) {m₁ m₂ m₃ m₄ : ℕ}
    (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (h3 : 1 ≤ m₃) (h4 : 1 ≤ m₄) :
    ∫ ω, f m₁ ω * starRingEnd ℂ (f m₂ ω) * starRingEnd ℂ (f m₃ ω) * f m₄ ω ∂P =
      if m₁ * m₄ = m₂ * m₃ then 1 else 0 := by
  have hrew : ∀ ω,
      f m₁ ω * starRingEnd ℂ (f m₂ ω) * starRingEnd ℂ (f m₃ ω) * f m₄ ω =
        f (m₁ * m₄) ω * starRingEnd ℂ (f (m₂ * m₃) ω) := fun ω ↦ by
    rw [hf.map_mul ω h1 h4, hf.map_mul ω h2 h3, _root_.map_mul]
    ring
  simp_rw [hrew]
  exact hf.integral_mul_conj (one_le_mul h1 h4) (one_le_mul h2 h3)

/-- Parseval identity for linear combinations of a Steinhaus RMF over positive integers. -/
theorem IsSteinhausRMF.integral_norm_sq_sum [IsProbabilityMeasure P]
    (hf : IsSteinhausRMF f P) (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ s, a n * f n ω‖ ^ 2 ∂P = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have hint (m n : ℕ) :=
    integrable_mul_conj_of_ae_norm_le_one hf.aemeasurable hf.ae_norm_le_one a m n
  have hcast :
      ((∫ ω, ‖∑ n ∈ s, a n * f n ω‖ ^ 2 ∂P : ℝ) : ℂ) = ((∑ n ∈ s, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [norm_sum_sq_eq_double_sum s a]
    rw [integral_finsetSum s fun m _ ↦ integrable_finsetSum s fun n _ ↦ hint m n]
    have hinner : ∀ m ∈ s,
        ∫ ω, (∑ n ∈ s, a m * starRingEnd ℂ (a n) * (f m ω * starRingEnd ℂ (f n ω))) ∂P =
          ((‖a m‖ ^ 2 : ℝ) : ℂ) := fun m hm ↦ by
      rw [integral_finsetSum s fun n _ ↦ hint m n]
      have hterm : ∀ n ∈ s,
          ∫ ω, a m * starRingEnd ℂ (a n) * (f m ω * starRingEnd ℂ (f n ω)) ∂P =
            if m = n then ((‖a m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n hn ↦ by
        rw [integral_const_mul, hf.integral_mul_conj (hs m hm) (hs n hn)]
        split_ifs with hmn
        · subst hmn
          rw [mul_one, Complex.ofReal_pow, Complex.mul_conj']
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s m]
      simp [hm]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective hcast

private lemma prod_primes_eq_iff_exists_perm {k : ℕ} {u v : Fin k → ℕ}
    (hu : ∀ i, (u i).Prime) (hv : ∀ i, (v i).Prime) :
    (∏ i : Fin k, u i) = (∏ i : Fin k, v i) ↔ ∃ σ : Equiv.Perm (Fin k), v = u ∘ σ := by
  classical
  constructor
  · intro hprod
    have hperm : List.Perm (List.ofFn u) (List.ofFn v) := by
      have hlu : (List.ofFn u).prod = ∏ i : Fin k, u i := List.prod_ofFn
      have hlv : (List.ofFn v).prod = ∏ i : Fin k, v i := List.prod_ofFn
      have hpu : List.Perm (List.ofFn u) (∏ i : Fin k, u i).primeFactorsList :=
        Nat.primeFactorsList_unique hlu (fun p hp ↦ by
          rw [List.mem_ofFn] at hp
          rcases hp with ⟨i, rfl⟩
          exact hu i)
      have hpv : List.Perm (List.ofFn v) (∏ i : Fin k, v i).primeFactorsList :=
        Nat.primeFactorsList_unique hlv (fun p hp ↦ by
          rw [List.mem_ofFn] at hp
          rcases hp with ⟨i, rfl⟩
          exact hv i)
      rw [hprod] at hpu
      exact hpu.trans hpv.symm
    have hcount : ∀ p : ℕ, (Finset.univ.filter (fun i : Fin k ↦ u i = p)).card =
        (Finset.univ.filter (fun i : Fin k ↦ v i = p)).card := fun p ↦ by
      have hc (w : Fin k → ℕ) :
          (List.ofFn w).count p = (Finset.univ.filter (fun i : Fin k ↦ w i = p)).card := by
        rw [List.count_ofFn]
      rw [← hc u, ← hc v]
      exact hperm.count_eq p
    have hfib (p : ℕ) :
        Nonempty ({i : Fin k // v i = p} ≃ {i : Fin k // u i = p}) := by
      refine Fintype.card_eq.mp ?_
      rw [Fintype.card_subtype, Fintype.card_subtype, hcount p]
    let e : ∀ p : ℕ, {i : Fin k // v i = p} ≃ {i : Fin k // u i = p} :=
      fun p ↦ Classical.choice (hfib p)
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sigmaFiberEquiv v).symm.trans <|
        (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u)
    refine ⟨σ, funext fun i ↦ ?_⟩
    change v i = u (σ i)
    have hσ : u (σ i) = v i := (e (v i) ⟨i, rfl⟩).property
    exact hσ.symm
  · rintro ⟨σ, rfl⟩
    exact (Equiv.prod_comp σ u).symm

/-- Exact `2k`-th moment bound for Steinhaus prime linear combinations:
`E[‖∑ p ∈ S, a p * f p‖ ^ (2 * k)] ≤ k! * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k`. -/
theorem IsSteinhausRMF.integral_norm_sum_primes_pow_two_mul_le [IsProbabilityMeasure P]
    (hf : IsSteinhausRMF f P) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℂ) (k : ℕ) :
    ∫ ω, ‖∑ p ∈ S, a p * f p ω‖ ^ (2 * k) ∂P ≤ (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by
  classical
  let K : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ S
  have hmemK {u : Fin k → ℕ} : u ∈ K ↔ ∀ i : Fin k, u i ∈ S := Fintype.mem_piFinset
  have hterm_pt (ω : Ω) :
      ((‖∑ p ∈ S, a p * f p ω‖ ^ (2 * k) : ℝ) : ℂ) =
        ∑ u ∈ K, ∑ v ∈ K,
          (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))) *
            (∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω)) := by
    have hpow : ((‖∑ p ∈ S, a p * f p ω‖ ^ (2 * k) : ℝ) : ℂ) =
        (∑ p ∈ S, a p * f p ω) ^ k * (starRingEnd ℂ (∑ p ∈ S, a p * f p ω)) ^ k := by
      have hsq : ((‖∑ p ∈ S, a p * f p ω‖ ^ 2 : ℝ) : ℂ) =
          (∑ p ∈ S, a p * f p ω) * starRingEnd ℂ (∑ p ∈ S, a p * f p ω) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
      rw [pow_mul, Complex.ofReal_pow, hsq, mul_pow]
    rw [hpow, map_sum, Finset.sum_pow', Finset.sum_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc (∏ i : Fin k, a (u i) * f (u i) ω) *
          (∏ i : Fin k, starRingEnd ℂ (a (v i) * f (v i) ω))
        = ∏ i : Fin k,
            (a (u i) * f (u i) ω) * (starRingEnd ℂ (a (v i)) * starRingEnd ℂ (f (v i) ω)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [_root_.map_mul]
      _ = ∏ i : Fin k, (a (u i) * starRingEnd ℂ (a (v i))) *
            (f (u i) ω * starRingEnd ℂ (f (v i) ω)) := by
          refine Finset.prod_congr rfl fun i _ ↦ by ring
      _ = (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))) *
            (∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω)) := Finset.prod_mul_distrib
  have hint (u v : Fin k → ℕ) :
      Integrable (fun ω ↦
        (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))) *
          (∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω))) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦
        (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))) *
          (∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω))) P := by
      refine aestronglyMeasurable_const.mul ?_
      refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ ?_
      exact (hf.aemeasurable (u i)).aestronglyMeasurable.mul
        (Complex.continuous_conj.measurable.comp_aemeasurable
          (hf.aemeasurable (v i))).aestronglyMeasurable
    refine Integrable.of_bound hmeas ‖∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))‖ ?_
    have hae_u : ∀ᵐ ω ∂P, ∀ i : Fin k, ‖f (u i) ω‖ ≤ 1 :=
      (ae_all_iff).mpr fun i ↦ hf.ae_norm_le_one (u i)
    have hae_v : ∀ᵐ ω ∂P, ∀ i : Fin k, ‖f (v i) ω‖ ≤ 1 :=
      (ae_all_iff).mpr fun i ↦ hf.ae_norm_le_one (v i)
    filter_upwards [hae_u, hae_v] with ω hωu hωv
    rw [norm_mul]
    have hprod_le : ‖∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω)‖ ≤ 1 := by
      rw [norm_prod]
      have hgen : ∀ (t : Finset (Fin k)),
          ∏ i ∈ t, ‖f (u i) ω * starRingEnd ℂ (f (v i) ω)‖ ≤ 1 := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hjt ih =>
          rw [Finset.prod_insert hjt]
          calc ‖f (u j) ω * starRingEnd ℂ (f (v j) ω)‖ *
                ∏ i ∈ t, ‖f (u i) ω * starRingEnd ℂ (f (v i) ω)‖
              ≤ 1 * 1 := mul_le_mul (norm_mul_conj_le_one (hωu j) (hωv j)) ih
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      exact hgen Finset.univ
    calc ‖∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))‖ *
          ‖∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω)‖
        ≤ ‖∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = ‖∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))‖ := mul_one _
  have hprod_int (u v : Fin k → ℕ) (hu : u ∈ K) (hv : v ∈ K) :
      ∫ ω, (∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω)) ∂P =
        if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then 1 else 0 := by
    have hpos_u (i : Fin k) : 1 ≤ u i := (hS (u i) (hmemK.mp hu i)).one_le
    have hpos_v (i : Fin k) : 1 ≤ v i := (hS (v i) (hmemK.mp hv i)).one_le
    have hfmul : ∀ (w : Fin k → ℕ), (∀ i, 1 ≤ w i) →
        ∀ ω, ∏ i : Fin k, f (w i) ω = f (∏ i : Fin k, w i) ω := fun w hw ω ↦ by
      have hgen : ∀ (t : Finset (Fin k)),
          ∏ i ∈ t, f (w i) ω = f (∏ i ∈ t, w i) ω := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp [hf.map_one ω]
        | @insert j t hjt ih =>
          rw [Finset.prod_insert hjt, Finset.prod_insert hjt, ih, hf.map_mul ω (hw j)]
          exact Finset.one_le_prod fun i _ ↦ hw i
      exact hgen Finset.univ
    have hrew : ∀ ω,
        (∏ i : Fin k, f (u i) ω * starRingEnd ℂ (f (v i) ω)) =
          f (∏ i : Fin k, u i) ω * starRingEnd ℂ (f (∏ i : Fin k, v i) ω) := fun ω ↦ by
      rw [Finset.prod_mul_distrib, ← map_prod, hfmul u hpos_u ω, hfmul v hpos_v ω]
    simp_rw [hrew]
    exact hf.integral_mul_conj (Finset.one_le_prod fun i _ ↦ hpos_u i)
      (Finset.one_le_prod fun i _ ↦ hpos_v i)
  have hperm_iff (u v : Fin k → ℕ) (hu : u ∈ K) (hv : v ∈ K) :
      (∏ i : Fin k, u i) = (∏ i : Fin k, v i) ↔
        ∃ σ : Equiv.Perm (Fin k), v = u ∘ σ :=
    prod_primes_eq_iff_exists_perm
      (fun i ↦ hS (u i) (hmemK.mp hu i)) (fun i ↦ hS (v i) (hmemK.mp hv i))
  have h_eq :
      ∫ ω, ‖∑ p ∈ S, a p * f p ω‖ ^ (2 * k) ∂P =
        ∑ u ∈ K, ∑ v ∈ K,
          if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then
            (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))).re
          else 0 := by
    have hcast :
        ((∫ ω, ‖∑ p ∈ S, a p * f p ω‖ ^ (2 * k) ∂P : ℝ) : ℂ) =
          ∑ u ∈ K, ∑ v ∈ K,
            if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then
              ∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))
            else 0 := by
      rw [← integral_complex_ofReal]
      simp_rw [hterm_pt]
      rw [integral_finsetSum K fun u _ ↦ integrable_finsetSum K fun v _ ↦ hint u v]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [integral_finsetSum K fun v _ ↦ hint u v]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [integral_const_mul, hprod_int u v hu hv]
      split_ifs <;> simp
    have hre := congrArg Complex.re hcast
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [h_eq]
  have hterm_le (u v : Fin k → ℕ) (hu : u ∈ K) (hv : v ∈ K) :
      (if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then
        (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))).re else 0) ≤
        if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then ∏ i : Fin k, ‖a (u i)‖ ^ 2 else 0 := by
    split_ifs with hprod
    · rcases (hperm_iff u v hu hv).mp hprod with ⟨σ, rfl⟩
      calc (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (u (σ i)))).re
          ≤ ‖∏ i : Fin k, a (u i) * starRingEnd ℂ (a (u (σ i)))‖ := Complex.re_le_norm _
        _ = ∏ i : Fin k, (‖a (u i)‖ * ‖a (u (σ i))‖) := by
            rw [norm_prod]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [norm_mul, Complex.norm_conj]
        _ = (∏ i : Fin k, ‖a (u i)‖) * (∏ i : Fin k, ‖a (u (σ i))‖) := Finset.prod_mul_distrib
        _ = (∏ i : Fin k, ‖a (u i)‖) * (∏ i : Fin k, ‖a (u i)‖) := by
            rw [Equiv.prod_comp σ (fun i ↦ ‖a (u i)‖)]
        _ = ∏ i : Fin k, ‖a (u i)‖ ^ 2 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ (sq _).symm
    · exact le_rfl
  calc ∑ u ∈ K, ∑ v ∈ K,
        (if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then
          (∏ i : Fin k, a (u i) * starRingEnd ℂ (a (v i))).re else 0)
      ≤ ∑ u ∈ K, ∑ v ∈ K,
          (if (∏ i : Fin k, u i) = (∏ i : Fin k, v i) then ∏ i : Fin k, ‖a (u i)‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm_le u v hu hv
    _ ≤ ∑ u ∈ K, (k.factorial : ℝ) * ∏ i : Fin k, ‖a (u i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (K.filter fun v ↦ (∏ i : Fin k, u i) = (∏ i : Fin k, v i)).card ≤
            k.factorial := by
          have hsub : K.filter (fun v ↦ (∏ i : Fin k, u i) = (∏ i : Fin k, v i)) ⊆
              Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ u ∘ σ) := by
            intro v hv
            rw [Finset.mem_filter] at hv
            rcases (hperm_iff u v hu hv.1).mp hv.2 with ⟨σ, rfl⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
          calc (K.filter fun v ↦ (∏ i : Fin k, u i) = (∏ i : Fin k, v i)).card
              ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ u ∘ σ)).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
            _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
          (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)
    _ = (k.factorial : ℝ) * ∑ u ∈ K, ∏ i : Fin k, ‖a (u i)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k := by
        rw [Finset.sum_pow']

end SteinhausAPI

/-! ### Algebraic, measurability, and orthogonality API for Rademacher RMFs -/

section RademacherAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℂ}

/-- A Rademacher RMF takes value `1` at `1`. -/
theorem IsRademacherRMF.map_one (hf : IsRademacherRMF f P) (ω : Ω) : f 1 ω = 1 := by
  rw [hf.eq_ite_prod_primeFactors ω one_ne_zero]
  simp

/-- A Rademacher RMF vanishes on every non-squarefree integer. -/
theorem IsRademacherRMF.apply_of_not_squarefree (hf : IsRademacherRMF f P) (ω : Ω) {n : ℕ}
    (hn : ¬ Squarefree n) : f n ω = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    exact hf.map_zero ω
  · rw [hf.eq_ite_prod_primeFactors ω hn0, ite_eq_right hn]

/-- Multiplicativity of a Rademacher RMF on coprime positive integers. -/
theorem IsRademacherRMF.map_mul_of_coprime (hf : IsRademacherRMF f P) (ω : Ω) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    f (m * n) ω = f m ω * f n ω := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [hf.eq_ite_prod_primeFactors ω hmn0, hf.eq_ite_prod_primeFactors ω hm0,
    hf.eq_ite_prod_primeFactors ω hn0]
  by_cases hsq : Squarefree (m * n)
  · have hsqm : Squarefree m := hsq.of_mul_left
    have hsqn : Squarefree n := hsq.of_mul_right
    rw [ite_eq_left hsq, ite_eq_left hsqm, ite_eq_left hsqn, hcop.primeFactors_mul,
      Finset.prod_union hcop.disjoint_primeFactors]
  · rw [ite_eq_right hsq]
    have hnot : ¬ Squarefree m ∨ ¬ Squarefree n := by
      by_contra hall
      push Not at hall
      exact hsq ((Nat.squarefree_mul hcop).mpr hall)
    rcases hnot with hm' | hn'
    · simp [hm']
    · simp [hn']

/-- Every value `f n` of a Rademacher RMF is almost-everywhere measurable. -/
theorem IsRademacherRMF.aemeasurable (hf : IsRademacherRMF f P) (n : ℕ) :
    AEMeasurable (f n) P := by
  by_cases hn : n = 0
  · subst hn
    have h0 : f 0 = fun _ ↦ (0 : ℂ) := funext hf.map_zero
    rw [h0]
    exact aemeasurable_const
  · by_cases hsq : Squarefree n
    · have hfn : f n = fun ω ↦ ∏ p ∈ n.primeFactors, f p ω :=
        funext fun ω ↦ by rw [hf.eq_ite_prod_primeFactors ω hn, ite_eq_left hsq]
      rw [hfn]
      refine Finset.aemeasurable_fun_prod n.primeFactors fun p hp ↦ ?_
      exact (hf.hasLaw_prime ⟨p, Nat.prime_of_mem_primeFactors hp⟩).aemeasurable
    · have hfn : f n = fun _ ↦ (0 : ℂ) :=
        funext fun ω ↦ hf.apply_of_not_squarefree ω hsq
      rw [hfn]
      exact aemeasurable_const

private lemma IsRademacherRMF.ae_prime_eq_one_or_neg_one (hf : IsRademacherRMF f P)
    (p : Nat.Primes) : ∀ᵐ ω ∂P, f p.val ω = 1 ∨ f p.val ω = -1 := by
  have hmeas : MeasurableSet {z : ℂ | z = 1 ∨ z = -1} :=
    (measurableSet_singleton (1 : ℂ)).union (measurableSet_singleton (-1 : ℂ))
  have hlaw := hf.hasLaw_prime p
  have hae : ∀ᵐ z ∂(P.map (f p.val)), z = 1 ∨ z = -1 := by
    rw [hlaw.map_eq]
    exact ae_mem_rademacherComplex
  exact (ae_map_iff hlaw.aemeasurable hmeas).mp hae

private lemma IsRademacherRMF.ae_eq_one_or_neg_one_of_squarefree (hf : IsRademacherRMF f P)
    {n : ℕ} (hn : Squarefree n) : ∀ᵐ ω ∂P, f n ω = 1 ∨ f n ω = -1 := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hall : ∀ᵐ ω ∂P, ∀ p ∈ n.primeFactors, f p ω = 1 ∨ f p ω = -1 :=
    (ae_ball_iff n.primeFactors.countable_toSet).mpr fun p hp ↦
      hf.ae_prime_eq_one_or_neg_one ⟨p, Nat.prime_of_mem_primeFactors hp⟩
  filter_upwards [hall] with ω hω
  rw [hf.eq_ite_prod_primeFactors ω hn0, ite_eq_left hn]
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, f p ω = 1 ∨ f p ω = -1) →
      (∏ p ∈ s, f p ω) = 1 ∨ (∏ p ∈ s, f p ω) = -1 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => intro _; exact Or.inl (by simp)
    | @insert q t hqt ih =>
      intro h
      rw [Finset.prod_insert hqt]
      rcases h q (Finset.mem_insert_self q t) with hq | hq <;>
        rcases ih (fun p hp ↦ h p (Finset.mem_insert_of_mem hp)) with ht | ht <;>
        simp [hq, ht]
  exact hgen n.primeFactors hω

/-- Every value `f n` of a Rademacher RMF is almost surely real (`(f n ω).im = 0`). -/
theorem IsRademacherRMF.ae_im_eq_zero (hf : IsRademacherRMF f P) (n : ℕ) :
    ∀ᵐ ω ∂P, (f n ω).im = 0 := by
  by_cases hsq : Squarefree n
  · filter_upwards [hf.ae_eq_one_or_neg_one_of_squarefree hsq] with ω hω
    rcases hω with h | h <;> simp [h]
  · filter_upwards with ω
    simp [hf.apply_of_not_squarefree ω hsq]

/-- Every value `f n` of a Rademacher RMF is almost surely self-conjugate. -/
theorem IsRademacherRMF.ae_conj_eq (hf : IsRademacherRMF f P) (n : ℕ) :
    ∀ᵐ ω ∂P, starRingEnd ℂ (f n ω) = f n ω := by
  filter_upwards [hf.ae_im_eq_zero n] with ω hω
  exact Complex.conj_eq_iff_im.mpr hω

/-- For every `n`, `‖f n ω‖ = if Squarefree n then 1 else 0` almost surely. -/
theorem IsRademacherRMF.ae_norm_eq_ite_squarefree (hf : IsRademacherRMF f P) (n : ℕ) :
    ∀ᵐ ω ∂P, ‖f n ω‖ = if Squarefree n then 1 else 0 := by
  by_cases hsq : Squarefree n
  · filter_upwards [hf.ae_eq_one_or_neg_one_of_squarefree hsq] with ω hω
    rw [ite_eq_left hsq]
    rcases hω with h | h <;> simp [h]
  · filter_upwards with ω
    rw [ite_eq_right hsq, hf.apply_of_not_squarefree ω hsq, norm_zero]

/-- For every `n`, `‖f n ω‖ ≤ 1` almost surely under a Rademacher RMF. -/
theorem IsRademacherRMF.ae_norm_le_one (hf : IsRademacherRMF f P) (n : ℕ) :
    ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1 := by
  filter_upwards [hf.ae_norm_eq_ite_squarefree n] with ω hω
  rw [hω]
  split_ifs <;> norm_num

/-- Prime-cutoff independence for Rademacher random multiplicative functions. -/
theorem IsRademacherRMF.indepFun_finset_primes (hf : IsRademacherRMF f P)
    {S₁ S₂ : Finset ℕ} (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime)
    (hdisj : Disjoint S₁ S₂) :
    IndepFun (fun ω (p : S₁) ↦ f p.val ω) (fun ω (p : S₂) ↦ f p.val ω) P :=
  iIndepFun_primes_indepFun_finset hf.iIndepFun_primes
    (fun p ↦ (hf.hasLaw_prime p).aemeasurable) hS₁ hS₂ hdisj

/-- Joint product law of a Rademacher RMF restricted to any finite set of primes. -/
theorem IsRademacherRMF.hasLaw_finset_primes (hf : IsRademacherRMF f P) [IsProbabilityMeasure P]
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasLaw (fun ω (p : S) ↦ f p.val ω)
      (Measure.pi fun _ : S ↦ TauCeti.Probability.rademacherMeasure.map (Complex.ofReal : ℝ → ℂ))
      P :=
  iIndepFun_primes_hasLaw_finset hf.iIndepFun_primes hf.hasLaw_prime hS

/-- Mutual independence of an injectively indexed family of prime values of a Rademacher RMF. -/
theorem IsRademacherRMF.iIndepFun_of_injective {ι : Type*} (hf : IsRademacherRMF f P)
    {g : ι → ℕ} (hg : Function.Injective g) (hgp : ∀ i, (g i).Prime) :
    iIndepFun (fun i ↦ f (g i)) P :=
  hf.iIndepFun_primes.precomp (g := fun i ↦ ⟨g i, hgp i⟩) fun _ _ h ↦
    hg (congrArg (fun x : Nat.Primes ↦ x.val) h)

/-- Every value `f n` of a Rademacher RMF belongs to `L^q(P)` for every `q : ℝ≥0∞`. -/
theorem IsRademacherRMF.memLp (hf : IsRademacherRMF f P) [IsProbabilityMeasure P]
    (n : ℕ) (q : ℝ≥0∞) : MemLp (f n) q P :=
  MemLp.of_bound (hf.aemeasurable n).aestronglyMeasurable 1 (hf.ae_norm_le_one n)

/-- Every prime value `f p` of a Rademacher RMF has mean zero. -/
theorem IsRademacherRMF.integral_prime (hf : IsRademacherRMF f P)
    {p : ℕ} (hp : p.Prime) : ∫ ω, f p ω ∂P = 0 :=
  (hf.hasLaw_prime ⟨p, hp⟩).integral_eq.trans integral_id_rademacherComplex

/-- Every `k`-th norm moment `E[‖f n‖ ^ k]` of a Rademacher RMF at squarefree `n` equals `1`. -/
theorem IsRademacherRMF.integral_norm_pow_of_squarefree [IsProbabilityMeasure P]
    (hf : IsRademacherRMF f P) {n : ℕ} (hn : Squarefree n) (k : ℕ) :
    ∫ ω, ‖f n ω‖ ^ k ∂P = 1 := by
  have hae : (fun ω ↦ ‖f n ω‖ ^ k) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hf.ae_norm_eq_ite_squarefree n] with ω hω
    simp [hω, hn]
  rw [integral_congr_ae hae]
  simp

/-- Every `k`-th norm moment `E[‖f p‖ ^ k]` of a Rademacher RMF at a prime `p` equals `1`. -/
theorem IsRademacherRMF.integral_norm_pow_prime [IsProbabilityMeasure P] (hf : IsRademacherRMF f P)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : ∫ ω, ‖f p ω‖ ^ k ∂P = 1 :=
  hf.integral_norm_pow_of_squarefree hp.squarefree k

/-- Real-part covariance of a Rademacher RMF at a prime `p`. -/
theorem IsRademacherRMF.integral_re_mul_re_prime (hf : IsRademacherRMF f P)
    {p : ℕ} (hp : p.Prime) (c₁ c₂ : ℂ) :
    ∫ ω, (c₁ * f p ω).re * (c₂ * f p ω).re ∂P = c₁.re * c₂.re := by
  have hcont : Continuous (fun z : ℂ ↦ (c₁ * z).re * (c₂ * z).re) := by fun_prop
  exact ((hf.hasLaw_prime ⟨p, hp⟩).integral_comp hcont.aestronglyMeasurable).trans
    (integral_re_mul_re_rademacherComplex c₁ c₂)

/-- Orthogonality of a Rademacher RMF:
`E[f(m) * conj(f(n))] = 1_{m = n ∧ Squarefree m}` for positive `m, n`. -/
theorem IsRademacherRMF.integral_mul_conj
    (hf : IsRademacherRMF f P) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ ω, f m ω * starRingEnd ℂ (f n ω) ∂P = if m = n ∧ Squarefree m then 1 else 0 := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  by_cases hsq : Squarefree m ∧ Squarefree n
  · rcases hsq with ⟨hsqm, hsqn⟩
    let S : Finset ℕ := m.primeFactors ∪ n.primeFactors
    have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
    let a : ℕ → ℕ := fun p ↦ if p ∈ m.primeFactors then 1 else 0
    let b : ℕ → ℕ := fun p ↦ if p ∈ n.primeFactors then 1 else 0
    have hrew : ∀ ω, f m ω * starRingEnd ℂ (f n ω) =
        ∏ p ∈ S, (f p ω) ^ (a p) * (starRingEnd ℂ (f p ω)) ^ (b p) := fun ω ↦ by
      rw [hf.eq_ite_prod_primeFactors ω hm0, hf.eq_ite_prod_primeFactors ω hn0,
        ite_eq_left hsqm, ite_eq_left hsqn, map_prod]
      have h1 : ∏ p ∈ m.primeFactors, f p ω = ∏ p ∈ S, (f p ω) ^ (a p) := by
        rw [← Finset.prod_subset Finset.subset_union_left (f := fun p ↦ (f p ω) ^ (a p))]
        · refine Finset.prod_congr rfl fun p hp ↦ ?_
          dsimp [a]
          rw [ite_eq_left hp, pow_one]
        · intro p _ hp
          dsimp [a]
          rw [ite_eq_right hp, pow_zero]
      have h2 : ∏ p ∈ n.primeFactors, starRingEnd ℂ (f p ω) =
          ∏ p ∈ S, (starRingEnd ℂ (f p ω)) ^ (b p) := by
        rw [← Finset.prod_subset Finset.subset_union_right
          (f := fun p ↦ (starRingEnd ℂ (f p ω)) ^ (b p))]
        · refine Finset.prod_congr rfl fun p hp ↦ ?_
          dsimp [b]
          rw [ite_eq_left hp, pow_one]
        · intro p _ hp
          dsimp [b]
          rw [ite_eq_right hp, pow_zero]
      rw [h1, h2, ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    let ι := S
    let emb : ι → Nat.Primes := fun p ↦ ⟨p.val, hS p.val p.property⟩
    have hemb : Function.Injective emb := fun p q h ↦
      Subtype.ext (congrArg (fun x : Nat.Primes ↦ x.val) h)
    have hind : iIndepFun (fun p : ι ↦ f (emb p).val) P := hf.iIndepFun_primes.precomp hemb
    let g : ι → ℂ → ℂ := fun p z ↦ z ^ (a p.val) * (starRingEnd ℂ z) ^ (b p.val)
    have hcoe : ∀ ω,
        (∏ p ∈ S, (f p ω) ^ (a p) * (starRingEnd ℂ (f p ω)) ^ (b p)) =
          ∏ p : ι, g p (f (emb p).val ω) := fun ω ↦ by
      rw [← Finset.prod_coe_sort S]
    simp_rw [hcoe]
    rw [hind.integral_fun_prod_comp
      (fun p ↦ (hf.hasLaw_prime (emb p)).aemeasurable)
      (fun p ↦ (by fun_prop : Continuous (g p)).aestronglyMeasurable)]
    have hfactor : ∀ p : ι,
        ∫ ω, g p (f (emb p).val ω) ∂P = if Even (a p.val + b p.val) then 1 else 0 := fun p ↦ by
      have hlaw := hf.hasLaw_prime (emb p)
      have hcomp := hlaw.integral_comp (by fun_prop : Continuous (g p)).aestronglyMeasurable
      simpa [g, Function.comp_def] using
        hcomp.trans (integral_pow_mul_conj_pow_rademacherComplex _ _)
    simp_rw [hfactor]
    have hmn_iff : m = n ↔ ∀ p : ι, Even (a p.val + b p.val) := by
      constructor
      · rintro rfl p
        dsimp [a, b]
        split_ifs <;> simp
      · intro heven
        have hpf : m.primeFactors = n.primeFactors := by
          ext p
          by_cases hp : p ∈ S
          · have h := heven ⟨p, hp⟩
            dsimp [a, b] at h
            by_cases hpm : p ∈ m.primeFactors <;> by_cases hpn : p ∈ n.primeFactors <;>
              simp [hpm, hpn] at h ⊢
          · constructor <;> intro hmem
            · exact (hp (Finset.mem_union_left _ hmem)).elim
            · exact (hp (Finset.mem_union_right _ hmem)).elim
        rw [← Nat.prod_primeFactors_of_squarefree hsqm, ← Nat.prod_primeFactors_of_squarefree hsqn,
          hpf]
    by_cases hmn : m = n
    · rw [ite_eq_left ⟨hmn, hsqm⟩]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      rw [ite_eq_left (hmn_iff.mp hmn p)]
    · rw [ite_eq_right (fun h ↦ hmn h.1)]
      have hnot : ∃ p : ι, ¬ Even (a p.val + b p.val) := by
        by_contra hall
        push Not at hall
        exact hmn (hmn_iff.mpr hall)
      rcases hnot with ⟨p, hp⟩
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      rw [ite_eq_right hp]
  · have hzero : ∀ ω, f m ω * starRingEnd ℂ (f n ω) = 0 := fun ω ↦ by
      rw [not_and_or] at hsq
      rcases hsq with hm' | hn'
      · rw [hf.apply_of_not_squarefree ω hm', zero_mul]
      · rw [hf.apply_of_not_squarefree ω hn', _root_.map_zero, mul_zero]
    simp_rw [hzero]
    rw [integral_zero, ite_eq_right]
    rintro ⟨rfl, hsqm⟩
    exact hsq ⟨hsqm, hsqm⟩

/-- Parseval identity for linear combinations of a Rademacher RMF over positive integers. -/
theorem IsRademacherRMF.integral_norm_sq_sum [IsProbabilityMeasure P]
    (hf : IsRademacherRMF f P) (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ s, a n * f n ω‖ ^ 2 ∂P = ∑ n ∈ s, if Squarefree n then ‖a n‖ ^ 2 else 0 := by
  have hint (m n : ℕ) :=
    integrable_mul_conj_of_ae_norm_le_one hf.aemeasurable hf.ae_norm_le_one a m n
  have hcast :
      ((∫ ω, ‖∑ n ∈ s, a n * f n ω‖ ^ 2 ∂P : ℝ) : ℂ) =
        ((∑ n ∈ s, if Squarefree n then ‖a n‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [norm_sum_sq_eq_double_sum s a]
    rw [integral_finsetSum s fun m _ ↦ integrable_finsetSum s fun n _ ↦ hint m n]
    have hinner : ∀ m ∈ s,
        ∫ ω, (∑ n ∈ s, a m * starRingEnd ℂ (a n) * (f m ω * starRingEnd ℂ (f n ω))) ∂P =
          ((if Squarefree m then ‖a m‖ ^ 2 else 0 : ℝ) : ℂ) := fun m hm ↦ by
      rw [integral_finsetSum s fun n _ ↦ hint m n]
      have hterm : ∀ n ∈ s,
          ∫ ω, a m * starRingEnd ℂ (a n) * (f m ω * starRingEnd ℂ (f n ω)) ∂P =
            if m = n then
              ((if Squarefree m then ‖a m‖ ^ 2 else 0 : ℝ) : ℂ)
            else 0 := fun n hn ↦ by
        rw [integral_const_mul, hf.integral_mul_conj (hs m hm) (hs n hn)]
        by_cases hmn : m = n
        · subst hmn
          by_cases hsq : Squarefree m
          · simp [hsq, Complex.mul_conj']
          · simp [hsq]
        · simp [hmn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s m]
      simp [hm]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective hcast

end RademacherAPI

end PaperLib.RandomMultiplicative
