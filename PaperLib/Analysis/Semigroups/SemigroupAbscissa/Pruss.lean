module

public import PaperLib.Analysis.Semigroups.Spectral

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Semigroups.SemigroupAbscissa.Adjoint
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Prüss's Growth Abscissa Theorem on Complex Hilbert Spaces

This module proves Prüss's resolvent abscissa theorem for complex-linear $C_0$-semigroups
`S` on a complex Hilbert space `H`: if the resolvent `R(z, A)` of `A = S.complexGenerator hS`
exists and is uniformly norm-bounded on a right half-plane `{z : ℂ | ω₀ < z.re}`, then `S`
satisfies a growth bound `S.HasGrowthBound r M` for every `r > ω₀`, and hence
`S.growthBound ≤ ω₀`.

The proof proceeds without assuming uniform boundedness of `S`:
1. Expressing `R(z, A)^2 x` as `∫ t in (0, ∞), t • exp (-z t) • S(t) x dt`
   (`PaperLib.Semigroups.StronglyContinuousSemigroup.resolvent_complexGenerator_sq_apply`) via
   `phaseShift` and `resolvent_pow_succ_apply`.
2. Applying the Bochner–Plancherel theorem (`MeasureTheory.Integrable.memLp_bochnerFourier_two`,
   `integral_norm_sq_bochnerFourier_eq`) on vertical lines `Re z = b > ω₁` to obtain `L²(ℝ)`
   integrability and explicit bounds for `s ↦ ‖R(b + i s, A) x‖²` and, via
   `PaperLib.Semigroups.StronglyContinuousSemigroup.hilbertAdjoint_complexGenerator`, for
   `s ↦ ‖R(b - i s, A†) y‖²`.
3. Applying Fourier inversion (`MeasureTheory.Integrable.fourierInv_fourier_eq`) to
   `φ(τ) = 1_{(0, ∞)}(τ) τ e^{-b τ} ⟪y, S(τ) x⟫_ℂ` and shifting the vertical contour from
   `Re z = b` to `Re z = 0` via Cauchy–Goursat on `[0, b] × [-R, R]` and the resolvent identity
   when `R(z, A)` is bounded on `{z | -δ < z.re}` (`δ > 0`), yielding
   `t ‖S(t) x‖ ≤ C₀ ‖x‖` for all `t > 0` and hence `∃ M, S.HasGrowthBound 0 M`.
4. Shifting by `S.expShift r` for any `r > ω₀` to deduce `S.growthBound ≤ ω₀` and the full
   Prüss abscissa characterization `S.growthBound = sInf {ω | sup_{Re z > ω} ‖R(z, A)‖ < ∞}`.

## Main results

Within `PaperLib.Semigroups`:

* `StronglyContinuousSemigroup.resolvent_complexGenerator_sq_apply`:
  Laplace integral representation of `R(z, A)^2 x` for `ω < z.re`.
* `StronglyContinuousSemigroup.integrable_sq_norm_resolvent_complexGenerator_vert`,
  `StronglyContinuousSemigroup.integral_sq_norm_resolvent_complexGenerator_vert_le`:
  vertical-line `L²` integrability and explicit Plancherel bound for `R(b + i s, A) x`.
* `StronglyContinuousSemigroup.exists_mul_norm_realOperator_le_of_resolvent_bounded_halfPlane_neg`,
  `StronglyContinuousSemigroup.hasGrowthBound_zero_of_resolvent_bounded_halfPlane_neg`:
  core Prüss theorem for bounded resolvent on `{z : ℂ | -δ < z.re}` (`δ > 0`).
* `StronglyContinuousSemigroup.hasGrowthBound_of_resolvent_bounded_halfPlane`,
  `StronglyContinuousSemigroup.growthBound_le_of_resolvent_bounded_halfPlane`,
  `StronglyContinuousSemigroup.growthBound_le_of_resolvent_bounded_halfPlanes`,
  `StronglyContinuousSemigroup.hasGrowthBound_of_resolvent_bounded_halfPlanes`,
  `StronglyContinuousSemigroup.growthBound_eq_sInf_resolvent_bounded`:
  main Prüss abscissa theorems on complex Hilbert spaces.
* Concrete examples on `ℂ` illustrating sharp growth abscissae for expanding and decaying
  semigroups.

## References

* Jan Prüss, *On the spectrum of $C_0$-semigroups*, Trans. Amer. Math. Soc. **284** (1984),
  no. 2, 847–857, DOI `10.1090/s0002-9947-1984-0743749-9`.
* Larry Gearhart, *Spectral theory for contraction semigroups on Hilbert space*, Trans. Amer.
  Math. Soc. **236** (1978), 385–394, DOI `10.1090/s0002-9947-1978-0461206-1`.
* Jan van Neerven, *The Asymptotic Behaviour of Semigroups of Linear Operators*, Birkhäuser,
  1996, DOI `10.1007/978-3-0348-9206-3`.
* Wolfgang Arendt, Charles J. K. Batty, Matthias Hieber, and Frank Neubrander, *Vector-valued
  Laplace Transforms and Cauchy Problems*, Springer, 2001, DOI `10.1007/978-3-0348-5075-9`.
* Loris Arnold, *Behavior of Kreiss bounded $C_0$-semigroups on a Hilbert space*,
  arXiv:2206.10426 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Semigroups

open Complex Filter MeasureTheory Set
open TauCeti.Semigroups
open scoped FourierTransform InnerProductSpace Interval NNReal Topology

namespace StronglyContinuousSemigroup

/-! ### 1. Squared resolvent Laplace formula and vertical-line `L²` integrability -/

section ResolventSquareAndL2

/-- **Squared resolvent Laplace formula**: if `S` is a complex-linear `C₀`-semigroup on a complex
Banach space `X` with `S.HasGrowthBound ω M` and `ω < z.re`, then
`(R(z, A) ^ 2) x = ∫ t in (0, ∞), t • exp (-(z * t)) • S(t) x dt`. -/
theorem resolvent_complexGenerator_sq_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {ω M : ℝ} (hb : S.HasGrowthBound ω M) {z : ℂ}
    (hz : ω < z.re) (x : X) :
    (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2) x =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) • Complex.exp (-(z * (t : ℂ))) • S.realOperator t x := by
  have hpow : (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2).restrictScalars ℝ =
      (LinearPMap.resolvent (S.complexGenerator hS) z).restrictScalars ℝ ^ 2 :=
    ContinuousLinearMap.ext fun y ↦ by
      simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_pow_eq_iterate]
  have hrestrict := congrArg (fun R : X →L[ℝ] X ↦ R x)
    (by rw [hpow, S.restrictScalars_resolvent_complexGenerator hS hb hz] :
      (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2).restrictScalars ℝ =
        (S.phaseShift hS z.im).resolvent (hb.phaseShift hS z.im) z.re hz ^ (1 + 1))
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hrestrict
  rw [hrestrict, (S.phaseShift hS z.im).resolvent_pow_succ_apply (hb.phaseShift hS z.im) 1 hz x]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, one_smul, pow_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [S.phaseShift_realOperator_apply_of_nonneg hS z.im t ht.le,
    ← algebraMap_smul ℂ (t * Real.exp (-(z.re * t))), Complex.coe_algebraMap,
    smul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_exp,
    mul_assoc, ← Complex.exp_add]
  congr 1; congr 1; congr 1
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_exp_neg_mul_realOperator_le {S : StronglyContinuousSemigroup H} {ω₁ M₁ b : ℝ}
    (hb : S.HasGrowthBound ω₁ M₁) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖Real.exp (-(b * t)) • S.realOperator t x‖ ≤ M₁ * ‖x‖ * Real.exp (-((b - ω₁) * t)) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 := ((S.realOperator t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg _))
  calc Real.exp (-(b * t)) * ‖S.realOperator t x‖
      ≤ Real.exp (-(b * t)) * (M₁ * Real.exp (ω₁ * t) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = M₁ * ‖x‖ * Real.exp (-((b - ω₁) * t)) := by
        rw [show -((b - ω₁) * t) = -(b * t) + ω₁ * t by ring, Real.exp_add]; ring

private lemma bochnerFourier_dampedHalfLine_sq_props (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    (x : H) :
    let f : ℝ → H := fun t ↦
      Set.indicator (Set.Ioi (0 : ℝ)) (fun u ↦ Real.exp (-(b * u)) • S.realOperator u x) t
    Integrable f ∧ MemLp f 2 volume ∧
      (∀ s : ℝ, ‖LinearPMap.resolvent (S.complexGenerator hS)
          ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 =
        (2 * Real.pi) * ‖bochnerFourier f s‖ ^ 2) ∧
      ∫ t : ℝ, ‖f t‖ ^ 2 ≤ (M₁ ^ 2 / (2 * (b - ω₁))) * ‖x‖ ^ 2 := by
  intro f
  have hmeas : AEStronglyMeasurable f volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)).aestronglyMeasurable.indicator measurableSet_Ioi
  have hf_int : Integrable f := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(b - ω₁)) (by linarith) 0).const_mul
        (M₁ * ‖x‖))).mono' hmeas (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simpa only [f, Set.indicator_of_mem ht, neg_mul] using
        norm_exp_neg_mul_realOperator_le hb ht.le x
    · simp [f, ht]
  have hdom2 : IntegrableOn (fun t : ℝ ↦ (M₁ * ‖x‖) ^ 2 * Real.exp (-2 * (b - ω₁) * t))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -2 * (b - ω₁)) (by linarith) 0).const_mul ((M₁ * ‖x‖) ^ 2)
  have hpt2 : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-(b * t)) • S.realOperator t x‖ ^ 2 ≤
      (M₁ * ‖x‖) ^ 2 * Real.exp (-2 * (b - ω₁) * t) := fun t ht ↦ by
    have hexp : Real.exp (-((b - ω₁) * t)) ^ 2 = Real.exp (-2 * (b - ω₁) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc ‖Real.exp (-(b * t)) • S.realOperator t x‖ ^ 2
        ≤ (M₁ * ‖x‖ * Real.exp (-((b - ω₁) * t))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_exp_neg_mul_realOperator_le hb ht.le x) 2
      _ = (M₁ * ‖x‖) ^ 2 * Real.exp (-2 * (b - ω₁) * t) := by rw [mul_pow, hexp]
  have hsq_int : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr hdom2).mono' (hmeas.norm.pow 2)
      (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simpa [f, ht, Real.norm_of_nonneg (sq_nonneg _)] using hpt2 t ht
    · simp [f, ht]
  have hFour : ∀ s : ℝ, bochnerFourier f s = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
      LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) + (s : ℂ) * Complex.I) x := fun s ↦ by
    rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]
    congr 1
    rw [S.resolvent_complexGenerator_apply hS hb (by simp [hb_gt]) x,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem ht]
      rw [show (Real.exp (-(b * t)) • S.realOperator t x : H) =
          (Complex.ofReal (Real.exp (-(b * t)))) • S.realOperator t x from
            (Complex.coe_smul _ _).symm,
        smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
    · simp [f, ht]
  have hc : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le, show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  refine ⟨hf_int, (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int, fun s ↦ ?_, ?_⟩
  · rw [hFour s, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, hc]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne]
  · have hrew : (fun t : ℝ ↦ ‖f t‖ ^ 2) = Set.indicator (Set.Ioi (0 : ℝ))
        (fun t ↦ ‖Real.exp (-(b * t)) • S.realOperator t x‖ ^ 2) := by
      ext t; by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [f, ht]
    rw [hrew, integral_indicator measurableSet_Ioi]
    rw [hrew, integrable_indicator_iff measurableSet_Ioi] at hsq_int
    refine (setIntegral_mono_on hsq_int hdom2 measurableSet_Ioi hpt2).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
    have hbw : b - ω₁ ≠ 0 := by linarith
    field_simp [hbw]

/-- **Vertical-line `L²` integrability of the resolvent**: if `S.HasGrowthBound ω₁ M₁` and
`ω₁ < b`, then `s ↦ ‖R(b + i s, A) x‖²` is integrable on `ℝ` for every `x : H`. -/
theorem integrable_sq_norm_resolvent_complexGenerator_vert (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    (x : H) :
    Integrable (fun s : ℝ ↦
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) := by
  obtain ⟨hf_int, hf₂, hsq_eq, -⟩ := bochnerFourier_dampedHalfLine_sq_props S hS hb hb_gt x
  rw [show (fun s : ℝ ↦ ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) = fun s : ℝ ↦ (2 * Real.pi) * ‖bochnerFourier _ s‖ ^ 2
    from funext hsq_eq]
  exact (hf_int.memLp_bochnerFourier_two hf₂).norm.integrable_sq.const_mul (2 * Real.pi)

/-- **Explicit vertical-line Plancherel bound for the resolvent**: if `S.HasGrowthBound ω₁ M₁`
and `ω₁ < b`, then `∫ s : ℝ, ‖R(b + i s, A) x‖² ≤ (π * M₁² / (b - ω₁)) * ‖x‖²`. -/
theorem integral_sq_norm_resolvent_complexGenerator_vert_le (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    (x : H) :
    ∫ s : ℝ,
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 ≤
      (Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ ^ 2 := by
  obtain ⟨hf_int, hf₂, hsq_eq, hf_le⟩ := bochnerFourier_dampedHalfLine_sq_props S hS hb hb_gt x
  rw [show (fun s : ℝ ↦ ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) = fun s : ℝ ↦ (2 * Real.pi) * ‖bochnerFourier _ s‖ ^ 2
    from funext hsq_eq, integral_const_mul, hf_int.integral_norm_sq_bochnerFourier_eq hf₂]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc (2 * Real.pi) * _
      ≤ (2 * Real.pi) * ((M₁ ^ 2 / (2 * (b - ω₁))) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hf_le hpi
    _ = (Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ ^ 2 := by
        have hbw : b - ω₁ ≠ 0 := by linarith
        field_simp [hbw]

end ResolventSquareAndL2

/-! ### 2. Core Prüss theorem on a half-plane `{z : ℂ | -δ < z.re}` -/

section CorePruss

private lemma isComplexLinear_expShift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) (r : ℝ) :
    (S.expShift r).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  rw [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply, hS.map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]

private lemma complexGenerator_expShift_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (r : ℝ) :
    (S.expShift r).complexGenerator (isComplexLinear_expShift hS r) =
      LinearPMap.subScalar (S.complexGenerator hS) (r : ℂ) := by
  refine (S.expShift r).complexGenerator_eq_of_generator_eq_restrictScalars
    (isComplexLinear_expShift hS r) ?_
  rw [S.generator_expShift r, ← S.complexGenerator_restrictScalars hS]
  refine LinearPMap.ext (by ext v; simp) fun x hx hy ↦ ?_
  rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply,
    LinearPMap.restrictScalars_apply, LinearPMap.subScalar_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dense_complexGenerator_domain (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) : Dense ((S.complexGenerator hS).domain : Set H) := by
  rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS

private lemma integrable_sq_norm_resolvent_adjoint_vert (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    (y : H) :
    Integrable (fun s : ℝ ↦
        ‖((S.complexGenerator hS).adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I)) y‖ ^ 2) ∧
      ∫ s : ℝ,
          ‖((S.complexGenerator hS).adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I)) y‖ ^ 2 ≤
        (Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖y‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hgen := (hilbertAdjoint_complexGenerator S hS).symm
  have hSadj : S.hilbertAdjoint.IsComplexLinear := IsComplexLinear.hilbertAdjoint hS
  have hb_adj : S.hilbertAdjoint.HasGrowthBound ω₁ M₁ := hb.hilbertAdjoint
  have hint := integrable_sq_norm_resolvent_complexGenerator_vert S.hilbertAdjoint hSadj hb_adj
    hb_gt y
  have hle := integral_sq_norm_resolvent_complexGenerator_vert_le S.hilbertAdjoint hSadj hb_adj
    hb_gt y
  have heq : (fun s : ℝ ↦
        ‖((S.complexGenerator hS).adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I)) y‖ ^ 2) =
      fun s : ℝ ↦
        ‖LinearPMap.resolvent (S.hilbertAdjoint.complexGenerator hSadj)
          ((b : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) y‖ ^ 2 := by
    ext s; rw [show (b : ℂ) - (s : ℂ) * Complex.I = (b : ℂ) + ((-s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, hgen]
  rw [heq]
  refine ⟨hint.comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun s : ℝ ↦
    ‖LinearPMap.resolvent (S.hilbertAdjoint.complexGenerator hSadj)
      ((b : ℂ) + (s : ℂ) * Complex.I) y‖ ^ 2)]
  exact hle

private lemma integrable_pairing_vert_majorant (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    (x y : H) :
    let m : ℝ → ℝ := fun s ↦
      ‖((S.complexGenerator hS).adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I)) y‖ *
        ‖((S.complexGenerator hS).resolvent ((b : ℂ) + (s : ℂ) * Complex.I)) x‖
    Integrable m ∧ ∫ s : ℝ, m s ≤ (Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ * ‖y‖ := by
  intro m
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  set A := S.complexGenerator hS
  have hx_int := integrable_sq_norm_resolvent_complexGenerator_vert S hS hb hb_gt x
  have hx_le := integral_sq_norm_resolvent_complexGenerator_vert_le S hS hb hb_gt x
  obtain ⟨hy_int, hy_le⟩ := integrable_sq_norm_resolvent_adjoint_vert S hS hb hb_gt y
  have hcont_x : Continuous (fun s : ℝ ↦ A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x) :=
    (ContinuousLinearMap.apply ℂ H x).continuous.comp <| continuousOn_univ.mp <|
      (LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp (by fun_prop) fun s _ ↦
        S.mem_continuousResolventSet_complexGenerator hS hb (by simp [hb_gt])
  have hcont_y : Continuous (fun s : ℝ ↦ A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y) :=
    (ContinuousLinearMap.apply ℂ H y).continuous.comp <| continuousOn_univ.mp <|
      (LinearPMap.analyticOnNhd_resolvent A.adjoint).continuousOn.comp (by fun_prop) fun s _ ↦ by
        simpa [sub_eq_add_neg] using PaperLib.LinearPMap.conj_mem_resolventSet_adjoint
          (dense_complexGenerator_domain S hS)
          (S.mem_continuousResolventSet_complexGenerator hS hb
            (lambda := (b : ℂ) + (s : ℂ) * Complex.I) (by simp [hb_gt]))
  have hm_meas : AEStronglyMeasurable m volume :=
    (hcont_y.norm.mul hcont_x.norm).aestronglyMeasurable
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨by simp [m], by simp [m]⟩
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨by simp [m], by simp [m]⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let dom : ℝ → ℝ := fun s ↦ (‖x‖ * ‖y‖ / 2) *
    (‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖ ^ 2 / ‖y‖ ^ 2 +
      ‖A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 / ‖x‖ ^ 2)
  have hdom_int : Integrable dom := ((hy_int.div_const _).add (hx_int.div_const _)).const_mul _
  have hpt : ∀ s : ℝ, m s ≤ dom s := fun s ↦ by
    set u := ‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖ / ‖y‖
    set v := ‖A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x‖ / ‖x‖
    have ham := two_mul_le_add_sq u v
    have hmul : ‖x‖ * ‖y‖ * (u * v) = m s := by
      dsimp only [u, v, m, A]; field_simp [hx_pos.ne', hy_pos.ne']
    have hdom_eq : dom s = (‖x‖ * ‖y‖ / 2) * (u ^ 2 + v ^ 2) := by
      dsimp only [dom, u, v]; rw [div_pow, div_pow]
    rw [hdom_eq, ← hmul]; nlinarith [mul_nonneg hx_pos.le hy_pos.le]
  have hm_int : Integrable m := hdom_int.mono' hm_meas (.of_forall fun s ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hpt s)
  refine ⟨hm_int, (integral_mono hm_int hdom_int hpt).trans ?_⟩
  dsimp only [dom]
  rw [integral_const_mul, integral_add (hy_int.div_const _) (hx_int.div_const _),
    integral_div, integral_div]
  calc (‖x‖ * ‖y‖ / 2) *
        ((∫ s : ℝ, ‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖ ^ 2) / ‖y‖ ^ 2 +
          (∫ s : ℝ, ‖A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) / ‖x‖ ^ 2)
      ≤ (‖x‖ * ‖y‖ / 2) *
          (((Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖y‖ ^ 2) / ‖y‖ ^ 2 +
            ((Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ ^ 2) / ‖x‖ ^ 2) := by gcongr
    _ = (Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ * ‖y‖ := by
        field_simp [hx_pos.ne', hy_pos.ne']; ring

omit [CompleteSpace H] in
private lemma norm_resolvent_strip_le {B : H →ₗ.[ℂ] H} {δ K b u s : ℝ}
    (hδ : 0 < δ) (hu : u ∈ Set.Icc (0 : ℝ) b)
    (hmem : {z : ℂ | -δ < z.re} ⊆ B.continuousResolventSet)
    (hbound : ∀ z : ℂ, -δ < z.re → ‖B.resolvent z‖ ≤ K) (w : H) :
    ‖B.resolvent ((u : ℂ) + (s : ℂ) * Complex.I) w‖ ≤
      (1 + b * K) * ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ := by
  have hu_re : -δ < ((u : ℂ) + (s : ℂ) * Complex.I).re := by simp; linarith [hu.1]
  have hb_re : -δ < ((b : ℂ) + (s : ℂ) * Complex.I).re := by simp; linarith [hu.1, hu.2]
  have hb_nn : 0 ≤ b := le_trans hu.1 hu.2
  have hid := LinearPMap.resolvent_sub_resolvent_apply (hmem hu_re) (hmem hb_re) w
  rw [show ((b : ℂ) + (s : ℂ) * Complex.I) - ((u : ℂ) + (s : ℂ) * Complex.I) =
    ((b - u : ℝ) : ℂ) by push_cast; ring] at hid
  have hsub := eq_add_of_sub_eq' hid
  have hbu : |b - u| ≤ b := by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
  have hsmul : ‖((b - u : ℝ) : ℂ) • B.resolvent ((u : ℂ) + (s : ℂ) * Complex.I)
      (B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w)‖ ≤
      b * K * ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |b - u| * ‖B.resolvent ((u : ℂ) + (s : ℂ) * Complex.I)
          (B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w)‖
        ≤ |b - u| * (‖B.resolvent ((u : ℂ) + (s : ℂ) * Complex.I)‖ *
            ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖) :=
          mul_le_mul_of_nonneg_left ((B.resolvent _).le_opNorm _) (abs_nonneg _)
      _ ≤ b * (K * ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖) := by
          gcongr; exact hbound _ hu_re
      _ = b * K * ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ := by ring
  calc ‖B.resolvent ((u : ℂ) + (s : ℂ) * Complex.I) w‖
      ≤ ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ +
          ‖((b - u : ℝ) : ℂ) • B.resolvent ((u : ℂ) + (s : ℂ) * Complex.I)
            (B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w)‖ := by
          rw [hsub]; exact norm_add_le _ _
    _ ≤ ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ +
          b * K * ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ := add_le_add le_rfl hsmul
    _ = (1 + b * K) * ‖B.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) w‖ := by ring

private lemma norm_pairing_resolvent_sq_vert_le (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {δ K b u s : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hu : u ∈ Set.Icc (0 : ℝ) b)
    (hmem : {z : ℂ | -δ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K)
    (x y : H) :
    ‖⟪y, (LinearPMap.resolvent (S.complexGenerator hS)
        ((u : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖ ≤
      (1 + b * K) ^ 2 *
        (‖((S.complexGenerator hS).adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I)) y‖ *
          ‖((S.complexGenerator hS).resolvent ((b : ℂ) + (s : ℂ) * Complex.I)) x‖) := by
  set A := S.complexGenerator hS
  have hadj_mem : {z : ℂ | -δ < z.re} ⊆ A.adjoint.continuousResolventSet := fun z hz ↦ by
    simpa only [starRingEnd_self_apply] using PaperLib.LinearPMap.conj_mem_resolventSet_adjoint
      (dense_complexGenerator_domain S hS) (hmem (by simpa using hz : -δ < (starRingEnd ℂ z).re))
  have hadj_bound : ∀ z : ℂ, -δ < z.re → ‖A.adjoint.resolvent z‖ ≤ K := fun z hz ↦ by
    simpa only [starRingEnd_self_apply] using
      (PaperLib.LinearPMap.norm_resolvent_adjoint_conj (dense_complexGenerator_domain S hS)
        (hmem (by simpa using hz : -δ < (starRingEnd ℂ z).re))).trans_le
        (hbound _ (by simpa using hz))
  have hRx := norm_resolvent_strip_le hδ hu hmem hbound x (s := s)
  have hRy := norm_resolvent_strip_le hδ hu hadj_mem hadj_bound y (s := -s)
  have hrew : ∀ r : ℝ, (r : ℂ) + ((-s : ℝ) : ℂ) * Complex.I = (r : ℂ) - (s : ℂ) * Complex.I :=
    fun r ↦ by push_cast; ring
  rw [hrew u, hrew b] at hRy
  have hu_mem : (u : ℂ) + (s : ℂ) * Complex.I ∈ A.continuousResolventSet :=
    hmem (by simp; linarith [hu.1])
  have hadj_eq := PaperLib.LinearPMap.adjoint_resolvent_eq_resolvent_adjoint
    (dense_complexGenerator_domain S hS) hu_mem
  rw [show starRingEnd ℂ ((u : ℂ) + (s : ℂ) * Complex.I) = (u : ℂ) - (s : ℂ) * Complex.I by
    simp [Complex.conj_ofReal]; ring] at hadj_eq
  rw [sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ← hadj_eq]
  have hfac_nn : 0 ≤ (1 + b * K) * ‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖ :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (le_trans hu.1 hu.2) hK)) (norm_nonneg _)
  calc ‖⟪A.adjoint.resolvent ((u : ℂ) - (s : ℂ) * Complex.I) y,
          A.resolvent ((u : ℂ) + (s : ℂ) * Complex.I) x⟫_ℂ‖
      ≤ ‖A.adjoint.resolvent ((u : ℂ) - (s : ℂ) * Complex.I) y‖ *
          ‖A.resolvent ((u : ℂ) + (s : ℂ) * Complex.I) x‖ := norm_inner_le_norm _ _
    _ ≤ ((1 + b * K) * ‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖) *
          ((1 + b * K) * ‖A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x‖) :=
        mul_le_mul hRy hRx (norm_nonneg _) hfac_nn
    _ = _ := by ring

private lemma fourier_inversion_resolvent_sq_vert (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    {t : ℝ} (ht : 0 < t) (x y : H) :
    (t : ℂ) * ⟪y, S.realOperator t x⟫_ℂ =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ s : ℝ, Complex.exp (((b : ℂ) + (s : ℂ) * Complex.I) * (t : ℂ)) *
          ⟪y, (LinearPMap.resolvent (S.complexGenerator hS)
            ((b : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ := by
  set A := S.complexGenerator hS
  let φ : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ))
    (fun τ ↦ (τ : ℂ) * Complex.exp (-((b : ℂ) * (τ : ℂ))) * ⟪y, S.realOperator τ x⟫_ℂ)
  have htau_int : ∀ (z : ℂ), z.re = b →
      IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) • Complex.exp (-(z * (τ : ℂ))) • S.realOperator τ x)
        (Set.Ioi (0 : ℝ)) := fun z hz ↦ by
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦
        (τ : ℂ) • Complex.exp (-(z * (τ : ℂ))) • S.realOperator τ x)
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_ofReal.smul ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-(z * (τ : ℂ)))).smul
          (S.continuous_realOperator_apply x))).continuousOn.aestronglyMeasurable measurableSet_Ioi
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (b := b - ω₁) 1 (by linarith)).const_mul
      (M₁ * ‖x‖)).mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ ↦ ?_)
    have hre : (-(z * (τ : ℂ))).re = -(b * τ) := by simp [hz]
    have hop_le := ((S.realOperator τ).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hb.bound τ hτ.le) (norm_nonneg _))
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le, Complex.norm_exp, hre]
    calc τ * (Real.exp (-(b * τ)) * ‖S.realOperator τ x‖)
        ≤ τ * (Real.exp (-(b * τ)) * (M₁ * Real.exp (ω₁ * τ) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hop_le (Real.exp_nonneg _)) hτ.le
      _ = M₁ * ‖x‖ * (τ ^ 1 * Real.exp (-((b - ω₁) * τ))) := by
          rw [pow_one, show -((b - ω₁) * τ) = -(b * τ) + ω₁ * τ by ring, Real.exp_add]; ring
  have hφ_cont : ContinuousAt φ t := by
    have hcont : Continuous (fun τ : ℝ ↦
        (τ : ℂ) * Complex.exp (-((b : ℂ) * (τ : ℂ))) * ⟪y, S.realOperator τ x⟫_ℂ) :=
      (Complex.continuous_ofReal.mul (by fun_prop)).mul
        ((innerSL ℂ y).continuous.comp (S.continuous_realOperator_apply x))
    refine hcont.continuousAt.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ; simp [φ, hτ]
  have hφ_int : Integrable φ := by
    have hmeas : AEStronglyMeasurable φ volume :=
      ((Complex.continuous_ofReal.mul (by fun_prop)).mul ((innerSL ℂ y).continuous.comp
        (S.continuous_realOperator_apply x))).aestronglyMeasurable.indicator measurableSet_Ioi
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((htau_int (b : ℂ) (by simp)).norm.const_mul ‖y‖)).mono' hmeas (.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
    · simp only [φ, Set.indicator_of_mem hτ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hτ.le, Complex.norm_exp, norm_smul,
        show (-((b : ℂ) * (τ : ℂ))).re = -(b * τ) by simp]
      calc τ * Real.exp (-(b * τ)) * ‖⟪y, S.realOperator τ x⟫_ℂ‖
          ≤ τ * Real.exp (-(b * τ)) * (‖y‖ * ‖S.realOperator τ x‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
              (mul_nonneg hτ.le (Real.exp_nonneg _))
        _ = ‖y‖ * (τ * (Real.exp (-(b * τ)) * ‖S.realOperator τ x‖)) := by ring
    · simp [φ, hτ]
  have hFφ_eq : ∀ v : ℝ, 𝓕 φ v =
      ⟪y, (A.resolvent ((b : ℂ) + (2 * Real.pi * v : ℝ) * Complex.I) ^ 2) x⟫_ℂ := fun v ↦ by
    rw [Real.fourier_eq', resolvent_complexGenerator_sq_apply S hS hb (by simp [hb_gt]) x]
    change _ = (innerSL ℂ y) _
    rw [← (innerSL ℂ y).integral_comp_comm
        (htau_int ((b : ℂ) + (2 * Real.pi * v : ℝ) * Complex.I) (by simp)),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
    · simp only [φ, Set.indicator_of_mem hτ]
      change _ = ⟪y, (τ : ℂ) • Complex.exp _ • S.realOperator τ x⟫_ℂ
      simp only [inner_smul_right, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hexp : Complex.exp (((-2 * Real.pi * (v * τ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((b : ℂ) * (τ : ℂ))) =
          Complex.exp (-(((b : ℂ) + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) * (τ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (τ : ℂ) * ⟪y, S.realOperator τ x⟫_ℂ * hexp
    · simp [φ, hτ]
  have hFφ_int : Integrable (𝓕 φ) := by
    have hm_scaled := (integrable_pairing_vert_majorant S hS hb hb_gt x y).1.comp_mul_left'
      (show 2 * Real.pi ≠ 0 by positivity)
    have hcont := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hφ_int
    refine hm_scaled.mono' hcont.aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [hFφ_eq v]
    have hadj_res := PaperLib.LinearPMap.adjoint_resolvent_eq_resolvent_adjoint
      (dense_complexGenerator_domain S hS) (S.mem_continuousResolventSet_complexGenerator hS hb
        (lambda := (b : ℂ) + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) (by simp [hb_gt]))
    rw [show starRingEnd ℂ ((b : ℂ) + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) =
        (b : ℂ) - ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp]
      at hadj_res
    rw [sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ← hadj_res]
    exact norm_inner_le_norm _ _
  have hinv := hφ_int.fourierInv_fourier_eq hFφ_int hφ_cont
  rw [show φ t = (t : ℂ) * Complex.exp (-((b : ℂ) * (t : ℂ))) * ⟪y, S.realOperator t x⟫_ℂ by
      simp [φ, ht], Real.fourierInv_eq'] at hinv
  have hscaled : ∫ v : ℝ, Complex.exp (((2 * Real.pi * ⟪v, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 φ v =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ s : ℝ, Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I) *
          ⟪y, (A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ := by
    have hrew : (fun v : ℝ ↦
        Complex.exp (((2 * Real.pi * ⟪v, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 φ v) =
        fun v : ℝ ↦ (fun s : ℝ ↦ Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I) *
          ⟪y, (A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ) (2 * Real.pi * v) := by
      ext v; rw [hFφ_eq v, smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
    rw [hrew, Measure.integral_comp_mul_left (fun s : ℝ ↦
        Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I) *
          ⟪y, (A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ) (2 * Real.pi),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hscaled] at hinv
  have hmul := congrArg (Complex.exp ((b : ℂ) * (t : ℂ)) * ·) hinv.symm
  have hL : Complex.exp ((b : ℂ) * (t : ℂ)) *
      ((t : ℂ) * Complex.exp (-((b : ℂ) * (t : ℂ))) * ⟪y, S.realOperator t x⟫_ℂ) =
      (t : ℂ) * ⟪y, S.realOperator t x⟫_ℂ := by
    rw [← mul_assoc, mul_left_comm (Complex.exp ((b : ℂ) * (t : ℂ))), ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hL, mul_left_comm, ← integral_const_mul] at hmul
  refine hmul.trans ?_
  congr 1; refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma exists_gt_norm_add_neg_lt {f : ℝ → ℝ} (hf : Integrable f) (N : ℝ)
    (ε : ℝ) (hε : 0 < ε) : ∃ R > N, |f R| + |f (-R)| < ε := by
  by_contra! h
  have hsum : Integrable (fun R : ℝ ↦ |f R| + |f (-R)|) := hf.norm.add hf.norm.comp_neg
  have hlt : volume (Set.Ioi N) < ⊤ :=
    (measure_mono (fun R hR ↦ h R hR)).trans_lt (hsum.measure_ge_lt_top hε)
  simp at hlt

private lemma contour_shift_resolvent_sq_vert (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {δ K ω₁ M₁ b : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hmem : {z : ℂ | -δ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K)
    (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b) (hb_pos : 0 < b) {t : ℝ} (ht : 0 < t)
    (x y : H) :
    ∫ s : ℝ, Complex.exp (((b : ℂ) + (s : ℂ) * Complex.I) * (t : ℂ)) *
        ⟪y, (LinearPMap.resolvent (S.complexGenerator hS)
          ((b : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ =
      ∫ s : ℝ, Complex.exp (((s : ℂ) * Complex.I) * (t : ℂ)) *
        ⟪y, (LinearPMap.resolvent (S.complexGenerator hS)
          ((s : ℂ) * Complex.I) ^ 2) x⟫_ℂ := by
  set A := S.complexGenerator hS
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z * (t : ℂ)) * ⟪y, (A.resolvent z ^ 2) x⟫_ℂ
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | -δ < z.re} := by
    have hres_diff : DifferentiableOn ℂ A.resolvent A.continuousResolventSet :=
      (LinearPMap.analyticOnNhd_resolvent A).differentiableOn
    have happ1 : DifferentiableOn ℂ (fun z ↦ A.resolvent z x) A.continuousResolventSet :=
      fun z hz ↦ (hres_diff z hz).clm_apply (differentiableWithinAt_const x)
    have happ2 :
        DifferentiableOn ℂ (fun z ↦ A.resolvent z (A.resolvent z x)) A.continuousResolventSet :=
      fun z hz ↦ (hres_diff z hz).clm_apply (happ1 z hz)
    have hinner :
        DifferentiableOn ℂ (fun z ↦ ⟪y, (A.resolvent z ^ 2) x⟫_ℂ) A.continuousResolventSet :=
      ((innerSL ℂ y).differentiable.comp_differentiableOn happ2).congr fun z _ ↦ by simp [sq]
    exact ((Complex.differentiable_exp.comp
      (differentiable_id.mul_const _)).differentiableOn.mul (hinner.mono hmem))
  have hm_int := (integrable_pairing_vert_majorant S hS hb hb_gt x y).1
  set m : ℝ → ℝ := fun s ↦
    ‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖ *
      ‖A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x‖
  have hg_bound : ∀ u ∈ Set.Icc (0 : ℝ) b, ∀ s : ℝ,
      ‖g ((u : ℂ) + (s : ℂ) * Complex.I)‖ ≤
        Real.exp (b * t) * (1 + b * K) ^ 2 * m s := fun u hu s ↦ by
    have hexp_n : ‖Complex.exp (((u : ℂ) + (s : ℂ) * Complex.I) * (t : ℂ))‖ ≤
        Real.exp (b * t) := by
      rw [Complex.norm_exp, show (((u : ℂ) + (s : ℂ) * Complex.I) * (t : ℂ)).re = u * t by simp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 ht.le)
    have hpair := norm_pairing_resolvent_sq_vert_le S hS hδ hK hu hmem hbound x y (s := s)
    dsimp only [g]; rw [norm_mul]
    calc _ ≤ Real.exp (b * t) * ((1 + b * K) ^ 2 * m s) :=
          mul_le_mul hexp_n hpair (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring
  have hg_cont : ContinuousOn g {z : ℂ | -δ < z.re} := hg_diff.continuousOn
  have hgb_int : Integrable (fun s : ℝ ↦ g ((b : ℂ) + (s : ℂ) * Complex.I)) :=
    (hm_int.const_mul (Real.exp (b * t) * (1 + b * K) ^ 2)).mono'
      (continuousOn_univ.mp (hg_cont.comp (by fun_prop) fun s _ ↦ by
        simp; linarith)).aestronglyMeasurable
      (.of_forall fun s ↦ hg_bound b ⟨hb_pos.le, le_rfl⟩ s)
  have hg0_int : Integrable (fun s : ℝ ↦ g ((s : ℂ) * Complex.I)) :=
    (hm_int.const_mul (Real.exp (b * t) * (1 + b * K) ^ 2)).mono'
      (continuousOn_univ.mp (hg_cont.comp (by fun_prop) fun s _ ↦ by
        simpa using hδ)).aestronglyMeasurable
      (.of_forall fun s ↦ by simpa using hg_bound 0 ⟨le_rfl, hb_pos.le⟩ s)
  choose R hR_gt hRm_lt using fun n : ℕ ↦
    exists_gt_norm_add_neg_lt hm_int (n + 1 : ℝ) (n + 1 : ℝ)⁻¹ (by positivity)
  have hR_tend : Tendsto R atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, _⟩ := exists_nat_gt M
    refine ⟨N, fun n hn ↦ by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith [hR_gt n]⟩
  have hVb := intervalIntegral_tendsto_integral hgb_int
    (tendsto_neg_atTop_atBot.comp hR_tend) hR_tend
  have hV0 := intervalIntegral_tendsto_integral hg0_int
    (tendsto_neg_atTop_atBot.comp hR_tend) hR_tend
  have hrect : ∀ n : ℕ,
      (∫ s in (-R n)..(R n), g ((b : ℂ) + (s : ℂ) * Complex.I)) -
        (∫ s in (-R n)..(R n), g ((s : ℂ) * Complex.I)) =
      Complex.I⁻¹ *
        ((∫ u in (0 : ℝ)..b, g ((u : ℂ) + (R n : ℂ) * Complex.I)) -
          (∫ u in (0 : ℝ)..b, g ((u : ℂ) + (-R n : ℝ) * Complex.I))) := fun n ↦ by
    let z₁ : ℂ := ((0 : ℝ) : ℂ) + ((-R n : ℝ) : ℂ) * Complex.I
    let w₁ : ℂ := (b : ℂ) + (R n : ℂ) * Complex.I
    have hz₁_re : z₁.re = 0 := by simp [z₁]
    have hz₁_im : z₁.im = -R n := by simp [z₁]
    have hw₁_re : w₁.re = b := by simp [w₁]
    have hw₁_im : w₁.im = R n := by simp [w₁]
    have hsub_rect : [[z₁.re, w₁.re]] ×ℂ [[z₁.im, w₁.im]] ⊆ {z : ℂ | -δ < z.re} := fun z hz ↦ by
      rw [Complex.mem_reProdIm, hz₁_re, hw₁_re, uIcc_of_le hb_pos.le] at hz
      exact lt_of_lt_of_le (neg_lt_zero.mpr hδ) hz.1.1
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₁ w₁
      (hg_diff.mono hsub_rect)
    rw [hz₁_re, hz₁_im, hw₁_re, hw₁_im] at hcg
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, neg_mul, smul_eq_mul] at hcg
    have h1 : Complex.I *
        ((∫ s in (-R n)..(R n), g ((b : ℂ) + (s : ℂ) * Complex.I)) -
          (∫ s in (-R n)..(R n), g ((s : ℂ) * Complex.I))) =
        (∫ u in (0 : ℝ)..b, g ((u : ℂ) + (R n : ℂ) * Complex.I)) -
          (∫ u in (0 : ℝ)..b, g ((u : ℂ) + -((R n : ℂ) * Complex.I))) := by
      linear_combination hcg
    have h2 := congrArg (Complex.I⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul] at h2
    simpa only [Complex.ofReal_neg, neg_mul] using h2
  have hhoriz_zero : Tendsto (fun n : ℕ ↦
      (∫ s in (-R n)..(R n), g ((b : ℂ) + (s : ℂ) * Complex.I)) -
        (∫ s in (-R n)..(R n), g ((s : ℂ) * Complex.I))) atTop (𝓝 0) := by
    have hC_tend : Tendsto (fun n : ℕ ↦
        (b * (Real.exp (b * t) * (1 + b * K) ^ 2)) * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul
        (b * (Real.exp (b * t) * (1 + b * K) ^ 2))
    refine squeeze_zero_norm (fun n ↦ ?_) hC_tend
    rw [hrect n, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
    have h_each : ∀ s : ℝ, ‖∫ u in (0 : ℝ)..b, g ((u : ℂ) + (s : ℂ) * Complex.I)‖ ≤
        (Real.exp (b * t) * (1 + b * K) ^ 2 * m s) * b := fun s ↦ by
      simpa only [sub_zero, abs_of_pos hb_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
          (C := Real.exp (b * t) * (1 + b * K) ^ 2 * m s)
          (f := fun u : ℝ ↦ g ((u : ℂ) + (s : ℂ) * Complex.I)) fun u hu ↦ by
          rw [uIoc_of_le hb_pos.le] at hu; exact hg_bound u ⟨hu.1.le, hu.2⟩ s
    calc ‖(∫ u in (0 : ℝ)..b, g ((u : ℂ) + (R n : ℂ) * Complex.I)) -
            (∫ u in (0 : ℝ)..b, g ((u : ℂ) + (-R n : ℝ) * Complex.I))‖
        ≤ ‖∫ u in (0 : ℝ)..b, g ((u : ℂ) + (R n : ℂ) * Complex.I)‖ +
            ‖∫ u in (0 : ℝ)..b, g ((u : ℂ) + (-R n : ℝ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (Real.exp (b * t) * (1 + b * K) ^ 2 * |m (R n)|) * b +
            (Real.exp (b * t) * (1 + b * K) ^ 2 * |m (-R n)|) * b :=
          add_le_add ((h_each (R n)).trans (by gcongr; exact le_abs_self _))
            ((h_each (-R n)).trans (by gcongr; exact le_abs_self _))
      _ = (b * (Real.exp (b * t) * (1 + b * K) ^ 2)) * (|m (R n)| + |m (-R n)|) := by ring
      _ ≤ (b * (Real.exp (b * t) * (1 + b * K) ^ 2)) * (n + 1 : ℝ)⁻¹ := by
          gcongr; exact (hRm_lt n).le
  exact sub_eq_zero.mp (tendsto_nhds_unique (hVb.sub hV0) hhoriz_zero)

/-- **Linear-in-time decay estimate from a bounded resolvent on `{z | -δ < z.re}`**:
if `δ > 0`, `{z : ℂ | -δ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet`, and
`‖R(z, A)‖ ≤ K` on that half-plane, then there exists `C₀ > 0` such that
`t * ‖S.realOperator t x‖ ≤ C₀ * ‖x‖` for all `t > 0` and `x : H`. -/
theorem exists_mul_norm_realOperator_le_of_resolvent_bounded_halfPlane_neg
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {δ K : ℝ} (hδ : 0 < δ)
    (hmem : {z : ℂ | -δ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    ∃ C₀ > 0, ∀ t > 0, ∀ x : H, t * ‖S.realOperator t x‖ ≤ C₀ * ‖x‖ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  set K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hbound' : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K' :=
    fun z hz ↦ (hbound z hz).trans (le_max_left K 0)
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  set b : ℝ := max ω₁ 0 + 1
  have hb_gt : ω₁ < b := by linarith [le_max_left ω₁ 0]
  have hb_pos : 0 < b := by linarith [le_max_right ω₁ 0]
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hb₁.one_le
  set C₀ : ℝ := (1 + b * K') ^ 2 * M₁ ^ 2 / (2 * (b - ω₁))
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun t ht x ↦ ?_⟩
  set y : H := S.realOperator t x
  have hinv := fourier_inversion_resolvent_sq_vert S hS hb₁ hb_gt ht x y
  rw [contour_shift_resolvent_sq_vert S hS hδ hK' hmem hbound' hb₁ hb_gt hb_pos ht x y] at hinv
  set A := S.complexGenerator hS
  obtain ⟨hm_int, hm_le⟩ := integrable_pairing_vert_majorant S hS hb₁ hb_gt x y
  have hint_norm : ‖∫ s : ℝ, Complex.exp (((s : ℂ) * Complex.I) * (t : ℂ)) *
        ⟪y, (A.resolvent ((s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖ ≤
      (1 + b * K') ^ 2 * ((Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ * ‖y‖) := by
    have hpt : ∀ s : ℝ, ‖Complex.exp (((s : ℂ) * Complex.I) * (t : ℂ)) *
          ⟪y, (A.resolvent ((s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖ ≤
        (1 + b * K') ^ 2 *
          (‖A.adjoint.resolvent ((b : ℂ) - (s : ℂ) * Complex.I) y‖ *
            ‖A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I) x‖) := fun s ↦ by
      have hexp_norm : ‖Complex.exp (((s : ℂ) * Complex.I) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      simpa only [norm_mul, hexp_norm, one_mul, Complex.ofReal_zero, zero_add] using
        norm_pairing_resolvent_sq_vert_le S hS hδ hK' ⟨le_rfl, hb_pos.le⟩ hmem hbound' x y (s := s)
    calc ‖∫ s : ℝ, Complex.exp (((s : ℂ) * Complex.I) * (t : ℂ)) *
          ⟪y, (A.resolvent ((s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖
        ≤ ∫ s : ℝ, (1 + b * K') ^ 2 * _ :=
          norm_integral_le_of_norm_le (hm_int.const_mul _) (.of_forall hpt)
      _ = (1 + b * K') ^ 2 * ∫ s : ℝ, _ := integral_const_mul _ _
      _ ≤ (1 + b * K') ^ 2 * ((Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ * ‖y‖) := by gcongr
  have hnorm_lhs : ‖(t : ℂ) * ⟪y, S.realOperator t x⟫_ℂ‖ = t * ‖y‖ ^ 2 := by
    have hself : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
      show S.realOperator t x = y from rfl, hself, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hsq_le : t * ‖y‖ ^ 2 ≤ C₀ * ‖x‖ * ‖y‖ := by
    calc t * ‖y‖ ^ 2
        = (2 * Real.pi)⁻¹ * ‖∫ s : ℝ, Complex.exp (((s : ℂ) * Complex.I) * (t : ℂ)) *
            ⟪y, (A.resolvent ((s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖ := by
          rw [← hnorm_lhs, hinv, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpi_pos.le]
      _ ≤ (2 * Real.pi)⁻¹ * ((1 + b * K') ^ 2 * ((Real.pi * M₁ ^ 2 / (b - ω₁)) * ‖x‖ * ‖y‖)) :=
          mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hpi_pos.le)
      _ = C₀ * ‖x‖ * ‖y‖ := by
          dsimp only [C₀]; have hbw : b - ω₁ ≠ 0 := by linarith
          field_simp [hbw, Real.pi_ne_zero]
  by_cases hy0 : ‖y‖ = 0
  · change t * ‖y‖ ≤ C₀ * ‖x‖
    rw [hy0, mul_zero]; exact mul_nonneg hC₀_pos.le (norm_nonneg x)
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    have hmul : (t * ‖y‖) * ‖y‖ ≤ (C₀ * ‖x‖) * ‖y‖ := by
      simpa only [sq, mul_assoc] using hsq_le
    exact le_of_mul_le_mul_right hmul hy_pos

/-- **Core Prüss Theorem**: if `S` is a complex-linear `C₀`-semigroup on a complex Hilbert space `H`
such that `{z : ℂ | -δ < z.re} ⊆ ρ(A)` for some `δ > 0` and `‖R(z, A)‖` is uniformly bounded on
`{z : ℂ | -δ < z.re}`, then `S` is uniformly bounded: `∃ M : ℝ, S.HasGrowthBound 0 M`. -/
theorem hasGrowthBound_zero_of_resolvent_bounded_halfPlane_neg
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {δ : ℝ} (hδ : 0 < δ)
    (hmem : {z : ℂ | -δ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∃ K : ℝ, ∀ z : ℂ, -δ < z.re →
      ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    ∃ M : ℝ, S.HasGrowthBound 0 M := by
  obtain ⟨K, hK⟩ := hbound
  obtain ⟨C₀, hC₀_pos, hlinear⟩ :=
    exists_mul_norm_realOperator_le_of_resolvent_bounded_halfPlane_neg S hS hδ hmem hK
  obtain ⟨M₀, hM₀_ge, hM₀_bound⟩ := S.exists_norm_realOperator_le_on_unitInterval
  refine ⟨max M₀ C₀, StronglyContinuousSemigroup.hasGrowthBound_of_bound
    (hM₀_ge.trans (le_max_left M₀ C₀)) fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  by_cases ht1 : t ≤ 1
  · exact (hM₀_bound t ht ht1).trans (le_max_left M₀ C₀)
  · push Not at ht1
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans hC₀_pos.le (le_max_right M₀ C₀))
      fun x ↦ ?_
    have h1 : ‖S.realOperator t x‖ ≤ C₀ * ‖x‖ :=
      (le_mul_of_one_le_left (norm_nonneg _) ht1.le).trans (hlinear t (zero_lt_one.trans ht1) x)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right M₀ C₀) (norm_nonneg x))

end CorePruss

/-! ### 3. Main Prüss growth abscissa theorems -/

section PrussMain

private lemma ereal_le_of_forall_gt {a : EReal} {ω₀ : ℝ} (ha : a < ⊤)
    (h : ∀ r : ℝ, ω₀ < r → a ≤ (r : EReal)) : a ≤ (ω₀ : EReal) := by
  by_contra! hlt
  have hne_bot : a ≠ ⊥ := (bot_le.trans_lt hlt).ne'
  set g : ℝ := a.toReal
  have hg_coe : (g : EReal) = a := EReal.coe_toReal ha.ne hne_bot
  have hωg : ω₀ < g := by rwa [← EReal.coe_lt_coe_iff, hg_coe]
  have hle := (h ((ω₀ + g) / 2) (by linarith)).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by linarith : (ω₀ + g) / 2 < g))
  rw [hg_coe] at hle
  exact lt_irrefl _ hle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Prüss's Growth Abscissa Theorem (single half-plane)**: if `{z : ℂ | ω₀ < z.re} ⊆ ρ(A)` and
`‖R(z, A)‖` is uniformly bounded on `{z : ℂ | ω₀ < z.re}`, then `S` satisfies a growth bound
`S.HasGrowthBound r M` for every `r > ω₀`. -/
theorem hasGrowthBound_of_resolvent_bounded_halfPlane (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₀ : ℝ}
    (hmem : {z : ℂ | ω₀ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∃ K : ℝ, ∀ z : ℂ, ω₀ < z.re →
      ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    ∀ r : ℝ, ω₀ < r → ∃ M : ℝ, S.HasGrowthBound r M := by
  intro r hr
  obtain ⟨K, hK⟩ := hbound
  let T := S.expShift r
  have hT : T.IsComplexLinear := isComplexLinear_expShift hS r
  have hgenT := complexGenerator_expShift_eq S hS r
  set δ : ℝ := (r - ω₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hadd : ∀ z : ℂ, -δ < z.re → ω₀ < (z + (r : ℂ)).re := fun z hz ↦ by
    simp only [Complex.add_re, Complex.ofReal_re]; dsimp only [δ] at hz; linarith
  have hmemT : {z : ℂ | -δ < z.re} ⊆ (T.complexGenerator hT).continuousResolventSet :=
    fun z hz ↦ by
      rw [hgenT, TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff]
      exact hmem (hadd z hz)
  have hboundT : ∃ K' : ℝ, ∀ z : ℂ, -δ < z.re →
      ‖LinearPMap.resolvent (T.complexGenerator hT) z‖ ≤ K' := ⟨K, fun z hz ↦ by
    rw [hgenT, TauCeti.LinearPMap.resolvent_subScalar (hmem (hadd z hz))]
    exact hK (z + (r : ℂ)) (hadd z hz)⟩
  obtain ⟨M, hbT⟩ := hasGrowthBound_zero_of_resolvent_bounded_halfPlane_neg T hT hδ hmemT hboundT
  have hbS := hbT.expShift (lambda := -r)
  have hback : T.expShift (-r) = S := by
    dsimp only [T]
    rw [StronglyContinuousSemigroup.expShift_expShift, add_neg_cancel,
      StronglyContinuousSemigroup.expShift_zero]
  rw [hback, zero_sub, neg_neg] at hbS
  exact ⟨M, hbS⟩

/-- **Prüss's Growth Abscissa Bound (single half-plane)**: if `{z : ℂ | ω₀ < z.re} ⊆ ρ(A)` and
`‖R(z, A)‖` is uniformly bounded on `{z : ℂ | ω₀ < z.re}`, then `S.growthBound ≤ ω₀`. -/
theorem growthBound_le_of_resolvent_bounded_halfPlane (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₀ : ℝ}
    (hmem : {z : ℂ | ω₀ < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∃ K : ℝ, ∀ z : ℂ, ω₀ < z.re →
      ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    S.growthBound ≤ (ω₀ : EReal) :=
  ereal_le_of_forall_gt S.growthBound_lt_top fun r hr ↦
    let ⟨_, hb⟩ := hasGrowthBound_of_resolvent_bounded_halfPlane S hS hmem hbound r hr
    S.growthBound_le_of_hasGrowthBound hb

/-- **Prüss's Growth Abscissa Bound (family of half-planes)**: if for every `ω > ω₀`,
`{z : ℂ | ω < z.re} ⊆ ρ(A)` and `‖R(z, A)‖` is uniformly bounded on `{z : ℂ | ω < z.re}`, then
`S.growthBound ≤ ω₀`. -/
theorem growthBound_le_of_resolvent_bounded_halfPlanes (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₀ : ℝ}
    (h : ∀ ω : ℝ, ω₀ < ω →
      {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
        ∃ K : ℝ, ∀ z : ℂ, ω < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    S.growthBound ≤ (ω₀ : EReal) :=
  ereal_le_of_forall_gt S.growthBound_lt_top fun r hr ↦
    let ⟨hmem, hbound⟩ := h r hr
    growthBound_le_of_resolvent_bounded_halfPlane S hS hmem hbound

/-- **Prüss's Growth Bound Existence (family of half-planes)**: if for every `ω > ω₀`,
`{z : ℂ | ω < z.re} ⊆ ρ(A)` and `‖R(z, A)‖` is uniformly bounded on `{z : ℂ | ω < z.re}`, then
`S.HasGrowthBound r M` holds for every `r > ω₀` and some `M`. -/
theorem hasGrowthBound_of_resolvent_bounded_halfPlanes (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₀ : ℝ}
    (h : ∀ ω : ℝ, ω₀ < ω →
      {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
        ∃ K : ℝ, ∀ z : ℂ, ω < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    ∀ r : ℝ, ω₀ < r → ∃ M : ℝ, S.HasGrowthBound r M := fun _ hr ↦
  S.exists_hasGrowthBound_of_growthBound_lt
    ((growthBound_le_of_resolvent_bounded_halfPlanes S hS h).trans_lt
      (EReal.coe_lt_coe_iff.mpr hr))

/-- **Prüss's Resolvent Abscissa Identity**: for any complex-linear `C₀`-semigroup `S` on a
complex Hilbert space `H`, `S.growthBound` equals the infimum of all `ω : ℝ` for which
`{z : ℂ | ω < z.re} ⊆ ρ(A)` and `‖R(z, A)‖` is uniformly bounded on `{z : ℂ | ω < z.re}`. -/
theorem growthBound_eq_sInf_resolvent_bounded (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) :
    S.growthBound =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
        {ω : ℝ | {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
          ∃ K : ℝ, ∀ z : ℂ, ω < z.re →
            ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K}) := by
  let S_res : EReal := sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
    {ω : ℝ | {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
      ∃ K : ℝ, ∀ z : ℂ, ω < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K})
  change S.growthBound = S_res
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨ω, ⟨hmem, hbound⟩, rfl⟩
    exact growthBound_le_of_resolvent_bounded_halfPlane S hS hmem hbound
  · rw [S.growthBound_def]
    refine le_sInf ?_
    rintro _ ⟨ω₀, ⟨M, hb⟩, rfl⟩
    have hlt_forall : ∀ ω : ℝ, ω₀ < ω → S_res ≤ (ω : EReal) := fun ω hω ↦
      sInf_le ⟨ω,
        ⟨S.setOf_lt_re_subset_continuousResolventSet_complexGenerator hS (hb.mono_omega hω.le),
        M / (ω - ω₀), fun z hz ↦
          (S.norm_resolvent_complexGenerator_le hS hb (hω.trans hz)).trans
            (div_le_div_of_nonneg_left (zero_le_one.trans hb.one_le) (sub_pos.mpr hω)
              (by linarith))⟩, rfl⟩
    exact ereal_le_of_forall_gt
      ((hlt_forall (ω₀ + 1) (lt_add_one ω₀)).trans_lt (EReal.coe_lt_top _)) hlt_forall

end PrussMain

end StronglyContinuousSemigroup

/-! ### 4. Sharp nontrivial examples on `ℂ` -/

section Examples

private lemma id_isComplexLinear_complex :
    (StronglyContinuousSemigroup.id ℂ).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x; simp

private lemma id_complexGenerator_complex :
    (StronglyContinuousSemigroup.id ℂ).complexGenerator id_isComplexLinear_complex = 0 := by
  refine (StronglyContinuousSemigroup.id ℂ).complexGenerator_eq_of_generator_eq_restrictScalars
    id_isComplexLinear_complex ?_
  rw [StronglyContinuousSemigroup.id_generator_eq_zero]
  refine LinearPMap.ext (by ext x; simp) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.restrictScalars_apply]; rfl

/- **Nontrivial expanding example on `ℂ`**: `(StronglyContinuousSemigroup.id ℂ).expShift (-1)`
satisfies `growthBound = 1` and its generator has resolvent bounded by `(ω - 1)⁻¹` on every
half-plane `{z : ℂ | ω < z.re}` (`1 < ω`), matching the Prüss abscissa bound sharply. -/
example :
    let S := (StronglyContinuousSemigroup.id ℂ).expShift (-1)
    let hS : S.IsComplexLinear := (StronglyContinuousSemigroup.isComplexLinear_iff S).mpr
      fun t z x ↦ by
        dsimp only [S]
        rw [StronglyContinuousSemigroup.expShift_apply_apply,
          StronglyContinuousSemigroup.expShift_apply_apply,
          StronglyContinuousSemigroup.id_apply_apply,
          StronglyContinuousSemigroup.id_apply_apply, smul_eq_mul, smul_eq_mul,
          Complex.real_smul, Complex.real_smul]
        ring
    S.growthBound = 1 ∧
      (∀ ω : ℝ, 1 < ω →
        {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
          ∀ z : ℂ, ω < z.re →
            ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ (ω - 1)⁻¹) ∧
      (1 : ℂ) ∈ (S.complexGenerator hS).spectrum := by
  intro S hS
  have hS_eq : hS =
      StronglyContinuousSemigroup.isComplexLinear_expShift id_isComplexLinear_complex (-1) :=
    Subsingleton.elim _ _
  have hgb : S.growthBound = 1 := by
    rw [StronglyContinuousSemigroup.growthBound_expShift,
      StronglyContinuousSemigroup.growthBound_id]
    simp
  have hb1 : S.HasGrowthBound 1 1 := by
    simpa using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := -1)
  refine ⟨hgb, fun ω hω ↦ ⟨S.setOf_lt_re_subset_continuousResolventSet_complexGenerator hS
    (hb1.mono_omega hω.le), fun z hz ↦ ?_⟩, ?_⟩
  · rw [← one_div]
    exact (S.norm_resolvent_complexGenerator_le hS hb1 (hω.trans hz)).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hω) (by linarith))
  · rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_continuousResolventSet_iff]
    rintro ⟨R, hR⟩
    have hgen_eq : S.complexGenerator hS = LinearPMap.subScalar (0 : ℂ →ₗ.[ℂ] ℂ) (-1 : ℂ) := by
      rw [hS_eq, StronglyContinuousSemigroup.complexGenerator_expShift_eq
        (StronglyContinuousSemigroup.id ℂ) id_isComplexLinear_complex (-1),
        id_complexGenerator_complex, Complex.ofReal_neg, Complex.ofReal_one]
    have hdom1 : (1 : ℂ) ∈ (S.complexGenerator hS).domain := by
      rw [hgen_eq, LinearPMap.subScalar_domain]; simp
    have hdom0 : (1 : ℂ) ∈ (LinearPMap.subScalar (0 : ℂ →ₗ.[ℂ] ℂ) (-1 : ℂ)).domain := by simp
    have h1 := hR.apply_smul_sub ⟨(1 : ℂ), hdom1⟩
    have hval1 : S.complexGenerator hS ⟨(1 : ℂ), hdom1⟩ = (1 : ℂ) := by
      rw [LinearPMap.congr_fun hgen_eq hdom1 hdom0, LinearPMap.subScalar_apply]; simp
    rw [hval1, smul_eq_mul, mul_one, sub_self, ContinuousLinearMap.map_zero] at h1
    exact zero_ne_one h1

/- **Nontrivial decaying example on `ℂ`**: `ofBounded ((-1 : ℂ) • id)` equals
`(StronglyContinuousSemigroup.id ℂ).expShift 1`, has `growthBound = -1`, and its resolvent is
bounded by `(ω + 1)⁻¹` on every half-plane `{z : ℂ | ω < z.re}` (`-1 < ω`). -/
example :
    let B : ℂ →L[ℂ] ℂ := (-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let S := StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)
    let hS : S.IsComplexLinear :=
      StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
        (A := (B : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) (by
          rw [StronglyContinuousSemigroup.ofBounded_generator]
          exact LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by
            rw [LinearPMap.restrictScalars_apply]; rfl)
    S.growthBound = (-1 : EReal) ∧
      ∀ ω : ℝ, -1 < ω →
        {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
          ∀ z : ℂ, ω < z.re →
            ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ (ω + 1)⁻¹ := by
  intro B S hS
  have heq : S = (StronglyContinuousSemigroup.id ℂ).expShift 1 := by
    refine StronglyContinuousSemigroup.eq_of_generator_eq ?_
    rw [StronglyContinuousSemigroup.ofBounded_generator,
      StronglyContinuousSemigroup.generator_expShift,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    refine LinearPMap.ext (by ext x; simp [LinearPMap.subScalar_domain]) fun x _ hx₂ ↦ ?_
    rw [LinearPMap.subScalar_apply]; simp [B]
  have hgb : S.growthBound = (-1 : EReal) := by
    rw [heq, StronglyContinuousSemigroup.growthBound_expShift,
      StronglyContinuousSemigroup.growthBound_id]
    simp
  have hb_neg1 : S.HasGrowthBound (-1) 1 := by
    rw [heq]
    simpa using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)
  refine ⟨hgb, fun ω hω ↦ ⟨S.setOf_lt_re_subset_continuousResolventSet_complexGenerator hS
    (hb_neg1.mono_omega hω.le), fun z hz ↦ ?_⟩⟩
  have hle := S.norm_resolvent_complexGenerator_le hS hb_neg1 (hω.trans hz)
  rw [sub_neg_eq_add] at hle; rw [← one_div]
  exact hle.trans (one_div_le_one_div_of_le (by linarith) (by linarith))

end Examples

end PaperLib.Semigroups

end
