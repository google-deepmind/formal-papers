module

public import PaperLib.Analysis.Fourier.PeriodicHelmholtz.UnitCircleKernel
public import PaperLib.Analysis.TorusSobolev.FriedrichsCommutator
public import PaperLib.Analysis.TorusSobolev.PeriodicMollifier
public import PaperLib.Analysis.TorusSobolev.RealCircleOperators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Spectral Sobolev Mollifiers on the 1D Unit Torus

Defines the cosine-moment symbol `UnitAddTorus.mollifySymbol` of the periodic bump kernel and the
associated spectral mollifier operators `UnitAddTorus.RealFracSobolev.mollifyL` and
`UnitAddTorus.PeriodicSobolev.mollifyL`, proves frequency-decay, approximation, commutator with
differentiation and Helmholtz operators, quantitative `O(ε)` / `O(ε^2)` smoothing rates,
inner-product symmetry, and Sobolev log-convexity interpolation inequalities.

## Main declarations

* `UnitAddTorus.mollifySymbol`, `UnitAddTorus.mollifySymbol_def`,
  `UnitAddTorus.mollifySymbol_apply`, `UnitAddTorus.mollifySymbol_even`,
  `UnitAddTorus.abs_mollifySymbol_le_one`, `UnitAddTorus.tendsto_mollifySymbol_one`,
  `UnitAddTorus.exists_norm_mollifySymbol_le`, `UnitAddTorus.zero_le_one_sub_mollifySymbol`,
  `UnitAddTorus.one_sub_mollifySymbol_le_sq`, `UnitAddTorus.one_sub_mollifySymbol_le_linear`.
* `UnitAddTorus.RealFracSobolev.mollifyL`, `UnitAddTorus.RealFracSobolev.mFourierCoeff_mollifyL`,
  `UnitAddTorus.RealFracSobolev.norm_mollifyL_le_of_le`,
  `UnitAddTorus.RealFracSobolev.tendsto_mollifyL`, `UnitAddTorus.RealFracSobolev.derivL_mollifyL`,
  `UnitAddTorus.RealFracSobolev.realSobolevRep_mollifyL`.
* `UnitAddTorus.PeriodicSobolev.mollifyL`, `UnitAddTorus.PeriodicSobolev.torusCosCoeff_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.torusSinCoeff_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.norm_mollifyL_le`,
  `UnitAddTorus.PeriodicSobolev.tendsto_mollifyL`, `UnitAddTorus.PeriodicSobolev.toLower_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.mollifyL_toLower`, `UnitAddTorus.PeriodicSobolev.derivL_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.helmholtzL_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.helmholtzInvL_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.realPeriodicMollify_periodicLift_eq_of_realSobolevRep`,
  `UnitAddTorus.PeriodicSobolev.deriv_realPeriodicMollify_periodicLift`,
  `UnitAddTorus.PeriodicSobolev.inner_mollifyL`,
  `UnitAddTorus.PeriodicSobolev.norm_mollifyL_sub_toLower_le_one`,
  `UnitAddTorus.PeriodicSobolev.norm_mollifyL_sub_toLower_le_two`,
  `UnitAddTorus.PeriodicSobolev.norm_sq_toLower_le_mul`,
  `UnitAddTorus.PeriodicSobolev.norm_sq_toLower_two_le_one_mul_three`.
* `UnitAddTorus.witness_realPeriodicMollify_cos`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval Real

namespace UnitAddTorus

section PrivateLiftHelpers

private def liftMap : ℝ → UnitAddTorus (Fin 1) := fun x _ ↦ (x : UnitAddCircle)

private theorem periodic_liftMap : Function.Periodic liftMap 1 := fun x ↦ by
  ext i; simp [liftMap]

private theorem measurePreserving_liftMap (t : ℝ) :
    MeasurePreserving liftMap (volume.restrict (Set.Ioc t (t + 1)))
      (volume : Measure (UnitAddTorus (Fin 1))) :=
  (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.comp
    (UnitAddCircle.measurePreserving_mk t)

private theorem liftMap_ae_eq_of_ae {f g : UnitAddTorus (Fin 1) → ℝ} (h : f =ᵐ[volume] g) :
    (fun x : ℝ ↦ f (liftMap x)) =ᵐ[volume] (fun x : ℝ ↦ g (liftMap x)) := by
  rw [Filter.EventuallyEq, ae_iff]
  have hS : {x : ℝ | ¬ f (liftMap x) = g (liftMap x)} =
      ⋃ n : ℤ, ({x : ℝ | ¬ f (liftMap x) = g (liftMap x)} ∩
        Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ ⟨Int.ceil x - 1, hx, by have := Int.ceil_lt_add_one x; push_cast; linarith,
      by have := Int.le_ceil x; push_cast; linarith⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hS]
  refine measure_iUnion_null fun n ↦ ?_
  simpa [Measure.restrict_apply'] using
    ae_iff.mp ((measurePreserving_liftMap (n : ℝ)).quasiMeasurePreserving.ae_eq_comp h)

private theorem periodic_volLift (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    Function.Periodic (fun x : ℝ ↦ f (liftMap x)) 1 := fun x ↦ by
  dsimp only; rw [periodic_liftMap x]

private theorem intervalIntegrable_volLift
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ f (liftMap x)) volume a b := by
  have hmp := measurePreserving_liftMap 0
  rw [zero_add] at hmp
  have h01 : IntervalIntegrable (fun x ↦ f (liftMap x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hmp.integrable_comp_of_integrable ((Lp.memLp f).integrable one_le_two))
  exact (periodic_volLift f).intervalIntegrable₀ one_ne_zero h01 a b

private theorem locallyIntegrable_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) : LocallyIntegrable f volume := fun x ↦
  ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x - 1 ≤ x + 1)).1
      (hf (x - 1) (x + 1))).mono_set Set.Ioo_subset_Ioc_self⟩

private theorem periodicLift_ae_eq_volLift (f : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
    periodicLift f =ᵐ[volume]
      fun x ↦ (periodicL2ToVolCLE 1 one_pos f) (liftMap x) := by
  rw [periodicLift_def]
  exact liftMap_ae_eq_of_ae (coeFn_periodicL2ToVolCLE one_pos f).symm

end PrivateLiftHelpers

/-! ### 1. Mollifier Multiplier Symbol -/

section MollifySymbol

/-- Fourier multiplier symbol `∫ z in (-ε)..ε, periodicMollifyKernel ε z * cos(2π k₀ z)` of
`realPeriodicMollify ε` on 1D trigonometric modes (and `0` when `ε ≤ 0`). -/
def mollifySymbol (ε : ℝ) (k : Fin 1 → ℤ) : ℝ :=
  if 0 < ε then
    ∫ z in (-ε)..ε, periodicMollifyKernel ε z * Real.cos (2 * Real.pi * (k 0 : ℝ) * z)
  else 0

/-- Unfolding identity for `mollifySymbol`. -/
theorem mollifySymbol_def (ε : ℝ) :
    mollifySymbol ε = fun k : Fin 1 → ℤ ↦
      if 0 < ε then
        ∫ z in (-ε)..ε, periodicMollifyKernel ε z * Real.cos (2 * Real.pi * (k 0 : ℝ) * z)
      else 0 := by rfl

/-- Pointwise evaluation formula for `mollifySymbol`. -/
@[simp]
theorem mollifySymbol_apply (ε : ℝ) (k : Fin 1 → ℤ) :
    mollifySymbol ε k =
      if 0 < ε then
        ∫ z in (-ε)..ε, periodicMollifyKernel ε z * Real.cos (2 * Real.pi * (k 0 : ℝ) * z)
      else 0 := by rfl

/-- Evenness of `mollifySymbol ε` in frequency `k`. -/
theorem mollifySymbol_even (ε : ℝ) (k : Fin 1 → ℤ) :
    mollifySymbol ε (-k) = mollifySymbol ε k := by
  simp only [mollifySymbol, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, Real.cos_neg]

private theorem integral_kernel_mul_sin_eq_zero (ε ω : ℝ) :
    ∫ z in (-ε)..ε, periodicMollifyKernel ε z * Real.sin (ω * z) = 0 := by
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun z ↦ periodicMollifyKernel ε z * Real.sin (ω * z)) (a := -ε) (b := ε)
  simp only [neg_neg] at hneg
  have hodd : (∫ z in (-ε)..ε, periodicMollifyKernel ε (-z) * Real.sin (ω * (-z))) =
      -∫ z in (-ε)..ε, periodicMollifyKernel ε z * Real.sin (ω * z) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      rw [periodicMollifyKernel_even, mul_neg, Real.sin_neg, mul_neg]
  linarith

private theorem realPeriodicMollify_cos_mode {ε : ℝ} (hε : 0 < ε) (k : Fin 1 → ℤ) (x : ℝ) :
    realPeriodicMollify ε (fun y ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * y)) x =
      mollifySymbol ε k * Real.cos (2 * Real.pi * (k 0 : ℝ) * x) := by
  let ω : ℝ := 2 * Real.pi * (k 0 : ℝ)
  have hK : Continuous (periodicMollifyKernel ε) := (contDiff_periodicMollifyKernel ε).continuous
  simp only [realPeriodicMollify_apply, mollifySymbol_apply, hε, ↓reduceIte]
  have heq : (fun z ↦ periodicMollifyKernel ε z * Real.cos (ω * (x - z))) =
      fun z ↦ Real.cos (ω * x) * (periodicMollifyKernel ε z * Real.cos (ω * z)) +
        Real.sin (ω * x) * (periodicMollifyKernel ε z * Real.sin (ω * z)) := funext fun z ↦ by
    rw [mul_sub, Real.cos_sub]; ring
  rw [heq, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun z ↦
      Real.cos (ω * x) * (periodicMollifyKernel ε z * Real.cos (ω * z))).intervalIntegrable (-ε) ε)
    ((by fun_prop : Continuous fun z ↦
      Real.sin (ω * x) * (periodicMollifyKernel ε z * Real.sin (ω * z))).intervalIntegrable (-ε) ε),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_kernel_mul_sin_eq_zero ε ω, mul_zero, add_zero, mul_comm]

private theorem realPeriodicMollify_sin_mode {ε : ℝ} (hε : 0 < ε) (k : Fin 1 → ℤ) (x : ℝ) :
    realPeriodicMollify ε (fun y ↦ Real.sin (2 * Real.pi * (k 0 : ℝ) * y)) x =
      mollifySymbol ε k * Real.sin (2 * Real.pi * (k 0 : ℝ) * x) := by
  let ω : ℝ := 2 * Real.pi * (k 0 : ℝ)
  have hK : Continuous (periodicMollifyKernel ε) := (contDiff_periodicMollifyKernel ε).continuous
  simp only [realPeriodicMollify_apply, mollifySymbol_apply, hε, ↓reduceIte]
  have heq : (fun z ↦ periodicMollifyKernel ε z * Real.sin (ω * (x - z))) =
      fun z ↦ Real.sin (ω * x) * (periodicMollifyKernel ε z * Real.cos (ω * z)) -
        Real.cos (ω * x) * (periodicMollifyKernel ε z * Real.sin (ω * z)) := funext fun z ↦ by
    rw [mul_sub, Real.sin_sub]; ring
  rw [heq, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun z ↦
      Real.sin (ω * x) * (periodicMollifyKernel ε z * Real.cos (ω * z))).intervalIntegrable (-ε) ε)
    ((by fun_prop : Continuous fun z ↦
      Real.cos (ω * x) * (periodicMollifyKernel ε z * Real.sin (ω * z))).intervalIntegrable (-ε) ε),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_kernel_mul_sin_eq_zero ε ω, mul_zero, sub_zero, mul_comm]

private theorem mollifySymbol_eq_realPeriodicMollify_cos_zero (ε : ℝ) (k : Fin 1 → ℤ) :
    mollifySymbol ε k =
      realPeriodicMollify ε (fun y ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * y)) 0 := by
  rw [mollifySymbol_apply, realPeriodicMollify_apply]
  split_ifs
  · refine intervalIntegral.integral_congr fun z _ ↦ ?_; rw [zero_sub, mul_neg, Real.cos_neg]
  · rfl

/-- Uniform bound `|mollifySymbol ε k| ≤ 1`. -/
theorem abs_mollifySymbol_le_one (ε : ℝ) (k : Fin 1 → ℤ) : |mollifySymbol ε k| ≤ 1 := by
  rw [mollifySymbol_eq_realPeriodicMollify_cos_zero]
  exact abs_realPeriodicMollify_le ε (by fun_prop : Continuous _).aestronglyMeasurable zero_le_one
    (fun y ↦ Real.abs_cos_le_one _) 0

/-- Lower bound `0 ≤ 1 - mollifySymbol ε k`. -/
theorem zero_le_one_sub_mollifySymbol (ε : ℝ) (k : Fin 1 → ℤ) : 0 ≤ 1 - mollifySymbol ε k :=
  sub_nonneg.mpr ((abs_le.mp (abs_mollifySymbol_le_one ε k)).2)

private theorem one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ (1 / 2) * θ ^ 2 := by
  have hs := Real.sin_sq_eq_half_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hs
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by linarith
  have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
  linarith [show 2 * (θ / 2) ^ 2 = (1 / 2) * θ ^ 2 by ring]

private theorem one_sub_cos_le_abs (θ : ℝ) : 1 - Real.cos θ ≤ |θ| := by
  have hs := Real.sin_sq_eq_half_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hs
  have h1 : 1 - Real.cos θ = 2 * (|Real.sin (θ / 2)| * |Real.sin (θ / 2)|) := by
    rw [← sq, sq_abs]; linarith
  have h2 : |Real.sin (θ / 2)| * |Real.sin (θ / 2)| ≤ 1 * |θ / 2| :=
    mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
  rw [one_mul, abs_div, (abs_of_pos zero_lt_two : |(2 : ℝ)| = 2)] at h2
  linarith

/-- Quadratic small-`ε` error bound `1 - mollifySymbol ε k ≤ (1 / 2) * (2π k₀ ε)^2` for `0 < ε`. -/
theorem one_sub_mollifySymbol_le_sq {ε : ℝ} (hε : 0 < ε) (k : Fin 1 → ℤ) :
    1 - mollifySymbol ε k ≤ (1 / 2) * (2 * Real.pi * (k 0 : ℝ) * ε) ^ 2 := by
  have hK_cont : Continuous (periodicMollifyKernel ε) :=
    (contDiff_periodicMollifyKernel ε).continuous
  let c : ℝ := (1 / 2) * (2 * Real.pi * (k 0 : ℝ) * ε) ^ 2
  have hdiff : 1 - mollifySymbol ε k = ∫ z in (-ε)..ε,
      periodicMollifyKernel ε z * (1 - Real.cos (2 * Real.pi * (k 0 : ℝ) * z)) := by
    simp only [mollifySymbol_apply, hε, ↓reduceIte]
    conv_lhs => rw [← intervalIntegral_periodicMollifyKernel hε]
    refine (intervalIntegral.integral_sub (hK_cont.intervalIntegrable (-ε) ε)
      ((hK_cont.mul (by fun_prop : Continuous fun z ↦
        Real.cos (2 * Real.pi * (k 0 : ℝ) * z))).intervalIntegrable (-ε) ε)).symm.trans ?_
    exact intervalIntegral.integral_congr fun z _ ↦ by dsimp only [Pi.mul_apply]; ring
  rw [hdiff]
  calc ∫ z in (-ε)..ε, periodicMollifyKernel ε z * (1 - Real.cos (2 * Real.pi * (k 0 : ℝ) * z))
      ≤ ∫ z in (-ε)..ε, periodicMollifyKernel ε z * c := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hK_cont.mul (by fun_prop)).intervalIntegrable (-ε) ε)
          ((hK_cont.mul continuous_const).intervalIntegrable (-ε) ε) fun z hz ↦ ?_
        refine mul_le_mul_of_nonneg_left ((one_sub_cos_le_half_sq _).trans ?_)
          (periodicMollifyKernel_nonneg ε z)
        have hz_abs : |z| ≤ ε := abs_le.mpr ⟨hz.1, hz.2⟩
        have hz_sq : z ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs z, ← sq_abs ε, abs_of_pos hε]
          exact pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
        calc (1 / 2 : ℝ) * (2 * Real.pi * (k 0 : ℝ) * z) ^ 2
            = (1 / 2 : ℝ) * (2 * Real.pi * (k 0 : ℝ)) ^ 2 * z ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * (2 * Real.pi * (k 0 : ℝ)) ^ 2 * ε ^ 2 := by gcongr
          _ = c := by dsimp only [c]; ring
    _ = (∫ z in (-ε)..ε, periodicMollifyKernel ε z) * c := by
        simp_rw [mul_comm (periodicMollifyKernel ε _) c]
        rw [intervalIntegral.integral_const_mul, mul_comm]
    _ = c := by rw [intervalIntegral_periodicMollifyKernel hε, one_mul]

/-- Linear small-`ε` error bound `1 - mollifySymbol ε k ≤ |2π k₀| * ε` for `0 < ε`. -/
theorem one_sub_mollifySymbol_le_linear {ε : ℝ} (hε : 0 < ε) (k : Fin 1 → ℤ) :
    1 - mollifySymbol ε k ≤ |2 * Real.pi * (k 0 : ℝ)| * ε := by
  have hK_cont : Continuous (periodicMollifyKernel ε) :=
    (contDiff_periodicMollifyKernel ε).continuous
  let c : ℝ := |2 * Real.pi * (k 0 : ℝ)| * ε
  have hdiff : 1 - mollifySymbol ε k = ∫ z in (-ε)..ε,
      periodicMollifyKernel ε z * (1 - Real.cos (2 * Real.pi * (k 0 : ℝ) * z)) := by
    simp only [mollifySymbol_apply, hε, ↓reduceIte]
    conv_lhs => rw [← intervalIntegral_periodicMollifyKernel hε]
    refine (intervalIntegral.integral_sub (hK_cont.intervalIntegrable (-ε) ε)
      ((hK_cont.mul (by fun_prop : Continuous fun z ↦
        Real.cos (2 * Real.pi * (k 0 : ℝ) * z))).intervalIntegrable (-ε) ε)).symm.trans ?_
    exact intervalIntegral.integral_congr fun z _ ↦ by dsimp only [Pi.mul_apply]; ring
  rw [hdiff]
  calc ∫ z in (-ε)..ε, periodicMollifyKernel ε z * (1 - Real.cos (2 * Real.pi * (k 0 : ℝ) * z))
      ≤ ∫ z in (-ε)..ε, periodicMollifyKernel ε z * c := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hK_cont.mul (by fun_prop)).intervalIntegrable (-ε) ε)
          ((hK_cont.mul continuous_const).intervalIntegrable (-ε) ε) fun z hz ↦ ?_
        refine mul_le_mul_of_nonneg_left ((one_sub_cos_le_abs _).trans ?_)
          (periodicMollifyKernel_nonneg ε z)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz.1, hz.2⟩) (abs_nonneg _)
    _ = (∫ z in (-ε)..ε, periodicMollifyKernel ε z) * c := by
        simp_rw [mul_comm (periodicMollifyKernel ε _) c]
        rw [intervalIntegral.integral_const_mul, mul_comm]
    _ = c := by rw [intervalIntegral_periodicMollifyKernel hε, one_mul]

/-- Pointwise limit `mollifySymbol ε k → 1` as `ε → 0⁺`. -/
theorem tendsto_mollifySymbol_one (k : Fin 1 → ℤ) :
    Tendsto (fun ε ↦ mollifySymbol ε k) (𝓝[>] 0) (𝓝 1) := by
  let f : ℝ → ℝ := fun y ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * y)
  have hf_cont : Continuous f := by fun_prop
  have hf_per : Function.Periodic f 1 := fun y ↦ by
    dsimp only [f]
    rw [show 2 * Real.pi * (k 0 : ℝ) * (y + 1) =
        2 * Real.pi * (k 0 : ℝ) * y + (k 0 : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨ε₀, hε₀, hmol⟩ := tendsto_realPeriodicMollify_uniform hf_cont hf_per δ hδ
  refine ⟨ε₀, hε₀, fun {ε} hε hdist ↦ ?_⟩
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  rw [mollifySymbol_eq_realPeriodicMollify_cos_zero, Real.dist_eq, (by simp [f] : (1 : ℝ) = f 0)]
  exact hmol ε ⟨hε_pos, by simpa [Real.dist_eq, abs_of_pos hε_pos] using hdist⟩ 0

private theorem iteratedDeriv_eq_zero_of_le_abs {K : ℝ → ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) {ε : ℝ} (hε : 0 < ε)
    (hsupp : ∀ z, ε ≤ |z| → K z = 0) (n : ℕ) :
    ∀ z, ε ≤ |z| → iteratedDeriv n K z = 0 := by
  induction n with
  | zero => intro z hz; rw [iteratedDeriv_zero]; exact hsupp z hz
  | succ n ih =>
    intro z hz; rw [iteratedDeriv_succ]
    have hcont : Continuous (deriv (iteratedDeriv n K)) := by
      simpa only [← iteratedDeriv_succ] using
        hK.continuous_iteratedDeriv (n + 1) (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))
    have h_pos : Set.EqOn (deriv (iteratedDeriv n K)) 0 (Set.Ici ε) := by
      rw [← closure_Ioi (a := ε)]
      refine Set.EqOn.closure (fun w hw ↦ ?_) hcont continuous_const
      have hev : iteratedDeriv n K =ᶠ[𝓝 w] 0 := by
        filter_upwards [Ioi_mem_nhds hw] with y hy
        exact ih y (le_trans (Set.mem_Ioi.mp hy).le (le_abs_self y))
      simpa using hev.deriv_eq
    have h_neg : Set.EqOn (deriv (iteratedDeriv n K)) 0 (Set.Iic (-ε)) := by
      rw [← closure_Iio (a := -ε)]
      refine Set.EqOn.closure (fun w hw ↦ ?_) hcont continuous_const
      have hev : iteratedDeriv n K =ᶠ[𝓝 w] 0 := by
        filter_upwards [Iio_mem_nhds hw] with y hy
        have hlt : y < -ε := Set.mem_Iio.mp hy
        exact ih y (by rw [abs_of_neg (by linarith)]; linarith)
      simpa using hev.deriv_eq
    rcases le_abs.mp hz with h | h
    · exact h_pos h
    · exact h_neg (Set.mem_Iic.mpr (by linarith))

private theorem ibp_cos_two_step {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {ε : ℝ}
    (hε : 0 < ε) (hsupp : ∀ z, ε ≤ |z| → G z = 0) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ z in (-ε)..ε, G z * Real.cos (ω * z) =
      -(ω ^ 2)⁻¹ * ∫ z in (-ε)..ε, deriv (deriv G) z * Real.cos (ω * z) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdG : ContDiff ℝ (⊤ : ℕ∞) (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have hdG1 : ContDiff ℝ 1 (deriv G) := hdG.of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdG_supp : ∀ z, ε ≤ |z| → deriv G z = 0 := fun z hz ↦ by
    simpa only [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_le_abs hG hε hsupp 1 z hz
  have hωd : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ ω * t) ω z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul ω
  have hcos_d : ∀ z ∈ Set.uIcc (-ε) ε,
      HasDerivAt (fun t ↦ Real.sin (ω * t) / ω) (Real.cos (ω * z)) z := fun z _ ↦ by
    simpa only [mul_div_cancel_right₀ _ hω] using ((hωd z).sin).div_const ω
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ ↦ (hG1.differentiable_one z).hasDerivAt) hcos_d
    ((hG1.continuous_deriv le_rfl).intervalIntegrable (-ε) ε)
    ((by fun_prop : Continuous fun t ↦ Real.cos (ω * t)).intervalIntegrable (-ε) ε)
  rw [hsupp ε (by rw [abs_of_pos hε]), hsupp (-ε) (by rw [abs_neg, abs_of_pos hε]),
    zero_mul, zero_mul, sub_self] at h1
  have hsin_d : ∀ z ∈ Set.uIcc (-ε) ε,
      HasDerivAt (fun t ↦ -Real.cos (ω * t) / ω) (Real.sin (ω * z)) z := fun z _ ↦ by
    convert (((hωd z).cos).neg).div_const ω using 1
    field_simp [hω]
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ ↦ (hdG1.differentiable_one z).hasDerivAt) hsin_d
    ((hdG1.continuous_deriv le_rfl).intervalIntegrable (-ε) ε)
    ((by fun_prop : Continuous fun t ↦ Real.sin (ω * t)).intervalIntegrable (-ε) ε)
  rw [hdG_supp ε (by rw [abs_of_pos hε]), hdG_supp (-ε) (by rw [abs_neg, abs_of_pos hε]),
    zero_mul, zero_mul, sub_self] at h2
  have h1' : ∫ z in (-ε)..ε, G z * Real.cos (ω * z) =
      -ω⁻¹ * ∫ z in (-ε)..ε, deriv G z * Real.sin (ω * z) := by
    have heq : ∫ z in (-ε)..ε, deriv G z * (Real.sin (ω * z) / ω) =
        ω⁻¹ * ∫ z in (-ε)..ε, deriv G z * Real.sin (ω * z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    linarith
  have h2' : ∫ z in (-ε)..ε, deriv G z * Real.sin (ω * z) =
      ω⁻¹ * ∫ z in (-ε)..ε, deriv (deriv G) z * Real.cos (ω * z) := by
    have heq : ∫ z in (-ε)..ε, deriv (deriv G) z * (-Real.cos (ω * z) / ω) =
        -ω⁻¹ * ∫ z in (-ε)..ε, deriv (deriv G) z * Real.cos (ω * z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    linarith
  rw [h1', h2']; ring

private theorem abs_integral_cos_le_iteratedDeriv {ε : ℝ} (hε : 0 < ε) {ω : ℝ} (hω : ω ≠ 0)
    (n : ℕ) : ∀ (G : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G → (∀ z, ε ≤ |z| → G z = 0) →
      |∫ z in (-ε)..ε, G z * Real.cos (ω * z)| ≤
        (ω ^ (2 * n))⁻¹ * ∫ z in (-ε)..ε, |iteratedDeriv (2 * n) G z| := by
  induction n with
  | zero =>
    intro G hG _
    rw [mul_zero, pow_zero, inv_one, one_mul, iteratedDeriv_zero]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
      (intervalIntegral.integral_mono_on (by linarith)
        ((hG.continuous.mul (by fun_prop)).intervalIntegrable (-ε) ε).abs
        (hG.continuous.abs.intervalIntegrable (-ε) ε) fun z _ ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  | succ n ih =>
    intro G hG hsupp
    have hdG : ContDiff ℝ (⊤ : ℕ∞) (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
    have hddG : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv G)) := (contDiff_infty_iff_deriv.mp hdG).2
    have hdd_supp : ∀ z, ε ≤ |z| → deriv (deriv G) z = 0 := fun z hz ↦ by
      have h2 := iteratedDeriv_eq_zero_of_le_abs hG hε hsupp 2 z hz
      rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hibp := ibp_cos_two_step hG hε hsupp hω
    have hind := ih (deriv (deriv G)) hddG hdd_supp
    have heq_it : iteratedDeriv (2 * (n + 1)) G = iteratedDeriv (2 * n) (deriv (deriv G)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, iteratedDeriv_succ', iteratedDeriv_succ']
    calc |∫ z in (-ε)..ε, G z * Real.cos (ω * z)|
        = |-(ω ^ 2)⁻¹ * ∫ z in (-ε)..ε, deriv (deriv G) z * Real.cos (ω * z)| := by rw [hibp]
      _ = (ω ^ 2)⁻¹ * |∫ z in (-ε)..ε, deriv (deriv G) z * Real.cos (ω * z)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ω))]
      _ ≤ (ω ^ 2)⁻¹ * ((ω ^ (2 * n))⁻¹ *
            ∫ z in (-ε)..ε, |iteratedDeriv (2 * n) (deriv (deriv G)) z|) :=
          mul_le_mul_of_nonneg_left hind (inv_nonneg.mpr (sq_nonneg ω))
      _ = (ω ^ (2 * (n + 1)))⁻¹ * ∫ z in (-ε)..ε, |iteratedDeriv (2 * (n + 1)) G z| := by
          rw [heq_it, ← mul_assoc, ← mul_inv, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by ring]

/-- Rapid frequency decay of `mollifySymbol ε` for every pair of Sobolev orders `s₁ s₂ : ℝ`. -/
theorem exists_norm_mollifySymbol_le (ε s₁ s₂ : ℝ) :
    ∃ C > 0, ∀ k : Fin 1 → ℤ, |mollifySymbol ε k| ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2) := by
  by_cases hε : 0 < ε
  · let N : ℕ := Nat.ceil (max (s₂ - s₁) 0 / 2)
    let M_N : ℝ := ∫ z in (-ε)..ε, |iteratedDeriv (2 * N) (periodicMollifyKernel ε) z|
    refine ⟨max 1 M_N, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
    have h_exp : -(N : ℝ) ≤ (s₁ - s₂) / 2 := by
      have hceil : max (s₂ - s₁) 0 / 2 ≤ (N : ℝ) := Nat.le_ceil _
      linarith [le_max_left (s₂ - s₁) 0]
    have hrpow_exp : torusBracketSq k ^ (-(N : ℝ)) ≤ torusBracketSq k ^ ((s₁ - s₂) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_torusBracketSq k) h_exp
    by_cases hk : k 0 = 0
    · have hbr : torusBracketSq k = 1 := by
        rw [torusBracketSq_apply, Fin.sum_univ_one, hk]; norm_num
      have h1 : 1 ≤ max 1 M_N * torusBracketSq k ^ ((s₁ - s₂) / 2) := by
        rw [hbr, Real.one_rpow, mul_one]; exact le_max_left 1 M_N
      exact (abs_mollifySymbol_le_one ε k).trans h1
    · have hk1 : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hk_sq : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hk1 2
      let ω : ℝ := 2 * Real.pi * (k 0 : ℝ)
      have hω : ω ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)
      have hbr_le : torusBracketSq k ≤ ω ^ 2 := by
        rw [torusBracketSq_apply, Fin.sum_univ_one]
        have h2pi : (2 : ℝ) ≤ (2 * Real.pi) ^ 2 := by have := Real.two_le_pi; nlinarith
        calc 1 + (k 0 : ℝ) ^ 2 ≤ (k 0 : ℝ) ^ 2 + (k 0 : ℝ) ^ 2 := by linarith
          _ = 2 * (k 0 : ℝ) ^ 2 := by ring
          _ ≤ (2 * Real.pi) ^ 2 * (k 0 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2pi (sq_nonneg _)
          _ = ω ^ 2 := by dsimp only [ω]; ring
      have hsym_bd := abs_integral_cos_le_iteratedDeriv hε hω N (periodicMollifyKernel ε)
        (contDiff_periodicMollifyKernel ε)
        (fun z hz ↦ periodicMollifyKernel_eq_zero_of_le_abs hε hz)
      have hm : |mollifySymbol ε k| ≤ M_N * (ω ^ (2 * N))⁻¹ := by
        simp only [mollifySymbol, hε, ↓reduceIte]; exact hsym_bd.trans_eq (mul_comm _ _)
      have hpow_le : (ω ^ (2 * N))⁻¹ ≤ torusBracketSq k ^ ((s₁ - s₂) / 2) := by
        have hinv : (ω ^ (2 * N))⁻¹ = (ω ^ 2) ^ (-(N : ℝ)) := by
          rw [Real.rpow_neg (sq_nonneg ω), Real.rpow_natCast, ← pow_mul]
        rw [hinv]
        exact (Real.rpow_le_rpow_of_nonpos (torusBracketSq_pos k) hbr_le
          (neg_nonpos.mpr (Nat.cast_nonneg N))).trans hrpow_exp
      calc |mollifySymbol ε k| ≤ M_N * (ω ^ (2 * N))⁻¹ := hm
        _ ≤ max 1 M_N * torusBracketSq k ^ ((s₁ - s₂) / 2) :=
            mul_le_mul (le_max_right 1 M_N) hpow_le
              (inv_nonneg.mpr (by rw [mul_comm, pow_mul]; positivity))
              (le_trans zero_le_one (le_max_left 1 M_N))
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    simp only [mollifySymbol, hε, ↓reduceIte, abs_zero, one_mul]
    exact torusBracketSq_rpow_nonneg _ k

private theorem mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus (Fin 1) → E} (h : f =ᵐ[volume] g) (k : Fin 1 → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem mFourierCoeff_sub_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))))
    (k : Fin 1 → ℤ) : mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  have hae : ((f - g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
      UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume] (f : UnitAddTorus (Fin 1) → ℂ) +
        (-1 : ℂ) • (g : UnitAddTorus (Fin 1) → ℂ) := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  rw [mFourierCoeff_congr_ae hae,
    mFourierCoeff_add ((Lp.memLp f).integrable one_le_two)
      (((Lp.memLp g).integrable one_le_two).smul (-1 : ℂ)) k,
    mFourierCoeff_smul (-1 : ℂ) (g : UnitAddTorus (Fin 1) → ℂ) k, smul_eq_mul]
  ring

private theorem torusCoeff_realPeriodicMollify_volLift {ε : ℝ} (hε : 0 < ε)
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) (k : Fin 1 → ℤ) :
    let h := fun y : ℝ ↦ f (liftMap y)
    let g := realPeriodicMollify ε h
    have hg_per : Function.Periodic g 1 := periodic_realPeriodicMollify ε (periodic_volLift f)
    torusCosCoeff (Fourier.unitCircleLift hg_per) k = mollifySymbol ε k * torusCosCoeff f k ∧
      torusSinCoeff (Fourier.unitCircleLift hg_per) k = mollifySymbol ε k * torusSinCoeff f k := by
  intro h g hg_per
  have hh_loc : LocallyIntegrable h volume :=
    locallyIntegrable_of_intervalIntegrable (intervalIntegrable_volLift f)
  have mF_re : ∀ x : ℝ, (mFourier (-k) (fun _ : Fin 1 ↦ (x : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * (k 0 : ℝ) * x) := fun x ↦ by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    have harg : (2 * Real.pi * Complex.I * ∑ i : Fin 1, (((-k) i : ℤ) : ℂ) * (x : ℂ)) =
        ((-(2 * Real.pi * (k 0 : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.neg_apply,
        Int.cast_neg]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Real.cos_neg]
  have mF_im : ∀ x : ℝ, (mFourier (-k) (fun _ : Fin 1 ↦ (x : UnitAddCircle))).im =
      -Real.sin (2 * Real.pi * (k 0 : ℝ) * x) := fun x ↦ by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    have harg : (2 * Real.pi * Complex.I * ∑ i : Fin 1, (((-k) i : ℤ) : ℂ) * (x : ℂ)) =
        ((-(2 * Real.pi * (k 0 : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.neg_apply,
        Int.cast_neg]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add, Real.sin_neg]
  have hcos_f : torusCosCoeff f k =
      ∫ x in (0 : ℝ)..1, h x * Real.cos (2 * Real.pi * (k 0 : ℝ) * x) := by
    rw [torusCosCoeff_def, integral_unitAddTorus_finOne]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [smul_eq_mul, mF_re, mul_comm]; rfl
  have hsin_f : torusSinCoeff f k =
      -∫ x in (0 : ℝ)..1, h x * Real.sin (2 * Real.pi * (k 0 : ℝ) * x) := by
    rw [torusSinCoeff_def, integral_unitAddTorus_finOne, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [smul_eq_mul, mF_im, neg_mul, mul_comm]; rfl
  have hcos_per : Function.Periodic (fun y : ℝ ↦ Real.cos (2 * Real.pi * (k 0 : ℝ) * y)) 1 :=
    fun y ↦ by
      dsimp only
      rw [show 2 * Real.pi * (k 0 : ℝ) * (y + 1) =
          2 * Real.pi * (k 0 : ℝ) * y + (k 0 : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
  have hsin_per : Function.Periodic (fun y : ℝ ↦ Real.sin (2 * Real.pi * (k 0 : ℝ) * y)) 1 :=
    fun y ↦ by
      dsimp only
      rw [show 2 * Real.pi * (k 0 : ℝ) * (y + 1) =
          2 * Real.pi * (k 0 : ℝ) * y + (k 0 : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
  refine ⟨?_, ?_⟩
  · rw [Fourier.torusCosCoeff_unitCircleLift hg_per k]
    simp_rw [mul_comm (Real.cos _) (g _)]
    rw [realPeriodicMollify_self_adjoint ε hh_loc (by fun_prop : Continuous _).locallyIntegrable
      (periodic_volLift f) hcos_per]
    simp_rw [realPeriodicMollify_cos_mode hε k, mul_left_comm (h _) (mollifySymbol ε k) _,
      intervalIntegral.integral_const_mul, ← hcos_f]
  · rw [Fourier.torusSinCoeff_unitCircleLift hg_per k]
    simp_rw [mul_comm (Real.sin _) (g _)]
    rw [realPeriodicMollify_self_adjoint ε hh_loc (by fun_prop : Continuous _).locallyIntegrable
      (periodic_volLift f) hsin_per]
    simp_rw [realPeriodicMollify_sin_mode hε k, mul_left_comm (h _) (mollifySymbol ε k) _,
      intervalIntegral.integral_const_mul, neg_mul_eq_mul_neg, ← hsin_f]

private theorem complex_real_mul_iff (a b c d r : ℝ) :
    (a : ℂ) + (b : ℂ) * I = (r : ℂ) * ((c : ℂ) + (d : ℂ) * I) ↔ a = r * c ∧ b = r * d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; push_cast; ring⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hre; linarith
  · have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im] at him; linarith

end MollifySymbol

/-! ### 2. Spectral Sobolev Mollifiers on `RealFracSobolev` and `PeriodicSobolev` -/

namespace RealFracSobolev

/-- Spectral Sobolev mollifier `RealFracSobolev (Fin 1) s₁ →L[ℝ] RealFracSobolev (Fin 1) s₂`
acting on mode `k` by `mollifySymbol ε k` (`0 ≤ s₂`). -/
def mollifyL (ε : ℝ) {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) :
    RealFracSobolev (Fin 1) s₁ →L[ℝ] RealFracSobolev (Fin 1) s₂ :=
  realMultiplierCLM hs₂ (fun k ↦ (mollifySymbol ε k : ℂ)) (fun k ↦ by simp)
    (fun k ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (exists_norm_mollifySymbol_le ε s₁ s₂).choose_spec.2 k)

/-- Fourier coefficient formula for `RealFracSobolev.mollifyL`. -/
@[simp]
theorem mFourierCoeff_mollifyL (ε : ℝ) {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (u : RealFracSobolev (Fin 1) s₁) (k : Fin 1 → ℤ) :
    mFourierCoeff (mollifyL ε hs₂ u).toFracSobolev.val k =
      (mollifySymbol ε k : ℂ) * mFourierCoeff u.toFracSobolev.val k := by
  dsimp only [mollifyL]; rw [mFourierCoeff_realMultiplierCLM]

/-- Contraction bound `‖mollifyL ε hs₂ u‖ ≤ ‖u‖` whenever `s₂ ≤ s₁`. -/
theorem norm_mollifyL_le_of_le (ε : ℝ) {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hle : s₂ ≤ s₁)
    (u : RealFracSobolev (Fin 1) s₁) : ‖mollifyL ε hs₂ u‖ ≤ ‖u‖ := by
  have hsq : ‖mollifyL ε hs₂ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : HasSum (fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ s₂ *
        ‖(mollifySymbol ε k : ℂ) * mFourierCoeff u.toFracSobolev.val k‖ ^ 2)
        (‖mollifyL ε hs₂ u‖ ^ 2) := by
      simpa only [norm_toFracSobolev, mFourierCoeff_mollifyL] using
        FracSobolev.hasSum_norm_sq (mollifyL ε hs₂ u).toFracSobolev
    have h2 : HasSum (fun k : Fin 1 → ℤ ↦
        torusBracketSq k ^ s₁ * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2) (‖u‖ ^ 2) := by
      simpa only [norm_toFracSobolev] using FracSobolev.hasSum_norm_sq u.toFracSobolev
    refine hasSum_le (fun k ↦ ?_) h1 h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hm1 : |mollifySymbol ε k| ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_mollifySymbol_le_one ε k) 2
    have hbr : torusBracketSq k ^ s₂ ≤ torusBracketSq k ^ s₁ :=
      Real.rpow_le_rpow_of_exponent_le (one_le_torusBracketSq k) hle
    have hnn := torusBracketSq_rpow_nonneg s₂ k
    calc torusBracketSq k ^ s₂ * (|mollifySymbol ε k| ^ 2 *
            ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2)
        ≤ torusBracketSq k ^ s₂ * (1 * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2) := by gcongr
      _ = torusBracketSq k ^ s₂ * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2 := by rw [one_mul]
      _ ≤ torusBracketSq k ^ s₁ * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2 := by gcongr
  nlinarith [norm_nonneg (mollifyL ε hs₂ u), norm_nonneg u]

/-- Strong convergence `mollifyL ε hs u → u` in `RealFracSobolev (Fin 1) s` as `ε → 0⁺`. -/
theorem tendsto_mollifyL {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev (Fin 1) s) :
    Tendsto (fun ε ↦ mollifyL ε hs u) (𝓝[>] 0) (𝓝 u) := by
  classical
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (tendsto_freqTrunc u) (δ / 3) (by positivity)
  let v : RealFracSobolev (Fin 1) s := freqTrunc S u
  have hv_norm : ‖u - v‖ < δ / 3 := by simpa [dist_eq_norm, norm_sub_rev] using hS S le_rfl
  let T : Finset (Fin 1 → ℤ) := S ∪ S.image Neg.neg
  have hsum_v : ∀ ε : ℝ, ‖mollifyL ε hs v - v‖ ^ 2 =
      ∑ k ∈ T, torusBracketSq k ^ s *
        ((mollifySymbol ε k - 1) ^ 2 * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2) := fun ε ↦ by
    have hcoeff : ∀ k : Fin 1 → ℤ,
        mFourierCoeff (mollifyL ε hs v - v).toFracSobolev.val k =
          ((mollifySymbol ε k - 1 : ℝ) : ℂ) * mFourierCoeff v.toFracSobolev.val k := fun k ↦ by
      rw [val_toFracSobolev, val_sub, map_sub, ← val_toFracSobolev, ← val_toFracSobolev,
        mFourierCoeff_sub_lp, mFourierCoeff_mollifyL]
      push_cast; ring
    have hs1 : HasSum (fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ s *
        ((mollifySymbol ε k - 1) ^ 2 * ‖mFourierCoeff v.toFracSobolev.val k‖ ^ 2))
        (‖mollifyL ε hs v - v‖ ^ 2) := by
      have h0 := FracSobolev.hasSum_norm_sq (mollifyL ε hs v - v).toFracSobolev
      rw [norm_toFracSobolev] at h0
      refine h0.congr_fun fun k ↦ ?_
      rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← hs1.tsum_eq]
    refine (tsum_eq_sum fun k hk ↦ ?_).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [mFourierCoeff_freqTrunc]; split_ifs with hmem
      · exact absurd hmem hk
      · simp
    · rw [mFourierCoeff_freqTrunc]; split_ifs with hmem
      · rfl
      · exact absurd hk hmem
  have hlim : Tendsto (fun ε : ℝ ↦ ∑ k ∈ T, torusBracketSq k ^ s *
      ((mollifySymbol ε k - 1) ^ 2 * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hterm : ∀ k : Fin 1 → ℤ, Tendsto (fun ε : ℝ ↦ torusBracketSq k ^ s *
        ((mollifySymbol ε k - 1) ^ 2 * ‖mFourierCoeff u.toFracSobolev.val k‖ ^ 2))
        (𝓝[>] 0) (𝓝 0) := fun k ↦ by
      have hk := ((tendsto_mollifySymbol_one k).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
      simpa using (hk.mul_const _).const_mul (torusBracketSq k ^ s)
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simpa only [Finset.sum_insert ha, zero_add] using (hterm a).add ih
  obtain ⟨ε₀, hε₀, hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ((δ / 3) ^ 2) (by positivity)
  refine ⟨ε₀, hε₀, fun {ε} hε hdist ↦ ?_⟩
  have hε_sq : ‖mollifyL ε hs v - v‖ ^ 2 < (δ / 3) ^ 2 := by
    have hs_lt := hsmall hε hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (torusBracketSq_rpow_nonneg s k) (by positivity)), ← hsum_v ε] at hs_lt
    exact hs_lt
  have hv_err : ‖mollifyL ε hs v - v‖ < δ / 3 := by nlinarith [norm_nonneg (mollifyL ε hs v - v)]
  have htri : ‖mollifyL ε hs u - u‖ ≤
      ‖mollifyL ε hs (u - v)‖ + ‖mollifyL ε hs v - v‖ + ‖v - u‖ := by
    have heq : mollifyL ε hs u - u = mollifyL ε hs (u - v) + (mollifyL ε hs v - v) + (v - u) := by
      rw [map_sub]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hu_contr : ‖mollifyL ε hs (u - v)‖ ≤ ‖u - v‖ := norm_mollifyL_le_of_le ε hs le_rfl (u - v)
  rw [dist_eq_norm]
  calc ‖mollifyL ε hs u - u‖
      ≤ ‖mollifyL ε hs (u - v)‖ + ‖mollifyL ε hs v - v‖ + ‖v - u‖ := htri
    _ ≤ ‖u - v‖ + ‖mollifyL ε hs v - v‖ + ‖u - v‖ := by rw [norm_sub_rev v u]; gcongr
    _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add hv_norm hv_err) hv_norm
    _ = δ := by ring

/-- Commutativity of `RealFracSobolev.mollifyL` with `RealFracSobolev.derivL`. -/
theorem derivL_mollifyL (ε : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (u : RealFracSobolev (Fin 1) (s₁ + 1)) :
    derivL hs₂ (mollifyL ε (by linarith : 0 ≤ s₂ + 1) u) = mollifyL ε hs₂ (derivL hs₁ u) := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_derivL, mFourierCoeff_mollifyL, mFourierCoeff_mollifyL, mFourierCoeff_derivL]
  ring

/-- Identification of the continuous representative of `RealFracSobolev.mollifyL` with
`realPeriodicMollify`. -/
theorem realSobolevRep_mollifyL {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₂ : 1 / 2 < s₂)
    (u : RealFracSobolev (Fin 1) s₁) (x : ℝ) :
    realSobolevRep (mollifyL ε (by linarith : 0 ≤ s₂) u).val (fun _ ↦ (x : UnitAddCircle)) =
      realPeriodicMollify ε (fun y ↦ u.val (fun _ ↦ (y : UnitAddCircle))) x := by
  let w := mollifyL ε (by linarith : 0 ≤ s₂) u
  let h := fun y : ℝ ↦ u.val (liftMap y)
  let g := realPeriodicMollify ε h
  have hh_loc : LocallyIntegrable h volume :=
    locallyIntegrable_of_intervalIntegrable (intervalIntegrable_volLift u.val)
  have hg_cont : Continuous g := (contDiff_realPeriodicMollify ε hh_loc).continuous
  have hg_per : Function.Periodic g 1 := periodic_realPeriodicMollify ε (periodic_volLift u.val)
  let G_cont := Fourier.continuous_unitCircleLift hg_cont hg_per
  let G_lp : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    (G_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp (Fourier.unitCircleLift hg_per)
  have hG_ae : (G_lp : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] Fourier.unitCircleLift hg_per :=
    MemLp.coeFn_toLp _
  have hw_eq : w.val = G_lp := by
    refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
    · have hcoeff := mFourierCoeff_mollifyL ε (by linarith : 0 ≤ s₂) u k
      rw [val_toFracSobolev, val_toFracSobolev, mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp]
        at hcoeff
      have hc := (complex_real_mul_iff _ _ _ _ _).1 hcoeff
      rw [hc.1, torusCosCoeff_congr_ae hG_ae k,
        (torusCoeff_realPeriodicMollify_volLift hε u.val k).1]
    · have hcoeff := mFourierCoeff_mollifyL ε (by linarith : 0 ≤ s₂) u k
      rw [val_toFracSobolev, val_toFracSobolev, mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp]
        at hcoeff
      have hc := (complex_real_mul_iff _ _ _ _ _).1 hcoeff
      rw [hc.2, torusSinCoeff_congr_ae hG_ae k,
        (torusCoeff_realPeriodicMollify_volLift hε u.val k).2]
  have hae_rep : realSobolevRep w.val =ᵐ[volume] Fourier.unitCircleLift hg_per := by
    filter_upwards [realSobolevRep_ae_eq (by simpa using hs₂) w.mem, hG_ae] with z hz1 hz2
    rw [← hz1, hw_eq, hz2]
  have h_eq : realSobolevRep w.val = Fourier.unitCircleLift hg_per :=
    (Continuous.ae_eq_iff_eq volume (continuous_realSobolevRep (by simpa using hs₂) w.mem)
      G_cont).mp hae_rep
  exact (congrFun h_eq (liftMap x)).trans (Fourier.unitCircleLift_coe hg_per x)

end RealFracSobolev

namespace PeriodicSobolev

/-- Spectral Sobolev mollifier `PeriodicSobolev 1 1 m₁ →L[ℝ] PeriodicSobolev 1 1 m₂`
acting on mode `k` by `mollifySymbol ε k`. -/
def mollifyL (ε : ℝ) (m₁ m₂ : ℕ) : PeriodicSobolev 1 1 m₁ →L[ℝ] PeriodicSobolev 1 1 m₂ :=
  RealFracSobolev.toPeriodicSobolev.comp
    ((RealFracSobolev.mollifyL ε (Nat.cast_nonneg m₂)).comp
      PeriodicSobolev.toRealFracSobolev)

private theorem toRealFracSobolev_mollifyL (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    (mollifyL ε m₁ m₂ u).toRealFracSobolev =
      RealFracSobolev.mollifyL ε (Nat.cast_nonneg m₂) u.toRealFracSobolev :=
  PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev _

private theorem mollifyL_coeff_pair (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (mollifyL ε m₁ m₂ u).val k = mollifySymbol ε k * torusCosCoeff u.val k ∧
      torusSinCoeff (mollifyL ε m₁ m₂ u).val k = mollifySymbol ε k * torusSinCoeff u.val k := by
  have h := congrArg (fun w : RealFracSobolev (Fin 1) m₂ ↦
      mFourierCoeff w.toFracSobolev.val k) (toRealFracSobolev_mollifyL ε m₁ m₂ u)
  rw [RealFracSobolev.mFourierCoeff_mollifyL, RealFracSobolev.val_toFracSobolev,
    RealFracSobolev.val_toFracSobolev, PeriodicSobolev.val_toRealFracSobolev,
    PeriodicSobolev.val_toRealFracSobolev, mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp,
    torusCosCoeff_periodicL2ToVolCLE, torusCosCoeff_periodicL2ToVolCLE,
    torusSinCoeff_periodicL2ToVolCLE, torusSinCoeff_periodicL2ToVolCLE] at h
  exact (complex_real_mul_iff _ _ _ _ _).1 h

/-- Cosine Fourier coefficient formula for `PeriodicSobolev.mollifyL`. -/
@[simp]
theorem torusCosCoeff_mollifyL (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (mollifyL ε m₁ m₂ u).val k = mollifySymbol ε k * torusCosCoeff u.val k :=
  (mollifyL_coeff_pair ε m₁ m₂ u k).1

/-- Sine Fourier coefficient formula for `PeriodicSobolev.mollifyL`. -/
@[simp]
theorem torusSinCoeff_mollifyL (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁)
    (k : Fin 1 → ℤ) :
    torusSinCoeff (mollifyL ε m₁ m₂ u).val k = mollifySymbol ε k * torusSinCoeff u.val k :=
  (mollifyL_coeff_pair ε m₁ m₂ u k).2

/-- Contraction bound `‖mollifyL ε m₁ m₂ u‖ ≤ ‖u‖` whenever `m₂ ≤ m₁`. -/
theorem norm_mollifyL_le {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) (ε : ℝ) (u : PeriodicSobolev 1 1 m₁) :
    ‖mollifyL ε m₁ m₂ u‖ ≤ ‖u‖ := by
  have hsq : ‖mollifyL ε m₁ m₂ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (mollifyL ε m₁ m₂ u))
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]
    have hm1 : mollifySymbol ε k ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_mollifySymbol_le_one ε k) 2
    have hpow : (1 + periodicFreqSq 1 k) ^ m₂ ≤ (1 + periodicFreqSq 1 k) ^ m₁ :=
      pow_le_pow_right₀ (one_le_one_add_periodicFreqSq 1 k) h
    have hsum_le : (mollifySymbol ε k * torusCosCoeff u.val k) ^ 2 +
          (mollifySymbol ε k * torusSinCoeff u.val k) ^ 2 ≤
        torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by
      rw [show (mollifySymbol ε k * torusCosCoeff u.val k) ^ 2 +
            (mollifySymbol ε k * torusSinCoeff u.val k) ^ 2 =
          mollifySymbol ε k ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) by ring]
      exact mul_le_of_le_one_left (by positivity) hm1
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hsum_le (by positivity)
      (mul_nonneg (by positivity) (pow_nonneg (by linarith [one_le_one_add_periodicFreqSq 1 k]) _))
  nlinarith [norm_nonneg (mollifyL ε m₁ m₂ u), norm_nonneg u]

/-- Strong convergence `mollifyL ε m m u → u` in `PeriodicSobolev 1 1 m` as `ε → 0⁺`. -/
theorem tendsto_mollifyL (m : ℕ) (u : PeriodicSobolev 1 1 m) :
    Tendsto (fun ε ↦ mollifyL ε m m u) (𝓝[>] 0) (𝓝 u) := by
  have hlim := (RealFracSobolev.toPeriodicSobolev (d := 1) (m := m)).continuous.tendsto _ |>.comp
    (RealFracSobolev.tendsto_mollifyL (Nat.cast_nonneg m) u.toRealFracSobolev)
  have hfun : (RealFracSobolev.toPeriodicSobolev (d := 1) (m := m)) ∘
      (fun ε ↦ RealFracSobolev.mollifyL ε (Nat.cast_nonneg m) u.toRealFracSobolev) =
      fun ε ↦ mollifyL ε m m u := funext fun ε ↦ rfl
  rw [hfun, RealFracSobolev.toPeriodicSobolev_toRealFracSobolev] at hlim
  exact hlim

/-- Compatibility of `PeriodicSobolev.mollifyL` with `PeriodicSobolev.toLower` on the output. -/
theorem toLower_mollifyL (ε : ℝ) (m₁ : ℕ) {m₂ m₃ : ℕ} (h : m₃ ≤ m₂)
    (u : PeriodicSobolev 1 1 m₁) :
    PeriodicSobolev.toLower h (mollifyL ε m₁ m₂ u) = mollifyL ε m₁ m₃ u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp only [PeriodicSobolev.val_toLower, torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]

/-- Compatibility of `PeriodicSobolev.mollifyL` with `PeriodicSobolev.toLower` on the input. -/
theorem mollifyL_toLower (ε : ℝ) {m₁ m₂ : ℕ} (m₃ : ℕ) (h : m₂ ≤ m₁)
    (u : PeriodicSobolev 1 1 m₁) :
    mollifyL ε m₂ m₃ (PeriodicSobolev.toLower h u) = mollifyL ε m₁ m₃ u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp only [PeriodicSobolev.val_toLower, torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]

/-- Commutativity of `PeriodicSobolev.mollifyL` with `PeriodicSobolev.derivL`. -/
theorem derivL_mollifyL (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 (m₁ + 1)) :
    PeriodicSobolev.derivL m₂ (mollifyL ε (m₁ + 1) (m₂ + 1) u) =
      mollifyL ε m₁ m₂ (PeriodicSobolev.derivL m₁ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_derivL, PeriodicSobolev.torusSinCoeff_derivL,
        torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]
      ring

/-- Commutativity of `PeriodicSobolev.mollifyL` with `PeriodicSobolev.helmholtzL`. -/
theorem helmholtzL_mollifyL (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 (m₁ + 2)) :
    PeriodicSobolev.helmholtzL m₂ (mollifyL ε (m₁ + 2) (m₂ + 2) u) =
      mollifyL ε m₁ m₂ (PeriodicSobolev.helmholtzL m₁ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_helmholtzL, PeriodicSobolev.torusSinCoeff_helmholtzL,
        torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]
      ring

/-- Commutativity of `PeriodicSobolev.mollifyL` with `PeriodicSobolev.helmholtzInvL`. -/
theorem helmholtzInvL_mollifyL (ε : ℝ) (m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    PeriodicSobolev.helmholtzInvL m₂ (mollifyL ε m₁ m₂ u) =
      mollifyL ε (m₁ + 2) (m₂ + 2) (PeriodicSobolev.helmholtzInvL m₁ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_helmholtzInvL,
        PeriodicSobolev.torusSinCoeff_helmholtzInvL,
        torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]
      ring

/-- Identification of `realSobolevRep` of `PeriodicSobolev.mollifyL` with
`realPeriodicMollify ε (periodicLift u.val)`. -/
theorem realSobolevRep_toRealFracSobolev_mollifyL {ε : ℝ} (hε : 0 < ε) (m₁ : ℕ) {m₂ : ℕ}
    (hm₂ : 1 ≤ m₂) (u : PeriodicSobolev 1 1 m₁) (x : ℝ) :
    realSobolevRep (mollifyL ε m₁ m₂ u).toRealFracSobolev.val (fun _ ↦ (x : UnitAddCircle)) =
      realPeriodicMollify ε (periodicLift u.val) x := by
  have hm₂' : (1 / 2 : ℝ) < (m₂ : ℝ) := by
    have : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
    linarith
  rw [toRealFracSobolev_mollifyL, RealFracSobolev.realSobolevRep_mollifyL hε hm₂']
  refine realPeriodicMollify_congr_ae ε ?_ x
  rw [PeriodicSobolev.val_toRealFracSobolev]
  exact (periodicLift_ae_eq_volLift u.val).symm

/-- Agreement of `realPeriodicMollify ε (periodicLift u.val)` and
`realPeriodicMollify ε (realSobolevRep u.toRealFracSobolev.val)` when `1 ≤ m`. -/
theorem realPeriodicMollify_periodicLift_eq_of_realSobolevRep (ε : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (u : PeriodicSobolev 1 1 m) (x : ℝ) :
    realPeriodicMollify ε (periodicLift u.val) x =
      realPeriodicMollify ε (fun y ↦ realSobolevRep u.toRealFracSobolev.val
        (fun _ ↦ (y : UnitAddCircle))) x := by
  have hm' : (1 / 2 : ℝ) < (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine realPeriodicMollify_congr_ae ε ?_ x
  have hae : (u.toRealFracSobolev.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      realSobolevRep u.toRealFracSobolev.val :=
    realSobolevRep_ae_eq (by simpa using hm') u.toRealFracSobolev.mem
  have hae' : ((periodicL2ToVolCLE 1 one_pos u.val : Lp ℝ 2 volume) :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] realSobolevRep u.toRealFracSobolev.val := by
    rwa [← PeriodicSobolev.val_toRealFracSobolev]
  exact (periodicLift_ae_eq_volLift u.val).trans (liftMap_ae_eq_of_ae hae')

/-- Classical derivative formula `deriv (J_ε u) = J_ε (derivL m u)` for `u : H^{m+1}`. -/
theorem deriv_realPeriodicMollify_periodicLift {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (u : PeriodicSobolev 1 1 (m + 1)) (x : ℝ) :
    deriv (realPeriodicMollify ε (periodicLift u.val)) x =
      realPeriodicMollify ε (periodicLift (PeriodicSobolev.derivL m u).val) x := by
  let w₂ : PeriodicSobolev 1 1 (1 + 1) := mollifyL ε (m + 1) (1 + 1) u
  let W : RealFracSobolev (Fin 1) (((1 : ℕ) : ℝ) + 1) :=
    RealFracSobolev.toLower (Nat.cast_succ 1).ge w₂.toRealFracSobolev
  have hfun : (fun t : ℝ ↦ realSobolevRep W.val (fun _ ↦ (t : UnitAddCircle))) =
      realPeriodicMollify ε (periodicLift u.val) := funext fun t ↦ by
    dsimp only [W]
    rw [RealFracSobolev.val_toLower]
    exact realSobolevRep_toRealFracSobolev_mollifyL hε (m + 1) (by omega : 1 ≤ 1 + 1) u t
  have hdrv := (RealFracSobolev.hasDerivAt_realSobolevRep (s := ((1 : ℕ) : ℝ))
    (by norm_num : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ)) W x).deriv
  rw [hfun] at hdrv
  rw [hdrv, ← PeriodicSobolev.toRealFracSobolev_derivL w₂, derivL_mollifyL ε m 1 u]
  exact realSobolevRep_toRealFracSobolev_mollifyL hε m le_rfl (PeriodicSobolev.derivL m u) x

/-- Inner-product self-adjointness `⟪mollifyL ε m m u, v⟫_ℝ = ⟪u, mollifyL ε m m v⟫_ℝ`. -/
theorem inner_mollifyL (ε : ℝ) (m : ℕ) (u v : PeriodicSobolev 1 1 m) :
    ⟪mollifyL ε m m u, v⟫_ℝ = ⟪u, mollifyL ε m m v⟫_ℝ := by
  have h1 := PeriodicSobolev.hasSum_inner (mollifyL ε m m u) v
  have h2 : HasSum (fun k : Fin 1 → ℤ ↦
      (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
        (torusCosCoeff (mollifyL ε m m u).val k * torusCosCoeff v.val k +
          torusSinCoeff (mollifyL ε m m u).val k * torusSinCoeff v.val k))
      ⟪u, mollifyL ε m m v⟫_ℝ := by
    refine (PeriodicSobolev.hasSum_inner u (mollifyL ε m m v)).congr_fun fun k ↦ ?_
    simp only [torusCosCoeff_mollifyL, torusSinCoeff_mollifyL]; ring
  exact h1.unique h2

/-- Quantitative `O(ε)` mollifier approximation error losing one derivative (`0 < ε`). -/
theorem norm_mollifyL_sub_toLower_le_one {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    (u : PeriodicSobolev 1 1 (m + 1)) :
    ‖mollifyL ε (m + 1) m u - PeriodicSobolev.toLower (Nat.le_succ m) u‖ ≤ ε * ‖u‖ := by
  have hsq : ‖mollifyL ε (m + 1) m u - PeriodicSobolev.toLower (Nat.le_succ m) u‖ ^ 2 ≤
      (ε * ‖u‖) ^ 2 := by
    let d := mollifyL ε (m + 1) m u - PeriodicSobolev.toLower (Nat.le_succ m) u
    have h1 := PeriodicSobolev.hasSum_norm_sq d
    have h2 := (PeriodicSobolev.hasSum_norm_sq u).mul_left (ε ^ 2)
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) h1 h2
    have hd_cos : torusCosCoeff d.val k = -(1 - mollifySymbol ε k) * torusCosCoeff u.val k := by
      dsimp only [d]; rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic one_pos,
        torusCosCoeff_mollifyL, PeriodicSobolev.val_toLower]; ring
    have hd_sin : torusSinCoeff d.val k = -(1 - mollifySymbol ε k) * torusSinCoeff u.val k := by
      dsimp only [d]; rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic one_pos,
        torusSinCoeff_mollifyL, PeriodicSobolev.val_toLower]; ring
    rw [hd_cos, hd_sin]
    have hsym_sq : (1 - mollifySymbol ε k) ^ 2 ≤ (2 * Real.pi * (k 0 : ℝ)) ^ 2 * ε ^ 2 := by
      calc (1 - mollifySymbol ε k) ^ 2
          ≤ (|2 * Real.pi * (k 0 : ℝ)| * ε) ^ 2 :=
            pow_le_pow_left₀ (zero_le_one_sub_mollifySymbol ε k)
              (one_sub_mollifySymbol_le_linear hε k) 2
        _ = (2 * Real.pi * (k 0 : ℝ)) ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]
    have hfreq : (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≤ 1 + periodicFreqSq 1 k := by
      rw [periodicFreqSq_def, Fin.sum_univ_one, div_one]; linarith
    have hbase : 0 ≤ (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      have := one_le_one_add_periodicFreqSq 1 k
      positivity
    calc (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
          ((-(1 - mollifySymbol ε k) * torusCosCoeff u.val k) ^ 2 +
            (-(1 - mollifySymbol ε k) * torusSinCoeff u.val k) ^ 2)
        = ((1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) *
            (1 - mollifySymbol ε k) ^ 2 := by ring
      _ ≤ ((1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) *
            ((1 + periodicFreqSq 1 k) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left (hsym_sq.trans (mul_le_mul_of_nonneg_right hfreq (sq_nonneg ε)))
            hbase
      _ = ε ^ 2 * ((1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ (m + 1) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
          rw [pow_succ]; ring
  nlinarith [norm_nonneg (mollifyL ε (m + 1) m u - PeriodicSobolev.toLower (Nat.le_succ m) u),
    norm_nonneg u, mul_nonneg hε.le (norm_nonneg u)]

/-- Quantitative `O(ε^2)` mollifier approximation error losing two derivatives (`0 < ε`). -/
theorem norm_mollifyL_sub_toLower_le_two {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    (u : PeriodicSobolev 1 1 (m + 2)) :
    ‖mollifyL ε (m + 2) m u - PeriodicSobolev.toLower (Nat.le_add_right m 2) u‖ ≤
      (1 / 2) * ε ^ 2 * ‖u‖ := by
  have hsq : ‖mollifyL ε (m + 2) m u - PeriodicSobolev.toLower (Nat.le_add_right m 2) u‖ ^ 2 ≤
      ((1 / 2) * ε ^ 2 * ‖u‖) ^ 2 := by
    let d := mollifyL ε (m + 2) m u - PeriodicSobolev.toLower (Nat.le_add_right m 2) u
    have h1 := PeriodicSobolev.hasSum_norm_sq d
    have h2 := (PeriodicSobolev.hasSum_norm_sq u).mul_left (((1 / 2 : ℝ) * ε ^ 2) ^ 2)
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) h1 h2
    have hd_cos : torusCosCoeff d.val k = -(1 - mollifySymbol ε k) * torusCosCoeff u.val k := by
      dsimp only [d]; rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic one_pos,
        torusCosCoeff_mollifyL, PeriodicSobolev.val_toLower]; ring
    have hd_sin : torusSinCoeff d.val k = -(1 - mollifySymbol ε k) * torusSinCoeff u.val k := by
      dsimp only [d]; rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic one_pos,
        torusSinCoeff_mollifyL, PeriodicSobolev.val_toLower]; ring
    rw [hd_cos, hd_sin]
    have hsym_sq : (1 - mollifySymbol ε k) ^ 2 ≤
        ((2 * Real.pi * (k 0 : ℝ)) ^ 2) ^ 2 * ((1 / 2 : ℝ) * ε ^ 2) ^ 2 := by
      calc (1 - mollifySymbol ε k) ^ 2
          ≤ ((1 / 2 : ℝ) * (2 * Real.pi * (k 0 : ℝ) * ε) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (zero_le_one_sub_mollifySymbol ε k)
              (one_sub_mollifySymbol_le_sq hε k) 2
        _ = ((2 * Real.pi * (k 0 : ℝ)) ^ 2) ^ 2 * ((1 / 2 : ℝ) * ε ^ 2) ^ 2 := by ring
    have hfreq2 : ((2 * Real.pi * (k 0 : ℝ)) ^ 2) ^ 2 ≤ (1 + periodicFreqSq 1 k) ^ 2 := by
      have hfreq : (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≤ 1 + periodicFreqSq 1 k := by
        rw [periodicFreqSq_def, Fin.sum_univ_one, div_one]; linarith
      exact pow_le_pow_left₀ (sq_nonneg _) hfreq 2
    have hbase : 0 ≤ (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      have := one_le_one_add_periodicFreqSq 1 k
      positivity
    calc (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
          ((-(1 - mollifySymbol ε k) * torusCosCoeff u.val k) ^ 2 +
            (-(1 - mollifySymbol ε k) * torusSinCoeff u.val k) ^ 2)
        = ((1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) *
            (1 - mollifySymbol ε k) ^ 2 := by ring
      _ ≤ ((1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) *
            ((1 + periodicFreqSq 1 k) ^ 2 * ((1 / 2 : ℝ) * ε ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hsym_sq.trans (mul_le_mul_of_nonneg_right hfreq2 (sq_nonneg _))) hbase
      _ = ((1 / 2 : ℝ) * ε ^ 2) ^ 2 * ((1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ (m + 2) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
          rw [pow_add]; ring
  nlinarith [norm_nonneg (mollifyL ε (m + 2) m u -
      PeriodicSobolev.toLower (Nat.le_add_right m 2) u),
    norm_nonneg u, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ε))
      (norm_nonneg u)]

/-- Sobolev log-convexity interpolation inequality:
`‖u‖_{H^{m+1}}^2 ≤ ‖u‖_{H^m} ‖u‖_{H^{m+2}}`. -/
theorem norm_sq_toLower_le_mul (m : ℕ) (u : PeriodicSobolev 1 1 (m + 2)) :
    ‖PeriodicSobolev.toLower (Nat.le_succ (m + 1)) u‖ ^ 2 ≤
      ‖PeriodicSobolev.toLower (Nat.le_add_right m 2) u‖ * ‖u‖ := by
  let u0 := PeriodicSobolev.toLower (Nat.le_add_right m 2) u
  let u1 := PeriodicSobolev.toLower (Nat.le_succ (m + 1)) u
  let A : ℝ := ‖u0‖ ^ 2
  let B : ℝ := ‖u1‖ ^ 2
  let C : ℝ := ‖u‖ ^ 2
  have hA_hs : HasSum (fun k : Fin 1 → ℤ ↦
      (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) A := by
    simpa only [u0, PeriodicSobolev.val_toLower] using PeriodicSobolev.hasSum_norm_sq u0
  have hB_hs : HasSum (fun k : Fin 1 → ℤ ↦
      (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ (m + 1) *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) B := by
    simpa only [u1, PeriodicSobolev.val_toLower] using PeriodicSobolev.hasSum_norm_sq u1
  have hC_hs := PeriodicSobolev.hasSum_norm_sq u
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hsum : HasSum (fun k : Fin 1 → ℤ ↦
        (1 : ℝ) ^ 1 * (1 + periodicFreqSq 1 k) ^ m * (t + (1 + periodicFreqSq 1 k)) ^ 2 *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
        (t ^ 2 * A + 2 * t * B + C) := by
      have htot := ((hA_hs.mul_left (t ^ 2)).add (hB_hs.mul_left (2 * t))).add hC_hs
      refine htot.congr_fun fun k ↦ ?_
      rw [pow_succ _ m, pow_add _ m 2]
      ring
    exact hsum.nonneg fun k ↦ by
      have := one_le_one_add_periodicFreqSq 1 k
      positivity
  have hB2_le : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le (sq_nonneg ‖u0‖) with hA | hA
    · change 0 = A at hA
      have hA0 : A = 0 := hA.symm
      by_cases hB : B = 0
      · rw [hA0, hB]; norm_num
      · have ht := hquad (-(C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_add,
          (show 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) by field_simp [hB])] at ht
        linarith
    · change 0 < A at hA
      have ht := hquad (-B / A)
      rw [(show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A by
          field_simp [hA.ne']; ring), sub_nonneg, div_le_iff₀ hA] at ht
      linarith
  have hsq : (‖u1‖ ^ 2) ^ 2 ≤ (‖u0‖ * ‖u‖) ^ 2 := by
    simpa [A, B, C, mul_pow] using hB2_le
  rw [sq_le_sq, abs_of_nonneg (sq_nonneg ‖u1‖),
    abs_of_nonneg (mul_nonneg (norm_nonneg u0) (norm_nonneg u))] at hsq
  exact hsq

/-- Specialization of `norm_sq_toLower_le_mul` to `H^1`, `H^2`, `H^3`:
`‖u‖_{H^2}^2 ≤ ‖u‖_{H^1} ‖u‖_{H^3}`. -/
theorem norm_sq_toLower_two_le_one_mul_three (u : PeriodicSobolev 1 1 3) :
    ‖PeriodicSobolev.toLower (by omega : 2 ≤ 3) u‖ ^ 2 ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) u‖ * ‖u‖ :=
  norm_sq_toLower_le_mul 1 u

end PeriodicSobolev

/-! ### 3. Concrete Witness on the Fundamental Cosine Mode -/

section Witnesses

/-- Concrete verification of `periodicMollifyKernel`, `realPeriodicMollify` on `cos (2π y)`,
contraction of `RealFracSobolev.mollifyL`, and exact multiplier action on `cosWave`. -/
theorem witness_realPeriodicMollify_cos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ periodicMollifyKernel ε x ∧
      (∫ y in (-ε)..ε, periodicMollifyKernel ε y = 1) ∧
      realPeriodicMollify ε (fun y ↦ Real.cos (2 * Real.pi * y)) x =
        mollifySymbol ε (fun _ ↦ 1) * Real.cos (2 * Real.pi * x) ∧
      ‖RealFracSobolev.mollifyL ε (zero_le_one : (0 : ℝ) ≤ 1)
          (RealFracSobolev.cosWave 1 (fun _ : Fin 1 ↦ (1 : ℤ)))‖ ≤ 1 ∧
      RealFracSobolev.mollifyL ε (zero_le_one : (0 : ℝ) ≤ 1)
          (RealFracSobolev.cosWave 1 (fun _ : Fin 1 ↦ (1 : ℤ))) =
        mollifySymbol ε (fun _ ↦ 1) •
          RealFracSobolev.cosWave 1 (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  let cw := RealFracSobolev.cosWave 1 k₁
  have hcos : realPeriodicMollify ε (fun y ↦ Real.cos (2 * Real.pi * y)) x =
      mollifySymbol ε k₁ * Real.cos (2 * Real.pi * x) := by
    simpa [k₁] using realPeriodicMollify_cos_mode hε k₁ x
  have hnorm_cw : ‖cw‖ = 1 := by
    simpa [cw, k₁] using RealFracSobolev.norm_cosWave_one 1
  have hcontr : ‖RealFracSobolev.mollifyL ε (zero_le_one : (0 : ℝ) ≤ 1) cw‖ ≤ 1 :=
    (RealFracSobolev.norm_mollifyL_le_of_le ε zero_le_one le_rfl cw).trans_eq hnorm_cw
  have heq : RealFracSobolev.mollifyL ε (zero_le_one : (0 : ℝ) ≤ 1) cw =
      mollifySymbol ε k₁ • cw := by
    refine RealFracSobolev.eq_of_mFourierCoeff_eq fun n ↦ ?_
    have hsmul : (mollifySymbol ε k₁ • cw).toFracSobolev =
        mollifySymbol ε k₁ • cw.toFracSobolev := map_smul _ _ _
    have hsmul_val : (mollifySymbol ε k₁ • cw).toFracSobolev.val =
        (mollifySymbol ε k₁ : ℂ) • cw.toFracSobolev.val := by
      rw [hsmul]; rfl
    rw [RealFracSobolev.mFourierCoeff_mollifyL, hsmul_val,
      mFourierCoeff_congr_ae (Lp.coeFn_smul (mollifySymbol ε k₁ : ℂ) cw.toFracSobolev.val),
      mFourierCoeff_smul, smul_eq_mul]
    simp only [cw, RealFracSobolev.mFourierCoeff_cosWave]
    by_cases h1 : n = k₁
    · subst h1; simp
    · by_cases h2 : n = -k₁
      · subst h2; simp
      · simp [h1, h2]
  exact ⟨periodicMollifyKernel_nonneg ε x, intervalIntegral_periodicMollifyKernel hε,
    hcos, hcontr, heq⟩

end Witnesses

end UnitAddTorus
