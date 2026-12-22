module

public import PaperLib.Analysis.HarmonicAnalysis.LacunaryTrig
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.Floor

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.Reduction
import PaperLib.Probability.Independence.DyadicPeriodicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaposhkin's Quantitative Berry–Esseen Theorem for Weighted Dyadic Trigonometric Sums

This module proves Gaposhkin's (1966) quantitative central limit theorem for weighted base-`2`
lacunary trigonometric sums with arbitrary real weights and arbitrary phase shift, together with
cumulative distribution, Gaussian tail, dyadic-cell periodicity invariance, and `[Nontrivial]`
non-vacuity consequences.

## Main declarations

* `ProbabilityTheory.dyadicTrigSum`, `ProbabilityTheory.dyadicCosSum`,
  `ProbabilityTheory.dyadicSinSum`, `ProbabilityTheory.gaposhkinDyadicConst`: phase-general,
  cosine, and sine weighted dyadic trigonometric sums and the explicit Berry–Esseen constant `1250`.
* `ProbabilityTheory.integral_unitInterval_dyadicTrigSum_eq_zero`,
  `ProbabilityTheory.integral_unitInterval_dyadicTrigSum_sq`,
  `ProbabilityTheory.integral_unitInterval_dyadicTrigSum_pow_four_le`,
  `ProbabilityTheory.abs_dyadicTrigSum_sub_le`: zero-mean, `L²` isometry, `L⁴` Khintchine bound,
  and Lipschitz regularity.
* `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_le_rpow_one_third`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_Icc_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dyadicCosSum_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dyadicSinSum_le`: quantitative Kolmogorov–Smirnov
  Berry–Esseen bounds on `(unitInterval, volume)`.
* `ProbabilityTheory.abs_volumeReal_Ioo_dyadicCosSum_lt_sub_cdf_le`,
  `ProbabilityTheory.sSup_abs_volumeReal_Ioo_dyadicCosSum_lt_sub_cdf_le`,
  `ProbabilityTheory.abs_volumeReal_Ioo_dyadicSinSum_lt_sub_cdf_le`,
  `ProbabilityTheory.abs_volumeReal_Icc_dyadicTrigSum_ge_sub_gaussianQ_le`,
  `ProbabilityTheory.volumeReal_Icc_abs_dyadicTrigSum_gt_le`: CDF and tail bounds on `(0, 1)` and
  `[0, 1]`.
* `ProbabilityTheory.two_pow_mul_volumeReal_dyadicCell_dyadicTrigSum`,
  `ProbabilityTheory.volumeReal_Icc_zero_inv_two_pow_dyadicTrigSum`,
  `ProbabilityTheory.volumeReal_dyadicCell_abs_dyadicTrigSum_gt_le`,
  `ProbabilityTheory.volumeReal_dyadicCell_dyadicCosSum_ge_ge`,
  `ProbabilityTheory.exists_dyadicTrigBerryEsseen_witness`: dyadic-cell periodicity invariance,
  local cell Berry–Esseen bounds, and `[Nontrivial]` witness.

## References

* Christoph Aistleitner, Lorenz Frühwirth, Joscha Prochno, *Diophantine conditions in the law of
  the iterated logarithm for lacunary systems*, arXiv:2310.20257 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval
namespace ProbabilityTheory

/-! ### 1. Weighted Dyadic Trigonometric Sums and `L²`–`L⁴`–Lipschitz Estimates -/

/-- Phase-shifted weighted dyadic trigonometric sum `√2 * ∑ k ∈ s, c k * cos(2π 2^k x + φ)`. -/
def dyadicTrigSum (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * ∑ k ∈ s, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ)

/-- Function-level unfolding identity for `ProbabilityTheory.dyadicTrigSum`. -/
theorem dyadicTrigSum_def (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) :
    dyadicTrigSum c φ s =
      fun x ↦ Real.sqrt 2 * ∑ k ∈ s, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ) := by rfl

@[grind =] theorem dyadicTrigSum_apply (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) (x : ℝ) :
    dyadicTrigSum c φ s x =
      Real.sqrt 2 * ∑ k ∈ s, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ) := by rfl

@[simp, grind =] theorem dyadicTrigSum_empty (c : ℕ → ℝ) (φ : ℝ) (x : ℝ) :
    dyadicTrigSum c φ ∅ x = 0 := by simp [dyadicTrigSum_apply]

/-- Weighted dyadic cosine sum `√2 * ∑ k ∈ s, c k * cos(2π 2^k x)` on `ℝ`. -/
def dyadicCosSum (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * ∑ k ∈ s, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x)

/-- Function-level unfolding identity for `ProbabilityTheory.dyadicCosSum`. -/
theorem dyadicCosSum_def (c : ℕ → ℝ) (s : Finset ℕ) :
    dyadicCosSum c s =
      fun x ↦ Real.sqrt 2 * ∑ k ∈ s, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x) := by rfl

@[grind =] theorem dyadicCosSum_apply (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    dyadicCosSum c s x =
      Real.sqrt 2 * ∑ k ∈ s, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x) := by rfl

@[simp, grind =] theorem dyadicCosSum_empty (c : ℕ → ℝ) (x : ℝ) : dyadicCosSum c ∅ x = 0 := by
  simp [dyadicCosSum_apply]

/-- Weighted dyadic sine sum `√2 * ∑ k ∈ s, c k * sin(2π 2^k x)` on `ℝ`. -/
def dyadicSinSum (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * ∑ k ∈ s, c k * Real.sin (2 * Real.pi * (2 : ℝ) ^ k * x)

/-- Function-level unfolding identity for `ProbabilityTheory.dyadicSinSum`. -/
theorem dyadicSinSum_def (c : ℕ → ℝ) (s : Finset ℕ) :
    dyadicSinSum c s =
      fun x ↦ Real.sqrt 2 * ∑ k ∈ s, c k * Real.sin (2 * Real.pi * (2 : ℝ) ^ k * x) := by rfl

@[grind =] theorem dyadicSinSum_apply (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    dyadicSinSum c s x =
      Real.sqrt 2 * ∑ k ∈ s, c k * Real.sin (2 * Real.pi * (2 : ℝ) ^ k * x) := by rfl

@[simp, grind =] theorem dyadicSinSum_empty (c : ℕ → ℝ) (x : ℝ) : dyadicSinSum c ∅ x = 0 := by
  simp [dyadicSinSum_apply]

@[simp, grind =] theorem dyadicTrigSum_zero_phase (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    dyadicTrigSum c 0 s x = dyadicCosSum c s x := by simp [dyadicTrigSum_apply, dyadicCosSum_apply]

@[simp, grind =] theorem dyadicTrigSum_neg_pi_div_two (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    dyadicTrigSum c (-(Real.pi / 2)) s x = dyadicSinSum c s x := by
  simp only [dyadicTrigSum_apply, dyadicSinSum_apply, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]

/-- On `Finset.Icc 1 N`, `dyadicCosSum` equals `√2` times `MeasureTheory.lacunaryCos2`. -/
theorem dyadicCosSum_Icc_eq_sqrt_two_mul_lacunaryCos2 (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    dyadicCosSum c (Finset.Icc 1 N) x = Real.sqrt 2 * MeasureTheory.lacunaryCos2 c N x := by
  rw [dyadicCosSum_apply, MeasureTheory.lacunaryCos2_def]

/-- On `Finset.Icc 1 N`, `dyadicSinSum` equals `√2` times `MeasureTheory.lacunarySin2`. -/
theorem dyadicSinSum_Icc_eq_sqrt_two_mul_lacunarySin2 (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    dyadicSinSum c (Finset.Icc 1 N) x = Real.sqrt 2 * MeasureTheory.lacunarySin2 c N x := by
  rw [dyadicSinSum_apply, MeasureTheory.lacunarySin2_def]

/-- Every `dyadicTrigSum c φ s` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_dyadicTrigSum (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) :
    Continuous (dyadicTrigSum c φ s) := by rw [dyadicTrigSum_def]; fun_prop

/-- Every `dyadicTrigSum c φ s` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_dyadicTrigSum (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) :
    Measurable (dyadicTrigSum c φ s) := (continuous_dyadicTrigSum c φ s).measurable

/-- Every `dyadicCosSum c s` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_dyadicCosSum (c : ℕ → ℝ) (s : Finset ℕ) :
    Continuous (dyadicCosSum c s) := by rw [dyadicCosSum_def]; fun_prop

/-- Every `dyadicCosSum c s` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_dyadicCosSum (c : ℕ → ℝ) (s : Finset ℕ) :
    Measurable (dyadicCosSum c s) := (continuous_dyadicCosSum c s).measurable

/-- Every `dyadicSinSum c s` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_dyadicSinSum (c : ℕ → ℝ) (s : Finset ℕ) :
    Continuous (dyadicSinSum c s) := by rw [dyadicSinSum_def]; fun_prop

/-- Every `dyadicSinSum c s` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_dyadicSinSum (c : ℕ → ℝ) (s : Finset ℕ) :
    Measurable (dyadicSinSum c s) := (continuous_dyadicSinSum c s).measurable

/-- If `m ≤ k` for every `k ∈ s`, then `dyadicTrigSum c φ s` is `(2 ^ m)⁻¹`-periodic on `ℝ`. -/
theorem periodic_dyadicTrigSum_of_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ} {m : ℕ}
    (hm : ∀ k ∈ s, m ≤ k) : Function.Periodic (dyadicTrigSum c φ s) (((2 : ℝ) ^ m)⁻¹) := by
  intro x; simp only [dyadicTrigSum_apply]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : (2 : ℝ) ^ k * ((2 : ℝ) ^ m)⁻¹ = ((2 ^ (k - m) : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - m) * (2 : ℝ) ^ m by
      rw [← pow_add, Nat.sub_add_cancel (hm k hk)],
      mul_inv_cancel_right₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  congr 1; rw [show 2 * Real.pi * (2 : ℝ) ^ k * (x + ((2 : ℝ) ^ m)⁻¹) + φ =
    (2 * Real.pi * (2 : ℝ) ^ k * x + φ) +
      ((2 : ℝ) ^ k * ((2 : ℝ) ^ m)⁻¹) * (2 * Real.pi) by ring, hpow]
  exact Real.cos_periodic.nat_mul (2 ^ (k - m)) _

/-- Every `dyadicTrigSum c φ s` is `1`-periodic on `ℝ`. -/
theorem periodic_one_dyadicTrigSum (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) :
    Function.Periodic (dyadicTrigSum c φ s) 1 := by
  simpa using periodic_dyadicTrigSum_of_le (c := c) (φ := φ) (s := s) (m := 0) fun _ _ ↦ by omega

private lemma integral_cos_two_pi_int_add_zero_one (n : ℤ) (ψ : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x + ψ) =
      if n = 0 then Real.cos ψ else 0 := by
  split_ifs with hn
  · subst hn; simp
  · set ω : ℝ := 2 * Real.pi * (n : ℝ)
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y + ψ) / ω) (Real.cos (ω * x + ψ)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ ω * y + ψ) ω x := by
        simpa using ((hasDerivAt_id x).const_mul ω).add_const ψ
      exact ((Real.hasDerivAt_sin (ω * x + ψ)).comp x h1).div_const ω |>.congr_deriv
        (mul_div_cancel_right₀ _ hω)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      show ω * 1 + ψ = (ω * 0 + ψ) + (n : ℝ) * (2 * Real.pi) by dsimp [ω]; ring,
      Real.sin_add_int_mul_two_pi _ n, sub_self]

/-- Every `dyadicTrigSum c φ s` has mean `0` on `(unitInterval, volume)`. -/
theorem integral_unitInterval_dyadicTrigSum_eq_zero (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) :
    ∫ x : I, dyadicTrigSum c φ s (x : ℝ) = 0 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (dyadicTrigSum c φ s), dyadicTrigSum_def,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
  suffices ∑ k ∈ s, ∫ x in (0 : ℝ)..1, c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ) = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcos := integral_cos_two_pi_int_add_zero_one ((2 : ℤ) ^ k) φ
  simp only [pow_ne_zero k (by decide : (2 : ℤ) ≠ 0), ↓reduceIte, Int.cast_pow, Int.cast_ofNat]
    at hcos
  rw [intervalIntegral.integral_const_mul, hcos, mul_zero]

/-- Exact `L²(unitInterval)` isometry for `dyadicTrigSum c φ s` for every finite index set `s`. -/
theorem integral_unitInterval_dyadicTrigSum_sq (c : ℕ → ℝ) (φ : ℝ) (s : Finset ℕ) :
    ∫ x : I, (dyadicTrigSum c φ s (x : ℝ)) ^ 2 = ∑ k ∈ s, (c k) ^ 2 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun t ↦ (dyadicTrigSum c φ s t) ^ 2)]
  have hpair : ∀ j ∈ s, ∀ k ∈ s,
      ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (2 : ℝ) ^ j * x + φ) *
        Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ) = if j = k then 1 / 2 else 0 :=
    fun j _ k _ ↦ by
      have hadd_ne : (2 : ℤ) ^ j + (2 : ℤ) ^ k ≠ 0 := by positivity
      have hsub_eq : ((2 : ℤ) ^ j - (2 : ℤ) ^ k = 0) ↔ j = k := by
        refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
        have hnat : 2 ^ j = 2 ^ k := by exact_mod_cast sub_eq_zero.mp h
        exact Nat.pow_right_injective (by norm_num) hnat
      have hfun : (fun x : ℝ ↦ Real.cos (2 * Real.pi * (2 : ℝ) ^ j * x + φ) *
          Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ)) = fun x : ℝ ↦ (1 / 2 : ℝ) *
            (Real.cos (2 * Real.pi * (((2 : ℤ) ^ j - (2 : ℤ) ^ k : ℤ) : ℝ) * x + 0) +
             Real.cos (2 * Real.pi * (((2 : ℤ) ^ j + (2 : ℤ) ^ k : ℤ) : ℝ) * x + 2 * φ)) := by
        ext x
        have h1 := Real.cos_sub (2 * Real.pi * (2 : ℝ) ^ j * x + φ)
          (2 * Real.pi * (2 : ℝ) ^ k * x + φ)
        have h2 := Real.cos_add (2 * Real.pi * (2 : ℝ) ^ j * x + φ)
          (2 * Real.pi * (2 : ℝ) ^ k * x + φ)
        push_cast
        rw [show (2 * Real.pi * (2 : ℝ) ^ j * x + φ) - (2 * Real.pi * (2 : ℝ) ^ k * x + φ) =
          2 * Real.pi * ((2 : ℝ) ^ j - (2 : ℝ) ^ k) * x + 0 by ring] at h1
        rw [show (2 * Real.pi * (2 : ℝ) ^ j * x + φ) + (2 * Real.pi * (2 : ℝ) ^ k * x + φ) =
          2 * Real.pi * ((2 : ℝ) ^ j + (2 : ℝ) ^ k) * x + 2 * φ by ring] at h2
        linarith
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
          ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        integral_cos_two_pi_int_add_zero_one, integral_cos_two_pi_int_add_zero_one]
      simp only [hadd_ne, ↓reduceIte, add_zero, hsub_eq, Real.cos_zero]
      split_ifs <;> ring
  rw [show (fun x : ℝ ↦ (dyadicTrigSum c φ s x) ^ 2) =
      fun x : ℝ ↦ 2 * ∑ j ∈ s, ∑ k ∈ s, (c j * c k) *
        (Real.cos (2 * Real.pi * (2 : ℝ) ^ j * x + φ) *
          Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ)) by
      ext x; rw [dyadicTrigSum_apply, mul_pow, Real.sq_sqrt zero_le_two, sq, Finset.sum_mul]
      congr 1; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [intervalIntegral.integral_const_mul, hpair j hj k hk],
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (fun h ↦ absurd hj h)]
  simp [sq]; ring

/-- `L⁴(unitInterval)` Khintchine-type upper bound for `dyadicTrigSum c φ s` (`∀ k ∈ s, 1 ≤ k`). -/
theorem integral_unitInterval_dyadicTrigSum_pow_four_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, 1 ≤ k) :
    ∫ x : I, (dyadicTrigSum c φ s (x : ℝ)) ^ 4 ≤ 96 * (∑ k ∈ s, (c k) ^ 2) ^ 2 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun t ↦ (dyadicTrigSum c φ s t) ^ 4)]
  classical
  let N : ℕ := s.sup id
  let c' : ℕ → ℝ := fun k ↦ if k ∈ s then c k else 0
  have hsub : s ⊆ Finset.Icc 1 N := fun k hk ↦
    Finset.mem_Icc.mpr ⟨hs k hk, Finset.le_sup (f := id) hk⟩
  have hsum_eq (g : ℕ → ℝ) : ∑ k ∈ s, c k * g k = ∑ k ∈ Finset.Icc 1 N, c' k * g k := by
    rw [← Finset.sum_subset hsub (fun k _ hks ↦ by simp [c', hks])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  have hsq_eq : ∑ k ∈ Finset.Icc 1 N, (c' k) ^ 2 = ∑ k ∈ s, (c k) ^ 2 := by
    rw [← Finset.sum_subset hsub (fun k _ hks ↦ by simp [c', hks])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  have hpt (x : ℝ) : (dyadicTrigSum c φ s x) ^ 4 ≤
      8 * ((MeasureTheory.lacunaryCos2 c' N x) ^ 4 +
        (MeasureTheory.lacunarySin2 c' N x) ^ 4) := by
    have hdecomp : dyadicTrigSum c φ s x =
        Real.sqrt 2 * (Real.cos φ * MeasureTheory.lacunaryCos2 c' N x -
          Real.sin φ * MeasureTheory.lacunarySin2 c' N x) := by
      rw [dyadicTrigSum_apply, MeasureTheory.lacunaryCos2_def, MeasureTheory.lacunarySin2_def,
        ← hsum_eq, ← hsum_eq]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.cos_add]; ring
    rw [hdecomp]
    set u := MeasureTheory.lacunaryCos2 c' N x; set v := MeasureTheory.lacunarySin2 c' N x
    have hcs : (Real.cos φ * u - Real.sin φ * v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
      have h1 : (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (u ^ 2 + v ^ 2) -
          (Real.cos φ * u - Real.sin φ * v) ^ 2 = (Real.sin φ * u + Real.cos φ * v) ^ 2 := by ring
      rw [Real.cos_sq_add_sin_sq, one_mul] at h1
      linarith [sq_nonneg (Real.sin φ * u + Real.cos φ * v)]
    have hsq4 : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
      norm_num
    have hpow2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
    rw [mul_pow, hsq4, show (Real.cos φ * u - Real.sin φ * v) ^ 4 =
      ((Real.cos φ * u - Real.sin φ * v) ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun x _ ↦ hpt x
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)] at hmono
  have hc4 := MeasureTheory.integral_lacunaryCos2_pow_four_le c' N
  have hs4 := MeasureTheory.integral_lacunarySin2_pow_four_le c' N
  rw [hsq_eq] at hc4 hs4; linarith

/-- Global Lipschitz bound for `dyadicTrigSum c φ (Finset.Icc a b)` under `|c k| ≤ Λ`. -/
theorem abs_dyadicTrigSum_sub_le {c : ℕ → ℝ} {φ : ℝ} {a b : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc : ∀ k ∈ Finset.Icc a b, |c k| ≤ Λ) (x y : ℝ) :
    |dyadicTrigSum c φ (Finset.Icc a b) x - dyadicTrigSum c φ (Finset.Icc a b) y| ≤
      12 * Λ * (2 : ℝ) ^ (b + 1) * |x - y| := by
  have hgeom : ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (b + 1) := by
    have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    have hg (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    linarith [hg (b + 1)]
  rw [dyadicTrigSum_apply, dyadicTrigSum_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2), ← Finset.sum_sub_distrib]
  have hsum_le : |∑ k ∈ Finset.Icc a b,
      (c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ) -
        c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * y + φ))| ≤
      ∑ k ∈ Finset.Icc a b, Λ * (2 * Real.pi) * |x - y| * (2 : ℝ) ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [← mul_sub, abs_mul]
    have hcos_lip := (Real.abs_cos_sub_cos_le
      (2 * Real.pi * (2 : ℝ) ^ k * x + φ) (2 * Real.pi * (2 : ℝ) ^ k * y + φ)).trans_eq
      (by rw [show (2 * Real.pi * (2 : ℝ) ^ k * x + φ) - (2 * Real.pi * (2 : ℝ) ^ k * y + φ) =
        (2 * Real.pi * (2 : ℝ) ^ k) * (x - y) by ring, abs_mul, abs_of_pos (by positivity)])
    exact (mul_le_mul (hc k hk) hcos_lip (abs_nonneg _) hΛ).trans_eq (by ring)
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by positivity)).mpr (by norm_num)
  have hconst : Real.sqrt 2 * (Λ * (2 * Real.pi)) ≤ 12 * Λ := by
    have h0 : Real.sqrt 2 * (2 * Real.pi) ≤ 12 := by
      nlinarith [Real.sqrt_nonneg 2, Real.pi_pos, Real.pi_lt_four]
    rw [show Real.sqrt 2 * (Λ * (2 * Real.pi)) = (Real.sqrt 2 * (2 * Real.pi)) * Λ by ring]
    exact mul_le_mul_of_nonneg_right h0 hΛ
  calc
    Real.sqrt 2 * |∑ k ∈ Finset.Icc a b,
        (c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * x + φ) -
          c k * Real.cos (2 * Real.pi * (2 : ℝ) ^ k * y + φ))|
        ≤ Real.sqrt 2 * (Λ * (2 * Real.pi)) * |x - y| * ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ k :=
          (mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg 2)).trans_eq
            (by rw [← Finset.mul_sum]; ring)
    _ ≤ 12 * Λ * (2 : ℝ) ^ (b + 1) * |x - y| :=
          (mul_le_mul (mul_le_mul_of_nonneg_right hconst (abs_nonneg _)) hgeom
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg (by positivity) (abs_nonneg _))).trans_eq (by ring)

/-! ### 2. Dyadic Cell Discretization, Greedy Block Decomposition, and Gaposhkin's Theorem -/

/-- Explicit absolute constant `1250` in Gaposhkin's dyadic trigonometric Berry–Esseen theorem. -/
def gaposhkinDyadicConst : ℝ := 1250

/-- Unfolding identity for `ProbabilityTheory.gaposhkinDyadicConst`. -/
theorem gaposhkinDyadicConst_def : gaposhkinDyadicConst = 1250 := by rfl

/-- `ProbabilityTheory.gaposhkinDyadicConst` is strictly positive. -/
theorem gaposhkinDyadicConst_pos : 0 < gaposhkinDyadicConst := by
  rw [gaposhkinDyadicConst_def]; norm_num

section DyadicCellDiscretization

private def cellAvgVal (q : ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ q * ∫ y in ((j : ℝ) / (2 : ℝ) ^ q)..(((j : ℝ) + 1) / (2 : ℝ) ^ q), f y

private def dyadicCellAvg (q : ℕ) (f : ℝ → ℝ) (x : I) : ℝ :=
  cellAvgVal q f (TauCeti.unitInterval.cellIdx (2 ^ q) x)

private def dyadicStepAvg (q : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ q * ∫ y in ((⌊(2 : ℝ) ^ q * t⌋ : ℝ) / (2 : ℝ) ^ q)..
    (((⌊(2 : ℝ) ^ q * t⌋ : ℝ) + 1) / (2 : ℝ) ^ q), f y

private lemma measurable_dyadicCellAvg_dyadicFiltration (q : ℕ) (f : ℝ → ℝ) :
    Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q)] (dyadicCellAvg q f) := by
  rw [TauCeti.unitInterval.dyadicFiltration_two_pow_eq_comap q]
  change Measurable[MeasurableSpace.comap (TauCeti.unitInterval.cellIdx (2 ^ q)) ⊤]
    (cellAvgVal q f ∘ TauCeti.unitInterval.cellIdx (2 ^ q))
  exact measurable_from_top.comp (Measurable.of_comap_le le_rfl)

private lemma measurable_dyadicCellAvg (q : ℕ) (f : ℝ → ℝ) : Measurable (dyadicCellAvg q f) :=
  (measurable_dyadicCellAvg_dyadicFiltration q f).mono
    (TauCeti.unitInterval.dyadicFiltration.le _) le_rfl

private lemma measurable_dyadicStepAvg (q : ℕ) (f : ℝ → ℝ) : Measurable (dyadicStepAvg q f) := by
  let g : ℤ → ℝ := fun m ↦
    (2 : ℝ) ^ q * ∫ y in ((m : ℝ) / (2 : ℝ) ^ q)..(((m : ℝ) + 1) / (2 : ℝ) ^ q), f y
  change Measurable (g ∘ fun t : ℝ ↦ ⌊(2 : ℝ) ^ q * t⌋)
  exact measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))

private lemma dyadicCellAvg_ae_eq_step (q : ℕ) (f : ℝ → ℝ) :
    dyadicCellAvg q f =ᵐ[volume] fun x : I ↦ dyadicStepAvg q f (x : ℝ) := by
  refine (show ∀ᵐ x : I ∂volume, x ≠ 1 by rw [ae_iff]; simp).mono fun x hx1 ↦ ?_
  set j : ℕ := TauCeti.unitInterval.cellIdx (2 ^ q) x
  have hj_lt : j < 2 ^ q := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos q) x
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hlo : (j : ℝ) / (2 : ℝ) ^ q ≤ (x : ℝ) := by
    simpa [j, Nat.cast_pow] using TauCeti.unitInterval.cellIdx_div_le (2 ^ q) x
  have hhi : (x : ℝ) < ((j : ℝ) + 1) / (2 : ℝ) ^ q := by
    by_cases hj1 : j + 1 < 2 ^ q
    · simpa [Nat.cast_pow] using ((TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hj1 x).mp
        (rfl : TauCeti.unitInterval.cellIdx _ x = j)).2
    · rw [show (j : ℝ) + 1 = (2 : ℝ) ^ q by
        rw [show j = 2 ^ q - 1 by omega, Nat.cast_sub (Nat.two_pow_pos q), Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_one, sub_add_cancel], div_self h2q_pos.ne']
      exact lt_of_le_of_ne x.property.2 fun h ↦ hx1 (Subtype.ext h)
  have hfl : ⌊(2 : ℝ) ^ q * (x : ℝ)⌋ = (j : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast (div_le_iff₀' h2q_pos).mp hlo,
      by exact_mod_cast (lt_div_iff₀' h2q_pos).mp hhi⟩
  dsimp only [dyadicCellAvg, cellAvgVal, dyadicStepAvg]; rw [hfl, Int.cast_natCast]

private lemma periodic_dyadicStepAvg {p q : ℕ} (hpq : p ≤ q) {f : ℝ → ℝ}
    (hper : Function.Periodic f (((2 : ℝ) ^ p)⁻¹)) :
    Function.Periodic (dyadicStepAvg q f) (((2 : ℝ) ^ p)⁻¹) := by
  intro t; have h2q_ne : (2 : ℝ) ^ q ≠ 0 := by positivity
  have hqp : (2 : ℝ) ^ q * ((2 : ℝ) ^ p)⁻¹ = ((2 ^ (q - p) : ℤ) : ℝ) := by
    rw [show (2 : ℝ) ^ q = (2 : ℝ) ^ (q - p) * (2 : ℝ) ^ p by
      rw [← pow_add, Nat.sub_add_cancel hpq], mul_inv_cancel_right₀ (by positivity)]
    push_cast; rfl
  have hfl : ⌊(2 : ℝ) ^ q * (t + ((2 : ℝ) ^ p)⁻¹)⌋ = ⌊(2 : ℝ) ^ q * t⌋ + (2 : ℤ) ^ (q - p) := by
    rw [mul_add, hqp, Int.floor_add_intCast]
  have hdiv : ((2 ^ (q - p) : ℤ) : ℝ) / (2 : ℝ) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
    rw [div_eq_iff h2q_ne, mul_comm, hqp]
  have hcast : (((2 : ℤ) ^ (q - p) : ℤ) : ℝ) = ((2 ^ (q - p) : ℤ) : ℝ) := by push_cast; rfl
  dsimp only [dyadicStepAvg]; congr 1; rw [hfl,
    show ((⌊(2 : ℝ) ^ q * t⌋ + (2 : ℤ) ^ (q - p) : ℤ) : ℝ) / (2 : ℝ) ^ q =
      (⌊(2 : ℝ) ^ q * t⌋ : ℝ) / (2 : ℝ) ^ q + ((2 : ℝ) ^ p)⁻¹ by
        rw [Int.cast_add, hcast, add_div, hdiv],
    show (((⌊(2 : ℝ) ^ q * t⌋ + (2 : ℤ) ^ (q - p) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ q =
      ((⌊(2 : ℝ) ^ q * t⌋ : ℝ) + 1) / (2 : ℝ) ^ q + ((2 : ℝ) ^ p)⁻¹ by
        rw [Int.cast_add, hcast, ← hdiv]; ring,
    ← intervalIntegral.integral_comp_add_right f (((2 : ℝ) ^ p)⁻¹)]
  simp_rw [hper _]

private lemma integrable_and_integral_comp_cellIdx {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    Integrable (fun x : I ↦ g (TauCeti.unitInterval.cellIdx m x)) volume ∧
      ∫ x : I, g (TauCeti.unitInterval.cellIdx m x) = (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, g j := by
  have hsum_ind (s : Finset ℕ) :
      Integrable (fun x : I ↦ ∑ j ∈ s,
        (TauCeti.unitInterval.cellIdx m ⁻¹' {j}).indicator (fun _ ↦ g j) x) volume ∧
      ∫ x : I, (∑ j ∈ s, (TauCeti.unitInterval.cellIdx m ⁻¹' {j}).indicator (fun _ ↦ g j) x) =
        ∑ j ∈ s, ∫ x : I, (TauCeti.unitInterval.cellIdx m ⁻¹' {j}).indicator (fun _ ↦ g j) x := by
    induction s using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      have ha_int := (integrable_const (g a)).indicator
        (TauCeti.unitInterval.measurableSet_preimage_cellIdx m a) (μ := (volume : Measure I))
      simp_rw [Finset.sum_insert hat]
      exact ⟨ha_int.add ih.1, (integral_add ha_int ih.1).trans (by rw [ih.2])⟩
  have hpt (x : I) : g (TauCeti.unitInterval.cellIdx m x) =
      ∑ j ∈ Finset.range m, (TauCeti.unitInterval.cellIdx m ⁻¹' {j}).indicator (fun _ ↦ g j) x := by
    rw [Finset.sum_eq_single (TauCeti.unitInterval.cellIdx m x)
      (fun j _ hj ↦ Set.indicator_of_notMem (by simp [Ne.symm hj]) _)
      (fun hmem ↦ absurd (Finset.mem_range.mpr (TauCeti.unitInterval.cellIdx_lt hm x)) hmem)]; simp
  rw [funext hpt]
  refine ⟨(hsum_ind (Finset.range m)).1, (hsum_ind (Finset.range m)).2.trans ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_indicator_const _ (TauCeti.unitInterval.measurableSet_preimage_cellIdx m j),
    smul_eq_mul, measureReal_def,
    TauCeti.unitInterval.volume_preimage_cellIdx (Finset.mem_range.mp hj),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma integrable_pow_dyadicCellAvg (q k : ℕ) (f : ℝ → ℝ) :
    Integrable (fun x : I ↦ |dyadicCellAvg q f x| ^ k) volume :=
  (integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q) (fun j ↦ |cellAvgVal q f j| ^ k)).1

private lemma sum_cell_intervalIntegral (q : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∑ j ∈ Finset.range (2 ^ q),
      ∫ y in ((j : ℝ) / (2 : ℝ) ^ q)..(((j : ℝ) + 1) / (2 : ℝ) ^ q), g y =
      ∫ y in (0 : ℝ)..1, g y := by
  have h2q_ne : (2 : ℝ) ^ q ≠ 0 := by positivity
  let pts : ℕ → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ q
  simp_rw [show ∀ j : ℕ, ((j : ℝ) + 1) / (2 : ℝ) ^ q = pts (j + 1) by
    intro; dsimp [pts]; push_cast; rfl]
  refine (intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := pts) (n := 2 ^ q) fun _ _ ↦ hg.intervalIntegrable _ _).trans ?_
  dsimp [pts]; rw [Nat.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat, div_self h2q_ne]

private lemma integral_dyadicCellAvg_eq (q : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x : I, dyadicCellAvg q f x = ∫ y in (0 : ℝ)..1, f y := by
  have h2q_ne : (2 : ℝ) ^ q ≠ 0 := by positivity
  dsimp only [dyadicCellAvg]
  refine ((integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q) (cellAvgVal q f)).2.trans
    ?_).trans (sum_cell_intervalIntegral q hf)
  rw [Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [cellAvgVal]; rw [inv_mul_cancel_left₀ h2q_ne]

private lemma abs_sub_cellAvgVal_le (q j : ℕ) {f : ℝ → ℝ} {K : ℝ} (hf : Continuous f)
    (hK : 0 ≤ K) (hlip : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|) {y : ℝ}
    (hy : y ∈ Set.Icc ((j : ℝ) / (2 : ℝ) ^ q) (((j : ℝ) + 1) / (2 : ℝ) ^ q)) :
    |f y - cellAvgVal q f j| ≤ K * ((2 : ℝ) ^ q)⁻¹ := by
  set a : ℝ := (j : ℝ) / (2 : ℝ) ^ q; set b : ℝ := ((j : ℝ) + 1) / (2 : ℝ) ^ q
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hba : b - a = ((2 : ℝ) ^ q)⁻¹ := by
    dsimp [a, b]; rw [← sub_div, add_sub_cancel_left, one_div]
  have hab : a ≤ b := by linarith [inv_pos.mpr h2q_pos]
  have hconst : (2 : ℝ) ^ q * ∫ _ in a..b, f y = f y := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hba, ← mul_assoc,
      mul_inv_cancel₀ h2q_pos.ne', one_mul]
  have hdiff : f y - cellAvgVal q f j = (2 : ℝ) ^ q * ∫ z in a..b, (f y - f z) := by
    dsimp [cellAvgVal, a, b]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := f y))
      (hf.intervalIntegrable a b), mul_sub, hconst]
  rw [hdiff, abs_mul, abs_of_pos h2q_pos]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z ↦ f y - f z)
    (a := a) (b := b) (C := K * ((2 : ℝ) ^ q)⁻¹) fun z hz ↦ by
      rw [Set.uIoc_of_le hab] at hz; rw [Real.norm_eq_abs]
      exact (hlip y z).trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩) hK)
  rw [Real.norm_eq_abs, hba, abs_of_pos (inv_pos.mpr h2q_pos)] at hnorm
  exact (mul_le_mul_of_nonneg_left hnorm h2q_pos.le).trans_eq (by field_simp [h2q_pos.ne'])

private lemma abs_sub_dyadicCellAvg_le (q : ℕ) {f : ℝ → ℝ} {K : ℝ} (hf : Continuous f)
    (hK : 0 ≤ K) (hlip : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|) (x : I) :
    |f (x : ℝ) - dyadicCellAvg q f x| ≤ K * ((2 : ℝ) ^ q)⁻¹ :=
  abs_sub_cellAvgVal_le q (TauCeti.unitInterval.cellIdx (2 ^ q) x) hf hK hlip
    ⟨by simpa [Nat.cast_pow] using TauCeti.unitInterval.cellIdx_div_le (2 ^ q) x,
     by simpa [Nat.cast_pow] using
       TauCeti.unitInterval.le_cellIdx_add_one_div (Nat.two_pow_pos q) x⟩

private lemma cell_pythagorean {a b : ℝ} (hab : a < b) {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ y in a..b, (u y) ^ 2) - (b - a) * ((b - a)⁻¹ * ∫ y in a..b, u y) ^ 2 =
      ∫ y in a..b, (u y - (b - a)⁻¹ * ∫ z in a..b, u z) ^ 2 := by
  set h : ℝ := b - a; have hh : h ≠ 0 := (sub_pos.mpr hab).ne'
  set m : ℝ := h⁻¹ * ∫ z in a..b, u z
  rw [show (fun y : ℝ ↦ (u y - m) ^ 2) = fun y ↦ ((u y) ^ 2 - 2 * m * u y) + m ^ 2 by ext; ring,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable a b)
      intervalIntegrable_const,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable a b)
      ((by fun_prop : Continuous _).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    show ∫ y in a..b, u y = h * m by dsimp [m]; rw [mul_inv_cancel_left₀ hh]]
  dsimp [h]; ring

private lemma integral_dyadicCellAvg_sq_and_four_bounds (q : ℕ) {f : ℝ → ℝ} {K : ℝ}
    (hf : Continuous f) (hK : 0 ≤ K) (hlip : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y|) :
    ∫ x : I, (dyadicCellAvg q f x) ^ 2 ≤ ∫ y in (0 : ℝ)..1, (f y) ^ 2 ∧
      (∫ y in (0 : ℝ)..1, (f y) ^ 2) - ∫ x : I, (dyadicCellAvg q f x) ^ 2 ≤
        (K * ((2 : ℝ) ^ q)⁻¹) ^ 2 ∧
      ∫ x : I, (dyadicCellAvg q f x) ^ 4 ≤ ∫ y in (0 : ℝ)..1, (f y) ^ 4 := by
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  set h : ℝ := ((2 : ℝ) ^ q)⁻¹; have hh_pos : 0 < h := inv_pos.mpr h2q_pos
  let a (j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ q; let b (j : ℕ) : ℝ := ((j : ℝ) + 1) / (2 : ℝ) ^ q
  have hdiff (j : ℕ) : b j - a j = h := by
    dsimp [a, b, h]; rw [← sub_div, add_sub_cancel_left, one_div]
  have hlt (j : ℕ) : a j < b j := by linarith [hdiff j]
  have hU2 : ∫ x : I, (dyadicCellAvg q f x) ^ 2 =
      ∑ j ∈ Finset.range (2 ^ q), h * (cellAvgVal q f j) ^ 2 := by
    dsimp only [dyadicCellAvg]
    rw [(integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q)
      (fun j ↦ (cellAvgVal q f j) ^ 2)).2, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  have hf2 := (sum_cell_intervalIntegral q (g := fun y ↦ (f y) ^ 2) (by fun_prop)).symm
  have hcell_eq (j : ℕ) :
      (∫ y in a j..b j, (f y) ^ 2) - h * (cellAvgVal q f j) ^ 2 =
        ∫ y in a j..b j, (f y - cellAvgVal q f j) ^ 2 := by
    have hpy := cell_pythagorean (hlt j) hf; rw [hdiff j] at hpy
    have hm_eq : h⁻¹ * ∫ y in a j..b j, f y = cellAvgVal q f j := by
      dsimp [h, cellAvgVal, a, b]; rw [inv_inv]
    rwa [hm_eq] at hpy
  refine ⟨?_, ?_, ?_⟩
  · rw [hU2, hf2]; exact Finset.sum_le_sum fun j _ ↦ by
      linarith [hcell_eq j, intervalIntegral.integral_nonneg (μ := volume) (hlt j).le fun y _ ↦
        sq_nonneg (f y - cellAvgVal q f j)]
  · rw [hU2, hf2, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ hcell_eq j]
    have hcell_ub (j : ℕ) :
        ∫ y in a j..b j, (f y - cellAvgVal q f j) ^ 2 ≤ h * (K * h) ^ 2 :=
      (intervalIntegral.integral_mono_on (μ := volume) (hlt j).le
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        (intervalIntegrable_const (c := (K * h) ^ 2)) fun y hy ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_cellAvgVal_le q j hf hK hlip hy) 2
      ).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, hdiff j])
    refine (Finset.sum_le_sum fun j _ ↦ hcell_ub j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [h]; field_simp [h2q_pos.ne']
  · dsimp only [dyadicCellAvg]
    rw [(integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q)
        (fun j ↦ (cellAvgVal q f j) ^ 4)).2, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum,
      ← sum_cell_intervalIntegral q (g := fun y ↦ (f y) ^ 4) (by fun_prop)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hm2 : (cellAvgVal q f j) ^ 2 ≤ h⁻¹ * ∫ y in a j..b j, (f y) ^ 2 := by
      rw [le_inv_mul_iff₀ hh_pos]
      linarith [hcell_eq j, intervalIntegral.integral_nonneg (μ := volume) (hlt j).le fun y _ ↦
        sq_nonneg (f y - cellAvgVal q f j)]
    have hpy2 := cell_pythagorean (hlt j) (u := fun y ↦ (f y) ^ 2) (by fun_prop)
    rw [hdiff j] at hpy2
    simp_rw [show ∀ y : ℝ, ((f y) ^ 2) ^ 2 = (f y) ^ 4 from fun _ ↦ by ring] at hpy2
    have hm4_step : h * (h⁻¹ * ∫ y in a j..b j, (f y) ^ 2) ^ 2 ≤ ∫ y in a j..b j, (f y) ^ 4 := by
      linarith [intervalIntegral.integral_nonneg (μ := volume) (hlt j).le fun y _ ↦
        sq_nonneg ((f y) ^ 2 - h⁻¹ * ∫ z in a j..b j, (f z) ^ 2)]
    exact (by ring : h * (cellAvgVal q f j) ^ 4 = h * ((cellAvgVal q f j) ^ 2) ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hm2 2) hh_pos.le).trans hm4_step)

private lemma integral_abs_dyadicCellAvg_cube_le (q : ℕ) {f : ℝ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h2 : ∫ x : I, (dyadicCellAvg q f x) ^ 2 ≤ w)
    (h4 : ∫ x : I, (dyadicCellAvg q f x) ^ 4 ≤ 96 * w ^ 2) :
    ∫ x : I, |dyadicCellAvg q f x| ^ 3 ≤ 10 * w * Real.sqrt w := by
  dsimp only [dyadicCellAvg] at h2 h4 ⊢
  rw [(integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q)
    (fun j ↦ (cellAvgVal q f j) ^ 2)).2] at h2
  rw [(integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q)
    (fun j ↦ (cellAvgVal q f j) ^ 4)).2] at h4
  rw [(integrable_and_integral_comp_cellIdx (Nat.two_pow_pos q)
    (fun j ↦ |cellAvgVal q f j| ^ 3)).2]
  set h : ℝ := ((2 ^ q : ℕ) : ℝ)⁻¹; have hh : 0 ≤ h := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ q))
    (fun j ↦ |cellAvgVal q f j|) (fun j ↦ (cellAvgVal q f j) ^ 2)
  simp_rw [show ∀ j, |cellAvgVal q f j| * (cellAvgVal q f j) ^ 2 = |cellAvgVal q f j| ^ 3 from
      fun j ↦ by rw [← sq_abs (cellAvgVal q f j)]; ring,
    sq_abs, show ∀ j, ((cellAvgVal q f j) ^ 2) ^ 2 = (cellAvgVal q f j) ^ 4 from fun _ ↦ by ring]
    at hcs
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    (h * ∑ j ∈ Finset.range (2 ^ q), |cellAvgVal q f j| ^ 3) ^ 2
        ≤ h ^ 2 * ((∑ j ∈ Finset.range (2 ^ q), (cellAvgVal q f j) ^ 2) *
          ∑ j ∈ Finset.range (2 ^ q), (cellAvgVal q f j) ^ 4) :=
        (mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hcs (sq_nonneg h))
    _ = (h * ∑ j ∈ Finset.range (2 ^ q), (cellAvgVal q f j) ^ 2) *
          (h * ∑ j ∈ Finset.range (2 ^ q), (cellAvgVal q f j) ^ 4) := by ring
    _ ≤ 100 * w ^ 3 := (mul_le_mul h2 h4
        (mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ by positivity)) hw).trans
          (by nlinarith [pow_nonneg hw 3])
    _ = (10 * w * Real.sqrt w) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hw]; ring

end DyadicCellDiscretization
section GreedyBlocks
private lemma exists_greedy_blocks_from (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) {N : ℕ} {δ B : ℝ}
    (hδ : 0 < δ) : ∀ (len s : ℕ), s + len = N → 1 ≤ s → (∀ k ∈ Finset.Icc s N, w k ≤ B) →
      ∃ (M : ℕ) (a b : ℕ → ℕ),
        1 ≤ M ∧ a 0 = s ∧ b (M - 1) = N ∧ (∀ r < M, a r ≤ b r ∧ b r ≤ N) ∧
        (∀ r, r + 1 < M → a (r + 1) = b r + 1) ∧
        (∀ r < M, ∑ k ∈ Finset.Icc (a r) (b r), w k ≤ δ + B) ∧
        (∀ r, r + 1 < M → δ ≤ ∑ k ∈ Finset.Icc (a r) (b r), w k) := by
  intro len; induction len using Nat.strongRecOn with
  | ind len ih =>
    intro s hslen hs1 hw_le; have hsN : s ≤ N := by omega
    have hB_nn : 0 ≤ B := (hw_nn s).trans (hw_le s (Finset.mem_Icc.mpr ⟨le_rfl, hsN⟩))
    rcases lt_or_ge (∑ k ∈ Finset.Icc s N, w k) δ with hlt | hge
    · refine ⟨1, fun _ ↦ s, fun _ ↦ N, le_rfl, rfl, rfl, fun _ _ ↦ ⟨hsN, le_rfl⟩,
        fun _ hr ↦ by omega, fun r hr ↦ ?_, fun _ hr ↦ by omega⟩
      have hr0 : r = 0 := by omega
      subst hr0; linarith
    · classical
      let P : ℕ → Prop := fun m ↦ s ≤ m ∧ m ≤ N ∧ δ ≤ ∑ k ∈ Finset.Icc s m, w k
      have hex : ∃ m, P m := ⟨N, hsN, le_rfl, hge⟩; let m₀ : ℕ := Nat.find hex
      obtain ⟨hsm₀, hm₀N, hm₀_ge⟩ := Nat.find_spec hex
      have hm₀_ub : ∑ k ∈ Finset.Icc s m₀, w k ≤ δ + B := by
        rcases eq_or_lt_of_le hsm₀ with hsm_eq | hlt_sm₀
        · rw [show m₀ = s from hsm_eq.symm, Finset.Icc_self, Finset.sum_singleton]
          linarith [hw_le s (Finset.mem_Icc.mpr ⟨le_rfl, hsN⟩)]
        · have hnotP : ¬ P (m₀ - 1) := Nat.find_min hex (by omega)
          have hsum_prev : ∑ k ∈ Finset.Icc s (m₀ - 1), w k < δ := by
            by_contra hge_prev; exact hnotP ⟨by omega, by omega, not_lt.mp hge_prev⟩
          have hsplit : ∑ k ∈ Finset.Icc s m₀, w k =
              (∑ k ∈ Finset.Icc s (m₀ - 1), w k) + w m₀ := by
            conv_lhs => rw [show m₀ = (m₀ - 1) + 1 by omega]
            rw [Finset.sum_Icc_succ_top (by omega : s ≤ (m₀ - 1) + 1),
              show (m₀ - 1) + 1 = m₀ by omega]
          linarith [hw_le m₀ (Finset.mem_Icc.mpr ⟨hsm₀, hm₀N⟩)]
      rcases eq_or_lt_of_le hm₀N with hmN_eq | hm₀_lt_N
      · refine ⟨1, fun _ ↦ s, fun _ ↦ N, le_rfl, rfl, rfl, fun _ _ ↦ ⟨hsN, le_rfl⟩,
          fun _ hr ↦ by omega, fun r hr ↦ ?_, fun _ hr ↦ by omega⟩
        have hr0 : r = 0 := by omega
        subst hr0; simpa [show m₀ = N from hmN_eq] using hm₀_ub
      · obtain ⟨M', a', b', hM'1, ha'0, hb'top, hab', hstep', hub', hlb'⟩ :=
          ih (N - (m₀ + 1)) (by omega) (m₀ + 1) (by omega) (by omega) fun k hk ↦
            hw_le k (Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1],
              (Finset.mem_Icc.mp hk).2⟩)
        let a : ℕ → ℕ := fun r ↦ match r with | 0 => s | r + 1 => a' r
        let b : ℕ → ℕ := fun r ↦ match r with | 0 => m₀ | r + 1 => b' r
        have hb_last : b (M' + 1 - 1) = N := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM'1; simpa [b, Nat.add_comm 1 k] using hb'top
        refine ⟨M' + 1, a, b, by omega, rfl, hb_last, ?_, ?_, ?_, ?_⟩
        · rintro (_ | r) hr <;> [exact ⟨hsm₀, hm₀_lt_N.le⟩; exact hab' r (by omega)]
        · rintro (_ | r) hr <;> [exact ha'0; exact hstep' r (by omega)]
        · rintro (_ | r) hr <;> [exact hm₀_ub; exact hub' r (by omega)]
        · rintro (_ | r) hr <;> [exact hm₀_ge; exact hlb' r (by omega)]

private lemma sum_blocks_eq_sum_Icc {α : Type*} [AddCommMonoid α] (g : ℕ → α) {M : ℕ}
    {a b : ℕ → ℕ} (hM : 1 ≤ M) (ha0 : a 0 = 1) (hab : ∀ r < M, a r ≤ b r)
    (hstep : ∀ r, r + 1 < M → a (r + 1) = b r + 1) :
    ∑ r ∈ Finset.range M, ∑ k ∈ Finset.Icc (a r) (b r), g k =
      ∑ k ∈ Finset.Icc 1 (b (M - 1)), g k := by
  suffices ∀ m : ℕ, m < M → ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc (a r) (b r), g k =
      ∑ k ∈ Finset.Icc 1 (b m), g k by simpa [Nat.sub_add_cancel hM] using this (M - 1) (by omega)
  intro m; induction m with
  | zero => intro _; simp [ha0]
  | succ m ih =>
    intro hmM; rw [Finset.sum_range_succ, ih (by omega)]
    have hs := hstep m hmM; have hab_m1 := hab (m + 1) hmM
    have hb0_ge : 1 ≤ b m := by
      suffices ∀ r ≤ m, 1 ≤ b r from this m le_rfl
      intro r hr; induction r with
      | zero => have := hab 0 (by omega); omega
      | succ r ihr =>
        have := ihr (by omega); have := hstep r (by omega); have := hab (r + 1) (by omega); omega
    have hdisj : Disjoint (Finset.Icc 1 (b m)) (Finset.Icc (a (m + 1)) (b (m + 1))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
    rw [← Finset.sum_union hdisj, show Finset.Icc 1 (b m) ∪ Finset.Icc (a (m + 1)) (b (m + 1)) =
      Finset.Icc 1 (b (m + 1)) by ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
end GreedyBlocks
section GaposhkinCoreProof

private lemma iIndepFun_restrict_range_of_chain {M : ℕ} {p q : ℕ → ℕ}
    (hpq : ∀ r < M, p r ≤ q r) (hqp : ∀ r, r + 1 < M → q r ≤ p (r + 1)) {U : ℕ → I → ℝ}
    (hmeas : ∀ r < M, Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q r)] (U r))
    (hper : ∀ r < M, ∃ g : ℝ → ℝ, Measurable g ∧
      Function.Periodic g (((2 : ℝ) ^ p r)⁻¹) ∧ U r =ᵐ[volume] fun x : I ↦ g (x : ℝ)) :
    iIndepFun ((Finset.range M).restrict U) (volume : Measure I) := by
  refine iIndepFun_of_dyadicFiltration_ae_periodic_of_lt
    (p := fun i : Finset.range M ↦ p i.val) (q := fun i : Finset.range M ↦ q i.val) ?_
    (fun i ↦ ⟨U i.val, hmeas i.val (Finset.mem_range.mp i.property), Filter.EventuallyEq.rfl⟩)
    (fun i ↦ let ⟨g, hgm, hgp, hgae⟩ := hper i.val (Finset.mem_range.mp i.property)
      ⟨g, hgm, by simpa using hgp, hgae⟩)
  intro i j hij
  have hilt : i.val < j.val := hij; have hjM : j.val < M := Finset.mem_range.mp j.property
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hilt
  suffices ∀ t : ℕ, i.val + t + 1 < M → q i.val ≤ p (i.val + t + 1) from hd ▸ this d (by omega)
  intro t; induction t with
  | zero => exact fun ht ↦ by simpa using hqp i.val ht
  | succ t ih =>
    exact fun ht ↦ (ih (by omega)).trans ((hpq (i.val + t + 1) (by omega)).trans
      (by simpa [Nat.add_assoc] using hqp (i.val + t + 1) ht))

private lemma dyadicTrigBlock_estimates {c : ℕ → ℝ} {φ : ℝ} {a b : ℕ} {u : ℝ} (ha : 1 ≤ a)
    (hu : 0 ≤ u) (hc : ∀ k ∈ Finset.Icc a b, |c k| ≤ u ^ 3)
    (hw_le : ∑ k ∈ Finset.Icc a b, (c k) ^ 2 ≤ 2 * u ^ 2) :
    let X := dyadicTrigSum c φ (Finset.Icc a b); let U := dyadicCellAvg (b + 1) X
    let w := ∑ k ∈ Finset.Icc a b, (c k) ^ 2
    (∀ x : I, |X (x : ℝ) - U x| ≤ 12 * u ^ 3) ∧ (∫ x : I, U x = 0) ∧
      (∫ x : I, (U x) ^ 2 ≤ w) ∧ (w - ∫ x : I, (U x) ^ 2 ≤ 144 * u ^ 6) ∧
      (∫ x : I, |U x| ^ 3 ≤ 15 * u * w) := by
  intro X U w; have hb_ne : (2 : ℝ) ^ (b + 1) ≠ 0 := by positivity
  have hw_nn : 0 ≤ w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlip (x y : ℝ) : |X x - X y| ≤ (12 * u ^ 3 * (2 : ℝ) ^ (b + 1)) * |x - y| :=
    abs_dyadicTrigSum_sub_le (by positivity) hc x y
  have hosc (x : I) : |X (x : ℝ) - U x| ≤ 12 * u ^ 3 :=
    (abs_sub_dyadicCellAvg_le (b + 1) (continuous_dyadicTrigSum _ _ _)
      (by positivity) hlip x).trans_eq (by field_simp [hb_ne])
  have hmean : ∫ x : I, U x = 0 := by
    dsimp [U]; rw [integral_dyadicCellAvg_eq (b + 1) (continuous_dyadicTrigSum _ _ _),
      TauCeti.intervalIntegral_eq_integral_unitInterval]
    exact integral_unitInterval_dyadicTrigSum_eq_zero c φ _
  have hbds := integral_dyadicCellAvg_sq_and_four_bounds (b + 1) (continuous_dyadicTrigSum _ _ _)
    (by positivity) hlip
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval (fun y ↦ (X y) ^ 2),
    integral_unitInterval_dyadicTrigSum_sq c φ _] at hbds
  have hX4 : ∫ y in (0 : ℝ)..1, (X y) ^ 4 ≤ 96 * w ^ 2 := by
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval (fun y ↦ (X y) ^ 4)]
    exact integral_unitInterval_dyadicTrigSum_pow_four_le fun k hk ↦
      ha.trans (Finset.mem_Icc.mp hk).1
  have hc3 := integral_abs_dyadicCellAvg_cube_le (b + 1) hw_nn hbds.1 (hbds.2.2.trans hX4)
  have hsqrt_w : Real.sqrt w ≤ (3 / 2 : ℝ) * u :=
    (Real.sqrt_le_sqrt hw_le).trans ((Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith [sq_nonneg u]))
  exact ⟨hosc, hmean, hbds.1, hbds.2.1.trans_eq (by field_simp [hb_ne]; ring),
    hc3.trans ((mul_le_mul_of_nonneg_left hsqrt_w (mul_nonneg (by norm_num) hw_nn)).trans_eq
      (by ring))⟩

/-- **Gaposhkin's quantitative Berry–Esseen theorem on `Finset.Icc 1 N` (`Λ ^ (1 / 3)` rate)**:
for any real weights `c : ℕ → ℝ`, phase `φ : ℝ`, horizon `N : ℕ`, and uniform bound `Λ : ℝ` with
`∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 = 1` and `∀ k ∈ Finset.Icc 1 N, |c k| ≤ Λ`, the Kolmogorov–Smirnov
distance on `(unitInterval, volume)` is at most `gaposhkinDyadicConst * Λ ^ (1 / 3 : ℝ)`. -/
theorem kolmogorovSmirnovDist_dyadicTrigSum_Icc_le_rpow_one_third {c : ℕ → ℝ} {φ : ℝ} {N : ℕ}
    {Λ : ℝ} (hsum : ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ Finset.Icc 1 N, |c k| ≤ Λ) :
    kolmogorovSmirnovDist
        ((volume : Measure I).map (fun x : I ↦ dyadicTrigSum c φ (Finset.Icc 1 N) (x : ℝ)))
        (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 3 : ℝ) := by
  have hN1 : 1 ≤ N := by by_contra hlt; have h0 : N = 0 := by omega
                         subst h0; simp at hsum
  have hΛ_pos : 0 < Λ := by
    by_contra hle; linarith [Finset.sum_eq_zero (s := Finset.Icc 1 N) (f := fun k ↦ (c k) ^ 2)
      fun k hk ↦ by simp [abs_eq_zero.mp (le_antisymm ((hΛ k hk).trans (not_lt.mp hle))
        (abs_nonneg _))]]
  set u : ℝ := Λ ^ (1 / 3 : ℝ); have hu_pos : 0 < u := Real.rpow_pos_of_pos hΛ_pos _
  have hu3 : u ^ 3 = Λ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ_pos.le]; norm_num
  rcases le_or_gt (1 / 10 : ℝ) u with hu_big | hu_small
  · rw [gaposhkinDyadicConst_def]; exact (kolmogorovSmirnovDist_le_one _ _).trans (by linarith)
  · set δ : ℝ := u ^ 2; have hδ_pos : 0 < δ := sq_pos_of_pos hu_pos
    obtain ⟨M, a, b, hM1, ha0, hbtop, hab_all, hstep, hub, hlb⟩ :=
      exists_greedy_blocks_from (N := N) (fun k ↦ (c k) ^ 2) (fun k ↦ sq_nonneg (c k)) hδ_pos
        (N - 1) 1 (by omega) le_rfl fun k hk ↦ by
          rw [← sq_abs (c k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΛ k hk) 2
    have hab : ∀ r < M, a r ≤ b r := fun r hr ↦ (hab_all r hr).1
    have ha_pos : ∀ r < M, 1 ≤ a r := by
      intro r hr; induction r with
      | zero => omega
      | succ r ih => have := ih (by omega); have := hab r (by omega); have := hstep r hr; omega
    let X : ℕ → ℝ → ℝ := fun r t ↦ dyadicTrigSum c φ (Finset.Icc (a r) (b r)) t
    let U : ℕ → I → ℝ := fun r ↦ dyadicCellAvg (b r + 1) (X r)
    let w : ℕ → ℝ := fun r ↦ ∑ k ∈ Finset.Icc (a r) (b r), (c k) ^ 2
    have hw_nn (r : ℕ) : 0 ≤ w r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_w : ∑ r ∈ Finset.range M, w r = 1 := by
      dsimp [w]; rw [sum_blocks_eq_sum_Icc (fun k ↦ (c k) ^ 2) hM1 ha0 hab hstep, hbtop, hsum]
    have hX_sum (t : ℝ) : ∑ r ∈ Finset.range M, X r t = dyadicTrigSum c φ (Finset.Icc 1 N) t := by
      dsimp [X]; simp_rw [dyadicTrigSum_apply, ← Finset.mul_sum]
      rw [sum_blocks_eq_sum_Icc _ hM1 ha0 hab hstep, hbtop]
    have hM_le : (M : ℝ) ≤ 2 / u ^ 2 := by
      have hm1_mul : ((M - 1 : ℕ) : ℝ) * δ ≤ ∑ r ∈ Finset.range M, w r := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM1
        rw [Nat.add_comm 1 m, Finset.sum_range_succ]; simp only [Nat.add_sub_cancel]
        refine (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
          (m : ℝ) * δ = ∑ _ ∈ Finset.range m, δ).trans_le
          ((Finset.sum_le_sum fun r hr ↦ hlb r (by have := Finset.mem_range.mp hr; omega)).trans
            (le_add_of_nonneg_right (hw_nn m)))
      rw [hsum_w, Nat.cast_sub hM1, Nat.cast_one] at hm1_mul
      rw [le_div_iff₀ hδ_pos]; dsimp [δ] at hm1_mul ⊢; nlinarith
    have hw_le (r : ℕ) (hr : r < M) : w r ≤ 2 * u ^ 2 := by
      have hΛ2 : Λ ^ 2 ≤ u ^ 2 := by
        rw [← hu3, show (u ^ 3) ^ 2 = u ^ 2 * u ^ 4 by ring]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hu_pos.le (by linarith))
          (sq_nonneg u)).trans_eq (mul_one _)
      linarith [hub r hr]
    have hblk (r : ℕ) (hr : r < M) := dyadicTrigBlock_estimates (c := c) (φ := φ)
      (ha_pos r hr) hu_pos.le (fun k hk ↦ hu3 ▸ hΛ k (Finset.mem_Icc.mpr
        ⟨(ha_pos r hr).trans (Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (hab_all r hr).2⟩)) (hw_le r hr)
    have hind : iIndepFun ((Finset.range M).restrict U) (volume : Measure I) :=
      iIndepFun_restrict_range_of_chain (p := a) (q := fun r ↦ b r + 1)
        (fun r hr ↦ Nat.le_succ_of_le (hab r hr)) (fun r hr ↦ by rw [hstep r hr])
        (fun r _ ↦ measurable_dyadicCellAvg_dyadicFiltration (b r + 1) (X r)) fun r hr ↦
          ⟨dyadicStepAvg (b r + 1) (X r), measurable_dyadicStepAvg (b r + 1) (X r),
            periodic_dyadicStepAvg (Nat.le_succ_of_le (hab r hr))
              (periodic_dyadicTrigSum_of_le fun k hk ↦ (Finset.mem_Icc.mp hk).1),
            dyadicCellAvg_ae_eq_step (b r + 1) (X r)⟩
    set V : ℝ := ∑ r ∈ Finset.range M, ∫ x : I, (U r x) ^ 2
    have hV_le1 : V ≤ 1 :=
      (Finset.sum_le_sum fun r hr ↦ (hblk r (Finset.mem_range.mp hr)).2.2.1).trans_eq hsum_w
    have h1_sub_V : 1 - V ≤ 288 * u ^ 4 := by
      rw [show 1 - V = ∑ r ∈ Finset.range M, (w r - ∫ x : I, (U r x) ^ 2) by
        rw [Finset.sum_sub_distrib, hsum_w]]
      refine (Finset.sum_le_sum fun r hr ↦ (hblk r (Finset.mem_range.mp hr)).2.2.2.1).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq
        (by field_simp [hu_pos.ne']; ring)
    have hu4_lt : u ^ 4 < 1 / 10000 :=
      (pow_lt_pow_left₀ hu_small hu_pos.le (by norm_num)).trans_eq (by norm_num)
    have hV_ge_half : 1 / 2 ≤ V := by linarith
    have hV_pos : 0 < V := by linarith
    let SU : I → ℝ := fun x ↦ ∑ r ∈ Finset.range M, U r x
    let Z : I → ℝ := fun x ↦ (Real.sqrt V)⁻¹ * SU x
    let R : I → ℝ := fun x ↦ ∑ r ∈ Finset.range M, (X r (x : ℝ) - U r x)
    have hSU_meas : Measurable SU :=
      Finset.measurable_sum (Finset.range M) fun _ _ ↦ measurable_dyadicCellAvg _ _
    have hZ_meas : Measurable Z := hSU_meas.const_mul _
    have hR_meas : Measurable R := Finset.measurable_sum (Finset.range M) fun _ _ ↦
      ((measurable_dyadicTrigSum _ _ _).comp measurable_subtypeVal).sub
        (measurable_dyadicCellAvg _ _)
    have hbe_sup := sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
      (P := (volume : Measure I)) (n := M) (X := U)
      (fun _ _ ↦ (measurable_dyadicCellAvg _ _).aemeasurable) hind
      (fun r _ ↦ integrable_pow_dyadicCellAvg (b r + 1) 3 (X r)) (fun r hr ↦ (hblk r hr).2.1) hV_pos
    have hks_Z_eq : kolmogorovSmirnovDist ((volume : Measure I).map Z) (gaussianReal 0 1) =
        sSup (Set.range fun x : ℝ ↦
          |(volume : Measure I).real {ω : I | Z ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
      rw [kolmogorovSmirnovDist_def]; congr 1; ext y; simp only [Set.mem_range]
      congr! 3 with t; rw [cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic]; rfl
    have hsum_cube : ∑ r ∈ Finset.range M, ∫ x : I, |U r x| ^ 3 ≤ 15 * u :=
      (Finset.sum_le_sum fun r hr ↦ (hblk r (Finset.mem_range.mp hr)).2.2.2.2).trans_eq
        (by rw [← Finset.mul_sum, hsum_w, mul_one])
    have hsqrtV_ge : 2 / 3 ≤ Real.sqrt V :=
      ((Real.le_sqrt (by positivity) (by positivity)).mpr (by norm_num)).trans
        (Real.sqrt_le_sqrt hV_ge_half)
    have hsqrtV3_ge : 1 / 3 ≤ (Real.sqrt V) ^ 3 := by
      have hv_eq : V * Real.sqrt V = (Real.sqrt V) ^ 3 := by
        calc V * Real.sqrt V = (Real.sqrt V) ^ 2 * Real.sqrt V := by rw [Real.sq_sqrt hV_pos.le]
          _ = (Real.sqrt V) ^ 3 := by ring
      rw [← hv_eq]; exact ((by norm_num : (1 / 3 : ℝ) = (1 / 2) * (2 / 3))).trans_le
        (mul_le_mul hV_ge_half hsqrtV_ge (by positivity) hV_pos.le)
    have hks_Z : kolmogorovSmirnovDist ((volume : Measure I).map Z) (gaussianReal 0 1) ≤
        1215 * u := by
      rw [hks_Z_eq]; refine hbe_sup.trans ((div_le_iff₀
        (pow_pos (Real.sqrt_pos.mpr hV_pos) 3)).mpr ?_)
      exact (mul_le_mul_of_nonneg_left hsum_cube (by norm_num)).trans
        (((by ring : 27 * (15 * u) = (1215 * u) * (1 / 3))).trans_le
          (mul_le_mul_of_nonneg_left hsqrtV3_ge (by positivity)))
    have hSU_eq_div : SU = fun x : I ↦ Z x / (Real.sqrt V)⁻¹ := by
      ext x; dsimp [Z]; rw [div_inv_eq_mul, mul_comm, ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hV_pos).ne', one_mul]
    have hscale_err : 2 * |(Real.sqrt V)⁻¹ - 1| ≤ u := by
      have hsqrtV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
      have hsqrtV_le1 : Real.sqrt V ≤ 1 := Real.sqrt_le_one.mpr hV_le1
      rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hsqrtV_pos).mpr hsqrtV_le1))]
      have h1 : (Real.sqrt V)⁻¹ - 1 ≤ (3 / 2 : ℝ) * (1 - V) := by
        have h1_sub_sqrt : 1 - Real.sqrt V ≤ 1 - V := by
          have : (1 - Real.sqrt V) * 1 ≤ (1 - Real.sqrt V) * (1 + Real.sqrt V) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          nlinarith [Real.sq_sqrt hV_pos.le]
        rw [show (Real.sqrt V)⁻¹ - 1 = (1 - Real.sqrt V) / Real.sqrt V by
          field_simp [hsqrtV_pos.ne'], div_le_iff₀ hsqrtV_pos]
        exact h1_sub_sqrt.trans ((by ring : 1 - V = (3 / 2 : ℝ) * (1 - V) * (2 / 3)).trans_le
          (mul_le_mul_of_nonneg_left hsqrtV_ge (by linarith)))
      have hu3_lt : 864 * u ^ 3 < 1 := by
        have : u ^ 3 < 1 / 1000 :=
          (pow_lt_pow_left₀ hu_small hu_pos.le (by norm_num)).trans_eq (by norm_num)
        linarith
      nlinarith [mul_lt_mul_of_pos_right hu3_lt hu_pos]
    have hks_SU : kolmogorovSmirnovDist ((volume : Measure I).map SU) (gaussianReal 0 1) ≤
        1216 * u := by
      rw [hSU_eq_div]; exact (kolmogorovSmirnovDist_map_div_gaussianReal_le hZ_meas.aemeasurable
        (inv_pos.mpr (Real.sqrt_pos.mpr hV_pos))).trans (by linarith)
    have hR_bdd (x : I) : |R x| ≤ 24 * u := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun r hr ↦ (hblk r (Finset.mem_range.mp hr)).1 x).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq
        (by field_simp [hu_pos.ne']; ring)
    have htot_eq : (fun x : I ↦ dyadicTrigSum c φ (Finset.Icc 1 N) (x : ℝ)) =
        fun x : I ↦ SU x + R x := by
      ext x; dsimp [SU, R]
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ ↦ add_sub_cancel _ _, hX_sum]
    have hempty_tail : (volume : Measure I).real {x : I | 24 * u < |R x|} = 0 := by
      have heq : {x : I | 24 * u < |R x|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x (hx : 24 * u < |R x|) ↦ not_le_of_gt hx (hR_bdd x)
      simp [heq]
    have hsqrt2pi_ge2 : 2 ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith [Real.pi_gt_three])
    have h24_div : 24 * u / Real.sqrt (2 * Real.pi) ≤ 12 * u :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt2pi_ge2).trans_eq (by ring)
    rw [htot_eq, gaposhkinDyadicConst_def]
    have hadd := kolmogorovSmirnovDist_map_add_gaussianReal_le (P := (volume : Measure I))
      hSU_meas.aemeasurable hR_meas.aemeasurable (by positivity : 0 < 24 * u)
    rw [hempty_tail, add_zero] at hadd; linarith

/-- **Gaposhkin's quantitative Berry–Esseen theorem (`Λ ^ (1 / 3)` rate)** for arbitrary finite
index sets `s : Finset ℕ` satisfying `∀ k ∈ s, 1 ≤ k`. -/
theorem kolmogorovSmirnovDist_dyadicTrigSum_le_rpow_one_third {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ}
    {Λ : ℝ} (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) :
    kolmogorovSmirnovDist ((volume : Measure I).map (fun x : I ↦ dyadicTrigSum c φ s (x : ℝ)))
      (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 3 : ℝ) := by
  classical
  have hΛ_nn : 0 ≤ Λ := by
    obtain ⟨k, hk⟩ : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hsum; simp at hsum
    exact (abs_nonneg (c k)).trans (hΛ k hk)
  let N : ℕ := s.sup id; let c' : ℕ → ℝ := fun k ↦ if k ∈ s then c k else 0
  have hsub : s ⊆ Finset.Icc 1 N := fun k hk ↦
    Finset.mem_Icc.mpr ⟨hs k hk, Finset.le_sup (f := id) hk⟩
  have hsum' : ∑ k ∈ Finset.Icc 1 N, (c' k) ^ 2 = 1 := by
    rw [← Finset.sum_subset hsub (fun k _ hks ↦ by simp [c', hks]), ← hsum]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  have hΛ' : ∀ k ∈ Finset.Icc 1 N, |c' k| ≤ Λ := fun k _ ↦ by
    dsimp [c']; split_ifs with hks <;> [exact hΛ k hks; simpa using hΛ_nn]
  have hfun_eq : (fun x : I ↦ dyadicTrigSum c φ s (x : ℝ)) =
      fun x : I ↦ dyadicTrigSum c' φ (Finset.Icc 1 N) (x : ℝ) := by
    ext x; simp only [dyadicTrigSum_apply]; congr 1
    rw [← Finset.sum_subset hsub (fun k _ hks ↦ by simp [c', hks])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]
  rw [hfun_eq]; exact kolmogorovSmirnovDist_dyadicTrigSum_Icc_le_rpow_one_third hsum' hΛ'

/-- **Gaposhkin's quantitative Berry–Esseen theorem (`Λ ^ (1 / 4)` rate)** on
`(unitInterval, volume)` for any `s : Finset ℕ` (`∀ k ∈ s, 1 ≤ k`), real weights `c : ℕ → ℝ`
(`∑ k ∈ s, (c k) ^ 2 = 1`, `∀ k ∈ s, |c k| ≤ Λ`), and phase `φ : ℝ`. -/
theorem kolmogorovSmirnovDist_dyadicTrigSum_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) :
    kolmogorovSmirnovDist ((volume : Measure I).map (fun x : I ↦ dyadicTrigSum c φ s (x : ℝ)))
      (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  have hΛ_pos : 0 < Λ := by
    by_contra hle
    have hc0 : ∀ k ∈ s, (c k) ^ 2 = 0 := fun k hk ↦ by
      have habs : |c k| = 0 := le_antisymm ((hΛ k hk).trans (not_lt.mp hle)) (abs_nonneg _)
      simp [abs_eq_zero.mp habs]
    linarith [Finset.sum_eq_zero hc0]
  rcases le_or_gt Λ 1 with hΛ_le1 | hΛ_gt1
  · exact (kolmogorovSmirnovDist_dyadicTrigSum_le_rpow_one_third hs hsum hΛ).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_le1 (by norm_num)) gaposhkinDyadicConst_pos.le)
  · have h1_le : 1 ≤ Λ ^ (1 / 4 : ℝ) := Real.one_le_rpow hΛ_gt1.le (by positivity)
    rw [gaposhkinDyadicConst_def]; exact (kolmogorovSmirnovDist_le_one _ _).trans (by linarith)

/-- Specialization of `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_le` to `Icc 1 N`. -/
theorem kolmogorovSmirnovDist_dyadicTrigSum_Icc_le {c : ℕ → ℝ} {φ : ℝ} {N : ℕ} {Λ : ℝ}
    (hsum : ∑ k ∈ Finset.Icc 1 N, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ Finset.Icc 1 N, |c k| ≤ Λ) :
    kolmogorovSmirnovDist
        ((volume : Measure I).map (fun x : I ↦ dyadicTrigSum c φ (Finset.Icc 1 N) (x : ℝ)))
        (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) :=
  kolmogorovSmirnovDist_dyadicTrigSum_le (fun _ hk ↦ (Finset.mem_Icc.mp hk).1) hsum hΛ

/-- Cosine specialization of `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_le`. -/
theorem kolmogorovSmirnovDist_dyadicCosSum_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) :
    kolmogorovSmirnovDist ((volume : Measure I).map (fun x : I ↦ dyadicCosSum c s (x : ℝ)))
      (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  simpa only [dyadicTrigSum_zero_phase] using
    kolmogorovSmirnovDist_dyadicTrigSum_le (φ := 0) hs hsum hΛ

/-- Sine specialization of `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_le`. -/
theorem kolmogorovSmirnovDist_dyadicSinSum_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) :
    kolmogorovSmirnovDist ((volume : Measure I).map (fun x : I ↦ dyadicSinSum c s (x : ℝ)))
      (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  simpa only [dyadicTrigSum_neg_pi_div_two] using
    kolmogorovSmirnovDist_dyadicTrigSum_le (φ := -(Real.pi / 2)) hs hsum hΛ
end GaposhkinCoreProof

/-! ### 3. Pointwise CDF, Tail, and Two-Sided Consequences on `(0, 1)`, `[0, 1]`, and `I` -/

section TailConsequences

private lemma volumeReal_unitInterval_eq_Icc (P : ℝ → Prop) :
    (volume : Measure I).real {x : I | P (x : ℝ)} = volume.real {x ∈ Set.Icc (0 : ℝ) 1 | P x} := by
  rw [measureReal_def, measureReal_def, unitInterval.volume_apply]
  congr 2; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨hxr ▸ x.property, hxr ▸ hx⟩, fun ⟨hrI, hrP⟩ ↦ ⟨⟨r, hrI⟩, hrP, rfl⟩⟩

private lemma volumeReal_Ioo_eq_Icc (P : ℝ → Prop) :
    volume.real {x ∈ Set.Ioo (0 : ℝ) 1 | P x} = volume.real {x ∈ Set.Icc (0 : ℝ) 1 | P x} := by
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (measure_congr (MeasureTheory.Ioo_ae_eq_Icc.inter .rfl))

private lemma abs_measureReal_lt_sub_cdf_gaussianReal_le_ks
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (t : ℝ) :
    |P.real {ω | Y ω < t} - cdf (gaussianReal 0 1) t| ≤
      kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) := by
  let tn : ℕ → ℝ := fun n ↦ t - 1 / ((n : ℝ) + 1)
  have htn_mono : Monotone tn := fun m n hmn ↦ by
    dsimp [tn]; have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have htn_lim : Tendsto tn atTop (𝓝 t) := by
    simpa [tn] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let Sn : ℕ → Set Ω := fun n ↦ {ω | Y ω ≤ tn n}
  have hSn_mono : Monotone Sn := fun m n hmn ω (hω : Y ω ≤ tn m) ↦ hω.trans (htn_mono hmn)
  have hunion : (⋃ n : ℕ, Sn n) = {ω | Y ω < t} := by
    ext ω; simp only [Set.mem_iUnion, Sn, tn, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, _⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - Y ω))
    refine ⟨n, ?_⟩; have hdiv : 1 / ((n : ℝ) + 1) < t - Y ω := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < (t - Y ω) * (n : ℝ) := (div_lt_iff₀' (sub_pos.mpr hlt)).mp hn
      nlinarith [sub_pos.mpr hlt]
    linarith
  have hP_lim : Tendsto (fun n ↦ P.real (Sn n)) atTop (𝓝 (P.real {ω | Y ω < t})) := by
    simp only [measureReal_def, ← hunion]
    exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _)
      (measure_ne_top _ _)).mpr (tendsto_measure_iUnion_atTop hSn_mono)
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun z ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
  refine le_of_tendsto (hP_lim.sub ((hcdf_cont.tendsto t).comp htn_lim)).abs
    (Eventually.of_forall fun n ↦ ?_)
  have hcdf_eq : P.real (Sn n) = cdf (P.map Y) (tn n) := by
    rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]; rfl
  rw [hcdf_eq]; exact abs_cdf_sub_le_kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) (tn n)

private lemma abs_measureReal_ge_sub_gaussianQ_le_ks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    |P.real {ω | t ≤ Y ω} - gaussianQ t| ≤ kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) := by
  have hcompl : {ω | t ≤ Y ω} = {ω | Y ω < t}ᶜ := by ext ω; simp [not_lt]
  have hm : MeasurableSet {ω | Y ω < t} := hY measurableSet_Iio
  rw [hcompl, probReal_compl_eq_one_sub hm, gaussianQ_eq_one_sub_cdf,
    show 1 - P.real {ω | Y ω < t} - (1 - cdf (gaussianReal 0 1) t) =
      -(P.real {ω | Y ω < t} - cdf (gaussianReal 0 1) t) by ring, abs_neg]
  exact abs_measureReal_lt_sub_cdf_gaussianReal_le_ks hY t

private lemma measureReal_abs_gt_le_two_mul_gaussianQ_add_ks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    P.real {ω | t < |Y ω|} ≤
      2 * gaussianQ t + 2 * kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) := by
  have hsub : {ω | t < |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | Y ω < -t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h | h <;> [exact Or.inl h.le; exact Or.inr (by linarith)]
  have h1 := (abs_le.mp (abs_measureReal_ge_sub_gaussianQ_le_ks (P := P) hY t)).2
  have h2 := (abs_le.mp (abs_measureReal_lt_sub_cdf_gaussianReal_le_ks (P := P) hY (-t))).2
  rw [← gaussianQ_eq_cdf_neg t] at h2
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Pointwise strict-sublevel CDF bound for `dyadicTrigSum c φ s` on `Set.Ioo (0 : ℝ) 1`. -/
theorem abs_volumeReal_Ioo_dyadicTrigSum_lt_sub_cdf_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) (t : ℝ) :
    |volume.real {x ∈ Set.Ioo (0 : ℝ) 1 | dyadicTrigSum c φ s x < t} -
        cdf (gaussianReal 0 1) t| ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  rw [volumeReal_Ioo_eq_Icc, ← volumeReal_unitInterval_eq_Icc]
  exact (abs_measureReal_lt_sub_cdf_gaussianReal_le_ks (P := (volume : Measure I))
    (Y := fun x : I ↦ dyadicTrigSum c φ s (x : ℝ))
    ((measurable_dyadicTrigSum c φ s).comp measurable_subtypeVal) t).trans
      (kolmogorovSmirnovDist_dyadicTrigSum_le (φ := φ) hs hsum hΛ)

/-- Pointwise strict-sublevel CDF bound for `dyadicCosSum c s` on `Set.Ioo (0 : ℝ) 1`. -/
theorem abs_volumeReal_Ioo_dyadicCosSum_lt_sub_cdf_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) (t : ℝ) :
    |volume.real {x ∈ Set.Ioo (0 : ℝ) 1 | dyadicCosSum c s x < t} -
        cdf (gaussianReal 0 1) t| ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  simpa only [dyadicTrigSum_zero_phase] using
    abs_volumeReal_Ioo_dyadicTrigSum_lt_sub_cdf_le (φ := 0) hs hsum hΛ t

/-- Uniform `sSup` strict-sublevel CDF bound for `dyadicCosSum c s` on `Set.Ioo (0 : ℝ) 1`. -/
theorem sSup_abs_volumeReal_Ioo_dyadicCosSum_lt_sub_cdf_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) :
    sSup (Set.range fun t : ℝ ↦
        |volume.real {x ∈ Set.Ioo (0 : ℝ) 1 | dyadicCosSum c s x < t} -
          cdf (gaussianReal 0 1) t|) ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩; exact abs_volumeReal_Ioo_dyadicCosSum_lt_sub_cdf_le hs hsum hΛ t

/-- Pointwise strict-sublevel CDF bound for `dyadicSinSum c s` on `Set.Ioo (0 : ℝ) 1`. -/
theorem abs_volumeReal_Ioo_dyadicSinSum_lt_sub_cdf_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) (t : ℝ) :
    |volume.real {x ∈ Set.Ioo (0 : ℝ) 1 | dyadicSinSum c s x < t} -
        cdf (gaussianReal 0 1) t| ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  simpa only [dyadicTrigSum_neg_pi_div_two] using
    abs_volumeReal_Ioo_dyadicTrigSum_lt_sub_cdf_le (φ := -(Real.pi / 2)) hs hsum hΛ t

/-- Pointwise upper-tail (`≥ t`) bound for `dyadicTrigSum c φ s` on `Set.Icc (0 : ℝ) 1` against
`ProbabilityTheory.gaussianQ`. -/
theorem abs_volumeReal_Icc_dyadicTrigSum_ge_sub_gaussianQ_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ}
    {Λ : ℝ} (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (t : ℝ) :
    |volume.real {x ∈ Set.Icc (0 : ℝ) 1 | t ≤ dyadicTrigSum c φ s x} - gaussianQ t| ≤
      gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  rw [← volumeReal_unitInterval_eq_Icc]
  exact (abs_measureReal_ge_sub_gaussianQ_le_ks (P := (volume : Measure I))
    (Y := fun x : I ↦ dyadicTrigSum c φ s (x : ℝ))
    ((measurable_dyadicTrigSum c φ s).comp measurable_subtypeVal) t).trans
      (kolmogorovSmirnovDist_dyadicTrigSum_le (φ := φ) hs hsum hΛ)

/-- Two-sided tail bound for `|dyadicTrigSum c φ s x| > t` on `Set.Icc (0 : ℝ) 1`. -/
theorem volumeReal_Icc_abs_dyadicTrigSum_gt_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 | t < |dyadicTrigSum c φ s x|} ≤
      2 * gaussianQ t + 2 * gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  rw [← volumeReal_unitInterval_eq_Icc]
  have h1 := measureReal_abs_gt_le_two_mul_gaussianQ_add_ks (P := (volume : Measure I))
    (Y := fun x : I ↦ dyadicTrigSum c φ s (x : ℝ))
    ((measurable_dyadicTrigSum c φ s).comp measurable_subtypeVal) t
  linarith [kolmogorovSmirnovDist_dyadicTrigSum_le (φ := φ) hs hsum hΛ]

/-- Cosine specialization of `ProbabilityTheory.volumeReal_Icc_abs_dyadicTrigSum_gt_le`. -/
theorem volumeReal_Icc_abs_dyadicCosSum_gt_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 | t < |dyadicCosSum c s x|} ≤
      2 * gaussianQ t + 2 * gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  simpa only [dyadicTrigSum_zero_phase] using
    volumeReal_Icc_abs_dyadicTrigSum_gt_le (φ := 0) hs hsum hΛ t

/-- Sine specialization of `ProbabilityTheory.volumeReal_Icc_abs_dyadicTrigSum_gt_le`. -/
theorem volumeReal_Icc_abs_dyadicSinSum_gt_le {c : ℕ → ℝ} {s : Finset ℕ} {Λ : ℝ}
    (hs : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 | t < |dyadicSinSum c s x|} ≤
      2 * gaussianQ t + 2 * gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  simpa only [dyadicTrigSum_neg_pi_div_two] using
    volumeReal_Icc_abs_dyadicTrigSum_gt_le (φ := -(Real.pi / 2)) hs hsum hΛ t
end TailConsequences

/-! ### 4. Shifted-Index / Dyadic-Cell Periodicity Invariance and Local Berry–Esseen Bounds -/

section DyadicCellPeriodicity

/-- **Shifted-index frequency-scaling identity**: whenever `∀ k ∈ s, m ≤ k`, rescaling `x` by
`2 ^ m` in `dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m))` recovers
`dyadicTrigSum c φ s x` everywhere on `ℝ`. -/
theorem dyadicTrigSum_shift_mul_two_pow (c : ℕ → ℝ) (φ : ℝ) {s : Finset ℕ} (m : ℕ)
    (hm : ∀ k ∈ s, m ≤ k) (x : ℝ) :
    dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m)) ((2 : ℝ) ^ m * x) =
      dyadicTrigSum c φ s x := by
  simp only [dyadicTrigSum_apply]; congr 1
  have hinj : Set.InjOn (· - m) s := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    dsimp only at heq; have := hm k₁ hk₁; have := hm k₂ hk₂; omega
  rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmk : m ≤ k := hm k hk
  rw [Nat.sub_add_cancel hmk,
    show 2 * Real.pi * (2 : ℝ) ^ (k - m) * ((2 : ℝ) ^ m * x) + φ =
      2 * Real.pi * ((2 : ℝ) ^ (k - m) * (2 : ℝ) ^ m) * x + φ by ring,
    ← pow_add, Nat.sub_add_cancel hmk]

/-- **Fractional-dilation invariance**: whenever `∀ k ∈ s, m ≤ k`, composing
`dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m))` with `Int.fract (2 ^ m * x)` recovers
`dyadicTrigSum c φ s x` everywhere on `ℝ`. -/
theorem dyadicTrigSum_shift_fract_mul_two_pow (c : ℕ → ℝ) (φ : ℝ) {s : Finset ℕ} (m : ℕ)
    (hm : ∀ k ∈ s, m ≤ k) (x : ℝ) :
    dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m)) (Int.fract ((2 : ℝ) ^ m * x)) =
      dyadicTrigSum c φ s x := by
  have hper := periodic_one_dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m))
  rw [← Int.self_sub_floor, show (2 : ℝ) ^ m * x - (⌊(2 : ℝ) ^ m * x⌋ : ℝ) =
    (2 : ℝ) ^ m * x - (⌊(2 : ℝ) ^ m * x⌋ : ℝ) * 1 by ring,
    hper.sub_int_mul_eq, dyadicTrigSum_shift_mul_two_pow c φ m hm x]

/-- **Pushforward law invariance on dyadic equipartition cells**: for `a < 2 ^ m` and
`∀ k ∈ s, m ≤ k`, pushing `volume.restrict [a / 2^m, (a + 1) / 2^m)` forward by
`dyadicTrigSum c φ s` yields `(2 ^ m)⁻¹` times the pushforward of `volume.restrict [0, 1]` by
`dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m))`. -/
theorem map_dyadicTrigSum_restrict_Ico_div_two_pow (c : ℕ → ℝ) (φ : ℝ) {s : Finset ℕ}
    {m a : ℕ} (ha : a < 2 ^ m) (hm : ∀ k ∈ s, m ≤ k) :
    Measure.map (dyadicTrigSum c φ s)
        (volume.restrict (Set.Ico ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m))) =
      ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ • Measure.map (dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m)))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let g : ℝ → ℝ := dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m))
  let T : ℝ → ℝ := fun x ↦ Int.fract (((2 ^ m : ℕ) : ℝ) * x)
  have hg_meas : Measurable g := measurable_dyadicTrigSum _ _ _
  have hT_meas : Measurable T := measurable_fract.comp (measurable_const.mul measurable_id)
  have hcomp : dyadicTrigSum c φ s = g ∘ T := by
    ext x; dsimp [g, T]
    rw [Nat.cast_pow, Nat.cast_ofNat, dyadicTrigSum_shift_fract_mul_two_pow c φ m hm x]
  have hcell_eq : Set.Ico ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) =
      Set.Ico ((a : ℝ) / ((2 ^ m : ℕ) : ℝ)) (((a : ℝ) + 1) / ((2 ^ m : ℕ) : ℝ)) := by
    simp [Nat.cast_pow]
  rw [hcomp, hcell_eq, ← Measure.map_map hg_meas hT_meas,
    MeasureTheory.map_fract_mul_restrict_Ico ha, Measure.map_smul _ hg_meas.aemeasurable]

private lemma volume_Ico_eq_volume_Icc_sep (u v : ℝ) (Q : ℝ → Prop) :
    volume {x ∈ Set.Ico u v | Q x} = volume {x ∈ Set.Icc u v | Q x} :=
  measure_congr ((MeasureTheory.Ico_ae_eq_Icc (a := u) (b := v)).inter .rfl)

/-- **Exact dyadic-cell periodicity identity**: for any `m a : ℕ`, `∀ k ∈ s, m ≤ k`, and any
`P : ℝ → Prop`, `2 ^ m * volume.real {x ∈ [a / 2^m, (a + 1) / 2^m] | P (dyadicTrigSum c φ s x)}`
equals `volume.real {x ∈ [0, 1] | P (dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m)) x)}`. -/
theorem two_pow_mul_volumeReal_dyadicCell_dyadicTrigSum
    (c : ℕ → ℝ) (φ : ℝ) {s : Finset ℕ} (m : ℕ) (hm : ∀ k ∈ s, m ≤ k) (a : ℕ) (P : ℝ → Prop) :
    (2 : ℝ) ^ m * volume.real
        {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
          P (dyadicTrigSum c φ s x)} =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        P (dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m)) x)} := by
  let g : ℝ → ℝ := dyadicTrigSum (fun k ↦ c (k + m)) φ (s.image (· - m))
  have hper : Function.Periodic g 1 := periodic_one_dyadicTrigSum _ _ _
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [measureReal_def, measureReal_def,
    ← volume_Ico_eq_volume_Icc_sep ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m),
    ← volume_Ico_eq_volume_Icc_sep (0 : ℝ) 1]
  let E : Set ℝ := {y ∈ Set.Ico (0 : ℝ) 1 | P (g y)}
  have hpre : {x ∈ Set.Ico ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
      P (dyadicTrigSum c φ s x)} = ((2 : ℝ) ^ m * ·) ⁻¹' ((· + (-(a : ℝ))) ⁻¹' E) := by
    ext x
    have hgx : dyadicTrigSum c φ s x = g ((2 : ℝ) ^ m * x + -(a : ℝ)) := by
      dsimp [g]; rw [← dyadicTrigSum_shift_mul_two_pow c φ m hm x,
        show (2 : ℝ) ^ m * x + -(a : ℝ) = (2 : ℝ) ^ m * x - ((a : ℤ) : ℝ) * 1 by push_cast; ring]
      exact (hper.sub_int_mul_eq (a : ℤ)).symm
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage, E, hgx,
      div_le_iff₀' h2m_pos, lt_div_iff₀' h2m_pos]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by linarith, by linarith⟩, hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by linarith, by linarith⟩, hp⟩⟩
  have hmul_vol (S : Set ℝ) : volume (((2 : ℝ) ^ m * ·) ⁻¹' S) =
      ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * volume S := by
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ ((2 : ℝ) ^ m) h2m_pos.ne').toMeasurableEquiv
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ S) (Real.map_volume_mul_left h2m_pos.ne')
    have he_map : (Measure.map ((2 : ℝ) ^ m * ·) volume) S =
        volume (((2 : ℝ) ^ m * ·) ⁻¹' S) := e.map_apply S
    rw [he_map, _root_.smul_apply, smul_eq_mul, abs_of_pos (inv_pos.mpr h2m_pos)] at hmap
    exact hmap
  rw [hpre, hmul_vol, measure_preimage_add_right, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr h2m_pos).le, mul_inv_cancel_left₀ h2m_pos.ne']

/-- **`[0, 2^{-h}]` periodicity identity**: specialization of
`ProbabilityTheory.two_pow_mul_volumeReal_dyadicCell_dyadicTrigSum` at `a = 0`. -/
theorem volumeReal_Icc_zero_inv_two_pow_dyadicTrigSum
    (c : ℕ → ℝ) (φ : ℝ) {s : Finset ℕ} (h : ℕ) (hh : ∀ k ∈ s, h ≤ k) (P : ℝ → Prop) :
    volume.real {x ∈ Set.Icc (0 : ℝ) (((2 : ℝ) ^ h)⁻¹) | P (dyadicTrigSum c φ s x)} =
      ((2 : ℝ) ^ h)⁻¹ * volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        P (dyadicTrigSum (fun k ↦ c (k + h)) φ (s.image (· - h)) x)} := by
  have h2h_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
  have hcell := two_pow_mul_volumeReal_dyadicCell_dyadicTrigSum c φ h hh 0 P
  simp only [Nat.cast_zero, zero_div, zero_add, one_div] at hcell
  rw [← hcell, inv_mul_cancel_left₀ h2h_ne]

private lemma shifted_weights_props {c : ℕ → ℝ} {s : Finset ℕ} {m : ℕ} {Λ : ℝ}
    (hm : ∀ k ∈ s, m + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ) :
    (∀ j ∈ s.image (· - m), 1 ≤ j) ∧ (∑ j ∈ s.image (· - m), (c (j + m)) ^ 2 = 1) ∧
      (∀ j ∈ s.image (· - m), |c (j + m)| ≤ Λ) := by
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩; have := hm k hk; omega
  · have hinj : Set.InjOn (· - m) s := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      dsimp only at heq; have := hm k₁ hk₁; have := hm k₂ hk₂; omega
    rw [Finset.sum_image hinj, ← hsum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (by have := hm k hk; omega)]
  · rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Nat.sub_add_cancel (by have := hm k hk; omega)]; exact hΛ k hk

/-- **Local dyadic-cell two-sided Berry–Esseen tail bound** on `[a / 2^m, (a + 1) / 2^m]` whenever
`∀ k ∈ s, m + 1 ≤ k`, `∑ k ∈ s, (c k) ^ 2 = 1`, and `∀ k ∈ s, |c k| ≤ Λ`. -/
theorem volumeReal_dyadicCell_abs_dyadicTrigSum_gt_le {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ} {m : ℕ}
    {Λ : ℝ} (hm : ∀ k ∈ s, m + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (a : ℕ) (t : ℝ) :
    volume.real {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
        t < |dyadicTrigSum c φ s x|} ≤
      ((2 : ℝ) ^ m)⁻¹ * (2 * gaussianQ t + 2 * gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ)) := by
  obtain ⟨hs', hsum', hΛ'⟩ := shifted_weights_props hm hsum hΛ
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcell := two_pow_mul_volumeReal_dyadicCell_dyadicTrigSum c φ m
    (fun k hk ↦ by have := hm k hk; omega) a (fun y ↦ t < |y|)
  have hub := volumeReal_Icc_abs_dyadicTrigSum_gt_le (φ := φ) hs' hsum' hΛ' t
  exact (mul_le_mul_of_nonneg_left (hcell.trans_le hub) (inv_nonneg.mpr h2m_pos.le)).trans'
    (by rw [inv_mul_cancel_left₀ h2m_pos.ne'])

/-- Cosine specialization of `ProbabilityTheory.volumeReal_dyadicCell_abs_dyadicTrigSum_gt_le`. -/
theorem volumeReal_dyadicCell_abs_dyadicCosSum_gt_le {c : ℕ → ℝ} {s : Finset ℕ} {m : ℕ} {Λ : ℝ}
    (hm : ∀ k ∈ s, m + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (a : ℕ) (t : ℝ) :
    volume.real {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
        t < |dyadicCosSum c s x|} ≤
      ((2 : ℝ) ^ m)⁻¹ * (2 * gaussianQ t + 2 * gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ)) := by
  simpa only [dyadicTrigSum_zero_phase] using
    volumeReal_dyadicCell_abs_dyadicTrigSum_gt_le (φ := 0) hm hsum hΛ a t

/-- Sine specialization of `ProbabilityTheory.volumeReal_dyadicCell_abs_dyadicTrigSum_gt_le`. -/
theorem volumeReal_dyadicCell_abs_dyadicSinSum_gt_le {c : ℕ → ℝ} {s : Finset ℕ} {m : ℕ} {Λ : ℝ}
    (hm : ∀ k ∈ s, m + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (a : ℕ) (t : ℝ) :
    volume.real {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
        t < |dyadicSinSum c s x|} ≤
      ((2 : ℝ) ^ m)⁻¹ * (2 * gaussianQ t + 2 * gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ)) := by
  simpa only [dyadicTrigSum_neg_pi_div_two] using
    volumeReal_dyadicCell_abs_dyadicTrigSum_gt_le (φ := -(Real.pi / 2)) hm hsum hΛ a t

/-- **Local dyadic-cell upper-tail lower bound** on `[a / 2^m, (a + 1) / 2^m]` whenever
`∀ k ∈ s, m + 1 ≤ k`, `∑ k ∈ s, (c k) ^ 2 = 1`, and `∀ k ∈ s, |c k| ≤ Λ`. -/
theorem volumeReal_dyadicCell_dyadicTrigSum_ge_ge {c : ℕ → ℝ} {φ : ℝ} {s : Finset ℕ} {m : ℕ}
    {Λ : ℝ} (hm : ∀ k ∈ s, m + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (a : ℕ) (t : ℝ) :
    ((2 : ℝ) ^ m)⁻¹ * (gaussianQ t - gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ)) ≤
      volume.real {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
        t ≤ dyadicTrigSum c φ s x} := by
  obtain ⟨hs', hsum', hΛ'⟩ := shifted_weights_props hm hsum hΛ
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcell := two_pow_mul_volumeReal_dyadicCell_dyadicTrigSum c φ m
    (fun k hk ↦ by have := hm k hk; omega) a (fun y ↦ t ≤ y)
  have hlb := (abs_le.mp (abs_volumeReal_Icc_dyadicTrigSum_ge_sub_gaussianQ_le
    (φ := φ) hs' hsum' hΛ' t)).1
  have hge : gaussianQ t - gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ m * volume.real
        {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
          t ≤ dyadicTrigSum c φ s x} := by linarith
  exact (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr h2m_pos.le)).trans_eq
    (inv_mul_cancel_left₀ h2m_pos.ne' _)

/-- Cosine specialization of `ProbabilityTheory.volumeReal_dyadicCell_dyadicTrigSum_ge_ge`. -/
theorem volumeReal_dyadicCell_dyadicCosSum_ge_ge {c : ℕ → ℝ} {s : Finset ℕ} {m : ℕ} {Λ : ℝ}
    (hm : ∀ k ∈ s, m + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (a : ℕ) (t : ℝ) :
    ((2 : ℝ) ^ m)⁻¹ * (gaussianQ t - gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ)) ≤
      volume.real {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ m) (((a : ℝ) + 1) / (2 : ℝ) ^ m) |
        t ≤ dyadicCosSum c s x} := by
  simpa only [dyadicTrigSum_zero_phase] using
    volumeReal_dyadicCell_dyadicTrigSum_ge_ge (φ := 0) hm hsum hΛ a t

/-- `[0, 2^{-h}]` upper-tail lower bound for `dyadicCosSum c s` whenever `∀ k ∈ s, h + 1 ≤ k`. -/
theorem volumeReal_Icc_zero_inv_two_pow_dyadicCosSum_ge_ge {c : ℕ → ℝ} {s : Finset ℕ} {h : ℕ}
    {Λ : ℝ} (hh : ∀ k ∈ s, h + 1 ≤ k) (hsum : ∑ k ∈ s, (c k) ^ 2 = 1) (hΛ : ∀ k ∈ s, |c k| ≤ Λ)
    (t : ℝ) :
    ((2 : ℝ) ^ h)⁻¹ * (gaussianQ t - gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ)) ≤
      volume.real {x ∈ Set.Icc (0 : ℝ) (((2 : ℝ) ^ h)⁻¹) | t ≤ dyadicCosSum c s x} := by
  simpa only [Nat.cast_zero, zero_div, zero_add, one_div] using
    volumeReal_dyadicCell_dyadicCosSum_ge_ge hh hsum hΛ 0 t
end DyadicCellPeriodicity

/-! ### 5. Non-Vacuity and Non-Degeneracy Witnesses -/

section Witnesses

/-- Active `[Nontrivial]` non-vacuity witness for Gaposhkin's dyadic trigonometric Berry–Esseen
theorem on `unitInterval`: the two-term equal-weight family on `s = {1, 2}` with `c k = (√2)⁻¹`
satisfies all hypotheses of `ProbabilityTheory.kolmogorovSmirnovDist_dyadicTrigSum_le` with
`Λ = (√2)⁻¹ < 1`, is non-constant on `unitInterval`, and obeys the quantitative Berry–Esseen bound
uniformly over all phases `φ : ℝ`. -/
theorem exists_dyadicTrigBerryEsseen_witness :
    Nontrivial I ∧ ∃ (c : ℕ → ℝ) (s : Finset ℕ) (Λ : ℝ),
      (∀ k ∈ s, 1 ≤ k) ∧ (∑ k ∈ s, (c k) ^ 2 = 1) ∧ (∀ k ∈ s, |c k| ≤ Λ) ∧ Λ < 1 ∧
      (∃ x y : I, dyadicCosSum c s (x : ℝ) ≠ dyadicCosSum c s (y : ℝ)) ∧
      ∀ φ : ℝ, kolmogorovSmirnovDist
          ((volume : Measure I).map (fun x : I ↦ dyadicTrigSum c φ s (x : ℝ)))
          (gaussianReal 0 1) ≤ gaposhkinDyadicConst * Λ ^ (1 / 4 : ℝ) := by
  let c : ℕ → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹; let s : Finset ℕ := {1, 2}
  have hs : ∀ k ∈ s, 1 ≤ k := fun k hk ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> omega
  have hsum : ∑ k ∈ s, (c k) ^ 2 = 1 := by
    dsimp [s, c]; rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hΛ : ∀ k ∈ s, |c k| ≤ (Real.sqrt 2)⁻¹ := fun _ _ ↦ by
    dsimp [c]; rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos))]
  have hΛ_lt1 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt zero_le_one]; norm_num
  have hnonconst : ∃ x y : I, dyadicCosSum c s (x : ℝ) ≠ dyadicCosSum c s (y : ℝ) := by
    refine ⟨0, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩; simp only [dyadicCosSum_apply, s, c]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hcos_pi : Real.cos (2 * Real.pi * (2 : ℝ) ^ 1 * (1 / 4 : ℝ)) = -1 := by
      rw [show 2 * Real.pi * (2 : ℝ) ^ 1 * (1 / 4 : ℝ) = Real.pi by ring, Real.cos_pi]
    have hcos_2pi : Real.cos (2 * Real.pi * (2 : ℝ) ^ 2 * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (2 : ℝ) ^ 2 * (1 / 4 : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi]
    simp only [Set.Icc.coe_zero, mul_zero, Real.cos_zero, hcos_pi, hcos_2pi]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    intro heq; have hmul := congrArg (Real.sqrt 2 * ·) heq
    change Real.sqrt 2 * _ = Real.sqrt 2 * _ at hmul
    field_simp [hne] at hmul; linarith [Real.sq_sqrt zero_le_two]
  exact ⟨inferInstance, c, s, (Real.sqrt 2)⁻¹, hs, hsum, hΛ, hΛ_lt1, hnonconst,
    fun φ ↦ kolmogorovSmirnovDist_dyadicTrigSum_le hs hsum hΛ⟩

/-- **Non-degeneracy of the `O(Λ ^ (1 / 4))` error term**: for a single-frequency sum (`s = {1}`,
`c 1 = 1`, `Λ = 1`), the pushforward law of `dyadicCosSum c {1}` is supported in `[-√2, √2]` and
therefore lies at strictly positive Kolmogorov–Smirnov distance from `gaussianReal 0 1`. -/
theorem kolmogorovSmirnovDist_dyadicCosSum_singleton_pos :
    0 < kolmogorovSmirnovDist
      ((volume : Measure I).map (fun x : I ↦ dyadicCosSum (fun _ ↦ 1) {1} (x : ℝ)))
      (gaussianReal 0 1) := by
  let Y : I → ℝ := fun x ↦ dyadicCosSum (fun _ ↦ 1) {1} (x : ℝ)
  have hY_meas : Measurable Y := (measurable_dyadicCosSum _ _).comp measurable_subtypeVal
  have hY_le2 (x : I) : Y x ≤ 2 := by
    dsimp [Y]; rw [dyadicCosSum_apply, Finset.sum_singleton, one_mul]
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by positivity)).mpr (by norm_num)
    nlinarith [Real.cos_le_one (2 * Real.pi * (2 : ℝ) ^ 1 * (x : ℝ)), Real.sqrt_nonneg 2]
  have hcdf_Y : cdf ((volume : Measure I).map Y) 2 = 1 := by
    rw [cdf_eq_real, map_measureReal_apply hY_meas measurableSet_Iic]
    have huniv : Y ⁻¹' Set.Iic 2 = Set.univ := Set.eq_univ_of_forall fun x ↦ hY_le2 x
    rw [huniv, probReal_univ]
  have hpos : 0 < |cdf ((volume : Measure I).map Y) 2 - cdf (gaussianReal 0 1) 2| := by
    rw [hcdf_Y, abs_pos]; linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 2]
  exact hpos.trans_le (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ 2)
end Witnesses
end ProbabilityTheory
