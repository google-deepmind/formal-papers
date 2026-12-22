module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Positive Stable Probability Measures via LePage Series

This module constructs positive `α`-stable probability laws (`0 < α < 1`) directly from LePage
Poisson arrival series on an infinite product of standard exponential measures, with zero external
axioms:

* `TauCeti.posStableMeasure α`: pushforward of `∑' k, Γ_k ^ (-1/α)` under `Measure.infinitePi`
  of `ProbabilityTheory.expMeasure 1`, with exact Laplace transform
  `∫ s, rexp (-t * s) ∂(posStableMeasure α) = rexp (-posStableConst α * t ^ α)` proved by a
  short Fubini/FTC induction on finite arrival sums;
* explicit tail decay `(posStableMeasure α).real (Ioi R) ≤ C * R ^ (-α)`, truncated first moment
  `∫ s in Iic R, s ≤ C * R ^ (1 - α)`, and truncated/global `√s` moment bounds for `1/2 < α < 1`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Finite arrival-time integral identity -/

section ArrivalIdentity

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- `∫⁻ u > 0, e^{-u} u^N / N! du = 1`, directly from the Gamma(N+1, 1) density. -/
private lemma lintegral_exp_neg_mul_pow_div_factorial (N : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-u) * u ^ N / (N.factorial : ℝ)) = 1 := by
  have h1 := lintegral_gammaPDF_eq_one (a := (N : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
  have hneg : ∫⁻ u in Iic (0 : ℝ), gammaPDF ((N : ℝ) + 1) 1 u = 0 := by
    have hio : ∫⁻ u in Iio (0 : ℝ), gammaPDF ((N : ℝ) + 1) 1 u = 0 :=
      lintegral_gammaPDF_of_nonpos le_rfl
    have hsplit : Iic (0 : ℝ) = Iio (0 : ℝ) ∪ {0} := Iio_union_right.symm
    rw [hsplit, lintegral_union (measurableSet_singleton 0) (disjoint_singleton_right.2 (by simp)),
      hio, lintegral_singleton, volume_singleton, mul_zero, zero_add]
  have hsplit : (∫⁻ u, gammaPDF ((N : ℝ) + 1) 1 u) =
      (∫⁻ u in Iic (0 : ℝ), gammaPDF ((N : ℝ) + 1) 1 u) +
      (∫⁻ u in Ioi (0 : ℝ), gammaPDF ((N : ℝ) + 1) 1 u) := by
    rw [← lintegral_add_compl _ measurableSet_Iic, compl_Iic]
  have hIoi : ∫⁻ u in Ioi (0 : ℝ), gammaPDF ((N : ℝ) + 1) 1 u = 1 := by
    rw [hsplit, hneg, zero_add] at h1; exact h1
  rw [← hIoi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [gammaPDF_of_nonneg hu.le]
  congr 1
  have hG : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  rw [one_rpow, hG, add_sub_cancel_right, Real.rpow_natCast, one_mul]
  ring

/-- Translation of a `lintegral` on `Ioi a` to `Ioi 0`. -/
private lemma lintegral_Ioi_shift (a : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi a, f t = ∫⁻ u in Ioi (0 : ℝ), f (a + u) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self (fun u ↦ (Ioi a).indicator f u) a]
  congr 1; ext u
  by_cases hu : 0 < u
  · have ha : a < a + u := by linarith
    simp [Set.indicator, hu, ha]
  · have ha : ¬ a < a + u := by linarith
    simp [Set.indicator, hu, ha]

/-- **Arrival-time product formula**: for any continuous `h : ℝ → ℝ` taking values in `[0, 1]`
with antiderivative `H T = ∫ u in 0..T, h u`, the expected value of `∏_{k < N} h (a + Γ_k)`
under `N` i.i.d. `Exp(1)` interarrival times equals
`∫⁻ T > a, e^{-(T - a)} (H T - H a)^N / N! dT`. -/
private lemma lintegral_arrival_prod_eq {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh0 : ∀ u, 0 ≤ h u) (N : ℕ) :
    ∀ a : ℝ,
      ∫⁻ x : Fin N → ℝ,
          ENNReal.ofReal (∏ k : Fin N, h (a + ∑ j ∈ Iic k, x j))
          ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1) =
        ∫⁻ T in Ioi a, ENNReal.ofReal
          (rexp (-(T - a)) * ((∫ u in (0 : ℝ)..T, h u) - ∫ u in (0 : ℝ)..a, h u) ^ N /
            (N.factorial : ℝ)) := by
  let H : ℝ → ℝ := fun T ↦ ∫ u in (0 : ℝ)..T, h u
  have hH_deriv (s : ℝ) : HasDerivAt H (h s) s :=
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 s)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hh_cont.continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun s ↦ (hH_deriv s).continuousAt
  have hH_mono : Monotone H := by
    intro s t hst
    have hsub : H t - H s = ∫ u in s..t, h u := by
      dsimp [H]
      rw [sub_eq_iff_eq_add, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable 0 s) (hh_cont.intervalIntegrable s t)).symm
    have hnn : 0 ≤ ∫ u in s..t, h u :=
      intervalIntegral.integral_nonneg hst fun u _ ↦ hh0 u
    linarith
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction N with
  | zero =>
    intro a
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ expMeasure 1) :=
      Measure.pi.instIsProbabilityMeasure _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, lintegral_const,
      measure_univ, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [lintegral_Ioi_shift a]
    simpa [add_sub_cancel_left] using (lintegral_exp_neg_mul_pow_div_factorial 0).symm
  | succ N ih =>
    intro a
    set μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ expMeasure 1
    have : IsProbabilityMeasure μN := Measure.pi.instIsProbabilityMeasure _
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm ((expMeasure 1).prod μN)
        (Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ expMeasure 1) 0).symm
    have hmeas_prod : Measurable fun x : Fin (N + 1) → ℝ ↦
        ENNReal.ofReal (∏ k : Fin (N + 1), h (a + ∑ j ∈ Iic k, x j)) := by
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ ↦ ?_)
      refine hh_cont.measurable.comp (measurable_const.add ?_)
      exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have hstep1 :
        ∫⁻ x : Fin (N + 1) → ℝ,
            ENNReal.ofReal (∏ k : Fin (N + 1), h (a + ∑ j ∈ Iic k, x j))
            ∂(Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1) =
          ∫⁻ x₀ : ℝ, ENNReal.ofReal (h (a + x₀)) *
            (∫⁻ T in Ioi (a + x₀), ENNReal.ofReal
              (rexp (-(T - (a + x₀))) * (H T - H (a + x₀)) ^ N / (N.factorial : ℝ)))
            ∂(expMeasure 1) := by
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      have hfactor (p : ℝ × (Fin N → ℝ)) :
          ENNReal.ofReal (∏ k : Fin (N + 1), h (a + ∑ j ∈ Iic k, e.symm p j)) =
            ENNReal.ofReal (h (a + p.1)) *
            ENNReal.ofReal (∏ k : Fin N, h ((a + p.1) + ∑ j ∈ Iic k, p.2 j)) := by
        rw [← ENNReal.ofReal_mul (hh0 _)]
        congr 1
        rw [Fin.prod_univ_succ]
        congr 1
        · have h0 : Finset.Iic (0 : Fin (N + 1)) = {0} := by ext j; simp
          rw [h0, sum_singleton]
          simp [e, MeasurableEquiv.piFinSuccAbove]
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          congr 1
          have hsum : ∑ j ∈ Finset.Iic k.succ, e.symm p j = p.1 + ∑ j ∈ Finset.Iic k, p.2 j := by
            have hbi : Finset.Iic k.succ =
                insert 0 ((Finset.Iic k).map ⟨Fin.succ, Fin.succ_injective N⟩) := by
              ext j
              refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [Fin.succ_le_succ_iff]
            rw [hbi, sum_insert (by simp), sum_map]
            simp [e, MeasurableEquiv.piFinSuccAbove]
          rw [hsum, add_assoc]
      simp_rw [hfactor]
      have hm_pair : Measurable fun p : ℝ × (Fin N → ℝ) ↦
          ENNReal.ofReal (h (a + p.1)) *
          ENNReal.ofReal (∏ k : Fin N, h ((a + p.1) + ∑ j ∈ Iic k, p.2 j)) := by
        refine (ENNReal.measurable_ofReal.comp
          (hh_cont.measurable.comp (measurable_const.add measurable_fst))).mul ?_
        refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ ↦ ?_)
        refine hh_cont.measurable.comp ((measurable_const.add measurable_fst).add ?_)
        exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
      rw [lintegral_prod _ hm_pair.aemeasurable]
      refine lintegral_congr fun x₀ ↦ ?_
      dsimp only
      rw [lintegral_const_mul _ (by
        refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ ↦ ?_)
        refine hh_cont.measurable.comp (measurable_const.add ?_)
        exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)]
      rw [ih (a + x₀)]
    -- Rewrite `expMeasure 1` as Lebesgue integral on `Ioi 0`, then shift to `Ioi a`.
    let Φ : ℝ → ℝ → ℝ≥0∞ := fun s T ↦
      (Ioi s).indicator (fun T ↦
        ENNReal.ofReal (rexp (-(T - a)) * h s * (H T - H s) ^ N / (N.factorial : ℝ))) T
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hbase : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (rexp (-(p.2 - a)) * h p.1 * (H p.2 - H p.1) ^ N / (N.factorial : ℝ)) :=
        ENNReal.measurable_ofReal.comp
          ((((Real.continuous_exp.measurable.comp (measurable_snd.sub measurable_const).neg).mul
            (hh_cont.measurable.comp measurable_fst)).mul
            (((hH_cont.measurable.comp measurable_snd).sub
              (hH_cont.measurable.comp measurable_fst)).pow_const N)).div_const _)
      have heq : Function.uncurry Φ = Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal
            (rexp (-(p.2 - a)) * h p.1 * (H p.2 - H p.1) ^ N / (N.factorial : ℝ))) := by
        ext ⟨s, T⟩
        simp [Function.uncurry, Φ, Set.indicator]
      rw [heq]
      exact hbase.indicator hset
    have hinner_meas : Measurable fun s : ℝ ↦
        ENNReal.ofReal (h s) * ∫⁻ T in Ioi s, ENNReal.ofReal
          (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ)) := by
      have h1 : Measurable fun s : ℝ ↦ ∫⁻ T : ℝ, (Ioi s).indicator (fun T ↦
          ENNReal.ofReal (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ))) T := by
        refine Measurable.lintegral_prod_right ?_
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
          measurableSet_lt measurable_fst measurable_snd
        have hbase : Measurable fun p : ℝ × ℝ ↦
            ENNReal.ofReal (rexp (-(p.2 - p.1)) * (H p.2 - H p.1) ^ N / (N.factorial : ℝ)) :=
          ENNReal.measurable_ofReal.comp
            (((Real.continuous_exp.measurable.comp (measurable_snd.sub measurable_fst).neg).mul
              (((hH_cont.measurable.comp measurable_snd).sub
                (hH_cont.measurable.comp measurable_fst)).pow_const N)).div_const _)
        have heq : Function.uncurry (fun s : ℝ ↦ (Ioi s).indicator fun T ↦
            ENNReal.ofReal (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ))) =
            Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p : ℝ × ℝ ↦
              ENNReal.ofReal (rexp (-(p.2 - p.1)) * (H p.2 - H p.1) ^ N / (N.factorial : ℝ))) := by
          ext ⟨s, T⟩; simp [Function.uncurry, Set.indicator]
        rw [heq]; exact hbase.indicator hset
      have h2 : (fun s : ℝ ↦ ENNReal.ofReal (h s) * ∫⁻ T in Ioi s, ENNReal.ofReal
          (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ))) =
          (fun s : ℝ ↦ ENNReal.ofReal (h s) * ∫⁻ T : ℝ, (Ioi s).indicator (fun T ↦
            ENNReal.ofReal (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ))) T) := by
        ext s; rw [lintegral_indicator measurableSet_Ioi]
      rw [h2]
      exact (ENNReal.measurable_ofReal.comp hh_cont.measurable).mul h1
    have hstep2 :
        ∫⁻ x₀ : ℝ, ENNReal.ofReal (h (a + x₀)) *
          (∫⁻ T in Ioi (a + x₀), ENNReal.ofReal
            (rexp (-(T - (a + x₀))) * (H T - H (a + x₀)) ^ N / (N.factorial : ℝ)))
          ∂(expMeasure 1) =
        ∫⁻ s in Ioi a, ∫⁻ T in Ioi a, Φ s T := by
      have hexp_eq : expMeasure 1 = volume.withDensity (exponentialPDF 1) := by
        rw [expMeasure, gammaMeasure]; rfl
      have hinner_shift : Measurable fun x₀ : ℝ ↦ ENNReal.ofReal (h (a + x₀)) *
          ∫⁻ T in Ioi (a + x₀), ENNReal.ofReal
            (rexp (-(T - (a + x₀))) * (H T - H (a + x₀)) ^ N / (N.factorial : ℝ)) :=
        hinner_meas.comp (measurable_const.add measurable_id)
      have hm_pdf : Measurable (exponentialPDF 1) :=
        ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
      rw [hexp_eq, lintegral_withDensity_eq_lintegral_mul _ hm_pdf hinner_shift]
      simp only [Pi.mul_apply]
      let G : ℝ → ℝ≥0∞ := fun x₀ ↦ ENNReal.ofReal (h (a + x₀)) *
        ∫⁻ T in Ioi (a + x₀), ENNReal.ofReal
          (rexp (-(T - (a + x₀))) * (H T - H (a + x₀)) ^ N / (N.factorial : ℝ))
      have hsplit0 :
          (∫⁻ x₀ : ℝ, exponentialPDF 1 x₀ * G x₀) =
          ∫⁻ x₀ in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-x₀) * h (a + x₀)) *
            ∫⁻ T in Ioi (a + x₀), ENNReal.ofReal
              (rexp (-(T - (a + x₀))) * (H T - H (a + x₀)) ^ N / (N.factorial : ℝ)) := by
        rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), compl_Iic]
        have hzero : ∫⁻ x₀ in Iic (0 : ℝ), exponentialPDF 1 x₀ * G x₀ = 0 := by
          have hio : ∫⁻ x₀ in Iio (0 : ℝ), exponentialPDF 1 x₀ * G x₀ = 0 := by
            rw [setLIntegral_congr_fun measurableSet_Iio fun x₀ hx₀ ↦ by
              rw [exponentialPDF_of_neg hx₀, zero_mul], lintegral_zero]
          have hsp : Iic (0 : ℝ) = Iio (0 : ℝ) ∪ {0} := Iio_union_right.symm
          rw [hsp, lintegral_union (measurableSet_singleton 0)
            (disjoint_singleton_right.2 (by simp)), hio, lintegral_singleton,
            volume_singleton, mul_zero, zero_add]
        rw [hzero, zero_add]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x₀ hx₀ ↦ ?_
        dsimp only [G]
        rw [exponentialPDF_of_nonneg hx₀.le, one_mul, one_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      change (∫⁻ x₀ : ℝ, exponentialPDF 1 x₀ * G x₀) = _
      have hshift := lintegral_Ioi_shift a (fun s ↦
        ENNReal.ofReal (rexp (-(s - a)) * h s) *
          ∫⁻ T in Ioi s, ENNReal.ofReal (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ)))
      simp only [add_sub_cancel_left] at hshift
      rw [hsplit0, ← hshift]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hmeasT : Measurable fun T ↦
          ENNReal.ofReal (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ)) :=
        ENNReal.measurable_ofReal.comp
          (((Real.continuous_exp.measurable.comp (measurable_id.sub measurable_const).neg).mul
            ((hH_cont.measurable.sub measurable_const).pow_const N)).div_const _)
      rw [← lintegral_const_mul _ hmeasT, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun T ↦ ?_
      by_cases hTa : a < T
      · by_cases hTs : s < T
        · simp only [Set.indicator, Set.mem_Ioi, hTa, hTs, ↓reduceIte, Φ]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hh0 s))]
          congr 1
          have hexp_add : rexp (-(s - a)) * rexp (-(T - s)) = rexp (-(T - a)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (rexp (-(s - a)) * h s) * (rexp (-(T - s)) * (H T - H s) ^ N / (N.factorial : ℝ))
              = (rexp (-(s - a)) * rexp (-(T - s))) * h s * (H T - H s) ^ N / (N.factorial : ℝ) :=
                by ring
            _ = rexp (-(T - a)) * h s * (H T - H s) ^ N / (N.factorial : ℝ) := by rw [hexp_add]
        · simp [Set.indicator, hTa, hTs, Φ]
      · have hTs : ¬ s < T := fun h ↦ hTa (hs.trans h)
        simp [Set.indicator, hTa, hTs, Φ]
    rw [hstep1, hstep2, lintegral_lintegral_swap hΦ_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
    have hinner_eq : ∫⁻ s in Ioi a, Φ s T =
        ENNReal.ofReal (rexp (-(T - a))) *
          ∫⁻ s in Ioo a T, ENNReal.ofReal (h s * (H T - H s) ^ N / (N.factorial : ℝ)) := by
      have hm : Measurable fun s ↦ ENNReal.ofReal (h s * (H T - H s) ^ N / (N.factorial : ℝ)) :=
        ENNReal.measurable_ofReal.comp
          (((hh_cont.measurable.mul
            ((measurable_const.sub hH_cont.measurable).pow_const N))).div_const _)
      rw [← lintegral_const_mul _ hm, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hsa : a < s
      · by_cases hsT : s < T
        · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, hsa, hsT, and_self, ↓reduceIte, Φ]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1; ring
        · simp [Set.indicator, hsa, hsT, Φ]
      · simp [Set.indicator, hsa, Φ]
    rw [hinner_eq]
    have hftc : ∫ s in a..T, h s * (H T - H s) ^ N / (N.factorial : ℝ) =
        (H T - H a) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      let F : ℝ → ℝ := fun s ↦ -((H T - H s) ^ (N + 1) / ((N + 1).factorial : ℝ))
      have hderiv : ∀ s ∈ uIcc a T,
          HasDerivAt F (h s * (H T - H s) ^ N / (N.factorial : ℝ)) s := by
        intro s _
        have hsub : HasDerivAt (fun x ↦ H T - H x) (-h s) s :=
          (hasDerivAt_const s (H T)).sub (hH_deriv s) |>.congr_deriv (by ring)
        have hpow := hsub.pow (N + 1)
        have hdiv := hpow.div_const ((N + 1).factorial : ℝ)
        have hneg := hdiv.neg
        refine hneg.congr_deriv ?_
        have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
        have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
        rw [Nat.add_sub_cancel, hfac]; field_simp [hfac_ne, hN1_ne]
      have hint : IntervalIntegrable (fun s ↦ h s * (H T - H s) ^ N / (N.factorial : ℝ))
          volume a T :=
        ((hh_cont.mul ((continuous_const.sub hH_cont).pow N)).div_const _).intervalIntegrable a T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [F]
    have hlint_eq : ∫⁻ s in Ioo a T, ENNReal.ofReal (h s * (H T - H s) ^ N / (N.factorial : ℝ)) =
        ENNReal.ofReal ((H T - H a) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
      have hintOn : IntegrableOn (fun s ↦ h s * (H T - H s) ^ N / (N.factorial : ℝ))
          (Ioc a T) volume :=
        ((hh_cont.mul ((continuous_const.sub hH_cont).pow N)).div_const _).integrableOn_Ioc
      have hnn : ∀ᵐ s ∂(volume.restrict (Ioc a T)),
          0 ≤ h s * (H T - H s) ^ N / (N.factorial : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hHs : 0 ≤ H T - H s := sub_nonneg.2 (hH_mono hs.2)
        have hhs := hh0 s
        positivity
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hintOn hnn,
        ← intervalIntegral.integral_of_le hT.le, hftc]
    rw [hlint_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring

end ArrivalIdentity

/-! ### Section 2: Positive `α`-stable measure `posStableMeasure α` -/

section PositiveStable

/-- Normalization constant `c_α = ∫_0^∞ (1 - exp(-u^(-1/α))) du` for the positive `α`-stable
LePage series (`0 < α < 1`). -/
def posStableConst (α : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (1 - rexp (-u ^ (-1 / α)))

/-- Infinite i.i.d. product of unit exponential measures on `ℕ → ℝ`. -/
private def expSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

/-- Extended-real LePage series `∑' k, (Γ_k)^(-1/α)` on `ℕ → ℝ`. -/
private def lePageSumENN (α : ℝ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if 0 < ∑ j ∈ range (k + 1), ω j
    then ENNReal.ofReal ((∑ j ∈ range (k + 1), ω j) ^ (-1 / α))
    else ⊤

/-- Positive `α`-stable probability measure on `ℝ` (supported on `[0, ∞)`). -/
def posStableMeasure (α : ℝ) : Measure ℝ :=
  expSeqMeasure.map fun ω ↦ (lePageSumENN α ω).toReal

lemma integrableOn_one_sub_exp_neg_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun u : ℝ ↦ 1 - rexp (-u ^ (-1 / α))) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  have hmeas : Measurable fun u : ℝ ↦ 1 - rexp (-u ^ (-1 / α)) :=
    measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_id.pow_const (-1 / α)).neg))
  constructor
  · refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnn : 0 ≤ 1 - rexp (-u ^ (-1 / α)) := by
      have : rexp (-u ^ (-1 / α)) ≤ 1 := Real.exp_le_one_iff.2 (by
        linarith [Real.rpow_nonneg hu.1.le (-1 / α)])
      linarith
    rw [Real.norm_of_nonneg hnn]
    linarith [Real.exp_pos (-u ^ (-1 / α))]
  · have hlt : -1 / α < -1 := by
      rw [div_lt_iff₀ hα0]; linarith
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one)
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hrp_nn : 0 ≤ u ^ (-1 / α) := Real.rpow_nonneg hu0.le _
    have hle : 1 - rexp (-u ^ (-1 / α)) ≤ u ^ (-1 / α) := by
      linarith [Real.add_one_le_exp (-u ^ (-1 / α))]
    have hnn : 0 ≤ 1 - rexp (-u ^ (-1 / α)) := by
      have : rexp (-u ^ (-1 / α)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    rw [Real.norm_of_nonneg hnn]
    exact hle

lemma posStableConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < posStableConst α := by
  have hint := integrableOn_one_sub_exp_neg_rpow hα0 hα1
  have hle : ∫ u in Ioc (0 : ℝ) 1, (1 - rexp (-1)) ≤ posStableConst α := by
    calc ∫ u in Ioc (0 : ℝ) 1, (1 - rexp (-1))
        ≤ ∫ u in Ioc (0 : ℝ) 1, (1 - rexp (-u ^ (-1 / α))) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
          have hge1 : 1 ≤ u ^ (-1 / α) := by
            have hle1 : u ^ (1 / α) ≤ 1 := by
              simpa [Real.one_rpow] using Real.rpow_le_rpow hu.1.le hu.2 (by positivity : 0 ≤ 1 / α)
            rw [neg_div, Real.rpow_neg hu.1.le]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos hu.1 _)).2 hle1
          have : rexp (-u ^ (-1 / α)) ≤ rexp (-1) := Real.exp_le_exp.2 (by linarith)
          linarith
      _ ≤ ∫ u in Ioi (0 : ℝ), (1 - rexp (-u ^ (-1 / α))) := by
          refine setIntegral_mono_set hint ?_ Ioc_subset_Ioi_self.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have : rexp (-u ^ (-1 / α)) ≤ 1 := Real.exp_le_one_iff.2 (by
            linarith [Real.rpow_nonneg hu.le (-1 / α)])
          change 0 ≤ 1 - rexp (-u ^ (-1 / α))
          linarith
  have hval : ∫ u in Ioc (0 : ℝ) 1, (1 - rexp (-1)) = 1 - rexp (-1) := by
    simp
  have hpos : 0 < 1 - rexp (-1) := by
    have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  linarith

private lemma integral_one_sub_exp_neg_mul_rpow {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), (1 - rexp (-t * u ^ (-1 / α))) = posStableConst α * t ^ α := by
  have hc : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ 1 - rexp (-t * u ^ (-1 / α))) 0 hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcongr : ∫ x in Ioi (0 : ℝ), (1 - rexp (-t * (t ^ α * x) ^ (-1 / α))) =
      posStableConst α := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hpow : t * (t ^ α * x) ^ (-1 / α) = x ^ (-1 / α) := by
      rw [Real.mul_rpow hc.le hx.le, ← Real.rpow_mul ht.le,
        show α * (-1 / α) = -1 by field_simp [hα0.ne'], Real.rpow_neg_one, ← mul_assoc,
        mul_inv_cancel₀ ht.ne', one_mul]
    rw [neg_mul, hpow]
  rw [hcongr] at hsub
  have hmul := congrArg (fun z ↦ t ^ α * z) hsub.symm
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_comm (t ^ α)] at hmul
  exact hmul

private lemma continuous_lePageWeight {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    Continuous fun u : ℝ ↦ if 0 < u then rexp (-t * u ^ (-1 / α)) else 0 := by
  let g : ℝ → ℝ := fun u ↦ if 0 < u then rexp (-t * u ^ (-1 / α)) else 0
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : g =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with u hu
      simp [g, not_lt.2 (le_of_lt hu)]
    exact continuousAt_const.congr hev.symm
  · have hright : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have hev : g =ᶠ[𝓝[>] 0] fun u ↦ rexp (-t * u ^ (-1 / α)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        simp [g, hu0]
      refine Tendsto.congr' hev.symm ?_
      have h1 : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have h2 : Tendsto (fun v : ℝ ↦ v ^ (1 / α)) atTop atTop :=
        tendsto_rpow_atTop (by positivity)
      have h3 : Tendsto (fun u : ℝ ↦ u ^ (-1 / α)) (𝓝[>] 0) atTop := by
        refine (h2.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        simp only [Function.comp_apply, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, neg_div]
      have h4 : Tendsto (fun u : ℝ ↦ -t * u ^ (-1 / α)) (𝓝[>] 0) atBot := by
        simpa [Function.comp_def, neg_mul] using
          Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ht h3)
      exact Real.tendsto_exp_atBot.comp h4
    have hleft : Tendsto g (𝓝[≤] 0) (𝓝 0) := by
      have hev : g =ᶠ[𝓝[≤] 0] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0)
        simp [g, not_lt.2 hu]
      exact tendsto_const_nhds.congr' hev.symm
    have hval : g 0 = 0 := by simp [g]
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [hval]
    have hsup : 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := (nhdsLE_sup_nhdsGT 0).symm
    exact (tendsto_sup.2 ⟨hleft, hright⟩).mono_left hsup.le
  · have hev : g =ᶠ[𝓝 x] fun u ↦ rexp (-t * u ^ (-1 / α)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      have hu0 : 0 < u := hu
      simp [g, hu0]
    have hc : ContinuousAt (fun u : ℝ ↦ rexp (-t * u ^ (-1 / α))) x :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_rpow_const x (-1 / α) (Or.inl hx.ne')))
    exact hc.congr hev.symm

private instance isProbabilityMeasure_expSeqMeasure : IsProbabilityMeasure expSeqMeasure := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) :=
    fun _ ↦ isProbabilityMeasure_expMeasure zero_lt_one
  rw [expSeqMeasure]
  infer_instance

private lemma measurable_lePageSumENN (α : ℝ) : Measurable (lePageSumENN α) := by
  refine Measurable.tsum fun k ↦ ?_
  have hsum : Measurable fun ω : ℕ → ℝ ↦ ∑ j ∈ range (k + 1), ω j :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hset : MeasurableSet {ω : ℕ → ℝ | 0 < ∑ j ∈ range (k + 1), ω j} :=
    measurableSet_lt measurable_const hsum
  exact Measurable.ite hset
    (ENNReal.measurable_ofReal.comp (hsum.pow_const (-1 / α))) measurable_const

instance isProbabilityMeasure_posStableMeasure (α : ℝ) :
    IsProbabilityMeasure (posStableMeasure α) :=
  (Measure.isProbabilityMeasure_map_iff
    (ENNReal.measurable_toReal.comp (measurable_lePageSumENN α)).aemeasurable).2 inferInstance

lemma posStableMeasure_univ (α : ℝ) : posStableMeasure α Set.univ = 1 :=
  measure_univ

lemma ae_nonneg_posStableMeasure (α : ℝ) : ∀ᵐ s ∂(posStableMeasure α), 0 ≤ s :=
  (ae_map_iff (ENNReal.measurable_toReal.comp (measurable_lePageSumENN α)).aemeasurable
    (measurableSet_le measurable_const measurable_id)).2
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)

private lemma ae_pos_expSeqMeasure : ∀ᵐ ω ∂expSeqMeasure, ∀ j : ℕ, 0 < ω j := by
  rw [ae_all_iff]
  intro j
  have hmap : expSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω j) = expMeasure 1 := by
    have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) :=
      fun _ ↦ isProbabilityMeasure_expMeasure zero_lt_one
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) j
  have hmeas : expSeqMeasure {ω : ℕ → ℝ | ¬ 0 < ω j} = 0 := by
    have hpre : {ω : ℕ → ℝ | ¬ 0 < ω j} = (fun ω : ℕ → ℝ ↦ ω j) ⁻¹' Iic 0 := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic, hmap]
    have hle : expMeasure 1 (Iic 0) = ∫⁻ x in Iic (0 : ℝ), exponentialPDF 1 x := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]; rfl
    rw [hle]
    have hsp : Iic (0 : ℝ) = Iio (0 : ℝ) ∪ {0} := Iio_union_right.symm
    rw [hsp, lintegral_union (measurableSet_singleton 0) (disjoint_singleton_right.2 (by simp)),
      lintegral_exponentialPDF_of_nonpos le_rfl, lintegral_singleton, volume_singleton,
      mul_zero, zero_add]
  exact measure_mono_null (fun ω h ↦ h) hmeas

/-- Limit of the finite-arrival integral `K_N(0)` as `N → ∞`. -/
private lemma tendsto_arrival_integral_atTop {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    Tendsto
      (fun N : ℕ ↦ (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
        (rexp (-T) * (∫ u in (0 : ℝ)..T,
          (if 0 < u then rexp (-t * u ^ (-1 / α)) else 0)) ^ N /
          (N.factorial : ℝ))).toReal)
      atTop (𝓝 (rexp (-(posStableConst α * t ^ α)))) := by
  let h : ℝ → ℝ := fun u ↦ if 0 < u then rexp (-t * u ^ (-1 / α)) else 0
  have hh_cont : Continuous h := continuous_lePageWeight hα0 ht
  have hh0 (u : ℝ) : 0 ≤ h u := by dsimp [h]; split_ifs <;> positivity
  have hh1 (u : ℝ) : h u ≤ 1 := by
    dsimp [h]
    split_ifs with hu
    · exact Real.exp_le_one_iff.2 (by
        have := Real.rpow_nonneg hu.le (-1 / α); nlinarith)
    · exact zero_le_one
  let H : ℝ → ℝ := fun T ↦ ∫ u in (0 : ℝ)..T, h u
  let I : ℝ → ℝ := fun T ↦ ∫ u in Ioc (0 : ℝ) T, (1 - h u)
  let Iinf : ℝ := posStableConst α * t ^ α
  have hIinf_eq : Iinf = ∫ u in Ioi (0 : ℝ), (1 - rexp (-t * u ^ (-1 / α))) :=
    (integral_one_sub_exp_neg_mul_rpow hα0 ht).symm
  have hint_inf : IntegrableOn (fun u : ℝ ↦ 1 - rexp (-t * u ^ (-1 / α))) (Ioi 0) := by
    have hc : 0 < t ^ α := Real.rpow_pos_of_pos ht α
    have h0 := integrableOn_one_sub_exp_neg_rpow hα0 hα1
    -- Direct integrability by the same splitting as `integrableOn_one_sub_exp_neg_rpow`.
    have hsp : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsp, integrableOn_union]
    have hmeas : Measurable fun u : ℝ ↦ 1 - rexp (-t * u ^ (-1 / α)) :=
      measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const (-1 / α))))
    constructor
    · refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnn : 0 ≤ 1 - rexp (-t * u ^ (-1 / α)) := by
        have : rexp (-t * u ^ (-1 / α)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := Real.rpow_nonneg hu.1.le (-1 / α); nlinarith)
        linarith
      rw [Real.norm_of_nonneg hnn]
      linarith [Real.exp_pos (-t * u ^ (-1 / α))]
    · have hlt : -1 / α < -1 := by rw [div_lt_iff₀ hα0]; linarith
      refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul t)
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hrp := Real.rpow_nonneg hu0.le (-1 / α)
      have hnn : 0 ≤ 1 - rexp (-t * u ^ (-1 / α)) := by
        have : rexp (-t * u ^ (-1 / α)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      rw [Real.norm_of_nonneg hnn]
      linarith [Real.add_one_le_exp (-t * u ^ (-1 / α))]
  have hHT (T : ℝ) (hT : 0 ≤ T) : H T = T - I T := by
    have h1 : ∫ u in Ioc (0 : ℝ) T, (1 : ℝ) = T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT]
    have h2 : H T = ∫ u in Ioc (0 : ℝ) T, h u := intervalIntegral.integral_of_le hT
    have hsub : I T = (∫ u in Ioc (0 : ℝ) T, (1 : ℝ)) - ∫ u in Ioc (0 : ℝ) T, h u :=
      integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        hh_cont.integrableOn_Ioc
    linarith
  have hI_le_T (T : ℝ) (hT : 0 ≤ T) : I T ≤ T := by
    have hHnn : 0 ≤ H T := intervalIntegral.integral_nonneg hT fun u _ ↦ hh0 u
    linarith [hHT T hT]
  have hI_mono {M T : ℝ} (hM : 0 ≤ M) (hMT : M ≤ T) : I M ≤ I T := by
    refine setIntegral_mono_set (continuous_const.sub hh_cont).integrableOn_Ioc ?_
      (Ioc_subset_Ioc_right hMT).eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    change 0 ≤ 1 - h u
    linarith [hh1 u]
  have hI_le_inf (T : ℝ) (hT : 0 ≤ T) : I T ≤ Iinf := by
    rw [hIinf_eq]
    have heq : I T = ∫ u in Ioc (0 : ℝ) T, (1 - rexp (-t * u ^ (-1 / α))) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [h, hu.1]
    rw [heq]
    refine setIntegral_mono_set hint_inf ?_ Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hrp := Real.rpow_nonneg hu.le (-1 / α)
    have : rexp (-t * u ^ (-1 / α)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    change 0 ≤ 1 - rexp (-t * u ^ (-1 / α))
    linarith
  have hIinf_nn : 0 ≤ Iinf :=
    mul_nonneg (posStableConst_pos hα0 hα1).le (Real.rpow_pos_of_pos ht α).le
  have hK_le_one (N : ℕ) :
      ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ)) ≤ 1 := by
    rw [← lintegral_exp_neg_mul_pow_div_factorial N]
    refine setLIntegral_mono' measurableSet_Ioi fun T (hT : 0 < T) ↦ ?_
    have hHnn : 0 ≤ H T := intervalIntegral.integral_nonneg hT.le fun u _ ↦ hh0 u
    have hHle : H T ≤ T := by
      have hInn : 0 ≤ I T := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ by linarith [hh1 u]
      linarith [hHT T hT.le]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHnn hHle N) (Real.exp_pos _).le
  have hK_lower (N : ℕ) :
      ENNReal.ofReal (rexp (-Iinf)) ≤
        ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ)) := by
    have hsub : Ioi Iinf ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hIinf_nn
    calc ENNReal.ofReal (rexp (-Iinf))
        = ENNReal.ofReal (rexp (-Iinf)) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-u) * u ^ N / (N.factorial : ℝ)) := by
            rw [lintegral_exp_neg_mul_pow_div_factorial N, mul_one]
      _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-(Iinf + u)) * u ^ N / (N.factorial : ℝ)) := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            rw [neg_add, Real.exp_add]; ring
      _ = ∫⁻ T in Ioi Iinf, ENNReal.ofReal (rexp (-T) * (T - Iinf) ^ N / (N.factorial : ℝ)) := by
            rw [lintegral_Ioi_shift Iinf]; simp [add_sub_cancel_left]
      _ ≤ ∫⁻ T in Ioi Iinf, ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun T (hT : Iinf < T) ↦ ?_
            have hT0 : 0 ≤ T := hIinf_nn.trans hT.le
            have hge : T - Iinf ≤ H T := by linarith [hHT T hT0, hI_le_inf T hT0]
            refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sub_nonneg.2 hT.le) hge N) (Real.exp_pos _).le
      _ ≤ ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ)) :=
            lintegral_mono_set hsub
  have hK_upper (M : ℝ) (hM : 0 ≤ M) (N : ℕ) :
      ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ)) ≤
        ENNReal.ofReal (M ^ (N + 1) / (N.factorial : ℝ)) + ENNReal.ofReal (rexp (-I M)) := by
    have hsp : Ioi (0 : ℝ) = Ioc (0 : ℝ) M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi M) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2
    rw [hsp, lintegral_union measurableSet_Ioi hdisj]
    refine add_le_add ?_ ?_
    · calc ∫⁻ T in Ioc (0 : ℝ) M, ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ))
          ≤ ∫⁻ _ in Ioc (0 : ℝ) M, ENNReal.ofReal (M ^ N / (N.factorial : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun T hT ↦ ?_
            have hHnn : 0 ≤ H T := intervalIntegral.integral_nonneg hT.1.le fun u _ ↦ hh0 u
            have hInn : 0 ≤ I T :=
              setIntegral_nonneg measurableSet_Ioc fun u _ ↦ by linarith [hh1 u]
            have hHle : H T ≤ M := by linarith [hHT T hT.1.le, hT.2]
            have hexp1 : rexp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hT.1])
            refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
            calc rexp (-T) * H T ^ N ≤ 1 * M ^ N :=
                  mul_le_mul hexp1 (pow_le_pow_left₀ hHnn hHle N) (pow_nonneg hHnn N) zero_le_one
              _ = M ^ N := one_mul _
        _ = ENNReal.ofReal (M ^ (N + 1) / (N.factorial : ℝ)) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [pow_succ]; ring
    · have hIM_le : I M ≤ M := hI_le_T M hM
      calc ∫⁻ T in Ioi M, ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ))
          ≤ ∫⁻ T in Ioi M, ENNReal.ofReal (rexp (-T) * (T - I M) ^ N / (N.factorial : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun T (hT : M < T) ↦ ?_
            have hHnn : 0 ≤ H T := intervalIntegral.integral_nonneg (hM.trans hT.le) fun u _ ↦ hh0 u
            have hHle : H T ≤ T - I M := by
              linarith [hHT T (hM.trans hT.le), hI_mono hM hT.le]
            refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHnn hHle N) (Real.exp_pos _).le
        _ ≤ ∫⁻ T in Ioi (I M), ENNReal.ofReal (rexp (-T) * (T - I M) ^ N / (N.factorial : ℝ)) :=
            lintegral_mono_set (Ioi_subset_Ioi hIM_le)
        _ = ENNReal.ofReal (rexp (-I M)) := by
            rw [lintegral_Ioi_shift (I M)]
            have hrew : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal
                (rexp (-(I M + u)) * (I M + u - I M) ^ N / (N.factorial : ℝ))) =
                ENNReal.ofReal (rexp (-I M)) *
                  ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-u) * u ^ N / (N.factorial : ℝ)) := by
              rw [← lintegral_const_mul _ (by fun_prop)]
              refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1; rw [add_sub_cancel_left, neg_add, Real.exp_add]; ring
            rw [hrew, lintegral_exp_neg_mul_pow_div_factorial N, mul_one]
  -- Finish via `Metric.tendsto_atTop`: for any `ε > 0`, pick `M` with `e^{-I M} < e^{-Iinf} + ε/2`.
  have hI_tendsto : Tendsto I atTop (𝓝 Iinf) := by
    rw [hIinf_eq]
    exact (intervalIntegral_tendsto_integral_Ioi 0 hint_inf tendsto_id).congr'
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
        dsimp only [id]
        rw [intervalIntegral.integral_of_le hM]
        exact (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [h, hu.1]).symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_tend : Tendsto (fun M ↦ rexp (-I M)) atTop (𝓝 (rexp (-Iinf))) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hI_tendsto
  obtain ⟨M, hM0, hM_lt⟩ : ∃ M : ℝ, 0 ≤ M ∧ rexp (-I M) < rexp (-Iinf) + ε / 2 := by
    have hev := (tendsto_order.1 hexp_tend).2 (rexp (-Iinf) + ε / 2) (by linarith)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
    exact ⟨max M₀ 0, le_max_right _ _, hM₀ _ (le_max_left _ _)⟩
  have hpow_tend : Tendsto (fun N : ℕ ↦ M ^ (N + 1) / (N.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 := FloorSemiring.tendsto_pow_div_factorial_atTop M
    have h2 : (fun N : ℕ ↦ M ^ (N + 1) / (N.factorial : ℝ)) =
        fun N : ℕ ↦ M * (M ^ N / (N.factorial : ℝ)) := by
      ext N; rw [pow_succ]; ring
    rw [h2]
    simpa using h1.const_mul M
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.1 ((tendsto_order.1 hpow_tend).2 (ε / 2) (by linarith))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hfin : (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hK_le_one N)
  have hlo : rexp (-Iinf) ≤
      (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ))).toReal := by
    have := ENNReal.toReal_mono hfin (hK_lower N)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hhi :
      (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-T) * H T ^ N / (N.factorial : ℝ))).toReal ≤
        M ^ (N + 1) / (N.factorial : ℝ) + rexp (-I M) := by
    have hsum_fin : ENNReal.ofReal (M ^ (N + 1) / (N.factorial : ℝ)) +
        ENNReal.ofReal (rexp (-I M)) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have := ENNReal.toReal_mono hsum_fin (hK_upper M hM0 N)
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hN_lt := hN₀ N hN
  constructor <;> linarith

/-- **Exact Laplace transform of `posStableMeasure α`** (`0 < α < 1`):
`∫ s, rexp (-t * s) ∂(posStableMeasure α) = rexp (-posStableConst α * t ^ α)` for all `t ≥ 0`. -/
theorem laplace_posStableMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s, rexp (-t * s) ∂(posStableMeasure α) = rexp (-posStableConst α * t ^ α) := by
  have hmeas_S : Measurable fun ω : ℕ → ℝ ↦ (lePageSumENN α ω).toReal :=
    ENNReal.measurable_toReal.comp (measurable_lePageSumENN α)
  -- First prove the truncated-at-infinity integral formula for every `t > 0`.
  have hpos_trunc (t' : ℝ) (ht' : 0 < t') :
      ∫ ω, (if lePageSumENN α ω ≠ ⊤ then rexp (-t' * (lePageSumENN α ω).toReal) else 0)
        ∂expSeqMeasure = rexp (-(posStableConst α * t' ^ α)) := by
    let h : ℝ → ℝ := fun u ↦ if 0 < u then rexp (-t' * u ^ (-1 / α)) else 0
    have hh_cont : Continuous h := continuous_lePageWeight hα0 ht'
    have hh0 (u : ℝ) : 0 ≤ h u := by dsimp [h]; split_ifs <;> positivity
    have hh1 (u : ℝ) : h u ≤ 1 := by
      dsimp [h]
      split_ifs with hu
      · exact Real.exp_le_one_iff.2 (by
          have := Real.rpow_nonneg hu.le (-1 / α); nlinarith)
      · exact zero_le_one
    let f : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∏ k ∈ range N, h (∑ j ∈ range (k + 1), ω j)
    let g : (ℕ → ℝ) → ℝ := fun ω ↦
      if lePageSumENN α ω ≠ ⊤ then rexp (-t' * (lePageSumENN α ω).toReal) else 0
    have hf_int (N : ℕ) : ∫ ω, f N ω ∂expSeqMeasure =
        (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
          (rexp (-T) * (∫ u in (0 : ℝ)..T, h u) ^ N / (N.factorial : ℝ))).toReal := by
      have hf_meas : Measurable (f N) :=
        Finset.measurable_prod _ fun k _ ↦ hh_cont.measurable.comp
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
      have hf_nn : ∀ ω, 0 ≤ f N ω := fun ω ↦ Finset.prod_nonneg fun k _ ↦ hh0 _
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
        hf_meas.aestronglyMeasurable]
      congr 1
      let restrictN : (ℕ → ℝ) → (Fin N → ℝ) := fun ω i ↦ ω i.val
      have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) :=
        fun _ ↦ isProbabilityMeasure_expMeasure zero_lt_one
      have hmap : expSeqMeasure.map restrictN = Measure.pi fun _ : Fin N ↦ expMeasure 1 := by
        let e : Fin N ≃ (range N : Finset ℕ) :=
          { toFun := fun i ↦ ⟨i.val, mem_range.2 i.isLt⟩
            invFun := fun i ↦ ⟨i.val, mem_range.1 i.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hcomp : restrictN =
            (MeasurableEquiv.piCongrLeft (fun _ : (range N : Finset ℕ) ↦ ℝ) e).symm ∘
            Finset.restrict (range N) := rfl
        rw [expSeqMeasure, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
          @Measure.infinitePi_map_restrict _ _ _ (fun _ : ℕ ↦ expMeasure 1)
            (fun _ ↦ isProbabilityMeasure_expMeasure zero_lt_one) (range N)]
        have hmp := measurePreserving_piCongrLeft (fun _ : (range N : Finset ℕ) ↦ expMeasure 1) e
        exact hmp.symm.map_eq
      let φ : (Fin N → ℝ) → ℝ≥0∞ :=
        fun x ↦ ENNReal.ofReal (∏ k : Fin N, h (0 + ∑ j ∈ Iic k, x j))
      have hφ_meas : Measurable φ :=
        ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ ↦
          hh_cont.measurable.comp (measurable_const.add
            (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)))
      have hcomp_eq : (fun ω ↦ ENNReal.ofReal (f N ω)) = fun ω ↦ φ (restrictN ω) := by
        ext ω
        dsimp [φ, f, restrictN]
        congr 1
        rw [← Fin.prod_univ_eq_prod_range (fun k ↦ h (∑ j ∈ range (k + 1), ω j)) N]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [zero_add]
        congr 1
        have hsum_eq : ∑ j ∈ range (k.val + 1), ω j = ∑ j ∈ Iic k, ω j.val := by
          refine Finset.sum_nbij' (fun m ↦ if hm : m < N then ⟨m, hm⟩ else k)
            (fun j ↦ j.val) ?_ ?_ ?_ ?_ ?_
          · intro m hm
            have hm' : m < k.val + 1 := mem_range.1 hm
            have hmN : m < N := lt_of_lt_of_le hm' k.isLt
            simp [hmN, Fin.le_def]; omega
          · intro j hj
            simp only [Finset.mem_Iic, Fin.le_def] at hj
            exact mem_range.2 (by omega)
          · intro m hm
            have hm' : m < k.val + 1 := mem_range.1 hm
            have hmN : m < N := lt_of_lt_of_le hm' k.isLt
            simp [hmN]
          · intro j _
            simp [j.isLt]
          · intro m hm
            have hm' : m < k.val + 1 := mem_range.1 hm
            have hmN : m < N := lt_of_lt_of_le hm' k.isLt
            simp [hmN]
        exact hsum_eq
      have hmeas_res : Measurable restrictN :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val
      rw [hcomp_eq, ← lintegral_map hφ_meas hmeas_res, hmap]
      simpa [φ] using lintegral_arrival_prod_eq hh_cont hh0 N 0
    have hf_lim : ∀ᵐ ω ∂expSeqMeasure, Tendsto (fun N ↦ f N ω) atTop (𝓝 (g ω)) := by
      filter_upwards [ae_pos_expSeqMeasure] with ω hω
      have hΓ_pos (k : ℕ) : 0 < ∑ j ∈ range (k + 1), ω j :=
        Finset.sum_pos (fun j _ ↦ hω j) ⟨0, mem_range.2 (Nat.succ_pos k)⟩
      let a : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((∑ j ∈ range (k + 1), ω j) ^ (-1 / α))
      have hS_eq : lePageSumENN α ω = ∑' k : ℕ, a k := by
        dsimp [lePageSumENN, a]
        exact tsum_congr fun k ↦ by simp [hΓ_pos k]
      have hf_eq (N : ℕ) : f N ω = rexp (-t' * (∑ k ∈ range N, a k).toReal) := by
        dsimp [f, h, a]
        have hprod : ∏ k ∈ range N,
            (if 0 < ∑ j ∈ range (k + 1), ω j
              then rexp (-t' * (∑ j ∈ range (k + 1), ω j) ^ (-1 / α)) else 0) =
            ∏ k ∈ range N, rexp (-t' * (∑ j ∈ range (k + 1), ω j) ^ (-1 / α)) :=
          Finset.prod_congr rfl fun k _ ↦ by simp [hΓ_pos k]
        rw [hprod, ← Real.exp_sum, ← Finset.mul_sum,
          ENNReal.toReal_sum (fun k _ ↦ ENNReal.ofReal_ne_top)]
        congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hΓ_pos k).le _)]
      have hpart_tend : Tendsto (fun N ↦ ∑ k ∈ range N, a k) atTop (𝓝 (lePageSumENN α ω)) := by
        rw [hS_eq]; exact ENNReal.tendsto_nat_tsum a
      by_cases hfin : lePageSumENN α ω ≠ ⊤
      · have htoReal : Tendsto (fun N ↦ (∑ k ∈ range N, a k).toReal) atTop
            (𝓝 (lePageSumENN α ω).toReal) :=
          (ENNReal.continuousAt_toReal hfin).tendsto.comp hpart_tend
        have hexp := Real.continuous_exp.continuousAt.tendsto.comp (htoReal.const_mul (-t'))
        simpa [Function.comp_def, g, hfin, hf_eq] using hexp
      · push Not at hfin
        rw [hfin] at hpart_tend
        have htoTop : Tendsto (fun N ↦ (∑ k ∈ range N, a k).toReal) atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro B
          have hB : ENNReal.ofReal (max B 0) < ⊤ := ENNReal.ofReal_lt_top
          obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
            ((tendsto_order.1 hpart_tend).1 (ENNReal.ofReal (max B 0)) hB)
          rw [Filter.eventually_atTop]
          refine ⟨N₀, fun N hN ↦ ?_⟩
          have hne : ∑ k ∈ range N, a k ≠ ⊤ :=
            ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.ofReal_ne_top
          have hle := ENNReal.toReal_mono hne (hN₀ N hN).le
          rw [ENNReal.toReal_ofReal (le_max_right B 0)] at hle
          exact (le_max_left B 0).trans hle
        have hbot : Tendsto (fun N ↦ -t' * (∑ k ∈ range N, a k).toReal) atTop atBot := by
          simpa [Function.comp_def, neg_mul] using
            Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ht' htoTop)
        simpa [Function.comp_def, g, hfin, hf_eq] using Real.tendsto_exp_atBot.comp hbot
    have hdom : Tendsto (fun N ↦ ∫ ω, f N ω ∂expSeqMeasure) atTop
        (𝓝 (∫ ω, g ω ∂expSeqMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_
        hf_lim
      · intro N
        exact (Finset.measurable_prod _ fun k _ ↦ hh_cont.measurable.comp
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)).aestronglyMeasurable
      · intro N
        refine Eventually.of_forall fun ω ↦ ?_
        have hnn : 0 ≤ f N ω := Finset.prod_nonneg fun k _ ↦ hh0 _
        have hle_all : ∀ M : ℕ, f M ω ≤ 1 := by
          intro M
          induction M with
          | zero => simp [f]
          | succ k ih =>
            have hstep : f (k + 1) ω = f k ω * h (∑ j ∈ range (k + 1), ω j) :=
              Finset.prod_range_succ _ k
            rw [hstep]
            calc f k ω * h (∑ j ∈ range (k + 1), ω j)
                ≤ 1 * 1 := mul_le_mul ih (hh1 _) (hh0 _) zero_le_one
              _ = 1 := one_mul 1
        rw [Real.norm_of_nonneg hnn]
        exact hle_all N
    have hlim2 := tendsto_arrival_integral_atTop hα0 hα1 ht'
    simp_rw [hf_int] at hdom
    exact tendsto_nhds_unique hdom hlim2
  -- Deduce `lePageSumENN α ω ≠ ⊤` a.e. by sending `t' = 1 / (m + 1) ↓ 0`!
  have hae_fin : ∀ᵐ ω ∂expSeqMeasure, lePageSumENN α ω ≠ ⊤ := by
    let seq : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦
      if lePageSumENN α ω = ⊤
      then 0 else rexp (-((m + 1 : ℝ)⁻¹) * (lePageSumENN α ω).toReal)
    let ind : (ℕ → ℝ) → ℝ := fun ω ↦ if lePageSumENN α ω = ⊤ then 0 else 1
    have hseq_lim : ∀ ω, Tendsto (fun m ↦ seq m ω) atTop (𝓝 (ind ω)) := by
      intro ω
      by_cases htop : lePageSumENN α ω = ⊤
      · have hseq_eq : (fun m : ℕ ↦ seq m ω) = fun _ ↦ 0 := by ext m; simp [seq, htop]
        have hind_eq : ind ω = 0 := by simp [ind, htop]
        rw [hseq_eq, hind_eq]
        exact tendsto_const_nhds
      · have hseq_eq : (fun m : ℕ ↦ seq m ω) =
            fun m : ℕ ↦ rexp (-(((m : ℝ) + 1)⁻¹) * (lePageSumENN α ω).toReal) := by
          ext m; simp [seq, htop]
        have hind_eq : ind ω = 1 := by simp [ind, htop]
        rw [hseq_eq, hind_eq]
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have harg : Tendsto (fun m : ℕ ↦ -(((m : ℝ) + 1)⁻¹) * (lePageSumENN α ω).toReal)
            atTop (𝓝 0) := by
          simpa using (hinv.neg).mul_const (lePageSumENN α ω).toReal
        simpa [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp harg
    have hdom : Tendsto (fun m ↦ ∫ ω, seq m ω ∂expSeqMeasure) atTop
        (𝓝 (∫ ω, ind ω ∂expSeqMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
        ?_ (Eventually.of_forall hseq_lim)
      · intro m
        have hset : MeasurableSet {ω | lePageSumENN α ω = ⊤} :=
          (measurableSet_singleton ⊤).preimage (measurable_lePageSumENN α)
        exact (Measurable.ite hset measurable_const
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul hmeas_S))).aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun ω ↦ ?_
        by_cases htop : lePageSumENN α ω = ⊤
        · simp [seq, htop]
        · have hval_eq : seq m ω = rexp (-(((m : ℝ) + 1)⁻¹) * (lePageSumENN α ω).toReal) := by
            simp [seq, htop]
          rw [hval_eq, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.2 (by
            have hnn : 0 ≤ (lePageSumENN α ω).toReal := ENNReal.toReal_nonneg
            have hpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
            nlinarith)
    have hval (m : ℕ) : ∫ ω, seq m ω ∂expSeqMeasure =
        rexp (-(posStableConst α * ((m : ℝ) + 1)⁻¹ ^ α)) := by
      have hseq_eq : seq m = fun ω ↦
          if lePageSumENN α ω ≠ ⊤
          then rexp (-(((m : ℝ) + 1)⁻¹) * (lePageSumENN α ω).toReal) else 0 := by
        ext ω; by_cases htop : lePageSumENN α ω = ⊤ <;> simp [seq, htop]
      rw [hseq_eq]
      exact hpos_trunc ((m : ℝ) + 1)⁻¹ (by positivity)
    have hlim_one : Tendsto (fun m : ℕ ↦ rexp (-(posStableConst α * ((m : ℝ) + 1)⁻¹ ^ α)))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrp : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ α) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hα0.ne'] using
          (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp hinv
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
        ((hrp.const_mul (posStableConst α)).neg)
    simp_rw [hval] at hdom
    have hind_eq : ∫ ω, ind ω ∂expSeqMeasure = 1 := tendsto_nhds_unique hdom hlim_one
    have hset : MeasurableSet {ω | lePageSumENN α ω ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage (measurable_lePageSumENN α)
    have hind_meas : ∫ ω, ind ω ∂expSeqMeasure = expSeqMeasure.real {ω | lePageSumENN α ω ≠ ⊤} := by
      have hrew : ind = Set.indicator {ω | lePageSumENN α ω ≠ ⊤} (1 : (ℕ → ℝ) → ℝ) := by
        ext ω; simp [ind, Set.indicator]
      rw [hrew, integral_indicator_one hset]
    rw [hind_meas] at hind_eq
    have hcompl : expSeqMeasure {ω | ¬ lePageSumENN α ω ≠ ⊤} = 0 := by
      have h1 : expSeqMeasure {ω | lePageSumENN α ω ≠ ⊤} = 1 := by
        have hfin : expSeqMeasure {ω | lePageSumENN α ω ≠ ⊤} ≠ ⊤ := measure_ne_top _ _
        rwa [Measure.real, ENNReal.toReal_eq_one_iff] at hind_eq
      have hadd := measure_add_measure_compl hset (μ := expSeqMeasure)
      rw [measure_univ, h1] at hadd
      have hsub := ENNReal.add_right_inj ENNReal.one_ne_top |>.1 (hadd.trans (add_zero 1).symm)
      simpa [Set.compl_def] using hsub
    exact measure_mono_null (fun _ h ↦ h) hcompl
  -- Now finish for both `t = 0` and `t > 0`.
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hmeas_exp : AEStronglyMeasurable (fun s : ℝ ↦ rexp (-t * s)) (posStableMeasure α) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    rw [posStableMeasure, integral_map hmeas_S.aemeasurable hmeas_exp]
    have hae : (fun ω ↦ rexp (-t * (lePageSumENN α ω).toReal)) =ᵐ[expSeqMeasure]
        fun ω ↦ if lePageSumENN α ω ≠ ⊤ then rexp (-t * (lePageSumENN α ω).toReal) else 0 := by
      filter_upwards [hae_fin] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, hpos_trunc t ht_pos]
    congr 1; ring

/-- Power-law upper tail bound for `posStableMeasure α`:
`P(S > R) ≤ (c_α / (1 - e⁻¹)) * R ^ (-α)` for all `R > 0`. -/
lemma posStableMeasure_Ioi_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) :
    (posStableMeasure α).real (Ioi R) ≤
      (posStableConst α / (1 - rexp (-1))) * R ^ (-α) := by
  have he1_pos : 0 < 1 - rexp (-1) := by
    have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  have hint_exp : Integrable (fun s : ℝ ↦ rexp (-(R⁻¹) * s)) (posStableMeasure α) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_posStableMeasure α] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [inv_pos.2 hR])
  have hint : Integrable (fun s : ℝ ↦ 1 - rexp (-(R⁻¹) * s)) (posStableMeasure α) :=
    (integrable_const 1).sub hint_exp
  have hmarkov : (1 - rexp (-1)) * (posStableMeasure α).real (Ioi R) ≤
      ∫ s, (1 - rexp (-(R⁻¹) * s)) ∂(posStableMeasure α) := by
    calc (1 - rexp (-1)) * (posStableMeasure α).real (Ioi R)
        = ∫ _ in Ioi R, (1 - rexp (-1)) ∂(posStableMeasure α) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in Ioi R, (1 - rexp (-(R⁻¹) * s)) ∂(posStableMeasure α) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint.integrableOn measurableSet_Ioi fun s (hs : R < s) ↦ ?_
          have h1 : 1 ≤ R⁻¹ * s := by
            rw [← div_eq_inv_mul, one_le_div hR]; exact hs.le
          have : rexp (-(R⁻¹) * s) ≤ rexp (-1) := Real.exp_le_exp.2 (by linarith)
          linarith
      _ ≤ ∫ s, (1 - rexp (-(R⁻¹) * s)) ∂(posStableMeasure α) := by
          refine setIntegral_le_integral hint ?_
          filter_upwards [ae_nonneg_posStableMeasure α] with s hs
          have : rexp (-(R⁻¹) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [inv_pos.2 hR])
          change 0 ≤ 1 - rexp (-(R⁻¹) * s)
          linarith
  have hval : ∫ s, (1 - rexp (-(R⁻¹) * s)) ∂(posStableMeasure α) =
      1 - rexp (-posStableConst α * R ^ (-α)) := by
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul,
      laplace_posStableMeasure hα0 hα1 (inv_nonneg.2 hR.le), Real.inv_rpow hR.le,
      ← Real.rpow_neg hR.le]
  have hub : 1 - rexp (-posStableConst α * R ^ (-α)) ≤ posStableConst α * R ^ (-α) := by
    linarith [Real.add_one_le_exp (-posStableConst α * R ^ (-α))]
  rw [div_mul_eq_mul_div, le_div_iff₀ he1_pos]
  linarith

/-- Truncated first moment bound `∫ s in Iic R, s ∂(posStableMeasure α) ≤ C * R ^ (1 - α)`. -/
lemma integral_posStableMeasure_Iic_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) :
    ∫ s in Iic R, s ∂(posStableMeasure α) ≤
      (posStableConst α / ((1 - rexp (-1)) * (1 - α))) * R ^ (1 - α) := by
  let μ := posStableMeasure α
  have hint : IntegrableOn (fun s : ℝ ↦ s) (Iic R) μ := by
    refine Integrable.mono' (integrableOn_const (C := R) (hs := measure_ne_top _ _))
      measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (ae_nonneg_posStableMeasure α),
      ae_restrict_mem measurableSet_Iic] with s hs0 hsR
    rw [Real.norm_of_nonneg hs0]; exact hsR
  have hnn : ∀ᵐ s ∂(μ.restrict (Iic R)), 0 ≤ s := ae_restrict_of_ae (ae_nonneg_posStableMeasure α)
  have htonelli : ∫⁻ s in Iic R, ENNReal.ofReal s ∂μ =
      ∫⁻ t in Ioo (0 : ℝ) R, μ (Ioc t R) := by
    have hlayer (s : ℝ) (hs0 : 0 ≤ s) (hsR : s ≤ R) :
        ENNReal.ofReal s = ∫⁻ t in Ioo (0 : ℝ) R, (Ioo (0 : ℝ) s).indicator (fun _ ↦ 1) t := by
      have hsub : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) R := Ioo_subset_Ioo_right hsR
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left hsub, setLIntegral_const, one_mul, Real.volume_Ioo,
        sub_zero]
    have hae : (fun s ↦ ENNReal.ofReal s) =ᵐ[μ.restrict (Iic R)]
        fun s ↦ ∫⁻ t in Ioo (0 : ℝ) R, (Ioo (0 : ℝ) s).indicator (fun _ ↦ 1) t := by
      filter_upwards [hnn, ae_restrict_mem measurableSet_Iic] with s hs0 hsR
      exact hlayer s hs0 hsR
    rw [lintegral_congr_ae hae]
    have hmeas_pair :
        Measurable fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) p.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have heq : (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) p.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
          Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} (fun _ ↦ 1) := by
        ext ⟨s, t⟩; simp [Set.indicator]
      rw [heq]; exact measurable_const.indicator hset
    rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have heq : (fun s ↦ (Ioo (0 : ℝ) s).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
        (Ioi t).indicator (fun _ ↦ 1) := by
      ext s; simp [Set.indicator, ht.1]
    rw [heq, lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Ioi]
    congr 1
  have hle_tail : ∫⁻ t in Ioo (0 : ℝ) R, μ (Ioc t R) ≤
      ∫⁻ t in Ioo (0 : ℝ) R,
        ENNReal.ofReal ((posStableConst α / (1 - rexp (-1))) * t ^ (-α)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hsub : μ (Ioc t R) ≤ μ (Ioi t) := measure_mono Ioc_subset_Ioi_self
    have hfin : μ (Ioi t) ≠ ⊤ := measure_ne_top _ _
    calc μ (Ioc t R) ≤ μ (Ioi t) := hsub
      _ = ENNReal.ofReal (μ.real (Ioi t)) := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal ((posStableConst α / (1 - rexp (-1))) * t ^ (-α)) :=
          ENNReal.ofReal_le_ofReal (posStableMeasure_Ioi_le hα0 hα1 ht.1)
  have hC_pos : 0 < posStableConst α / (1 - rexp (-1)) := by
    have h1 := posStableConst_pos hα0 hα1
    have h2 : 0 < 1 - rexp (-1) := by
      have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
    positivity
  have hrp_int : IntegrableOn (fun t : ℝ ↦ (posStableConst α / (1 - rexp (-1))) * t ^ (-α))
      (Ioc 0 R) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).1.const_mul _
  have hrp_val : ∫ t in Ioc (0 : ℝ) R, (posStableConst α / (1 - rexp (-1))) * t ^ (-α) =
      (posStableConst α / ((1 - rexp (-1)) * (1 - α))) * R ^ (1 - α) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith : -1 < -α)),
      Real.zero_rpow (by linarith), sub_zero]
    have h1 : -α + 1 = 1 - α := by ring
    have hne1 : 1 - rexp (-1) ≠ 0 := by
      have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
    have hne2 : 1 - α ≠ 0 := by linarith
    rw [h1]; field_simp [hne1, hne2]
  have hrhs_eq : ∫⁻ t in Ioo (0 : ℝ) R,
        ENNReal.ofReal ((posStableConst α / (1 - rexp (-1))) * t ^ (-α)) =
      ENNReal.ofReal ((posStableConst α / ((1 - rexp (-1)) * (1 - α))) * R ^ (1 - α)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hrp_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg hC_pos.le (Real.rpow_nonneg ht.1.le _)),
      hrp_val]
  have hmain : ENNReal.ofReal (∫ s in Iic R, s ∂μ) ≤
      ENNReal.ofReal ((posStableConst α / ((1 - rexp (-1)) * (1 - α))) * R ^ (1 - α)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn, htonelli, ← hrhs_eq]
    exact hle_tail
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have h1 : 0 < 1 - α := by linarith
    have h2 := posStableConst_pos hα0 hα1
    have h3 : 0 < 1 - rexp (-1) := by
      have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
    positivity)).1 hmain

/-- Tail `√s` moment bound for `1 / 2 < α < 1` and `R > 0`, also yielding
`IntegrableOn √· (Ioi R)`. -/
lemma lintegral_sqrt_posStableMeasure_Ioi_le {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ s in Ioi R, ENNReal.ofReal (√s) ∂(posStableMeasure α) ≤
      ENNReal.ofReal ((posStableConst α / (1 - rexp (-1))) *
        (1 + 1 / (2 * α - 1)) * R ^ (1 / 2 - α)) := by
  have hα0 : 0 < α := by linarith
  let μ := posStableMeasure α
  let C : ℝ := posStableConst α / (1 - rexp (-1))
  have hC_pos : 0 < C := by
    have h1 := posStableConst_pos hα0 hα1
    have h2 : 0 < 1 - rexp (-1) := by
      have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
    positivity
  have hlayer (s : ℝ) (hs : R < s) :
      ENNReal.ofReal (√s) = ENNReal.ofReal (√R) +
        ∫⁻ t in Ioi R, (Ioo R s).indicator
          (fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) t := by
    have hsub : Ioo R s ⊆ Ioi R := Ioo_subset_Ioi_self
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hsub, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) (Ioc R s) volume :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2)).1.const_mul _
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioc R s)), 0 ≤ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hR.trans ht.1).le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show (1 / 2 : ℝ) * ((√s - √R) / (1 / 2)) = √s - √R by ring,
      ← ENNReal.ofReal_add (Real.sqrt_nonneg R) (sub_nonneg.2 (Real.sqrt_le_sqrt hs.le)),
      add_sub_cancel]
  have hae : (fun s ↦ ENNReal.ofReal (√s)) =ᵐ[μ.restrict (Ioi R)]
      fun s ↦ ENNReal.ofReal (√R) +
        ∫⁻ t in Ioi R, (Ioo R s).indicator
          (fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hlayer s hs
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, setLIntegral_const]
  have hmeas_pair : Measurable fun p : ℝ × ℝ ↦
      (Ioo R p.1).indicator (fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) p.2 := by
    have hset : MeasurableSet {p : ℝ × ℝ | R < p.2 ∧ p.2 < p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hbase : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_snd.pow_const (-1 / 2 : ℝ)))
    have heq : (fun p : ℝ × ℝ ↦
        (Ioo R p.1).indicator (fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) p.2) =
        Set.indicator {p : ℝ × ℝ | R < p.2 ∧ p.2 < p.1}
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ))) := by
      ext ⟨s, t⟩; simp [Set.indicator]
    rw [heq]; exact hbase.indicator hset
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hswap_eq : ∫⁻ t in Ioi R, ∫⁻ s in Ioi R,
      (Ioo R s).indicator (fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) t ∂μ =
      ∫⁻ t in Ioi R, ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) * μ (Ioi t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : R < t) ↦ ?_
    have heq : (fun s ↦ (Ioo R s).indicator
        (fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) t) =
        (Ioi t).indicator (fun _ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) := by
      ext s; simp [Set.indicator, ht]
    rw [heq, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
      Measure.restrict_apply measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left (Ioi_subset_Ioi ht.le)]
  rw [hswap_eq]
  have hterm1 : ENNReal.ofReal (√R) * μ (Ioi R) ≤
      ENNReal.ofReal (C * R ^ (1 / 2 - α)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Ioi R)),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg R)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htail := posStableMeasure_Ioi_le hα0 hα1 hR
    calc √R * μ.real (Ioi R) ≤ √R * (C * R ^ (-α)) :=
          mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg R)
      _ = C * (R ^ (1 / 2 : ℝ) * R ^ (-α)) := by rw [Real.sqrt_eq_rpow]; ring
      _ = C * R ^ (1 / 2 - α) := by rw [← Real.rpow_add hR, sub_eq_add_neg]
  have hterm2 : ∫⁻ t in Ioi R, ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) * μ (Ioi t) ≤
      ENNReal.ofReal (C * (1 / (2 * α - 1)) * R ^ (1 / 2 - α)) := by
    have hlt : -1 / 2 - α < -1 := by linarith
    have hint_tail : IntegrableOn (fun t : ℝ ↦ (C / 2) * t ^ (-1 / 2 - α)) (Ioi R) volume :=
      (integrableOn_Ioi_rpow_of_lt hlt hR).const_mul (C / 2)
    have hval_tail : ∫ t in Ioi R, (C / 2) * t ^ (-1 / 2 - α) =
        C * (1 / (2 * α - 1)) * R ^ (1 / 2 - α) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hR,
        show (-1 / 2 - α) + 1 = 1 / 2 - α by ring]
      have hne : 2 * α - 1 ≠ 0 := by linarith
      have hden : 1 / 2 - α = -((2 * α - 1) / 2) := by ring
      rw [hden]; field_simp [hne]
    calc ∫⁻ t in Ioi R, ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) * μ (Ioi t)
        ≤ ∫⁻ t in Ioi R, ENNReal.ofReal ((C / 2) * t ^ (-1 / 2 - α)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : R < t) ↦ ?_
          have ht0 : 0 < t := hR.trans ht
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Ioi t)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) * μ.real (Ioi t)
              ≤ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) * (C * t ^ (-α)) :=
                mul_le_mul_of_nonneg_left (posStableMeasure_Ioi_le hα0 hα1 ht0) (by positivity)
            _ = (C / 2) * (t ^ (-1 / 2 : ℝ) * t ^ (-α)) := by ring
            _ = (C / 2) * t ^ (-1 / 2 - α) := by rw [← Real.rpow_add ht0, sub_eq_add_neg]
      _ = ENNReal.ofReal (C * (1 / (2 * α - 1)) * R ^ (1 / 2 - α)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg (by positivity) (Real.rpow_nonneg (hR.trans ht).le _)),
            hval_tail]
  calc ENNReal.ofReal (√R) * μ (Ioi R) +
        ∫⁻ t in Ioi R, ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) * μ (Ioi t)
      ≤ ENNReal.ofReal (C * R ^ (1 / 2 - α)) +
        ENNReal.ofReal (C * (1 / (2 * α - 1)) * R ^ (1 / 2 - α)) := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (C * (1 + 1 / (2 * α - 1)) * R ^ (1 / 2 - α)) := by
        have h2a : 0 < 2 * α - 1 := by linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- `√s` is integrable with respect to `posStableMeasure α` whenever `1 / 2 < α < 1`. -/
lemma integrable_sqrt_posStableMeasure {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    Integrable (fun s : ℝ ↦ √s) (posStableMeasure α) := by
  let μ := posStableMeasure α
  refine ⟨Real.continuous_sqrt.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun s ↦ ‖√s‖ₑ) = fun s ↦ ENNReal.ofReal (√s) := by
    ext s; rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg s)]
  rw [heq, ← lintegral_add_compl _ measurableSet_Iic (s := Iic (1 : ℝ)), compl_Iic]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · calc ∫⁻ s in Iic (1 : ℝ), ENNReal.ofReal (√s) ∂μ
        ≤ ∫⁻ _ in Iic (1 : ℝ), 1 ∂μ := by
          refine setLIntegral_mono' measurableSet_Iic fun s (hs : s ≤ 1) ↦ ?_
          exact ENNReal.ofReal_le_one.2 ((Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one)
      _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one
      _ < ⊤ := ENNReal.one_lt_top
  · exact (lintegral_sqrt_posStableMeasure_Ioi_le hα_half hα1 zero_lt_one).trans_lt
      ENNReal.ofReal_lt_top

/-- Tail `√s` Bochner integral bound on `Ioi R` for `1 / 2 < α < 1` and `R > 0`. -/
lemma integral_sqrt_posStableMeasure_Ioi_le {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    {R : ℝ} (hR : 0 < R) :
    ∫ s in Ioi R, √s ∂(posStableMeasure α) ≤
      (posStableConst α / (1 - rexp (-1))) * (1 + 1 / (2 * α - 1)) * R ^ (1 / 2 - α) := by
  have hint := (integrable_sqrt_posStableMeasure hα_half hα1).integrableOn (s := Ioi R)
  have hle := lintegral_sqrt_posStableMeasure_Ioi_le hα_half hα1 hR
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have hα0 : 0 < α := by linarith
    have h1 := posStableConst_pos hα0 hα1
    have h2 : 0 < 1 - rexp (-1) := by
      have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
    have h3 : 0 < 2 * α - 1 := by linarith
    positivity)).1 hle

/-- The mean `∫ s, √s ∂(posStableMeasure α)` is strictly positive for `1 / 2 < α < 1`. -/
lemma integral_sqrt_posStableMeasure_pos {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    0 < ∫ s, √s ∂(posStableMeasure α) := by
  have hα0 : 0 < α := by linarith
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ ∫ s, √s ∂(posStableMeasure α) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hzero : ∫ s, √s ∂(posStableMeasure α) = 0 := le_antisymm hle hnn
  have hae : (fun s ↦ √s) =ᵐ[posStableMeasure α] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
      (integrable_sqrt_posStableMeasure hα_half hα1)).1 hzero
  have hae0 : ∀ᵐ s ∂(posStableMeasure α), s = 0 := by
    filter_upwards [hae, ae_nonneg_posStableMeasure α] with s hs hs0
    have hsq := congrArg (· ^ 2) hs
    simpa [Real.sq_sqrt hs0] using hsq
  have hlap := laplace_posStableMeasure hα0 hα1 zero_le_one
  have h1 : ∫ s, rexp (-(1 : ℝ) * s) ∂(posStableMeasure α) = 1 := by
    calc ∫ s, rexp (-(1 : ℝ) * s) ∂(posStableMeasure α)
        = ∫ _s, (1 : ℝ) ∂(posStableMeasure α) := by
          refine integral_congr_ae ?_
          filter_upwards [hae0] with s hs; simp [hs]
      _ = 1 := by simp
  rw [h1, Real.one_rpow, mul_one] at hlap
  have hlt : rexp (-posStableConst α) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (posStableConst_pos hα0 hα1))
  linarith

end PositiveStable

end TauCeti
