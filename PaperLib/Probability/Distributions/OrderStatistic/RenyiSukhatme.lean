/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Hypoexponential.Operations
import TauCeti.Probability.Distributions.Relations

/-!
# The Rényi–Sukhatme Representation and Weibull Squaring of Exponentials

This module establishes the Rényi–Sukhatme distributional representation for the maximum of `n`
independent identically distributed exponential random variables of positive rate `r`, together
with the Weibull-squaring identity sending a standard exponential variable `E ∼ Exp(1)` to
`E ^ 2 ∼ Weibull(1 / 2, 1)`.

For `n ≥ 1` and `r > 0`, the hypoexponential law with harmonic rates `(j + 1) * r` (`j : Fin n`)
has cumulative distribution function `(1 - exp (-r * x)) ^ n` on `[0, ∞)` and `0` on `(-∞, 0)`,
proved by induction on `n` via convolution of cumulative distribution functions and the fundamental
theorem of calculus on `[0, x]`. Matching cumulative distribution functions yields the measure-level
and random-variable Rényi–Sukhatme identities equating `max_{0 ≤ j < n} E_j` in law with the
harmonically weighted sum `∑_{j = 0}^{n - 1} (j + 1)⁻¹ * E_j`, alongside `Finset.range n` and
`Finset.Icc 1 n` sequence formulations, base-case specializations (`n = 1` and `n = 2`), and a
non-degeneracy witness separating `n = 2` from `expMeasure r`.

## Main declarations

* `ProbabilityTheory.cdf_hypoexponentialMeasure_harmonic`: closed-form CDF
  `if 0 ≤ x then (1 - Real.exp (-r * x)) ^ n else 0` of the harmonic-rate hypoexponential measure
  `TauCeti.Probability.hypoexponentialMeasure (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r))` for
  `0 < n` and `0 < r`.
* `ProbabilityTheory.map_weightedSum_pi_expMeasure_eq_hypoexponentialMeasure`,
  `ProbabilityTheory.map_sup'_pi_expMeasure_eq_hypoexponentialMeasure`, and
  `ProbabilityTheory.map_sup'_pi_expMeasure_eq_map_weightedSum`: measure-level Rényi–Sukhatme
  identities equating the coordinate-maximum and harmonically weighted-sum pushforwards of
  `Measure.pi (fun _ : Fin n ↦ expMeasure r)` with the harmonic-rate hypoexponential measure.
* `ProbabilityTheory.identDistrib_sup'_weightedSum_expMeasure`,
  `ProbabilityTheory.identDistrib_sup'_range_weightedSum_expMeasure`, and
  `ProbabilityTheory.identDistrib_sup'_Icc_weightedSum_expMeasure`: random-variable Rényi–Sukhatme
  identities indexed by `Fin n`, `Finset.range n`, and `Finset.Icc 1 n`.
* `ProbabilityTheory.hypoexponentialMeasure_harmonic_one`,
  `ProbabilityTheory.cdf_hypoexponentialMeasure_harmonic_two`, and
  `ProbabilityTheory.hypoexponentialMeasure_harmonic_two_ne_expMeasure`: base-case (`n = 1`,
  `n = 2`) and non-degeneracy witnesses.
* `ProbabilityTheory.cdf_weibullMeasure_half_one`,
  `ProbabilityTheory.expMeasure_one_map_sq`, and
  `ProbabilityTheory.hasLaw_sq_expMeasure_one`: Weibull `(1 / 2, 1)` CDF and squaring of `Exp(1)`.

## References

* Ludwig Baringhaus, Rudolf Grübel, *Mixture representations of noncentral distributions*,
  arXiv:2206.10236 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-! ### Harmonic-rate hypoexponential CDF -/

private lemma harmonicRate_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (j : Fin n) :
    0 < (((j : ℕ) + 1 : ℝ) * r) :=
  mul_pos (Nat.cast_add_one_pos j) hr

private lemma hypoexponentialMeasure_harmonic_succ (n : ℕ) {r : ℝ} (hr : 0 < r) :
    TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin (n + 1) ↦ (((j : ℕ) + 1 : ℝ) * r)) =
      expMeasure (((n : ℝ) + 1) * r) ∗
        TauCeti.Probability.hypoexponentialMeasure
          (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r)) := by
  let s : Fin n ⊕ Fin 1 → ℝ :=
    Sum.elim (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r)) (fun _ : Fin 1 ↦ (((n : ℝ) + 1) * r))
  have hre : TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin (n + 1) ↦ (((j : ℕ) + 1 : ℝ) * r)) =
      TauCeti.Probability.hypoexponentialMeasure s := by
    rw [← TauCeti.Probability.hypoexponentialMeasure_reindex s finSumFinEquiv.symm]
    congr 1
    funext i
    rcases finSumFinEquiv.surjective i with ⟨j | u, rfl⟩
    · simp [s]
    · fin_cases u
      simp [s]
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r))) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure (harmonicRate_pos hr)
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.hypoexponentialMeasure (fun _ : Fin 1 ↦ (((n : ℝ) + 1) * r))) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      (fun _ ↦ mul_pos (Nat.cast_add_one_pos n) hr)
  rw [hre, ← TauCeti.Probability.hypoexponentialMeasure_conv_hypoexponentialMeasure,
    Measure.conv_comm, TauCeti.Probability.hypoexponentialMeasure_of_unique]

private lemma hasDerivAt_neg_exp_sub_pow (n : ℕ) (r x y : ℝ) :
    HasDerivAt (fun t ↦ -(Real.exp (-r * t) - Real.exp (-r * x)) ^ (n + 1))
      ((((n : ℝ) + 1) * r) *
        ((Real.exp (-r * y) - Real.exp (-r * x)) ^ n * Real.exp (-r * y))) y := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-r * t)) (-r * Real.exp (-r * y)) y := by
    simpa [mul_comm] using (((hasDerivAt_id y).const_mul (-r)).exp)
  have hpow := ((hexp.sub_const (Real.exp (-r * x))).pow (n + 1)).neg
  refine hpow.congr_deriv ?_
  push_cast
  ring

/-- For `0 < n` and `0 < r`, the hypoexponential distribution with harmonic rates
`(j + 1) * r` (`j : Fin n`) has cumulative distribution function
`(1 - Real.exp (-r * x)) ^ n` for `0 ≤ x` and `0` for `x < 0`. -/
theorem cdf_hypoexponentialMeasure_harmonic {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (TauCeti.Probability.hypoexponentialMeasure
      (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r))) x =
      if 0 ≤ x then (1 - Real.exp (-r * x)) ^ n else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing x with
  | zero =>
    change cdf (TauCeti.Probability.hypoexponentialMeasure
      (fun j : Fin 1 ↦ (((j : ℕ) + 1 : ℝ) * r))) x =
      if 0 ≤ x then (1 - Real.exp (-r * x)) ^ 1 else 0
    rw [TauCeti.Probability.hypoexponentialMeasure_of_unique]
    simp [cdf_expMeasure_eq hr x, neg_mul]
  | succ m ih =>
    have hrate : 0 < (((m + 1 : ℕ) : ℝ) + 1) * r := by positivity
    let μm := TauCeti.Probability.hypoexponentialMeasure
      (fun j : Fin (m + 1) ↦ (((j : ℕ) + 1 : ℝ) * r))
    let _ : IsProbabilityMeasure μm :=
      TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure (harmonicRate_pos hr)
    let _ : IsProbabilityMeasure (expMeasure ((((m + 1 : ℕ) : ℝ) + 1) * r)) :=
      isProbabilityMeasure_expMeasure hrate
    rw [hypoexponentialMeasure_harmonic_succ (m + 1) hr, Measure.cdf_conv,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hrate]
    simp only [smul_eq_mul]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx]
      have hsupp : ∫ y in Ioi (0 : ℝ),
            ((((m + 1 : ℕ) : ℝ) + 1) * r *
              Real.exp (-((((m + 1 : ℕ) : ℝ) + 1) * r * y))) * cdf μm (x - y) =
          ∫ y in Ioc (0 : ℝ) x,
            ((((m + 1 : ℕ) : ℝ) + 1) * r) *
              ((Real.exp (-r * y) - Real.exp (-r * x)) ^ (m + 1) * Real.exp (-r * y)) := by
        rw [← Ioc_union_Ioi_eq_Ioi hx]
        have hint : IntegrableOn
            (fun y ↦ ((((m + 1 : ℕ) : ℝ) + 1) * r *
              Real.exp (-((((m + 1 : ℕ) : ℝ) + 1) * r * y))) * cdf μm (x - y)) (Ioi 0) := by
          simpa only [smul_eq_mul] using
            (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hrate
              (fun y ↦ cdf μm (x - y))).mp
              (memLp_one_iff_integrable.mp
                (Measure.memLp_cdf_comp μm (by fun_prop : AEMeasurable (fun y ↦ x - y) _) 1))
        rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx))]
        have htail : ∫ y in Ioi x,
            ((((m + 1 : ℕ) : ℝ) + 1) * r *
              Real.exp (-((((m + 1 : ℕ) : ℝ) + 1) * r * y))) * cdf μm (x - y) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          have hxy : ¬ 0 ≤ x - y := by linarith [mem_Ioi.mp hy]
          rw [ih (x - y), ite_eq_right hxy, mul_zero]
        rw [htail, add_zero]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        have hxy : 0 ≤ x - y := sub_nonneg.mpr hy.2
        rw [ih (x - y), ite_eq_left hxy]
        have hexp_split :
            Real.exp (-((((m + 1 : ℕ) : ℝ) + 1) * r * y)) =
              (Real.exp (-r * y)) ^ (m + 1) * Real.exp (-r * y) := by
          rw [← exp_natCast_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
        have hpow_combine :
            (1 - Real.exp (-r * (x - y))) ^ (m + 1) * (Real.exp (-r * y)) ^ (m + 1) =
              (Real.exp (-r * y) - Real.exp (-r * x)) ^ (m + 1) := by
          rw [← mul_pow]
          congr 1
          have hsub : -r * (x - y) + (-r * y) = -r * x := by ring
          calc
            (1 - Real.exp (-r * (x - y))) * Real.exp (-r * y)
                = Real.exp (-r * y) - Real.exp (-r * (x - y)) * Real.exp (-r * y) := by ring
            _ = Real.exp (-r * y) - Real.exp (-r * x) := by rw [← Real.exp_add, hsub]
        calc
          ((((m + 1 : ℕ) : ℝ) + 1) * r *
              Real.exp (-((((m + 1 : ℕ) : ℝ) + 1) * r * y))) *
              (1 - Real.exp (-r * (x - y))) ^ (m + 1)
              = ((((m + 1 : ℕ) : ℝ) + 1) * r) *
                  (((1 - Real.exp (-r * (x - y))) ^ (m + 1) * (Real.exp (-r * y)) ^ (m + 1)) *
                    Real.exp (-r * y)) := by
                rw [hexp_split]
                ring
          _ = ((((m + 1 : ℕ) : ℝ) + 1) * r) *
                ((Real.exp (-r * y) - Real.exp (-r * x)) ^ (m + 1) * Real.exp (-r * y)) := by
                rw [hpow_combine]
      rw [hsupp, ← intervalIntegral.integral_of_le hx]
      have hcont : Continuous (fun y : ℝ ↦
          ((((m + 1 : ℕ) : ℝ) + 1) * r) *
            ((Real.exp (-r * y) - Real.exp (-r * x)) ^ (m + 1) * Real.exp (-r * y))) := by
        fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -(Real.exp (-r * t) - Real.exp (-r * x)) ^ (m + 1 + 1))
        (a := 0) (b := x)
        (fun y _ ↦ hasDerivAt_neg_exp_sub_pow (m + 1) r x y)
        (hcont.intervalIntegrable 0 x)
      rw [hftc]
      simp [sub_self]
    · rw [ite_eq_right hx]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hxy : ¬ 0 ≤ x - y := by linarith [mem_Ioi.mp hy, not_le.mp hx]
      rw [ih (x - y), ite_eq_right hxy, mul_zero]

/-! ### Measure-level and random-variable Rényi–Sukhatme representations -/

/-- Pushing the `n`-fold exponential product measure `Measure.pi (fun _ : Fin n ↦ expMeasure r)`
forward along the harmonically weighted sum `x ↦ ∑ j : Fin n, ((j : ℕ) + 1)⁻¹ * x j` yields the
harmonic-rate hypoexponential distribution. -/
theorem map_weightedSum_pi_expMeasure_eq_hypoexponentialMeasure {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ ∑ j : Fin n, (((j : ℕ) + 1 : ℝ)⁻¹ * x j)) =
      TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r)) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hindep : iIndepFun (fun (j : Fin n) (x : Fin n → ℝ) ↦ (((j : ℕ) + 1 : ℝ)⁻¹ * x j))
      (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ expMeasure r) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).comp
      (fun (j : Fin n) (y : ℝ) ↦ (((j : ℕ) + 1 : ℝ)⁻¹ * y)) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : Fin n,
      HasLaw (fun x : Fin n → ℝ ↦ (((j : ℕ) + 1 : ℝ)⁻¹ * x j))
        (expMeasure ((((j : ℕ) + 1 : ℝ) * r)))
        (Measure.pi fun _ : Fin n ↦ expMeasure r) := by
    intro j
    have hpos : (0 : ℝ) < (((j : ℕ) + 1 : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_add_one_pos j)
    have hcoord : HasLaw (fun x : Fin n → ℝ ↦ x j) (expMeasure r)
        (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) j).hasLaw
    have hscale : HasLaw (fun y : ℝ ↦ (((j : ℕ) + 1 : ℝ)⁻¹ * y))
        (expMeasure (r / (((j : ℕ) + 1 : ℝ)⁻¹))) (expMeasure r) := by
      rw [← TauCeti.Probability.expMeasure_map_const_mul hpos]
      exact hasLaw_map (by fun_prop)
    have hrate : r / (((j : ℕ) + 1 : ℝ)⁻¹) = (((j : ℕ) + 1 : ℝ) * r) := by
      rw [div_inv_eq_mul, mul_comm]
    rw [← hrate]
    exact hscale.fun_comp hcoord
  exact (hindep.hasLaw_sum_hypoexponentialMeasure hlaw).map_eq

/-- Pushing the `n`-fold exponential product measure `Measure.pi (fun _ : Fin n ↦ expMeasure r)`
(`0 < n`, `0 < r`) forward along the coordinate maximum coincides with the harmonic-rate
hypoexponential distribution. -/
theorem map_sup'_pi_expMeasure_eq_hypoexponentialMeasure {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x) =
      TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r)) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ) * r))) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure (harmonicRate_pos hr)
  have hmeas : Measurable (fun x : Fin n → ℝ ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x) := by
    simp_rw [Finset.sup'_univ_eq_ciSup]
    exact Measurable.iSup fun i ↦ measurable_pi_apply i
  let _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  have hindep : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i)
      (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ expMeasure r) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin n, HasLaw (fun y : Fin n → ℝ ↦ y i) (expMeasure r)
      (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) i).hasLaw
  have hcdf_max := TauCeti.Probability.cdf_max_iid hindep hlaw x
  rw [Fintype.card_fin] at hcdf_max
  rw [hcdf_max, cdf_expMeasure_eq hr x, cdf_hypoexponentialMeasure_harmonic hn hr x]
  split_ifs with hx
  · simp [neg_mul]
  · exact zero_pow hn.ne'

/-- **Measure-level Rényi–Sukhatme representation.** For `0 < n` and `0 < r`, the coordinate
maximum and the harmonically weighted sum have the exact same pushforward law under the `n`-fold
product measure `Measure.pi (fun _ : Fin n ↦ expMeasure r)`. -/
theorem map_sup'_pi_expMeasure_eq_map_weightedSum {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x) =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ ∑ j : Fin n, (((j : ℕ) + 1 : ℝ)⁻¹ * x j)) := by
  rw [map_sup'_pi_expMeasure_eq_hypoexponentialMeasure hn hr,
    map_weightedSum_pi_expMeasure_eq_hypoexponentialMeasure hr]

/-- **Random-variable Rényi–Sukhatme theorem (`Fin n`-indexed).** For `0 < n`, `0 < r`, and
mutually independent random variables `E : Fin n → Ω → ℝ` with common law `expMeasure r` under `P`,
the sample maximum `max_{i : Fin n} E i` and the harmonically weighted sum
`∑ j : Fin n, ((j : ℕ) + 1)⁻¹ * E j` are identically distributed. -/
theorem identDistrib_sup'_weightedSum_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) {E : Fin n → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ i : Fin n, HasLaw (E i) (expMeasure r) P) :
    IdentDistrib
      (fun ω ↦ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i ↦ E i ω))
      (fun ω ↦ ∑ j : Fin n, (((j : ℕ) + 1 : ℝ)⁻¹ * E j ω)) P P := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpi : HasLaw (fun ω i ↦ E i ω) (Measure.pi fun _ : Fin n ↦ expMeasure r) P :=
    hindep.hasLaw_pi hlaw
  have hmeas_sup : Measurable (fun x : Fin n → ℝ ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x) := by
    simp_rw [Finset.sup'_univ_eq_ciSup]
    exact Measurable.iSup fun i ↦ measurable_pi_apply i
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ)⁻¹ * x j)) := by fun_prop
  have hsup_law := (hasLaw_map hmeas_sup.aemeasurable).fun_comp hpi
  have hsum_law := (hasLaw_map hmeas_sum.aemeasurable).fun_comp hpi
  rw [map_sup'_pi_expMeasure_eq_map_weightedSum hn hr] at hsup_law
  exact hsup_law.identDistrib hsum_law

/-- **Random-variable Rényi–Sukhatme theorem (`Finset.range n`-indexed).** For an independent
sequence `E : ℕ → Ω → ℝ` of `expMeasure r` random variables (`0 < r`) and `0 < n`, the maximum
over `Finset.range n` has the same distribution as `∑ j ∈ Finset.range n, (j + 1)⁻¹ * E j`. -/
theorem identDistrib_sup'_range_weightedSum_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) {E : ℕ → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ j : ℕ, HasLaw (E j) (expMeasure r) P) :
    IdentDistrib
      (fun ω ↦ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') (fun j ↦ E j ω))
      (fun ω ↦ ∑ j ∈ Finset.range n, (((j : ℝ) + 1)⁻¹ * E j ω)) P P := by
  have hindep_fin : iIndepFun (fun i : Fin n ↦ E i) P :=
    hindep.precomp Fin.val_injective
  have hfin := identDistrib_sup'_weightedSum_expMeasure hn hr hindep_fin (fun i ↦ hlaw i)
  have hsup_eq : (fun ω ↦ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne')
        (fun j ↦ E j ω)) =
      (fun ω ↦ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i : Fin n ↦ E i ω)) := by
    funext ω
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j hj
      exact Finset.le_sup' (f := fun i : Fin n ↦ E i ω)
        (Finset.mem_univ ⟨j, Finset.mem_range.mp hj⟩)
    · rw [Finset.sup'_le_iff]
      intro i _
      exact Finset.le_sup' (f := fun j : ℕ ↦ E j ω) (Finset.mem_range.mpr i.isLt)
  have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range n, (((j : ℝ) + 1)⁻¹ * E j ω)) =
      (fun ω ↦ ∑ j : Fin n, (((j : ℕ) + 1 : ℝ)⁻¹ * E j ω)) := by
    funext ω
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹ * E j ω)) n).symm
  rwa [hsup_eq, hsum_eq]

/-- **Random-variable Rényi–Sukhatme theorem (`Finset.Icc 1 n`-indexed).** For an independent
sequence `E : ℕ → Ω → ℝ` of `expMeasure r` random variables (`0 < r`) and `0 < n`, the maximum
over `Finset.Icc 1 n` has the same distribution as `∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ * E j`. -/
theorem identDistrib_sup'_Icc_weightedSum_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) {E : ℕ → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ j : ℕ, HasLaw (E j) (expMeasure r) P) :
    IdentDistrib
      (fun ω ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun j ↦ E j ω))
      (fun ω ↦ ∑ j ∈ Finset.Icc 1 n, ((j : ℝ)⁻¹ * E j ω)) P P := by
  have hinj : Function.Injective (fun j : ℕ ↦ j + 1) := add_left_injective 1
  have hindep_shift : iIndepFun (fun j : ℕ ↦ E (j + 1)) P := hindep.precomp hinj
  have hrange := identDistrib_sup'_range_weightedSum_expMeasure hn hr hindep_shift
    (fun j ↦ hlaw (j + 1))
  have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨fun j ↦ j + 1, hinj⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hk1, hkn⟩ ↦ ⟨k - 1, by omega, by omega⟩,
      by rintro ⟨j, hj, rfl⟩; omega⟩
  have hsup_eq : (fun ω ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun j ↦ E j ω)) =
      (fun ω ↦ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne')
        (fun j ↦ E (j + 1) ω)) := by
    funext ω
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k hk
      rw [hIcc, Finset.mem_map] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      exact Finset.le_sup' (f := fun j : ℕ ↦ E (j + 1) ω) hj
    · rw [Finset.sup'_le_iff]
      intro j hj
      have hk : j + 1 ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        exact ⟨Nat.le_add_left 1 j, Finset.mem_range.mp hj⟩
      exact Finset.le_sup' (f := fun k : ℕ ↦ E k ω) hk
  have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.Icc 1 n, ((j : ℝ)⁻¹ * E j ω)) =
      (fun ω ↦ ∑ j ∈ Finset.range n, (((j : ℝ) + 1)⁻¹ * E (j + 1) ω)) := by
    funext ω
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  rwa [hsup_eq, hsum_eq]

/-! ### Base cases and non-degeneracy witnesses -/

/-- At `n = 1`, the harmonic-rate hypoexponential measure reduces unconditionally to
`expMeasure r`. -/
theorem hypoexponentialMeasure_harmonic_one (r : ℝ) :
    TauCeti.Probability.hypoexponentialMeasure
        (fun j : Fin 1 ↦ (((j : ℕ) + 1 : ℝ) * r)) = expMeasure r := by
  simp [TauCeti.Probability.hypoexponentialMeasure_of_unique]

/-- At `n = 2` and `0 < r`, the harmonic-rate hypoexponential distribution has cumulative
distribution function `(1 - Real.exp (-r * x)) ^ 2` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
theorem cdf_hypoexponentialMeasure_harmonic_two {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (TauCeti.Probability.hypoexponentialMeasure
      (fun j : Fin 2 ↦ (((j : ℕ) + 1 : ℝ) * r))) x =
      if 0 ≤ x then (1 - Real.exp (-r * x)) ^ 2 else 0 :=
  cdf_hypoexponentialMeasure_harmonic (by decide : 0 < 2) hr x

/-- For any positive rate `0 < r`, the two-term harmonic-rate hypoexponential measure differs
strictly from `expMeasure r`, witnessing non-degeneracy of the `n = 2` Rényi–Sukhatme law. -/
theorem hypoexponentialMeasure_harmonic_two_ne_expMeasure {r : ℝ} (hr : 0 < r) :
    TauCeti.Probability.hypoexponentialMeasure
      (fun j : Fin 2 ↦ (((j : ℕ) + 1 : ℝ) * r)) ≠ expMeasure r := by
  intro heq
  have hcdf := congrArg (fun μ ↦ cdf μ r⁻¹) heq
  rw [cdf_hypoexponentialMeasure_harmonic_two hr r⁻¹, cdf_expMeasure_eq hr r⁻¹] at hcdf
  have hnonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  rw [ite_eq_left hnonneg, ite_eq_left hnonneg] at hcdf
  have hprod : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hprod' : -r * r⁻¹ = -1 := by linarith
  rw [hprod, hprod'] at hcdf
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

/-! ### Weibull squaring of standard exponentials -/

/-- The cumulative distribution function of `TauCeti.Probability.weibullMeasure (1 / 2) 1` is
`1 - Real.exp (-Real.sqrt x)` for `0 ≤ x` and `0` for `x < 0`. -/
theorem cdf_weibullMeasure_half_one (x : ℝ) :
    cdf (TauCeti.Probability.weibullMeasure (1 / 2) 1) x =
      if 0 ≤ x then 1 - Real.exp (-Real.sqrt x) else 0 := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2) one_pos x]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_left hx.le, ite_eq_right (not_le.mpr hx)]
  · simp
  · rw [ite_eq_right (not_le.mpr hx), ite_eq_left hx.le, div_one, Real.sqrt_eq_rpow]

/-- Squaring a standard exponential variable (`expMeasure 1`) pushes its law forward to
`TauCeti.Probability.weibullMeasure (1 / 2) 1`. -/
theorem expMeasure_one_map_sq :
    (expMeasure 1).map (fun x : ℝ ↦ x ^ 2) =
      TauCeti.Probability.weibullMeasure (1 / 2) 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmeas_sq : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  let _ : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sq.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure (1 / 2) 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_map _ _ hmeas_sq.aemeasurable, cdf_weibullMeasure_half_one x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have hae : ((fun t : ℝ ↦ t ^ 2) ⁻¹' Iic x : Set ℝ) =ᵐ[expMeasure 1] Iic (Real.sqrt x) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with t ht
      simp only [mem_preimage, mem_Iic]
      exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ by
        nlinarith [Real.mul_self_sqrt hx, ht]⟩
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_expMeasure_eq one_pos (Real.sqrt x),
      ite_eq_left (Real.sqrt_nonneg x), one_mul]
  · rw [ite_eq_right hx]
    have hempty : ((fun t : ℝ ↦ t ^ 2) ⁻¹' Iic x : Set ℝ) = ∅ := by
      ext t
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hx) (sq_nonneg t)
    simp [hempty]

/-- If `E : Ω → ℝ` has law `expMeasure 1` under `P`, then `fun ω ↦ E ω ^ 2` has law
`TauCeti.Probability.weibullMeasure (1 / 2) 1` under `P`. -/
theorem hasLaw_sq_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → ℝ}
    (hE : HasLaw E (expMeasure 1) P) :
    HasLaw (fun ω ↦ E ω ^ 2) (TauCeti.Probability.weibullMeasure (1 / 2) 1) P := by
  rw [← expMeasure_one_map_sq]
  exact (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).fun_comp hE

end ProbabilityTheory
