module

public import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Truncated Nevanlinna Counting Bounds and Attained Totally Ramified Values

This module establishes the truncated-counting form of Nevanlinna's Second Main Theorem for
transcendental entire functions, develops small-error and multiplicity comparison bounds for
`ValueDistribution.truncatedLogCounting`, and introduces *attained* totally ramified values
`Complex.IsAttainedTotallyRamified` (`a ∈ Set.range f ∧ Complex.IsTotallyRamifiedValue f a`)
together with Picard's Great Theorem for entire functions and Nevanlinna's multiplicity theorems:

1. **Truncated Nevanlinna counting bounds (`namespace ValueDistribution`)**:
   `ValueDistribution.truncatedLogCounting_eq_zero_of_forall_ne`,
   `ValueDistribution.mul_truncatedLogCounting_le_logCounting_of_forall_mult_ge`,
   `ValueDistribution.mul_truncatedLogCounting_le_characteristic_add`,
   `ValueDistribution.truncatedLogCounting_isSmallError_of_finite`, and
   `ValueDistribution.second_main_theorem_entire_truncated`.
2. **Attained totally ramified values and Picard's Great Theorem (`namespace Complex`)**:
   `Complex.IsAttainedTotallyRamified`, `Complex.attainedTotallyRamifiedValues`,
   `Complex.isAttainedTotallyRamified_iff_analyticOrderAt`,
   `Complex.isAttainedTotallyRamified_iff_zeroMultiplicity`,
   `Complex.subsingleton_attainedTotallyRamifiedValues_polynomial`,
   `Complex.subsingleton_finite_fiber_of_transcendental`,
   `Complex.card_attainedTotallyRamified_le_two_of_entire`,
   `Complex.finite_attainedTotallyRamifiedValues_of_entire`,
   `Complex.ncard_attainedTotallyRamifiedValues_le_two_of_entire`,
   `Complex.exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified`,
   `Complex.not_isAttainedTotallyRamified_of_omits`, and exact evaluations for `Complex.exp`,
   `Complex.sin`, `Complex.cos`, and constant functions.

## Main declarations

* `ValueDistribution.truncatedLogCounting_eq_zero_of_forall_ne`,
  `ValueDistribution.mul_truncatedLogCounting_le_logCounting_of_forall_mult_ge`,
  `ValueDistribution.mul_truncatedLogCounting_le_characteristic_add`,
  `ValueDistribution.truncatedLogCounting_isSmallError_of_finite`,
  `ValueDistribution.second_main_theorem_entire_truncated`
* `Complex.IsAttainedTotallyRamified`, `Complex.attainedTotallyRamifiedValues`,
  `Complex.attainedTotallyRamifiedValues_eq_range_inter`,
  `Complex.isAttainedTotallyRamified_iff_analyticOrderAt`,
  `Complex.isAttainedTotallyRamified_iff_zeroMultiplicity`
* `Complex.subsingleton_attainedTotallyRamifiedValues_polynomial`,
  `Complex.subsingleton_finite_fiber_of_transcendental`,
  `Complex.card_attainedTotallyRamified_le_two_of_entire`,
  `Complex.finite_attainedTotallyRamifiedValues_of_entire`,
  `Complex.ncard_attainedTotallyRamifiedValues_le_two_of_entire`,
  `Complex.exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified`,
  `Complex.not_isAttainedTotallyRamified_of_omits`
* `Complex.attainedTotallyRamifiedValues_exp`, `Complex.attainedTotallyRamifiedValues_sin`,
  `Complex.attainedTotallyRamifiedValues_cos`, `Complex.attainedTotallyRamifiedValues_const`

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeromorphicOn Metric Polynomial Real Set Topology

/-! ### Section 1: Truncated Nevanlinna Counting Bounds -/

namespace ValueDistribution

section TruncatedCounting

private lemma meromorphic_of_differentiable_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma differentiable_deriv_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) :=
  fun z ↦ (hf.analyticAt z).deriv.differentiableAt

private lemma divisor_posPart_entire_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    (divisor f univ)⁺ z = (analyticOrderNatAt f z : ℤ) := by
  rw [Function.locallyFinsuppWithin.posPart_apply,
    divisor_eq_analyticOrderNatAt (meromorphic_of_differentiable_entire hf).meromorphicOn
      (hf.analyticAt z) (mem_univ z)]
  exact max_eq_left (Nat.cast_nonneg _)

private lemma posPart_divisor_sub_eq_zero_of_ne {f : ℂ → ℂ} {a : ℂ} {z : ℂ}
    (hcont : ContinuousAt f z) (hne : f z ≠ a) :
    (divisor (fun w ↦ f w - a) univ)⁺ z = 0 := by
  let g : ℂ → ℂ := fun w ↦ f w - a
  change (divisor g univ)⁺ z = 0
  rw [Function.locallyFinsuppWithin.posPart_apply, posPart_eq_zero]
  by_cases hg : MeromorphicOn g univ
  · rw [divisor_apply hg (mem_univ z)]
    rcases le_or_gt (meromorphicOrderAt g z) 0 with hle | hgt
    · cases hord : meromorphicOrderAt g z with
      | top => simp
      | coe k => rw [hord] at hle; exact WithTop.coe_le_coe.mp hle
    · obtain ⟨G, hGa, hGeq⟩ := (hg z (mem_univ z)).meromorphicOrderAt_nonneg_iff.mp hgt.le
      have hG_ord : 0 < meromorphicOrderAt G z := by rwa [← meromorphicOrderAt_congr hGeq]
      rw [hGa.meromorphicOrderAt_eq] at hG_ord
      have hGz0 : G z = 0 := not_not.mp (hGa.analyticOrderAt_eq_zero.not.mp fun h0 ↦ by
        simp [h0] at hG_ord)
      have hval : g z = G z :=
        (((hcont.sub continuousAt_const).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          hGa.continuousAt).mp hGeq).eq_of_nhds
      exact absurd (sub_eq_zero.mp (hval.trans hGz0)) hne
  · rw [divisor_eq_zero_of_not_meromorphicOn hg]

/-- If a continuous function `f : ℂ → ℂ` omits `a : ℂ`, then `truncatedLogCounting f a r = 0` for
every radius `r : ℝ`. -/
theorem truncatedLogCounting_eq_zero_of_forall_ne {f : ℂ → ℂ} (hf : Continuous f) {a : ℂ}
    (hne : ∀ z : ℂ, f z ≠ a) (r : ℝ) :
    truncatedLogCounting f a r = 0 := by
  have hpos0 : (divisor (fun w ↦ f w - a) univ)⁺ = 0 := by
    ext z
    exact posPart_divisor_sub_eq_zero_of_ne hf.continuousAt (hne z)
  simp [truncatedLogCounting_coe, hpos0]

/-- If every `a`-point of a continuous function `f : ℂ → ℂ` has zero multiplicity at least `m ≥ 1`,
then `(m : ℝ) * truncatedLogCounting f a r ≤ logCounting f a r` for all `1 ≤ r`. -/
theorem mul_truncatedLogCounting_le_logCounting_of_forall_mult_ge {f : ℂ → ℂ} (hf : Continuous f)
    {a : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hmult : ∀ z : ℂ, f z = a → m ≤ zeroMultiplicity (fun w ↦ f w - a) z)
    {r : ℝ} (hr : 1 ≤ r) :
    (m : ℝ) * truncatedLogCounting f a r ≤ logCounting f a r := by
  let g : ℂ → ℂ := fun w ↦ f w - a
  let D := (divisor g univ)⁺
  have hle_div : m • D.truncate₁ ≤ D := fun z ↦ by
    change (m : ℤ) * min (D z) 1 ≤ D z
    by_cases hfa : f z = a
    · have hm' : m ≤ (divisor g univ z).toNat := by
        simpa [zeroMultiplicity_def, g] using hmult z hfa
      have hm_le : (m : ℤ) ≤ D z := by
        change (m : ℤ) ≤ max (divisor g univ z) 0
        by_cases hneg : divisor g univ z ≤ 0
        · have h0 : (divisor g univ z).toNat = 0 := Int.toNat_of_nonpos hneg
          omega
        · push Not at hneg
          rw [max_eq_left hneg.le]
          have hnn : ((divisor g univ z).toNat : ℤ) = divisor g univ z :=
            Int.toNat_of_nonneg hneg.le
          omega
      rw [min_eq_right (by omega), mul_one]
      exact hm_le
    · simp [D, g, posPart_divisor_sub_eq_zero_of_ne hf.continuousAt hfa]
  have hcnt := Function.locallyFinsuppWithin.logCounting_le hle_div hr
  rw [map_nsmul] at hcnt
  simpa [truncatedLogCounting_coe, logCounting_coe, g, D] using hcnt

/-- If `f : ℂ → ℂ` is entire and every `a`-point of `f` has zero multiplicity at least `m ≥ 1`,
then there exists a constant `C : ℝ` such that
`(m : ℝ) * truncatedLogCounting f a r ≤ characteristic f ⊤ r + C` for all `1 ≤ r`. -/
theorem mul_truncatedLogCounting_le_characteristic_add {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hmult : ∀ z : ℂ, f z = a → m ≤ zeroMultiplicity (fun w ↦ f w - a) z) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (m : ℝ) * truncatedLogCounting f a r ≤ characteristic f ⊤ r + C := by
  have hf_mer : Meromorphic f := meromorphic_of_differentiable_entire hf
  have hga_mer : Meromorphic (fun w ↦ f w - a) :=
    meromorphic_of_differentiable_entire (hf.sub_const a)
  set K : ℝ :=
    max |log ‖f 0 - a‖| |log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - a) 0‖|
  refine ⟨K + posLog ‖a‖ + log 2, fun r hr1 ↦ ?_⟩
  have h1 : (m : ℝ) * truncatedLogCounting f a r ≤ logCounting (fun w ↦ f w - a) 0 r :=
    (mul_truncatedLogCounting_le_logCounting_of_forall_mult_ge hf.continuous hm hmult hr1).trans_eq
      (congr_fun logCounting_coe_eq_logCounting_sub_const_zero r)
  have h2 : logCounting (fun w ↦ f w - a) 0 r ≤
      characteristic (fun w ↦ f w - a) ⊤ r + K := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hga_mer (R := r))).1
    simp only [characteristic, Pi.add_apply, logCounting_inv] at hfmt
    have hfmt' : -K ≤ proximity (fun w ↦ f w - a) ⊤ r + logCounting (fun w ↦ f w - a) ⊤ r -
        (proximity (fun w ↦ f w - a)⁻¹ ⊤ r + logCounting (fun w ↦ f w - a) 0 r) := hfmt
    have hchar_eq : characteristic (fun w ↦ f w - a) ⊤ r =
        proximity (fun w ↦ f w - a) ⊤ r + logCounting (fun w ↦ f w - a) ⊤ r := rfl
    linarith [show 0 ≤ proximity (fun w ↦ f w - a)⁻¹ ⊤ r from proximity_nonneg r]
  have h3 : characteristic (fun w ↦ f w - a) ⊤ r ≤
      characteristic f ⊤ r + posLog ‖a‖ + log 2 := by
    have hshift := (abs_le.mp
      (abs_characteristic_sub_characteristic_shift_le hf_mer (a₀ := a) (r := r))).1
    have hshift' : -(posLog ‖a‖ + log 2) ≤
        characteristic f ⊤ r - characteristic (fun w ↦ f w - a) ⊤ r := hshift
    linarith
  linarith

/-- If `f : ℂ → ℂ` is continuous and transcendental meromorphic and `{z : ℂ | f z = a}` is finite,
then `truncatedLogCounting f a` is a small error term `IsSmallError f`. -/
theorem truncatedLogCounting_isSmallError_of_finite {f : ℂ → ℂ} (hf : Continuous f)
    (htrans : IsTranscendental f) {a : ℂ} (hfin : {z : ℂ | f z = a}.Finite) :
    IsSmallError f (truncatedLogCounting f a) := by
  classical
  let g : ℂ → ℂ := fun w ↦ f w - a
  let D := ((divisor g univ)⁺).truncate₁
  set S : Finset ℂ := hfin.toFinset
  set C : ℝ := ∑ z ∈ S.erase 0, max (-log ‖z‖) 0
  have hupp : ∀ r : ℝ, 1 ≤ r → truncatedLogCounting f a r ≤ (S.card : ℝ) * log r + C := by
    intro r hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have habs : |r| = r := abs_of_pos hr_pos
    have hlogr_nn : 0 ≤ log r := log_nonneg hr1
    rw [truncatedLogCounting_coe]
    change Function.locallyFinsuppWithin.logCounting D r ≤ (S.card : ℝ) * log r + C
    simp only [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hsupp :
        Function.support (fun z : ℂ ↦ (D.toClosedBall r z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ S := by
      intro z hz
      rw [Function.mem_support] at hz
      have hDz_ne : D z ≠ 0 := fun h0 ↦ by
        by_cases hmem : z ∈ closedBall (0 : ℂ) |r|
        · simp [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem, h0] at hz
        · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hmem] at hz
      have hfa : f z = a := by
        by_contra hne
        simp [D, g, posPart_divisor_sub_eq_zero_of_ne hf.continuousAt hne] at hDz_ne
      exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hfa)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hD_le1 : ∀ z : ℂ, (D z : ℝ) ≤ 1 := fun z ↦ by
      have h1 : D z ≤ 1 := by simp [D]
      exact_mod_cast h1
    have h0_term : (D 0 : ℝ) * log r ≤ if (0 : ℂ) ∈ S then log r else 0 := by
      split_ifs with h0S
      · exact mul_le_of_le_one_left hlogr_nn (hD_le1 0)
      · have hne0 : f 0 ≠ a := fun hfa ↦ h0S (hfin.mem_toFinset.mpr hfa)
        simp [D, g, posPart_divisor_sub_eq_zero_of_ne hf.continuousAt hne0]
    have hsum_term : ∑ z ∈ S, (D.toClosedBall r z : ℝ) * log (r * ‖z‖⁻¹) ≤
        (∑ _ ∈ S.erase 0, log r) + C := by
      have hsplit : ∑ z ∈ S, (D.toClosedBall r z : ℝ) * log (r * ‖z‖⁻¹) =
          ∑ z ∈ S.erase 0, (D.toClosedBall r z : ℝ) * log (r * ‖z‖⁻¹) := by
        by_cases h0S : (0 : ℂ) ∈ S
        · rw [← Finset.add_sum_erase S _ h0S]; simp
        · rw [Finset.erase_eq_of_notMem h0S]
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      by_cases hmem : z ∈ closedBall (0 : ℂ) |r|
      · have hzr : ‖z‖ ≤ r := by rwa [mem_closedBall_zero_iff, habs] at hmem
        rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem]
        have hlog_eq : log (r * ‖z‖⁻¹) = log r + (-log ‖z‖) := by
          rw [log_mul hr_pos.ne' (inv_ne_zero hz_pos.ne'), log_inv]
        have hlog_nn : 0 ≤ log (r * ‖z‖⁻¹) :=
          log_nonneg ((le_mul_inv_iff₀ hz_pos).mpr (by simpa using hzr))
        calc (D z : ℝ) * log (r * ‖z‖⁻¹)
            ≤ 1 * log (r * ‖z‖⁻¹) := mul_le_mul_of_nonneg_right (hD_le1 z) hlog_nn
          _ = log r + (-log ‖z‖) := by rw [one_mul, hlog_eq]
          _ ≤ log r + max (-log ‖z‖) 0 := by gcongr; exact le_max_left _ _
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hmem, Int.cast_zero, zero_mul]
        exact add_nonneg hlogr_nn (le_max_right _ _)
    have hcard_eq : (∑ _ ∈ S.erase 0, log r) + (if (0 : ℂ) ∈ S then log r else 0) =
        (S.card : ℝ) * log r := by
      split_ifs with h0S
      · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0S,
          Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0S⟩), Nat.cast_one]
        ring
      · rw [add_zero, Finset.erase_eq_of_notMem h0S, Finset.sum_const, nsmul_eq_mul]
    linarith
  refine IsSmallError.of_isBigO_log htrans (IsBigO.of_bound ((S.card : ℝ) + C) ?_)
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
  have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr
  have hlog1 : 1 ≤ log r := by simpa [log_exp] using log_le_log (Real.exp_pos 1) hr
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  rw [Real.norm_of_nonneg (truncatedLogCounting_nonneg hr1),
    Real.norm_of_nonneg (zero_le_one.trans hlog1)]
  nlinarith [hupp r hr1]

private lemma sum_logCounting_sub_truncatedLogCounting_le_deriv {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) (s : Finset ℂ) {r : ℝ}
    (hr : 1 ≤ r) :
    ∑ a ∈ s, (logCounting f (a : WithTop ℂ) r - truncatedLogCounting f a r) ≤
      logCounting (deriv f) 0 r := by
  classical
  have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_entire hf
  have hdiv_le : (∑ a ∈ s,
      ((divisor (fun w ↦ f w - a) univ)⁺ - ((divisor (fun w ↦ f w - a) univ)⁺).truncate₁)) ≤
      (divisor (deriv f) univ)⁺ := by
    intro z
    rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    have hterm : ∀ a : ℂ,
        ((divisor (fun w ↦ f w - a) univ)⁺ -
          ((divisor (fun w ↦ f w - a) univ)⁺).truncate₁) z =
        if f z = a then (analyticOrderNatAt (deriv f) z : ℤ) else 0 := by
      intro a
      rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
        Function.locallyFinsuppWithin.truncate_apply]
      split_ifs with hfa
      · let ga : ℂ → ℂ := fun w ↦ f w - a
        have hga_diff : Differentiable ℂ ga := hf.sub_const a
        have hga_ord : analyticOrderAt ga z ≠ ⊤ :=
          (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w ↦ hga_diff.analyticAt w).not.mpr
            fun h0 ↦ hnc ⟨a, fun w ↦ sub_eq_zero.mp (congr_fun h0 w)⟩
        have hga_pos : 1 ≤ analyticOrderNatAt ga z := by
          have hne0 : analyticOrderAt ga z ≠ 0 :=
            (hga_diff.analyticAt z).analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr hfa)
          have hcast := Nat.cast_analyticOrderNatAt hga_ord
          cases h : analyticOrderNatAt ga z with
          | zero => simp [h] at hcast; exact absurd hcast.symm hne0
          | succ _ => omega
        have hDa_eq : (divisor ga univ)⁺ z = (analyticOrderNatAt ga z : ℤ) :=
          divisor_posPart_entire_apply hga_diff z
        have hdg_eq : deriv ga = deriv f := funext fun _ ↦ deriv_sub_const a
        have hga_cast : analyticOrderAt ga z = ((analyticOrderNatAt ga z - 1 : ℕ) : ENat) + 1 := by
          rw [← Nat.cast_analyticOrderNatAt hga_ord]
          exact_mod_cast (Nat.sub_add_cancel hga_pos).symm
        have hdg_ord : analyticOrderNatAt (deriv f) z = analyticOrderNatAt ga z - 1 := by
          rw [← hdg_eq, analyticOrderNatAt,
            analyticOrderAt_deriv_of_pos (hga_diff.analyticAt z) hga_cast, ENat.toNat_natCast]
        change (divisor ga univ)⁺ z - min ((divisor ga univ)⁺ z) 1 = _
        rw [hDa_eq, min_eq_right (by omega)]
        omega
      · simp [posPart_divisor_sub_eq_zero_of_ne (DifferentiableAt.continuousAt (hf z)) hfa]
    simp_rw [hterm]
    rw [divisor_posPart_entire_apply hdf z]
    by_cases hfz : f z ∈ s
    · rw [Finset.sum_eq_single (f z)
        (fun a _ hne ↦ ite_eq_right_iff.mpr fun hfa ↦ absurd hfa.symm hne)
        (fun hnot ↦ absurd hfz hnot),
        ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    · rw [Finset.sum_eq_zero]
      · exact Nat.cast_nonneg _
      · intro a ha
        exact ite_eq_right_iff.mpr fun hfa ↦ absurd (hfa ▸ ha) hfz
  have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [map_sum] at hcnt
  simpa [truncatedLogCounting_coe, logCounting_coe, logCounting_zero] using hcnt

/-- **Nevanlinna's Second Main Theorem (entire truncated-counting form)**: for every
transcendental entire function `f : ℂ → ℂ` and every finite target set `s : Finset ℂ`, there
exists a small error term `S` (`ValueDistribution.IsSmallError f S`) such that for all `1 ≤ r`,
`((s.card : ℝ) - 1) * characteristic f ⊤ r ≤ ∑ a ∈ s, truncatedLogCounting f a r + S r`. -/
theorem second_main_theorem_entire_truncated {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : IsTranscendental f) (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ r : ℝ, 1 ≤ r →
        ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
          ∑ a ∈ s, truncatedLogCounting f a r + S r := by
  have hnc : ¬ ∃ c : ℂ, ∀ z, f z = c := fun ⟨c, hc⟩ ↦
    ht.not_eventuallyEq_codiscrete_const ⟨c, Filter.Eventually.of_forall hc⟩
  obtain ⟨S, hS, hsmt⟩ := second_main_theorem_entire_coe hf ht s
  refine ⟨S, hS, fun r hr ↦ ?_⟩
  have hbound := hsmt r hr
  have hram := sum_logCounting_sub_truncatedLogCounting_le_deriv hf hnc s hr
  rw [Finset.sum_sub_distrib] at hram
  linarith

end TruncatedCounting

end ValueDistribution

/-! ### Section 2: Attained Totally Ramified Values and Picard's Great Theorem -/

namespace Complex

section AttainedTotallyRamified

/-- A complex value `a : ℂ` is an *attained totally ramified value* of `f : ℂ → ℂ` if `a` lies in
`Set.range f` and every `a`-point of `f` is a critical point (`Complex.IsTotallyRamifiedValue f a`).
Unlike `Complex.IsTotallyRamifiedValue`, omitted values are excluded. -/
def IsAttainedTotallyRamified (f : ℂ → ℂ) (a : ℂ) : Prop :=
  a ∈ Set.range f ∧ Complex.IsTotallyRamifiedValue f a

/-- Definitional characterization of `Complex.IsAttainedTotallyRamified`. -/
theorem isAttainedTotallyRamified_def (f : ℂ → ℂ) (a : ℂ) :
    IsAttainedTotallyRamified f a ↔ a ∈ Set.range f ∧ IsTotallyRamifiedValue f a := by
  unfold IsAttainedTotallyRamified
  rfl

@[simp, grind =]
theorem isAttainedTotallyRamified_iff {f : ℂ → ℂ} {a : ℂ} :
    IsAttainedTotallyRamified f a ↔
      (∃ z : ℂ, f z = a) ∧ ∀ z : ℂ, f z = a → deriv f z = 0 := by
  rw [isAttainedTotallyRamified_def, Set.mem_range, isTotallyRamifiedValue_iff]

/-- The set of all attained totally ramified values of `f : ℂ → ℂ`. -/
def attainedTotallyRamifiedValues (f : ℂ → ℂ) : Set ℂ :=
  {a : ℂ | IsAttainedTotallyRamified f a}

/-- Definitional formula for `Complex.attainedTotallyRamifiedValues`. -/
theorem attainedTotallyRamifiedValues_def (f : ℂ → ℂ) :
    attainedTotallyRamifiedValues f = {a : ℂ | IsAttainedTotallyRamified f a} := by
  unfold attainedTotallyRamifiedValues
  rfl

@[simp, grind =]
theorem mem_attainedTotallyRamifiedValues {f : ℂ → ℂ} {a : ℂ} :
    a ∈ attainedTotallyRamifiedValues f ↔ IsAttainedTotallyRamified f a := by
  rw [attainedTotallyRamifiedValues_def, Set.mem_ofPred_eq]

/-- `Complex.attainedTotallyRamifiedValues f` equals the intersection of `Set.range f` with
`Complex.totallyRamifiedValues f`. -/
theorem attainedTotallyRamifiedValues_eq_range_inter (f : ℂ → ℂ) :
    attainedTotallyRamifiedValues f = Set.range f ∩ totallyRamifiedValues f := by
  ext a
  rw [mem_attainedTotallyRamifiedValues, isAttainedTotallyRamified_def, Set.mem_inter_iff,
    isTotallyRamifiedValue_iff, mem_totallyRamifiedValues]

/-- Analytic-order characterization of `Complex.IsAttainedTotallyRamified` valid for every entire
function `f : ℂ → ℂ` (constant or non-constant): `a` is an attained totally ramified value of `f`
if and only if `f` attains `a` and every `a`-point `z` satisfies
`(2 : ENat) ≤ analyticOrderAt (fun w ↦ f w - a) z`. -/
theorem isAttainedTotallyRamified_iff_analyticOrderAt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) :
    IsAttainedTotallyRamified f a ↔
      (∃ z : ℂ, f z = a) ∧
        ∀ z : ℂ, f z = a → (2 : ENat) ≤ analyticOrderAt (fun w ↦ f w - a) z := by
  rw [isAttainedTotallyRamified_iff]
  let g : ℂ → ℂ := fun w ↦ f w - a
  have hg_diff : Differentiable ℂ g := hf.sub_const a
  have hdf_diff : Differentiable ℂ (deriv g) :=
    fun z ↦ (hg_diff.analyticAt z).deriv.differentiableAt
  refine and_congr_right fun _ ↦ forall₂_congr fun z hfz ↦ ?_
  have hderiv_eq : deriv f z = deriv g z := (deriv_sub_const a).symm
  rw [hderiv_eq, ← (hdf_diff.analyticAt z).analyticOrderAt_ne_zero, ← pos_iff_ne_zero,
    ← Order.one_le_iff_pos, ← Nat.cast_one,
    analyticOrderAt_deriv_ge_iff (hg_diff.analyticAt z) (sub_eq_zero.mpr hfz)]
  norm_num [g]

/-- Zero-multiplicity characterization of `Complex.IsAttainedTotallyRamified` for an entire
function `f : ℂ → ℂ` not identically equal to `a`: `a` is an attained totally ramified value of
`f` if and only if `f` attains `a` and every `a`-point has zero multiplicity at least `2`. -/
theorem isAttainedTotallyRamified_iff_zeroMultiplicity {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (hne : f ≠ fun _ ↦ a) :
    IsAttainedTotallyRamified f a ↔
      (∃ z : ℂ, f z = a) ∧
        ∀ z : ℂ, f z = a →
          2 ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z := by
  rw [isAttainedTotallyRamified_iff_analyticOrderAt hf a]
  let g : ℂ → ℂ := fun w ↦ f w - a
  have hg_diff : Differentiable ℂ g := hf.sub_const a
  have hg_mer : Meromorphic g := fun z ↦ (hg_diff.analyticAt z).meromorphicAt
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have hntop : analyticOrderAt g z ≠ ⊤ :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w ↦ hg_diff.analyticAt w).not.mpr
      fun h0 ↦ hne (funext fun w ↦ sub_eq_zero.mp (congr_fun h0 w))
  have hmult_eq : ValueDistribution.zeroMultiplicity g z = analyticOrderNatAt g z := by
    rw [ValueDistribution.zeroMultiplicity_def,
      divisor_eq_analyticOrderNatAt hg_mer.meromorphicOn (hg_diff.analyticAt z) (mem_univ z),
      Int.toNat_natCast]
  change (2 : ENat) ≤ analyticOrderAt g z ↔ 2 ≤ ValueDistribution.zeroMultiplicity g z
  rw [hmult_eq, ← Nat.cast_analyticOrderNatAt hntop]
  exact_mod_cast Iff.rfl

/-- Any function `f : ℂ → ℂ` admitting two distinct attained totally ramified values `a ≠ b` is
non-constant. -/
theorem nonconst_of_two_attainedTotallyRamified {f : ℂ → ℂ} {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    ¬ ∃ c : ℂ, ∀ z, f z = c := by
  rintro ⟨c, hc⟩
  obtain ⟨z₁, hz₁⟩ := (isAttainedTotallyRamified_iff.mp ha).1
  obtain ⟨z₂, hz₂⟩ := (isAttainedTotallyRamified_iff.mp hb).1
  exact hab ((hz₁.symm.trans (hc z₁)).trans ((hc z₂).symm.trans hz₂))

/-- Every non-constant complex polynomial `P : ℂ[X]` (`1 ≤ P.natDegree`) has at most one attained
totally ramified value. -/
theorem subsingleton_attainedTotallyRamifiedValues_polynomial {P : ℂ[X]} (hP : 1 ≤ P.natDegree) :
    (attainedTotallyRamifiedValues P.eval).Subsingleton := by
  rw [attainedTotallyRamifiedValues_eq_range_inter]
  exact (subsingleton_totallyRamifiedValues_polynomial hP).anti Set.inter_subset_right

/-- **Picard's Great Theorem for entire functions**: every transcendental entire function
`f : ℂ → ℂ` takes at most one complex value finitely many times. -/
theorem subsingleton_finite_fiber_of_transcendental {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htrans : ValueDistribution.IsTranscendental f) :
    {a : ℂ | {z : ℂ | f z = a}.Finite}.Subsingleton := by
  classical
  intro a ha b hb
  by_contra hab
  obtain ⟨S, hS_small, hsmt⟩ :=
    ValueDistribution.second_main_theorem_entire_truncated hf htrans {a, b}
  have hNa :=
    ValueDistribution.truncatedLogCounting_isSmallError_of_finite hf.continuous htrans ha
  have hNb :=
    ValueDistribution.truncatedLogCounting_isSmallError_of_finite hf.continuous htrans hb
  refine htrans.not_isSmallError_characteristic
    (ValueDistribution.IsSmallError.of_abs_le ?_ ((hNa.add hNb).add hS_small))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hle := hsmt r hr1
  rw [Finset.card_pair hab, Finset.sum_pair hab, Nat.cast_ofNat] at hle
  rw [abs_of_nonneg (ValueDistribution.characteristic_nonneg (f := f) (a := ⊤) hr1)]
  exact (by linarith : ValueDistribution.characteristic f ⊤ r ≤
    ValueDistribution.truncatedLogCounting f a r +
      ValueDistribution.truncatedLogCounting f b r + S r).trans (le_abs_self _)

/-- Every entire function `f : ℂ → ℂ` (constant or non-constant) has at most two attained totally
ramified values: among any three attained totally ramified values `a, b, c`, at least two are
equal. -/
theorem card_attainedTotallyRamified_le_two_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a b c : ℂ) (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b)
    (hc : IsAttainedTotallyRamified f c) :
    a = b ∨ a = c ∨ b = c := by
  classical
  by_contra! hne
  obtain ⟨hab, hac, hbc⟩ := hne
  obtain ⟨z₁, hz₁⟩ := ha.1
  obtain ⟨z₂, hz₂⟩ := hb.1
  have hnc : ∃ z w : ℂ, f z ≠ f w := ⟨z₁, z₂, fun h ↦ hab (hz₁.symm.trans (h.trans hz₂))⟩
  have hfin := finite_totallyRamifiedValues_of_differentiable hf hnc
  have hle2 := ncard_totallyRamifiedValues_le_two_of_differentiable hf hnc
  let s : Finset ℂ := {a, b, c}
  have hs_card : s.card = 3 := by
    have ha_not : a ∉ ({b, c} : Finset ℂ) := by simp [hab, hac]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]
  have hs_sub : (↑s : Set ℂ) ⊆ totallyRamifiedValues f := by
    rintro x hx
    simp only [s, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_totallyRamifiedValues.mpr (isTotallyRamifiedValue_iff.mp
        (isAttainedTotallyRamified_def f _ |>.mp ha).2)
    · exact mem_totallyRamifiedValues.mpr (isTotallyRamifiedValue_iff.mp
        (isAttainedTotallyRamified_def f _ |>.mp hb).2)
    · exact mem_totallyRamifiedValues.mpr (isTotallyRamifiedValue_iff.mp
        (isAttainedTotallyRamified_def f _ |>.mp hc).2)
  have hcard_le : (↑s : Set ℂ).ncard ≤ (totallyRamifiedValues f).ncard :=
    Set.ncard_le_ncard hs_sub hfin
  rw [Set.ncard_coe_finset, hs_card] at hcard_le
  omega

/-- For every entire function `f : ℂ → ℂ` (constant or non-constant), the set
`Complex.attainedTotallyRamifiedValues f` is finite. -/
theorem finite_attainedTotallyRamifiedValues_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (attainedTotallyRamifiedValues f).Finite := by
  rw [← Set.not_infinite]
  intro hinf
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs_card
  have ha : IsAttainedTotallyRamified f a := hs_sub (by simp)
  have hb : IsAttainedTotallyRamified f b := hs_sub (by simp)
  have hc : IsAttainedTotallyRamified f c := hs_sub (by simp)
  rcases card_attainedTotallyRamified_le_two_of_entire hf a b c ha hb hc with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

/-- Every entire function `f : ℂ → ℂ` (constant or non-constant) has at most `2` attained totally
ramified values (`(attainedTotallyRamifiedValues f).ncard ≤ 2`). -/
theorem ncard_attainedTotallyRamifiedValues_le_two_of_entire {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    (attainedTotallyRamifiedValues f).ncard ≤ 2 := by
  have hfin := finite_attainedTotallyRamifiedValues_of_entire hf
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_contra! hgt2
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hgt2
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs_card
  have hmem : ∀ x ∈ ({a, b, c} : Finset ℂ), IsAttainedTotallyRamified f x := fun x hx ↦
    (hfin.mem_toFinset).mp (hs_sub hx)
  rcases card_attainedTotallyRamified_le_two_of_entire hf a b c
      (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

private lemma isTranscendental_of_two_attainedTotallyRamified {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    ValueDistribution.IsTranscendental f := by
  have hnc := nonconst_of_two_attainedTotallyRamified hab ha hb
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hf with ⟨P, rfl⟩ | htrans
  · have hdeg1 : 1 ≤ P.natDegree := by
      by_contra hlt
      have h0 : P.natDegree = 0 := by omega
      exact hnc ⟨P.coeff 0, fun z ↦ by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp⟩
    exact absurd (subsingleton_attainedTotallyRamifiedValues_polynomial hdeg1 ha hb) hab
  · exact htrans

private lemma exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified_left {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    ∃ z, f z = a ∧ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z = 2 := by
  classical
  by_contra! hno2
  have hnc := nonconst_of_two_attainedTotallyRamified hab ha hb
  have htrans := isTranscendental_of_two_attainedTotallyRamified hf hab ha hb
  have hmult_a : ∀ z : ℂ, f z = a →
      3 ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z := by
    intro z hfz
    have h2 := ((isAttainedTotallyRamified_iff_zeroMultiplicity hf
      (fun heq ↦ hnc ⟨a, fun w ↦ congr_fun heq w⟩)).mp ha).2 z hfz
    have hne2 := hno2 z hfz
    omega
  have hmult_b : ∀ z : ℂ, f z = b →
      2 ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - b) z :=
    ((isAttainedTotallyRamified_iff_zeroMultiplicity hf
      (fun heq ↦ hnc ⟨b, fun w ↦ congr_fun heq w⟩)).mp hb).2
  obtain ⟨Ca, hCa⟩ :=
    ValueDistribution.mul_truncatedLogCounting_le_characteristic_add hf (by norm_num) hmult_a
  obtain ⟨Cb, hCb⟩ :=
    ValueDistribution.mul_truncatedLogCounting_le_characteristic_add hf (by norm_num) hmult_b
  obtain ⟨S, hS_small, hsmt⟩ :=
    ValueDistribution.second_main_theorem_entire_truncated hf htrans {a, b}
  refine htrans.not_isSmallError_characteristic (ValueDistribution.IsSmallError.of_abs_le ?_
    ((hS_small.const_mul 6).add (ValueDistribution.IsSmallError.of_const htrans (2 * Ca + 3 * Cb))))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hle := hsmt r hr1
  rw [Finset.card_pair hab, Finset.sum_pair hab, Nat.cast_ofNat] at hle
  have h1 := hCa r hr1
  have h2 := hCb r hr1
  norm_num at h1 h2
  rw [abs_of_nonneg (ValueDistribution.characteristic_nonneg (f := f) (a := ⊤) hr1)]
  exact (by linarith : ValueDistribution.characteristic f ⊤ r ≤
    6 * S r + (2 * Ca + 3 * Cb)).trans (le_abs_self _)

/-- If an entire function `f : ℂ → ℂ` admits two distinct attained totally ramified values `a ≠ b`,
then both `a` and `b` are attained by `f` with exact zero multiplicity `2`. -/
theorem exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAttainedTotallyRamified f a) (hb : IsAttainedTotallyRamified f b) :
    (∃ z, f z = a ∧ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z = 2) ∧
      (∃ z, f z = b ∧ ValueDistribution.zeroMultiplicity (fun w ↦ f w - b) z = 2) :=
  ⟨exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified_left hf hab ha hb,
   exists_zeroMultiplicity_eq_two_of_two_attainedTotallyRamified_left hf hab.symm hb ha⟩

/-- A non-constant entire function `f : ℂ → ℂ` that omits a finite value `a : ℂ` has no attained
totally ramified values. -/
theorem not_isAttainedTotallyRamified_of_omits {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ} (ha : ∀ z, f z ≠ a) (b : ℂ) :
    ¬ IsAttainedTotallyRamified f b := by
  classical
  intro hb
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨z, hz⟩ := (isAttainedTotallyRamified_iff.mp hb).1
    exact ha z hz
  have htrans : ValueDistribution.IsTranscendental f := by
    rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hf with ⟨P, rfl⟩ | ht
    · have hdeg : 0 < P.degree := by
        by_contra hle
        push Not at hle
        rw [Polynomial.degree_le_zero_iff] at hle
        exact hnc ⟨P.coeff 0, fun z ↦ by rw [hle]; simp⟩
      have hdeg_sub : 0 < (P - Polynomial.C a).degree := by rwa [Polynomial.degree_sub_C hdeg]
      obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_sub
      exact absurd (sub_eq_zero.mp (by simpa using hz₀)) (ha z₀)
    · exact ht
  have hmult_b : ∀ z : ℂ, f z = b →
      2 ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - b) z :=
    ((isAttainedTotallyRamified_iff_zeroMultiplicity hf
      (fun heq ↦ hnc ⟨b, fun w ↦ congr_fun heq w⟩)).mp hb).2
  obtain ⟨Cb, hCb⟩ :=
    ValueDistribution.mul_truncatedLogCounting_le_characteristic_add hf (by norm_num) hmult_b
  obtain ⟨S, hS_small, hsmt⟩ :=
    ValueDistribution.second_main_theorem_entire_truncated hf htrans {a, b}
  refine htrans.not_isSmallError_characteristic (ValueDistribution.IsSmallError.of_abs_le ?_
    ((hS_small.const_mul 2).add (ValueDistribution.IsSmallError.of_const htrans Cb)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hle := hsmt r hr1
  have hNa := ValueDistribution.truncatedLogCounting_eq_zero_of_forall_ne hf.continuous ha r
  rw [Finset.card_pair hab, Finset.sum_pair hab, hNa, Nat.cast_ofNat] at hle
  have h2 := hCb r hr1
  norm_num at h2
  rw [abs_of_nonneg (ValueDistribution.characteristic_nonneg (f := f) (a := ⊤) hr1)]
  exact (by linarith : ValueDistribution.characteristic f ⊤ r ≤
    2 * S r + Cb).trans (le_abs_self _)

/-! ### Section 3: Canonical Benchmarks for Attained Totally Ramified Values -/

/-- `Complex.exp` has no attained totally ramified values (`0` is omitted, and no attained value
has vanishing derivative). -/
@[simp]
theorem attainedTotallyRamifiedValues_exp :
    attainedTotallyRamifiedValues Complex.exp = ∅ := by
  rw [attainedTotallyRamifiedValues_eq_range_inter, totallyRamifiedValues_exp]
  ext a
  simp

/-- The attained totally ramified values of `Complex.sin` are `1` and `-1`. -/
@[simp]
theorem attainedTotallyRamifiedValues_sin :
    attainedTotallyRamifiedValues Complex.sin = {1, -1} := by
  rw [attainedTotallyRamifiedValues_eq_range_inter, Complex.range_sin,
    totallyRamifiedValues_sin, Set.univ_inter]

/-- The attained totally ramified values of `Complex.cos` are `1` and `-1`. -/
@[simp]
theorem attainedTotallyRamifiedValues_cos :
    attainedTotallyRamifiedValues Complex.cos = {1, -1} := by
  rw [attainedTotallyRamifiedValues_eq_range_inter, Complex.range_cos,
    totallyRamifiedValues_cos, Set.univ_inter]

/-- The unique attained totally ramified value of a constant map `fun _ ↦ c` is `c`. -/
@[simp]
theorem attainedTotallyRamifiedValues_const (c : ℂ) :
    attainedTotallyRamifiedValues (fun _ ↦ c) = {c} := by
  rw [attainedTotallyRamifiedValues_eq_range_inter, Set.range_const,
    totallyRamifiedValues_const, Set.inter_univ]

end AttainedTotallyRamified

end Complex
