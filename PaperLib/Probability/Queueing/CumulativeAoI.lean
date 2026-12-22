module

public import PaperLib.Probability.Queueing.AgeOfInformation.ContinuousAoI
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cumulative Continuous-Time Age of Information and Renewal Squeeze

This module develops continuous-time cumulative Age of Information (AoI) bounds, sample-path
monotonicity, an exact delivery-epoch decomposition, and an exponential tail-controlled expected
time-average convergence theorem:

1. **Cumulative continuous-time AoI**: `ProbabilityTheory.cumulativeAoI`, its definitional formula,
   and vanishing at $T = 0$.
2. **Sample-path bounds and delivery-epoch decomposition**: pointwise bounds
   `ProbabilityTheory.ageOfInformation_nonneg_of_zero_le` and
   `ProbabilityTheory.ageOfInformation_le_self_of_zero_le`, quadratic upper bound
   `ProbabilityTheory.cumulativeAoI_le_half_sq`, monotonicity
   `ProbabilityTheory.monotoneOn_cumulativeAoI`, and exact decomposition
   `ProbabilityTheory.cumulativeAoI_deliv_eq`.
3. **Expected time-average renewal squeeze**:
   `ProbabilityTheory.tendsto_integral_div_cumulativeAoI`, showing
   $T^{-1} \mathbb{E}[\int_0^T \Delta(\tau)\,d\tau] \to \Delta$ under constant stationary
   trapezoid expectation, uniformly bounded terminal second moment, and exponential upper/lower
   tail controls.

## Main declarations

- `ProbabilityTheory.cumulativeAoI`, `ProbabilityTheory.cumulativeAoI_def`,
  `ProbabilityTheory.cumulativeAoI_zero`.
- `ProbabilityTheory.ageOfInformation_nonneg_of_zero_le`,
  `ProbabilityTheory.ageOfInformation_le_self_of_zero_le`,
  `ProbabilityTheory.cumulativeAoI_nonneg`, `ProbabilityTheory.cumulativeAoI_le_half_sq`,
  `ProbabilityTheory.monotoneOn_cumulativeAoI`, `ProbabilityTheory.cumulativeAoI_deliv_eq`.
- `ProbabilityTheory.tendsto_integral_div_cumulativeAoI`.

## References

* Jixiang Zhang, Yinfei Xu, *On Discrete Age of Information of Infinite Size Status Updating
  System*, arXiv:2204.11532 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section CumulativeAoI

/-- Cumulative continuous-time Age of Information $\int_0^T \Delta(\tau)\,d\tau$ over `[0, T]`
for generation times `t : ℕ → ℝ` and delivery times `d : ℕ → ℝ`. -/
@[expose] def cumulativeAoI (t d : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, ageOfInformation t d τ

/-- Definitional formula for `ProbabilityTheory.cumulativeAoI`. -/
theorem cumulativeAoI_def (t d : ℕ → ℝ) (T : ℝ) :
    cumulativeAoI t d T = ∫ τ in (0 : ℝ)..T, ageOfInformation t d τ := rfl

/-- Cumulative AoI over `[0, 0]` vanishes identically. -/
@[simp]
theorem cumulativeAoI_zero (t d : ℕ → ℝ) : cumulativeAoI t d 0 = 0 := by
  rw [cumulativeAoI_def, intervalIntegral.integral_same]

/-- Instantaneous AoI is nonnegative at every `τ ≥ 0` when `t 0 = 0`, `d` is monotone,
and `t k ≤ d k` for all `k`. -/
theorem ageOfInformation_nonneg_of_zero_le {t d : ℕ → ℝ} (ht0 : t 0 = 0)
    (hd_mono : Monotone d) (htd : ∀ k, t k ≤ d k) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ ageOfInformation t d τ := by
  rw [ageOfInformation_apply]
  by_cases hlt : τ < d 0
  · have hemp : {k : ℕ | d k ≤ τ} = ∅ := by
      ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hlt (hd_mono (Nat.zero_le k))
    rw [latestDeliveredIndex_def, hemp, sSup_empty, Nat.bot_eq_zero, ht0, sub_zero]; exact hτ
  · push Not at hlt
    by_cases hbdd : BddAbove {k : ℕ | d k ≤ τ}
    · exact sub_nonneg.mpr ((htd _).trans (Nat.sSup_mem ⟨0, hlt⟩ hbdd))
    · rw [latestDeliveredIndex_def, Nat.sSup_of_not_bddAbove hbdd, ht0, sub_zero]; exact hτ

/-- Instantaneous AoI is at most `τ` at every `τ ≥ 0` when `t 0 = 0` and `t` is monotone. -/
theorem ageOfInformation_le_self_of_zero_le {t d : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : Monotone t)
    {τ : ℝ} : ageOfInformation t d τ ≤ τ := by
  rw [ageOfInformation_apply]
  have h0 : 0 ≤ t (latestDeliveredIndex d τ) := ht0 ▸ ht_mono (Nat.zero_le _)
  linarith

/-- Cumulative AoI over `[0, T]` (`T ≥ 0`) is nonnegative whenever `t 0 = 0`, `d` is monotone,
and `t k ≤ d k`. -/
theorem cumulativeAoI_nonneg {t d : ℕ → ℝ} (ht0 : t 0 = 0)
    (hd_mono : Monotone d) (htd : ∀ k, t k ≤ d k) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ cumulativeAoI t d T := by
  rw [cumulativeAoI_def]
  exact intervalIntegral.integral_nonneg hT fun τ hτ ↦
    ageOfInformation_nonneg_of_zero_le ht0 hd_mono htd hτ.1

/-- Cumulative AoI over `[0, T]` (`T ≥ 0`) is bounded above by `(1 / 2) * T ^ 2` whenever
`t 0 = 0` and `t` is monotone. -/
theorem cumulativeAoI_le_half_sq {t d : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : Monotone t)
    {T : ℝ} (hT : 0 ≤ T) :
    cumulativeAoI t d T ≤ (1 / 2 : ℝ) * T ^ 2 := by
  rw [cumulativeAoI_def]
  by_cases hint : IntervalIntegrable (ageOfInformation t d) volume 0 T
  · have hle := intervalIntegral.integral_mono_on hT hint (continuous_id.intervalIntegrable 0 T)
      fun _ _ ↦ ageOfInformation_le_self_of_zero_le ht0 ht_mono
    dsimp only [id_eq] at hle
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2) x x := by
      intro x _; convert ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)) using 1; ring
    have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 T)
    rw [hder] at hle; linarith [show (1 / 2 : ℝ) * T ^ 2 - 1 / 2 * 0 ^ 2 = 1 / 2 * T ^ 2 by ring]
  · rw [intervalIntegral.integral_undef hint]; positivity

private lemma monotone_latestDeliveredIndex {d : ℕ → ℝ}
    (hd_top : Tendsto d atTop atTop) : Monotone (latestDeliveredIndex d) := by
  intro τ₁ τ₂ hτ
  rw [latestDeliveredIndex_def, latestDeliveredIndex_def]
  by_cases hemp : {k : ℕ | d k ≤ τ₁}.Nonempty
  · obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hd_top (τ₂ + 1)
    have hbdd₂ : BddAbove {k : ℕ | d k ≤ τ₂} := ⟨N, fun k hk ↦ by
      have hk' : d k ≤ τ₂ := hk; by_contra! hlt; linarith [hN k hlt.le, hk']⟩
    exact csSup_le_csSup hbdd₂ hemp fun k hk ↦ le_trans hk hτ
  · rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, sSup_empty]; exact Nat.zero_le _

private lemma intervalIntegrable_ageOfInformation {t d : ℕ → ℝ} (ht_mono : Monotone t)
    (hd_top : Tendsto d atTop atTop) (a b : ℝ) :
    IntervalIntegrable (ageOfInformation t d) volume a b := by
  rw [show ageOfInformation t d = fun τ ↦ τ - t (latestDeliveredIndex d τ) from
    funext (ageOfInformation_apply t d)]
  exact (continuous_id.intervalIntegrable a b).sub
    ((ht_mono.comp (monotone_latestDeliveredIndex hd_top)).intervalIntegrable)

/-- Cumulative AoI `cumulativeAoI t d` is monotone nondecreasing on `[0, ∞)` whenever `t 0 = 0`,
`t` and `d` are monotone, `t k ≤ d k`, and `d k → ∞`. -/
theorem monotoneOn_cumulativeAoI {t d : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : Monotone t)
    (hd_mono : Monotone d) (htd : ∀ k, t k ≤ d k) (hd_top : Tendsto d atTop atTop) :
    MonotoneOn (cumulativeAoI t d) (Ici 0) := by
  intro T₁ hT₁ T₂ _ hle
  rw [cumulativeAoI_def, cumulativeAoI_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ageOfInformation ht_mono hd_top 0 T₁)
      (intervalIntegrable_ageOfInformation ht_mono hd_top T₁ T₂)]
  have hnonneg : 0 ≤ ∫ τ in T₁..T₂, ageOfInformation t d τ :=
    intervalIntegral.integral_nonneg hle fun τ hτ ↦
      ageOfInformation_nonneg_of_zero_le ht0 hd_mono htd (le_trans hT₁ hτ.1)
  linarith

/-- Exact cumulative AoI at delivery epoch `d n` when `t 0 = 0`, `0 ≤ d 0`, `t` and `d` are
monotone, and `d k → ∞`. -/
theorem cumulativeAoI_deliv_eq {t d : ℕ → ℝ} (ht0 : t 0 = 0) (hd0 : 0 ≤ d 0)
    (ht_mono : Monotone t) (hd_mono : Monotone d) (hd_top : Tendsto d atTop atTop) (n : ℕ) :
    cumulativeAoI t d (d n) =
      (∑ k ∈ Finset.Icc 1 n, aoiTrapezoidArea t d k) + (1 / 2 : ℝ) * (d n - t n) ^ 2 := by
  rw [cumulativeAoI_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ageOfInformation ht_mono hd_top 0 (d 0))
      (intervalIntegrable_ageOfInformation ht_mono hd_top (d 0) (d n))]
  have hinit : ∫ τ in (0 : ℝ)..d 0, ageOfInformation t d τ = (1 / 2 : ℝ) * (d 0) ^ 2 := by
    have hae : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc 0 (d 0) → ageOfInformation t d τ = τ := by
      have hne : ∀ᵐ τ ∂volume, τ ≠ d 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with τ hne hmem
      rw [Set.uIoc_of_le hd0] at hmem
      have hemp : {k : ℕ | d k ≤ τ} = ∅ := by
        ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hne) (hd_mono (Nat.zero_le k))
      rw [ageOfInformation_apply, latestDeliveredIndex_def, hemp, sSup_empty, Nat.bot_eq_zero,
        ht0, sub_zero]
    rw [intervalIntegral.integral_congr_ae hae]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (d 0), HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2) x x := by
      intro x _; convert ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)) using 1; ring
    have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 (d 0))
    rw [hder]; ring
  let t' : ℕ → ℝ := fun k ↦ t k - d 0
  let d' : ℕ → ℝ := fun k ↦ d k - d 0
  have hd'_mono : Monotone d' := fun _ _ h ↦ sub_le_sub_right (hd_mono h) (d 0)
  have hd'_top : Tendsto d' atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-d 0) hd_top
  have hshift : ∫ τ in d 0..d n, ageOfInformation t d τ =
      ∫ u in (0 : ℝ)..d' n, ageOfInformation t' d' u := by
    have hcomp := intervalIntegral.integral_comp_sub_right (ageOfInformation t' d') (d 0)
      (a := d 0) (b := d n)
    simp only [sub_self] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hset : {k : ℕ | d' k ≤ τ - d 0} = {k : ℕ | d k ≤ τ} := by
      ext k; simp only [d', mem_ofPred_eq, sub_le_sub_iff_right]
    simp only [ageOfInformation_apply, latestDeliveredIndex_def, hset, t', sub_sub_sub_cancel_right]
  have htrap_eq : ∀ k : ℕ, aoiTrapezoidArea t' d' k = aoiTrapezoidArea t d k := fun k ↦ by
    simp only [aoiTrapezoidArea_def, t', d', sub_sub_sub_cancel_right]
  rw [hinit, hshift,
    sum_aoiTrapezoidArea_eq_integral t' d' n (sub_self (d 0)) hd'_mono hd'_top]
  simp only [htrap_eq, t', d', ht0, sub_sub_sub_cancel_right, zero_sub, neg_neg]; ring

private def truncDeliveredIndex (d : ℕ → ℝ) (τ : ℝ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if d (N + 1) ≤ τ then N + 1 else truncDeliveredIndex d τ N

private lemma measurable_truncDeliveredIndex {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ → Ω → ℝ} (hd_meas : ∀ k, Measurable (d k)) :
    ∀ N, Measurable (fun p : Ω × ℝ ↦ truncDeliveredIndex (d · p.1) p.2 N)
  | 0 => measurable_const
  | N + 1 => Measurable.ite
      (measurableSet_le ((hd_meas (N + 1)).comp measurable_fst) measurable_snd)
      measurable_const (measurable_truncDeliveredIndex hd_meas N)

private lemma truncDeliveredIndex_eq_sSup {d : ℕ → ℝ} {τ : ℝ} :
    ∀ {B N : ℕ}, (∀ k, d k ≤ τ → k ≤ B) → B ≤ N →
      truncDeliveredIndex d τ N = sSup {k : ℕ | d k ≤ τ}
  | B, 0, hB, hBN => by
    have hB0 : B = 0 := Nat.eq_zero_of_le_zero hBN
    have hsub : {k : ℕ | d k ≤ τ} ⊆ {0} := fun k hk ↦ by
      simp [Nat.eq_zero_of_le_zero (hB0 ▸ hB k hk)]
    by_cases h0 : d 0 ≤ τ
    · simp [truncDeliveredIndex, Subset.antisymm hsub (singleton_subset_iff.mpr h0)]
    · have heq : {k : ℕ | d k ≤ τ} = ∅ := eq_empty_of_forall_notMem fun k hk ↦
        h0 ((mem_singleton_iff.mp (hsub hk)) ▸ hk)
      simp [truncDeliveredIndex, heq]
  | B, N + 1, hB, hBN => by
    simp only [truncDeliveredIndex]
    split_ifs with hN1
    · exact le_antisymm (le_csSup ⟨B, fun _ hk ↦ hB _ hk⟩ hN1)
        (csSup_le ⟨N + 1, hN1⟩ fun k hk ↦ (hB k hk).trans hBN)
    · have hB' : ∀ k, d k ≤ τ → k ≤ N := fun k hk ↦ by
        have hkB : k ≤ B := hB k hk
        have hkne : k ≠ N + 1 := fun h ↦ hN1 (h ▸ hk)
        omega
      exact truncDeliveredIndex_eq_sSup (B := N) hB' le_rfl

private lemma integrable_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ k, 1 ≤ k → Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, f k ω) P := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]; exact integrable_zero _ _ _
  | succ n ih =>
    rw [show (fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), f k ω) =
      fun ω ↦ (∑ k ∈ Finset.Icc 1 n, f k ω) + f (n + 1) ω from
      funext fun ω ↦ Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun k ↦ f k ω)]
    exact ih.add (hf (n + 1) (Nat.le_add_left 1 n))

private lemma integral_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ k, 1 ≤ k → Integrable (f k) P) :
    ∫ ω, ∑ k ∈ Finset.Icc 1 n, f k ω ∂P = ∑ k ∈ Finset.Icc 1 n, ∫ ω, f k ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), f k ω) =
      fun ω ↦ (∑ k ∈ Finset.Icc 1 n, f k ω) + f (n + 1) ω from
      funext fun ω ↦ Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun k ↦ f k ω),
      MeasureTheory.integral_add (integrable_sum_Icc n hf) (hf (n + 1) (Nat.le_add_left 1 n)),
      ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun k ↦ ∫ ω, f k ω ∂P)]

private lemma integrable_cumulativeAoI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t d : ℕ → Ω → ℝ} (ht_meas : ∀ k, Measurable (t k))
    (hd_meas : ∀ k, Measurable (d k)) (ht0 : ∀ ω, t 0 ω = 0)
    (ht_mono : ∀ᵐ ω ∂P, Monotone (fun k ↦ t k ω))
    (hd_mono : ∀ᵐ ω ∂P, Monotone (fun k ↦ d k ω))
    (htd : ∀ᵐ ω ∂P, ∀ k, t k ω ≤ d k ω) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ cumulativeAoI (t · ω) (d · ω) T) P := by
  classical
  let U : Set (Ω × ℝ) := ⋂ N : ℕ, ⋃ (k : ℕ) (_ : N ≤ k), {p : Ω × ℝ | d k p.1 ≤ p.2}
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le ((hd_meas k).comp measurable_fst) measurable_snd
  have hlim : Tendsto (fun N (p : Ω × ℝ) ↦ if p ∈ U then 0 else truncDeliveredIndex (d · p.1) p.2 N)
      atTop (𝓝 (fun p : Ω × ℝ ↦ latestDeliveredIndex (d · p.1) p.2)) := by
    rw [tendsto_pi_nhds]; intro p
    by_cases hpU : p ∈ U
    · simp only [hpU, ↓reduceIte, latestDeliveredIndex_def]
      have hnb : ¬ BddAbove {k : ℕ | d k p.1 ≤ p.2} := by
        rintro ⟨B, hB⟩; obtain ⟨k, _, hk⟩ := mem_iUnion₂.mp (mem_iInter.mp hpU (B + 1))
        have := hB hk; omega
      rw [Nat.sSup_of_not_bddAbove hnb]; exact tendsto_const_nhds
    · simp only [hpU, ↓reduceIte, latestDeliveredIndex_def]
      have hbdd : BddAbove {k : ℕ | d k p.1 ≤ p.2} := by
        by_contra hnb; apply hpU; rw [mem_iInter]; intro N; by_contra hall; apply hnb
        refine ⟨N, fun k hk ↦ ?_⟩; by_contra hgt; push Not at hgt
        exact hall (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hgt.le, hk⟩⟩)
      obtain ⟨B, hB⟩ := hbdd
      exact tendsto_atTop_of_eventually_const fun N hN ↦ truncDeliveredIndex_eq_sSup hB hN
  have hidx : Measurable (fun p : Ω × ℝ ↦ latestDeliveredIndex (d · p.1) p.2) :=
    measurable_of_tendsto_metrizable
      (fun N ↦ Measurable.ite hU_meas measurable_const (measurable_truncDeliveredIndex hd_meas N))
      hlim
  have ht_idx : Measurable (fun p : Ω × ℝ ↦ t (latestDeliveredIndex (d · p.1) p.2) p.1) := by
    intro s hs
    rw [show (fun p : Ω × ℝ ↦ t (latestDeliveredIndex (d · p.1) p.2) p.1) ⁻¹' s =
        ⋃ n : ℕ, ((fun p : Ω × ℝ ↦ latestDeliveredIndex (d · p.1) p.2) ⁻¹' {n}) ∩
          ((fun p : Ω × ℝ ↦ t n p.1) ⁻¹' s) by ext p; simp]
    exact MeasurableSet.iUnion fun n ↦
      (hidx (measurableSet_singleton n)).inter (((ht_meas n).comp measurable_fst) hs)
  have hprod : Measurable (fun p : Ω × ℝ ↦ ageOfInformation (t · p.1) (d · p.1) p.2) := by
    rw [show (fun p : Ω × ℝ ↦ ageOfInformation (t · p.1) (d · p.1) p.2) =
        fun p ↦ p.2 - t (latestDeliveredIndex (d · p.1) p.2) p.1 from
      funext fun p ↦ ageOfInformation_apply _ _ _]
    exact measurable_snd.sub ht_idx
  have hsm : StronglyMeasurable (fun ω ↦ cumulativeAoI (t · ω) (d · ω) T) := by
    rw [show (fun ω ↦ cumulativeAoI (t · ω) (d · ω) T) =
        fun ω ↦ ∫ τ in Set.Ioc 0 T, ageOfInformation (t · ω) (d · ω) τ from
      funext fun ω ↦ by rw [cumulativeAoI_def, intervalIntegral.integral_of_le hT]]
    exact hprod.stronglyMeasurable.integral_prod_right
  refine Integrable.mono' (integrable_const ((1 / 2 : ℝ) * T ^ 2)) hsm.aestronglyMeasurable ?_
  filter_upwards [ht_mono, hd_mono, htd] with ω htm hdm htdω
  rw [Real.norm_of_nonneg (cumulativeAoI_nonneg (ht0 ω) hdm htdω hT)]
  exact cumulativeAoI_le_half_sq (ht0 ω) htm hT

/-- **Expected Time-Average AoI Renewal Squeeze**: if generation times `t` and delivery times `d`
have constant stationary trapezoid expectation `Δ / r`, uniformly bounded terminal second moment
`𝔼[(d_n - t_n)^2] ≤ C`, and exponentially decaying upper-tail and lower-tail $L^2$ error bounds
at rate `r > 0`, then `T⁻¹ * 𝔼[∫_0^T Δ(τ) dτ] → Δ` as `T → ∞`. -/
theorem tendsto_integral_div_cumulativeAoI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t d : ℕ → Ω → ℝ} {r Δ C : ℝ} (hr : 0 < r) (hΔ : 0 < Δ)
    (ht_meas : ∀ k, Measurable (t k)) (hd_meas : ∀ k, Measurable (d k))
    (ht0 : ∀ ω, t 0 ω = 0) (hd0 : ∀ᵐ ω ∂P, 0 ≤ d 0 ω)
    (ht_mono : ∀ᵐ ω ∂P, Monotone (fun k ↦ t k ω))
    (hd_mono : ∀ᵐ ω ∂P, Monotone (fun k ↦ d k ω))
    (htd : ∀ᵐ ω ∂P, ∀ k, t k ω ≤ d k ω)
    (hd_top : ∀ᵐ ω ∂P, Tendsto (fun k ↦ d k ω) atTop atTop)
    (htrap_int : ∀ k, 1 ≤ k → ∫ ω, aoiTrapezoidArea (t · ω) (d · ω) k ∂P = Δ / r)
    (htrap_integ : ∀ k, 1 ≤ k → Integrable (fun ω ↦ aoiTrapezoidArea (t · ω) (d · ω) k) P)
    (hrem_bdd : ∀ n, ∫ ω, (d n ω - t n ω) ^ 2 ∂P ≤ C)
    (hrem_integ : ∀ n, Integrable (fun ω ↦ (d n ω - t n ω) ^ 2) P)
    (hd_sq_integ : ∀ n, Integrable (fun ω ↦ (d n ω) ^ 2) P)
    (hupper : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ c₁ > 0, ∃ T₀ ≥ 0, ∀ (T : ℝ) (m : ℕ),
      T₀ ≤ T → (1 + ε) * r * T ≤ m → P.real {ω | d m ω < T} ≤ Real.exp (-c₁ * T))
    (hlower : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ C₂ ≥ 0, ∃ c₂ > 0, ∃ T₀ ≥ 0, ∀ (T : ℝ) (n : ℕ),
      T₀ ≤ T → (n : ℝ) ≤ (1 - ε) * r * T →
        ∫ ω, (if T < d n ω then (d n ω) ^ 2 else 0) ∂P ≤ C₂ * Real.exp (-c₂ * T)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P) atTop (𝓝 Δ) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε : ℝ := min (1 / 4) (η / (2 * Δ))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (mul_pos zero_lt_two hΔ))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hεΔ : ε * Δ ≤ η / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le)
      (by field_simp [hΔ.ne']; linarith)
  have hεΔ_pos : 0 < ε * Δ := mul_pos hε0 hΔ
  obtain ⟨c₁, hc₁, T₁, _, hup_tail⟩ := hupper (ε / 2) ⟨half_pos hε0, by linarith⟩
  obtain ⟨C₂, hC₂, c₂, hc₂, T₂, _, hlow_tail⟩ := hlower (ε / 2) ⟨half_pos hε0, by linarith⟩
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hrem_bdd 0)
  have hae_deliv (k : ℕ) : ∀ᵐ ω ∂P,
      cumulativeAoI (t · ω) (d · ω) (d k ω) =
        (∑ j ∈ Finset.Icc 1 k, aoiTrapezoidArea (t · ω) (d · ω) j) +
          (1 / 2 : ℝ) * (d k ω - t k ω) ^ 2 := by
    filter_upwards [hd0, ht_mono, hd_mono, hd_top] with ω h0 htm hdm htop
    exact cumulativeAoI_deliv_eq (ht0 ω) h0 htm hdm htop k
  have hdeliv_eq (k : ℕ) : ∫ ω, cumulativeAoI (t · ω) (d · ω) (d k ω) ∂P =
      k * (Δ / r) + (1 / 2 : ℝ) * ∫ ω, (d k ω - t k ω) ^ 2 ∂P := by
    rw [integral_congr_ae (hae_deliv k),
      MeasureTheory.integral_add (integrable_sum_Icc k htrap_integ)
        ((hrem_integ k).const_mul (1 / 2 : ℝ)),
      integral_sum_Icc k htrap_integ, integral_const_mul,
      Finset.sum_congr rfl fun j hj ↦ htrap_int j (Finset.mem_Icc.mp hj).1,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hdeliv_integ (k : ℕ) : Integrable (fun ω ↦ cumulativeAoI (t · ω) (d · ω) (d k ω)) P :=
    Integrable.congr ((integrable_sum_Icc k htrap_integ).add ((hrem_integ k).const_mul (1 / 2 : ℝ)))
      ((hae_deliv k).mono fun _ h ↦ h.symm)
  let δ : ℝ := (ε / 2) * Δ / 2
  have hδ : 0 < δ := by positivity
  have htail_err : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * T * Real.exp (-c₁ * T) +
      T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T) + 2 * (Δ / r) + (1 / 2 : ℝ) * C))
      atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.tendsto_id.const_mul_atTop hc₁)
    have h1 : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * T * Real.exp (-c₁ * T)) atTop (𝓝 0) := by
      have h1' := (h0.const_mul ((1 / 2 : ℝ) * c₁⁻¹)).congr
        (f₂ := fun T : ℝ ↦ (1 / 2 : ℝ) * T * Real.exp (-c₁ * T)) fun T ↦ by
        dsimp only [Function.comp_def, id_eq]; simp only [pow_one]; field_simp [hc₁.ne']
      simpa using h1'
    have h2 : Tendsto (fun T : ℝ ↦ Real.exp (-c₂ * T)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc₂)).congr
        fun T ↦ by simp [neg_mul]
    simpa [add_assoc] using h1.add (tendsto_inv_atTop_zero.mul
      ((h2.const_mul ((1 / 2 : ℝ) * C₂)).add tendsto_const_nhds))
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (htail_err.eventually (Metric.ball_mem_nhds 0 hδ))
  refine ⟨max (max 1 T₁) (max T₂ T₃), fun T hT ↦ ?_⟩
  have hT_one : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_one
  have hT_ge1 : T₁ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_ge2 : T₂ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_ge3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have herr_lt : (1 / 2 : ℝ) * T * Real.exp (-c₁ * T) +
      T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T) + 2 * (Δ / r) + (1 / 2 : ℝ) * C) < δ := by
    have h := Real.dist_eq _ 0 ▸ hT₃ T hT_ge3; rwa [sub_zero, abs_of_nonneg (by positivity)] at h
  let m : ℕ := Nat.ceil ((1 + ε / 2) * r * T)
  have hm_ge : (1 + ε / 2) * r * T ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (1 + ε / 2) * r * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrT_nn : 0 ≤ r * T := mul_nonneg hr.le hT_pos.le
  let n : ℕ := Nat.floor ((1 - ε / 2) * r * T)
  have hn_le : (n : ℝ) ≤ (1 - ε / 2) * r * T := Nat.floor_le (by nlinarith)
  have hn_gt : (1 - ε / 2) * r * T - 1 < n := Nat.sub_one_lt_floor _
  have hmeas_m : MeasurableSet {ω | d m ω < T} := measurableSet_lt (hd_meas m) measurable_const
  have hae_up : ∀ᵐ ω ∂P, cumulativeAoI (t · ω) (d · ω) T ≤
      ((fun ω ↦ cumulativeAoI (t · ω) (d · ω) (d m ω)) +
        ({ω | d m ω < T}.indicator fun _ ↦ (1 / 2 : ℝ) * T ^ 2)) ω := by
    filter_upwards [hd0, ht_mono, hd_mono, htd, hd_top] with ω h0 htm hdm htdω hω
    by_cases hdm_lt : d m ω < T
    · simp only [Pi.add_apply, mem_ofPred_eq, hdm_lt, indicator_of_mem]
      have h1 := cumulativeAoI_le_half_sq (t := (t · ω)) (d := (d · ω)) (ht0 ω) htm hT_pos.le
      have h2 := cumulativeAoI_nonneg (ht0 ω) hdm htdω (h0.trans (hdm (Nat.zero_le m)))
      linarith
    · push Not at hdm_lt
      simp only [Pi.add_apply, mem_ofPred_eq, not_lt.mpr hdm_lt, not_false_eq_true,
        indicator_of_notMem, add_zero]
      exact monotoneOn_cumulativeAoI (ht0 ω) htm hdm htdω hω hT_pos.le
        (hT_pos.le.trans hdm_lt) hdm_lt
  have hint_up : ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P ≤
      (m : ℝ) * (Δ / r) + (1 / 2 : ℝ) * C + (1 / 2 : ℝ) * T ^ 2 * P.real {ω | d m ω < T} := by
    have hle := integral_mono_ae
      (integrable_cumulativeAoI ht_meas hd_meas ht0 ht_mono hd_mono htd hT_pos.le)
      ((hdeliv_integ m).add ((integrable_const ((1 / 2 : ℝ) * T ^ 2)).indicator hmeas_m))
      hae_up
    have hadd := MeasureTheory.integral_add (hdeliv_integ m)
      ((integrable_const ((1 / 2 : ℝ) * T ^ 2)).indicator hmeas_m)
    rw [integral_indicator_const _ hmeas_m, smul_eq_mul, mul_comm (P.real _)] at hadd
    have hle' := le_trans hle hadd.le; rw [hdeliv_eq m] at hle'; linarith [hrem_bdd m]
  have hupper_final : T⁻¹ * ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P ≤ Δ + ε * Δ := by
    have hmul : T⁻¹ * ((1 / 2 : ℝ) * T ^ 2 * P.real {ω | d m ω < T}) ≤
        (1 / 2 : ℝ) * T * Real.exp (-c₁ * T) := by
      calc T⁻¹ * ((1 / 2 : ℝ) * T ^ 2 * P.real {ω | d m ω < T})
          = (1 / 2 : ℝ) * T * P.real {ω | d m ω < T} := by field_simp [hT_pos.ne']
        _ ≤ (1 / 2 : ℝ) * T * Real.exp (-c₁ * T) :=
            mul_le_mul_of_nonneg_left (hup_tail T m hT_ge1 hm_ge) (by positivity)
    have hm_bound : T⁻¹ * ((m : ℝ) * (Δ / r)) ≤ (1 + ε / 2) * Δ + T⁻¹ * (Δ / r) := by
      calc T⁻¹ * ((m : ℝ) * (Δ / r))
          ≤ T⁻¹ * (((1 + ε / 2) * r * T + 1) * (Δ / r)) := by gcongr
        _ = (1 + ε / 2) * Δ + T⁻¹ * (Δ / r) := by field_simp [hT_pos.ne', hr.ne']
    have htot : T⁻¹ * ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P ≤
        T⁻¹ * ((m : ℝ) * (Δ / r)) + T⁻¹ * ((1 / 2 : ℝ) * C) +
          T⁻¹ * ((1 / 2 : ℝ) * T ^ 2 * P.real {ω | d m ω < T}) := by
      calc T⁻¹ * ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P
          ≤ T⁻¹ * ((m : ℝ) * (Δ / r) + (1 / 2 : ℝ) * C +
              (1 / 2 : ℝ) * T ^ 2 * P.real {ω | d m ω < T}) :=
            mul_le_mul_of_nonneg_left hint_up (inv_nonneg.mpr hT_pos.le)
        _ = _ := by ring
    have hsplit : T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T) + 2 * (Δ / r) + (1 / 2 : ℝ) * C) =
        T⁻¹ * ((1 / 2 : ℝ) * C) + T⁻¹ * (Δ / r) +
          T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T) + Δ / r) := by ring
    have hnn : 0 ≤ T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T) + Δ / r) := by positivity
    dsimp only [δ] at herr_lt; linarith
  have hmeas_n : MeasurableSet {ω | T < d n ω} := measurableSet_lt measurable_const (hd_meas n)
  have hlow_integ : Integrable (fun ω ↦ if T < d n ω then (d n ω) ^ 2 else 0) P := by
    rw [show (fun ω ↦ if T < d n ω then (d n ω) ^ 2 else 0) =
        {ω | T < d n ω}.indicator (fun ω ↦ (d n ω) ^ 2) from
      funext fun ω ↦ by simp only [Set.indicator, mem_ofPred_eq]]
    exact (hd_sq_integ n).indicator hmeas_n
  have hae_low : ∀ᵐ ω ∂P, cumulativeAoI (t · ω) (d · ω) (d n ω) ≤
      (fun ω ↦ cumulativeAoI (t · ω) (d · ω) T +
        (1 / 2 : ℝ) * (if T < d n ω then (d n ω) ^ 2 else 0)) ω := by
    filter_upwards [hd0, ht_mono, hd_mono, htd, hd_top] with ω h0 htm hdm htdω hω
    by_cases hdn : T < d n ω
    · simp only [hdn, ↓reduceIte]
      have h1 := cumulativeAoI_le_half_sq (t := (t · ω)) (d := (d · ω)) (ht0 ω) htm
        (h0.trans (hdm (Nat.zero_le n)))
      have h2 := cumulativeAoI_nonneg (ht0 ω) hdm htdω hT_pos.le
      linarith
    · push Not at hdn
      simp only [not_lt.mpr hdn, ↓reduceIte, mul_zero, add_zero]
      exact monotoneOn_cumulativeAoI (ht0 ω) htm hdm htdω hω
        (h0.trans (hdm (Nat.zero_le n))) hT_pos.le hdn
  have hint_low : (n : ℝ) * (Δ / r) ≤
      ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P +
        (1 / 2 : ℝ) * ∫ ω, (if T < d n ω then (d n ω) ^ 2 else 0) ∂P := by
    have hle := integral_mono_ae (hdeliv_integ n)
      ((integrable_cumulativeAoI ht_meas hd_meas ht0 ht_mono hd_mono htd hT_pos.le).add
        (hlow_integ.const_mul (1 / 2 : ℝ)))
      hae_low
    have hadd := MeasureTheory.integral_add
      (integrable_cumulativeAoI ht_meas hd_meas ht0 ht_mono hd_mono htd hT_pos.le)
      (hlow_integ.const_mul (1 / 2 : ℝ))
    rw [integral_const_mul] at hadd
    have hle' := le_trans hle hadd.le; rw [hdeliv_eq n] at hle'
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ ω, (d n ω - t n ω) ^ 2 ∂P :=
      mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ sq_nonneg _)
    linarith
  have hlower_final : Δ - ε * Δ ≤ T⁻¹ * ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P := by
    have hmul : T⁻¹ * ((1 / 2 : ℝ) * ∫ ω, (if T < d n ω then (d n ω) ^ 2 else 0) ∂P) ≤
        T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T)) := by
      have h1 := hlow_tail T n hT_ge2 hn_le
      have h2 : T⁻¹ * ((1 / 2 : ℝ) * (C₂ * Real.exp (-c₂ * T))) =
          T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T)) := by ring
      rw [← h2]; gcongr
    have hn_bound : (1 - ε / 2) * Δ - T⁻¹ * (Δ / r) ≤ T⁻¹ * ((n : ℝ) * (Δ / r)) := by
      calc (1 - ε / 2) * Δ - T⁻¹ * (Δ / r)
          = T⁻¹ * (((1 - ε / 2) * r * T - 1) * (Δ / r)) := by field_simp [hT_pos.ne', hr.ne']
        _ ≤ T⁻¹ * ((n : ℝ) * (Δ / r)) := by gcongr
    have htot : T⁻¹ * ((n : ℝ) * (Δ / r)) ≤
        T⁻¹ * ∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P +
          T⁻¹ * ((1 / 2 : ℝ) * ∫ ω, (if T < d n ω then (d n ω) ^ 2 else 0) ∂P) := by
      calc T⁻¹ * ((n : ℝ) * (Δ / r))
          ≤ T⁻¹ * (∫ ω, cumulativeAoI (t · ω) (d · ω) T ∂P +
              (1 / 2 : ℝ) * ∫ ω, (if T < d n ω then (d n ω) ^ 2 else 0) ∂P) :=
            mul_le_mul_of_nonneg_left hint_low (inv_nonneg.mpr hT_pos.le)
        _ = _ := by ring
    have hsplit : T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T) + 2 * (Δ / r) + (1 / 2 : ℝ) * C) =
        T⁻¹ * ((1 / 2 : ℝ) * C₂ * Real.exp (-c₂ * T)) + T⁻¹ * (Δ / r) +
          T⁻¹ * (Δ / r + (1 / 2 : ℝ) * C) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * T * Real.exp (-c₁ * T) + T⁻¹ * (Δ / r + (1 / 2 : ℝ) * C) := by
      positivity
    dsimp only [δ] at herr_lt; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end CumulativeAoI

end ProbabilityTheory

end
