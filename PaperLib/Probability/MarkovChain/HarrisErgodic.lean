/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.RegenerativeKac
public import PaperLib.Probability.MonteCarlo.HarrisMetropolis
public import Mathlib.NumberTheory.FrobeniusNumber

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.Probability.Renewal.Countdown.Convergence
import TauCeti.Probability.Renewal.Countdown.Mass

/-!
# General-State-Space Harris Ergodicity and Nummelin–Orey Total-Variation Convergence

General-state-space Harris-chain recurrence, cyclic periodicity, Birkhoff pathwise ergodic
averages from arbitrary initial distributions, and regenerative Nummelin–Orey total-variation
convergence (Orey 1971; Nummelin 1978, 1984; Tierney 1994; Robert–Casella 2004; Meyn–Tweedie 2009).

## Main declarations

* `Kernel.visitCount`, `Kernel.IsHarrisRecurrent`, `Kernel.IsPeriodic`,
  `Kernel.IsAperiodicGeneral`, `Kernel.isIrreducible_iff_lintegral_visitCount_pos`,
  `Kernel.isAperiodicGeneral_of_smallSet_pos`.
* `Kernel.Invariant.ergodic_shift_markovChainLaw_of_isIrreducible`,
  `Kernel.IsHarrisRecurrent.markovChainLaw_dirac_eq_one_of_shift_invariant`,
  `Kernel.IsHarrisRecurrent.ae_tendsto_cesaro`, `Kernel.IsHarrisRecurrent.ae_tendsto_cesaro_succ`,
  `Kernel.IsHarrisRecurrent.ae_tendsto_cesaro_dirac`,
  `Kernel.IsHarrisRecurrent.ae_tendsto_cesaro_succ_dirac`,
  `Kernel.IsHarrisRecurrent.eq_of_invariant`.
* `etvDist_comp_le_lintegral_etvDist`, `tvDist_comp_le_integral_tvDist`,
  `tendsto_tvDist_pow_comp_of_ae_tendsto`, `tendsto_tvDist_pow_comp_of_forall_tendsto`,
  `nummelinGapLaw`, `setGcd_nummelinGapLaw_eq_one_of_pos`,
  `Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_comp_of_setGcd_eq_one`,
  `Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_of_setGcd_eq_one`,
  `Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_comp_of_smallSet_pos`,
  `Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_of_smallSet_pos`.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology
namespace ProbabilityTheory

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurableSet_frequently_eval {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) : MeasurableSet {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} := by
  rw [show {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} = ⋂ m, ⋃ n ≥ m, (fun ω : ℕ → α ↦ ω n) ⁻¹' A by
    ext ω; simp [Filter.frequently_atTop]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)

private lemma preimage_shift_frequently_eval {α : Type*} (A : Set α) :
    shift α ⁻¹' {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} = {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} := by
  ext ω; simp only [mem_preimage, mem_ofPred_eq, Filter.frequently_atTop, shift_apply]
  exact ⟨fun h m ↦ let ⟨n, _, hm⟩ := h m; ⟨n + 1, by omega, hm⟩,
    fun h m ↦ let ⟨n, _, hm⟩ := h (m + 1)
      ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩⟩

/-! ### 1. Passage Counts, Global Harris Recurrence, and Cyclic Periodicity -/

namespace Kernel
section VisitCountPure
variable {E : Type*}

/-- **Number of positive-time passages** $\eta_A(\omega) = \sum_{n=1}^\infty \mathbf{1}_A(\omega_n)$
to `A`. -/
def visitCount (A : Set E) (ω : ℕ → E) : ℝ≥0∞ := ∑' n : ℕ, A.indicator 1 (ω (n + 1))

theorem visitCount_def (A : Set E) (ω : ℕ → E) :
    visitCount A ω = ∑' n : ℕ, A.indicator 1 (ω (n + 1)) := rfl

@[simp, grind =] theorem visitCount_apply (A : Set E) (ω : ℕ → E) :
    visitCount A ω = ∑' n : ℕ, A.indicator 1 (ω (n + 1)) := rfl

/-- Infinite passage count `visitCount A ω = ⊤` is equivalent to visiting `A` infinitely often. -/
theorem visitCount_eq_top_iff {A : Set E} {ω : ℕ → E} :
    visitCount A ω = ⊤ ↔ ∃ᶠ n in atTop, ω n ∈ A := by
  refine ⟨fun htop ↦ ?_, fun hfreq ↦ ?_⟩
  · by_contra hnf; rw [Filter.not_frequently, eventually_atTop] at hnf; obtain ⟨M, hM⟩ := hnf
    have heq : visitCount A ω = ∑ n ∈ Finset.range M, A.indicator 1 (ω (n + 1)) :=
      tsum_eq_sum fun n hn ↦ indicator_of_notMem
        (hM (n + 1) (by have := Finset.mem_range.not.mp hn; omega)) _
    exact (heq ▸ ENNReal.sum_lt_top.mpr fun n _ ↦ by
      by_cases h : ω (n + 1) ∈ A <;> simp [h]).ne htop
  · rw [Filter.frequently_atTop] at hfreq
    have hge (K : ℕ) : ∃ M : ℕ, (K : ℝ≥0∞) ≤ ∑ n ∈ Finset.range M, A.indicator 1 (ω (n + 1)) := by
      induction K with
      | zero => exact ⟨0, by simp⟩
      | succ K ih =>
        obtain ⟨M, hM⟩ := ih; obtain ⟨m, hm, hmA⟩ := hfreq (M + 1)
        have hm1 : m - 1 + 1 = m := by omega
        refine ⟨m, ?_⟩; conv_rhs => rw [← hm1, Finset.sum_range_succ]
        rw [hm1, indicator_of_mem hmA, Pi.one_apply, Nat.cast_add, Nat.cast_one]
        exact add_le_add (hM.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))))
          le_rfl
    by_contra hne; obtain ⟨K, hK⟩ := exists_nat_gt (visitCount A ω).toReal; obtain ⟨M, hM⟩ := hge K
    have hmono := ENNReal.toReal_mono hne <|
      hM.trans (sum_le_tsum (Finset.range M) |>.trans_eq (visitCount_def A ω).symm)
    rw [ENNReal.toReal_natCast] at hmono; exact not_le_of_gt hK hmono

private lemma succ_mod_ne_self {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ≠ i := by
  intro heq; have hval : (i.val + 1) % d = i.val := congrArg Fin.val heq
  by_cases hlt : i.val + 1 < d
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show i.val + 1 = d by have := i.isLt; omega, Nat.mod_self] at hval; omega
end VisitCountPure

section Foundations
variable {E : Type*} [MeasurableSpace E]

/-- Measurability of `ProbabilityTheory.Kernel.visitCount` for a measurable target set `A`. -/
@[fun_prop] theorem measurable_visitCount {A : Set E} (hA : MeasurableSet A) :
    Measurable (visitCount A) :=
  Measurable.tsum fun n ↦ (measurable_const.indicator hA).comp (measurable_pi_apply (n + 1))

/-- Expected number of positive-time visits to `A` under `markovChainLaw μ κ`. -/
theorem lintegral_visitCount (κ : Kernel E E) [IsMarkovKernel κ] (μ : Measure E)
    {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, visitCount A ω ∂markovChainLaw μ κ = ∑' n : ℕ, ((κ ^ (n + 1)) ∘ₘ μ) A := by
  have hm (n : ℕ) : Measurable fun ω : ℕ → E ↦ A.indicator (1 : E → ℝ≥0∞) (ω (n + 1)) :=
    (measurable_const.indicator hA).comp (measurable_pi_apply (n + 1))
  simp_rw [visitCount_def]; rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [show (fun ω : ℕ → E ↦ A.indicator (1 : E → ℝ≥0∞) (ω (n + 1))) =
        ((fun ω : ℕ → E ↦ ω (n + 1)) ⁻¹' A).indicator 1 by
      ext ω; by_cases hω : ω (n + 1) ∈ A <;> simp [hω],
    lintegral_indicator_one (hA.preimage (measurable_pi_apply (n + 1))),
    ← Measure.map_apply (measurable_pi_apply (n + 1)) hA, Measure.markovChainLaw_map_eval]

/-- Pointwise expected number of positive-time visits to `A` started from `x`. -/
theorem lintegral_visitCount_dirac (κ : Kernel E E) [IsMarkovKernel κ] (x : E)
    {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, visitCount A ω ∂markovChainLaw (Measure.dirac x) κ = ∑' n : ℕ, (κ ^ (n + 1)) x A := by
  rw [lintegral_visitCount κ (Measure.dirac x) hA]
  exact tsum_congr fun n ↦ congrArg (· A) (Measure.dirac_bind (κ ^ (n + 1)).measurable x)

/-- **Expected-passage characterization of `φ`-irreducibility** (Robert–Casella 2004). -/
theorem isIrreducible_iff_lintegral_visitCount_pos {κ : Kernel E E} [IsMarkovKernel κ]
    {φ : Measure E} :
    IsIrreducible φ κ ↔ ∀ ⦃A : Set E⦄, MeasurableSet A → 0 < φ A → ∀ x : E,
      0 < ∫⁻ ω, visitCount A ω ∂markovChainLaw (Measure.dirac x) κ := by
  rw [isIrreducible_iff]; refine ⟨fun hirr A hA hφA x ↦ ?_, fun hpos A hA hφA x ↦ ?_⟩
  · rw [lintegral_visitCount_dirac κ x hA]; set g : E → ℝ≥0∞ := fun y ↦ ∑' m : ℕ, (κ ^ m) y A
    have hg_meas : Measurable g := Measurable.tsum fun m ↦ (κ ^ m).measurable_coe hA
    have hg_pos (y : E) : 0 < g y := by
      obtain ⟨m, hm⟩ := hirr hA hφA y; dsimp only [g]; rw [ENNReal.tsum_eq_iSup_nat]
      exact hm.trans_le ((Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
        (le_iSup (fun N ↦ ∑ k ∈ Finset.range N, (κ ^ k) y A) (m + 1)))
    have hint_eq : ∫⁻ y, g y ∂(κ x) = ∑' m : ℕ, (κ ^ (m + 1)) x A := by
      rw [MeasureTheory.lintegral_tsum fun m ↦ ((κ ^ m).measurable_coe hA).aemeasurable]
      exact tsum_congr fun m ↦ by rw [Kernel.pow_add κ m 1, pow_one, Kernel.comp_apply' _ _ _ hA]
    rw [← hint_eq, lintegral_pos_iff_support hg_meas,
      eq_univ_iff_forall.mpr fun y ↦ Function.mem_support.mpr (hg_pos y).ne', measure_univ]
    exact zero_lt_one
  · have hv := hpos hA hφA x; rw [lintegral_visitCount_dirac κ x hA] at hv
    by_contra! hzero; exact hv.ne' (by simp [fun n ↦ le_antisymm (hzero (n + 1)) bot_le])

/-- **Global Harris recurrence** of a Markov kernel `κ` with respect to `π`. -/
def IsHarrisRecurrent (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) : Prop :=
  κ.IsHarrisRecurrentOn π Set.univ

theorem isHarrisRecurrent_def (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) :
    κ.IsHarrisRecurrent π = κ.IsHarrisRecurrentOn π Set.univ := rfl

@[simp, grind =] theorem isHarrisRecurrent_iff {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} :
    κ.IsHarrisRecurrent π ↔ ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A → 0 < π A →
      markovChainLaw (Measure.dirac x) κ {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = 1 := by
  simp [IsHarrisRecurrent]

/-- Passage-count characterization of `ProbabilityTheory.Kernel.IsHarrisRecurrent`. -/
theorem isHarrisRecurrent_iff_visitCount_eq_top {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} :
    κ.IsHarrisRecurrent π ↔ ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A → 0 < π A →
      markovChainLaw (Measure.dirac x) κ {ω : ℕ → E | visitCount A ω = ⊤} = 1 := by
  simp_rw [isHarrisRecurrent_iff, visitCount_eq_top_iff]

/-- Every `π`-Harris-recurrent Markov kernel is `π`-irreducible. -/
theorem IsHarrisRecurrent.isIrreducible {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    (h : κ.IsHarrisRecurrent π) : IsIrreducible π κ := by
  rw [isIrreducible_iff_lintegral_visitCount_pos]; intro A hA hπA x
  have h1 := (isHarrisRecurrent_iff_visitCount_eq_top.mp h) x hA hπA
  exact zero_lt_one.trans_le (((by rw [setLIntegral_one, h1] : (1 : ℝ≥0∞) =
    ∫⁻ _ in {ω | visitCount A ω = ⊤}, 1 ∂markovChainLaw (Measure.dirac x) κ).trans_le
    (setLIntegral_mono' ((measurableSet_singleton ⊤).preimage (measurable_visitCount hA))
      fun ω hω ↦ by rw [mem_ofPred_eq.mp hω]; exact le_top)).trans (setLIntegral_le_lintegral _ _))

/-- Global Harris recurrence from everywhere pointwise total-variation convergence. -/
theorem isHarrisRecurrent_of_tendsto_tvDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    (htv : ∀ x : E, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) :
    κ.IsHarrisRecurrent π :=
  isHarrisRecurrentOn_of_tendsto_tvDist hinv (ae_of_all _ fun _ ↦ mem_univ _) fun x _ ↦ htv x

/-- **Cyclic periodicity** of a general-state-space transition kernel (Tierney 1994). -/
def IsPeriodic (κ : Kernel E E) : Prop :=
  ∃ d : ℕ, ∃ hd : 2 ≤ d, ∃ S : Fin d → Set E,
    (∀ i, MeasurableSet (S i)) ∧ (∀ i, (S i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      ∀ (i : Fin d), ∀ x ∈ S i, κ x (S ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = 1

theorem isPeriodic_def (κ : Kernel E E) :
    κ.IsPeriodic = (∃ d : ℕ, ∃ hd : 2 ≤ d, ∃ S : Fin d → Set E,
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, (S i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ (i : Fin d), ∀ x ∈ S i, κ x (S ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = 1) := rfl

@[simp, grind =] theorem isPeriodic_iff {κ : Kernel E E} :
    κ.IsPeriodic ↔ ∃ d : ℕ, ∃ hd : 2 ≤ d, ∃ S : Fin d → Set E,
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, (S i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ (i : Fin d), ∀ x ∈ S i, κ x (S ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = 1 := Iff.rfl

/-- **General-state-space aperiodicity**: absence of a nontrivial deterministic cyclic partition. -/
def IsAperiodicGeneral (κ : Kernel E E) : Prop := ¬ κ.IsPeriodic

theorem isAperiodicGeneral_def (κ : Kernel E E) : κ.IsAperiodicGeneral = ¬ κ.IsPeriodic := rfl

@[simp, grind =]
theorem isAperiodicGeneral_iff {κ : Kernel E E} : κ.IsAperiodicGeneral ↔ ¬ κ.IsPeriodic := Iff.rfl

private lemma measure_eq_inter_of_compl_null (μ : Measure E) {C S : Set E}
    (hC : MeasurableSet C) (hS : MeasurableSet S) (hnull : μ Sᶜ = 0) : μ C = μ (C ∩ S) := by
  conv_lhs => rw [← inter_union_sdiff C S]
  rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hC.diff hS),
    measure_mono_null (fun _ (h : _ ∈ C \ S) ↦ h.2) hnull, add_zero]

private lemma pow_apply_cycle_eq_one {κ : Kernel E E} [IsMarkovKernel κ] {d : ℕ} (hd : 2 ≤ d)
    {S : Fin d → Set E} (hS_meas : ∀ i, MeasurableSet (S i))
    (hstep : ∀ (i : Fin d), ∀ x ∈ S i, κ x (S ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = 1) :
    ∀ (n : ℕ) (i : Fin d), ∀ x ∈ S i,
      (κ ^ n) x (S ⟨(i.val + n) % d, Nat.mod_lt _ (by omega)⟩) = 1
  | 0, i, x, hx => by
    rw [(by ext; simp [Nat.mod_eq_of_lt i.isLt] :
        (⟨(i.val + 0) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i),
      pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x (hS_meas i),
      indicator_of_mem hx, Pi.one_apply]
  | n + 1, i, x, hx => by
    let i₁ : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let i₂ : Fin d := ⟨(i.val + (n + 1)) % d, Nat.mod_lt _ (by omega)⟩
    have hi₂ : (⟨(i₁.val + n) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i₂ := by
      ext; dsimp only [i₁, i₂]; rw [Nat.mod_add_mod]; congr 1; omega
    change (κ ^ (n + 1)) x (S i₂) = 1
    rw [Kernel.pow_add κ n 1, pow_one, Kernel.comp_apply' _ _ _ (hS_meas i₂)]
    have hae : ∀ᵐ y ∂(κ x), (κ ^ n) y (S i₂) = 1 := by
      filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff (hS_meas i₁)).mpr (hstep i x hx))]
        with y hy
      exact hi₂ ▸ pow_apply_cycle_eq_one hd hS_meas hstep n i₁ y hy
    rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- Positive diagonal self-transition mass `0 < κ x {x}` everywhere implies `IsAperiodicGeneral`. -/
theorem isAperiodicGeneral_of_forall_singleton_pos
    {κ : Kernel E E} [IsMarkovKernel κ] (hdiag : ∀ x : E, 0 < κ x {x}) :
    κ.IsAperiodicGeneral := by
  rintro ⟨d, hd, S, hS_meas, hS_ne, hdisj, hstep⟩; let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨x, hx⟩ := hS_ne i₀; let i₁ : Fin d := ⟨(i₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  exact (hdiag x).ne' (measure_mono_null
    (singleton_subset_iff.mpr (Set.disjoint_left.mp (hdisj (succ_mod_ne_self hd i₀).symm) hx))
    ((prob_compl_eq_zero_iff (hS_meas i₁)).mpr (hstep i₀ x hx)))

/-- **Small-set aperiodicity criterion**: an accessible 1-step minorized small set with `0 < δ`,
`0 < ν C` implies `IsAperiodicGeneral`. -/
theorem isAperiodicGeneral_of_smallSet_pos {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} {δ : ℝ} {ν : Measure E} (hC : MeasurableSet C) (hδ : 0 < δ)
    (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hνC : 0 < ν C)
    (hacc : ∀ x : E, ∃ n : ℕ, 0 < (κ ^ n) x C) : κ.IsAperiodicGeneral := by
  have := hmin.isProbabilityMeasure; rintro ⟨d, hd, S, hS_meas, hS_ne, hdisj, hstep⟩
  let i₀ : Fin d := ⟨0, by omega⟩; obtain ⟨x₀, hx₀⟩ := hS_ne i₀; obtain ⟨n, hn⟩ := hacc x₀
  let i_n : Fin d := ⟨(i₀.val + n) % d, Nat.mod_lt _ (by omega)⟩
  have hCS_pos : 0 < (κ ^ n) x₀ (C ∩ S i_n) := by
    rwa [← measure_eq_inter_of_compl_null _ hC (hS_meas i_n) ((prob_compl_eq_zero_iff
      (hS_meas i_n)).mpr (pow_apply_cycle_eq_one hd hS_meas hstep n i₀ x₀ hx₀))]
  obtain ⟨y, hyC, hyS⟩ := nonempty_of_measure_ne_zero hCS_pos.ne'
  let j : Fin d := ⟨(i_n.val + 1) % d, Nat.mod_lt _ (by omega)⟩; have hν_compl : ν (S j)ᶜ = 0 := by
    have hle := hmin.le_apply hyC (hS_meas j).compl
    rw [(prob_compl_eq_zero_iff (hS_meas j)).mpr (hstep i_n y hyS),
      nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr hδ).ne'
  have hCSj_pos : 0 < ν (C ∩ S j) := by
    rwa [← measure_eq_inter_of_compl_null _ hC (hS_meas j) hν_compl]
  obtain ⟨z, hzC, hzS⟩ := nonempty_of_measure_ne_zero hCSj_pos.ne'
  let j₁ : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne'
    (((prob_compl_eq_zero_iff (hS_meas j)).mp hν_compl).symm ▸ one_ne_zero)).trans_le
    (hmin.le_apply hzC (hS_meas j))).ne'
    (measure_mono_null (fun _ hx ↦ Set.disjoint_left.mp (hdisj (succ_mod_ne_self hd j).symm) hx)
      ((prob_compl_eq_zero_iff (hS_meas j₁)).mpr (hstep j z hzS)))

/-- `φ`-irreducible specialization of `isAperiodicGeneral_of_smallSet_pos`. -/
theorem isAperiodicGeneral_of_smallSet_pos_of_isIrreducible {κ : Kernel E E} [IsMarkovKernel κ]
    {φ : Measure E} [IsIrreducible φ κ] {C : Set E} {δ : ℝ} {ν : Measure E}
    (hC : MeasurableSet C) (hδ : 0 < δ) (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    (hφC : 0 < φ C) (hνC : 0 < ν C) : κ.IsAperiodicGeneral :=
  isAperiodicGeneral_of_smallSet_pos hC hδ hmin hνC fun x ↦ IsIrreducible.irreducible hC hφC x

end Foundations

/-! ### 2. General-State-Space Harris Ergodic Theorem -/

section CesaroPure
variable {E : Type*}

private lemma cesaro_tendsto_shift_iff (g : E → ℝ) (c : ℝ) (ω : ℕ → E) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω (n + 1))) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c) := by
  have hinv0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]; have hinv1 := hinv0.comp (tendsto_add_atTop_nat 1)
    have hrat2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) :=
      (by simpa using tendsto_const_nhds.sub hinv1 :
        Tendsto (fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1)).congr fun N ↦ by
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hN1]; ring
    have hlim := (hinv1.mul_const (g (ω 0))).add (hrat2.mul h1)
    simp only [zero_mul, one_mul, zero_add] at hlim
    refine hlim.congr fun N ↦ ?_; rw [Finset.sum_range_succ' (fun n ↦ g (ω n)) N]
    rcases eq_or_ne N 0 with rfl | hN
    · simp [add_comm]
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_def]; push_cast; field_simp [hN0, hN1]; ring
  · have hrat1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv0
    have hlim := (hrat1.mul ((tendsto_add_atTop_iff_nat 1).mpr h0)).sub (hinv0.mul_const (g (ω 0)))
    simp only [one_mul, zero_mul, sub_zero] at hlim
    refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1' : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ' (fun n ↦ g (ω n)) N, Nat.cast_add, Nat.cast_one]
    field_simp [hN0, hN1']; ring

private lemma tendsto_cesaro_of_eventually_eq {f g : E → ℝ} {c : ℝ} {ω : ℕ → E}
    (hev : ∀ᶠ n in atTop, f (ω n) = g (ω n))
    (hg : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n)) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev; let C : ℝ := ∑ n ∈ Finset.range M, (f (ω n) - g (ω n))
  have hsum := hg.add (show Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * C) atTop (𝓝 0) by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C)
  rw [add_zero] at hsum; refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop M] with N hN
  rw [← mul_add, ← (show ∑ n ∈ Finset.range N, (f (ω n) - g (ω n)) = C by
      rw [← Finset.sum_range_add_sum_Ico _ hN,
        Finset.sum_eq_zero fun n hn ↦ sub_eq_zero.mpr (hM n (Finset.mem_Ico.mp hn).1), add_zero]),
    Finset.sum_sub_distrib, add_sub_cancel]
end CesaroPure

section HarrisErgodicTheorem
variable {E : Type*} [MeasurableSpace E]

private lemma ae_pow_compl_eq_zero_of_isAEAbsorbing {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) {B : Set E}
    (hB : κ.IsAEAbsorbing π B) : ∀ n : ℕ, ∀ᵐ x ∂π, x ∈ B → (κ ^ n) x Bᶜ = 0
  | 0 => ae_of_all _ fun x hx ↦ by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x hB.measurableSet.compl,
      indicator_of_notMem (not_notMem.mpr hx)]
  | n + 1 => by
    let N : Set E := {y : E | y ∈ B ∧ (κ ^ n) y Bᶜ ≠ 0}
    have hN_meas : MeasurableSet N := hB.measurableSet.inter (((measurableSet_singleton 0).compl
      ).preimage ((κ ^ n).measurable_coe hB.measurableSet.compl))
    have hκN : ∀ᵐ x ∂π, κ x N = 0 := (lintegral_eq_zero_iff (κ.measurable_coe hN_meas)).mp <| by
      rw [← Measure.bind_apply hN_meas κ.aemeasurable, hinv.def]
      exact measure_mono_null (fun y ⟨hyB, hne⟩ ↦ fun hy ↦ hne (hy hyB))
        (ae_iff.mp (ae_pow_compl_eq_zero_of_isAEAbsorbing hinv hB n))
    filter_upwards [hκN, (isAEAbsorbing_iff_ae_mem_and_notMem.mp hB).2.1] with x hxN hx hxB
    rw [Kernel.pow_add κ n 1, pow_one, Kernel.comp_apply' _ _ _ hB.measurableSet.compl]
    refine (lintegral_eq_zero_iff ((κ ^ n).measurable_coe hB.measurableSet.compl)).mpr ?_
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hB.measurableSet).mpr (hx hxB)),
      ae_iff.mpr (by simpa using hxN : κ x {y | ¬ y ∉ N} = 0)] with y hyB hyN
    exact Classical.byContradiction fun hne ↦ hyN ⟨hyB, hne⟩

/-- **General-state-space shift ergodicity under `π`-irreducibility**. -/
theorem Invariant.ergodic_shift_markovChainLaw_of_isIrreducible {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) [IsIrreducible π κ] :
    Ergodic (shift E) (markovChainLaw π κ) := by
  rw [hinv.ergodic_shift_markovChainLaw_iff_isAEAbsorbing]; intro B hB; by_cases h0 : π B = 0
  · exact Or.inl h0
  · right; by_contra hne1; have hBc_pos : 0 < π Bᶜ :=
      pos_iff_ne_zero.mpr fun hBc0 ↦ hne1 ((prob_compl_eq_zero_iff hB.measurableSet).mp hBc0)
    have hall : ∀ᵐ x ∂π, x ∈ B → ∀ n : ℕ, (κ ^ n) x Bᶜ = 0 :=
      (ae_all_iff.mpr (ae_pow_compl_eq_zero_of_isAEAbsorbing hinv hB)).mono
        fun _ hx hxB n ↦ hx n hxB
    let A₀ : Set E := {x : E | ∀ n : ℕ, (κ ^ n) x Bᶜ = 0}; have hBm : MeasurableSet A₀ := by
      rw [show A₀ = ⋂ n : ℕ, {x : E | (κ ^ n) x Bᶜ = 0} by ext; simp [A₀]]
      exact MeasurableSet.iInter fun n ↦ (measurableSet_singleton 0).preimage
        ((κ ^ n).measurable_coe hB.measurableSet.compl)
    have hdiff_null : π (B \ A₀) = 0 := measure_mono_null
      (fun (x : E) hx ↦ by simp only [mem_ofPred_eq, not_imp]; exact ⟨hx.1, hx.2⟩) (ae_iff.mp hall)
    have hsub : ¬ π (B ∩ A₀) = 0 := fun hnull ↦ h0 <| by
      rw [← inter_union_sdiff B A₀, measure_union (disjoint_sdiff_self_right.mono_left
        inter_subset_right) (hB.measurableSet.diff hBm), hnull, hdiff_null, add_zero]
    obtain ⟨x₀, _, hx₀_zero⟩ := nonempty_of_measure_ne_zero hsub
    obtain ⟨n, hn⟩ := IsIrreducible.irreducible (κ := κ) hB.measurableSet.compl hBc_pos x₀
    exact hn.ne' (hx₀_zero n)

/-- Under stationary `π`-irreducibility, every measurable `A` with `0 < π A` is visited i.o. a.s. -/
theorem Invariant.markovChainLaw_frequently_eq_one_of_isIrreducible {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    [IsIrreducible π κ] {A : Set E} (hA : MeasurableSet A) (hπA : 0 < π A) :
    markovChainLaw π κ {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A} = 1 := by
  let E_io : Set (ℕ → E) := {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ A}
  let tailU : ℕ → Set (ℕ → E) := fun m ↦ ⋃ n ≥ m, (fun ω : ℕ → E ↦ ω n) ⁻¹' A
  have htend := tendsto_measure_iInter_atTop (μ := markovChainLaw π κ) (s := tailU)
    (fun _ ↦ (MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)).nullMeasurableSet)
    (fun m₁ m₂ hm _ hω ↦ by
      simp only [tailU, mem_iUnion, mem_preimage] at hω ⊢
      obtain ⟨n, hn, hmem⟩ := hω; exact ⟨n, hm.trans hn, hmem⟩) ⟨0, measure_ne_top _ _⟩
  rw [← (show E_io = ⋂ m : ℕ, tailU m by ext ω; simp [E_io, tailU, Filter.frequently_atTop])]
    at htend
  have hpos : 0 < markovChainLaw π κ E_io := hπA.trans_le <| ge_of_tendsto' htend fun m ↦ by
    rw [show π A = markovChainLaw π κ ((fun ω : ℕ → E ↦ ω m) ⁻¹' A) by
      rw [← Measure.map_apply (measurable_pi_apply m) hA, Measure.markovChainLaw_map_eval,
        hinv.pow_comp m]]
    exact measure_mono (subset_iUnion_of_subset m (subset_iUnion_of_subset le_rfl Subset.rfl))
  rcases hinv.ergodic_shift_markovChainLaw_of_isIrreducible.ae_empty_or_univ
      (measurableSet_frequently_eval hA).nullMeasurableSet
      (by rw [preimage_shift_frequently_eval A]) with hemp | huniv
  · exact absurd ((measure_congr hemp).trans measure_empty) hpos.ne'
  · exact (measure_congr huniv).trans measure_univ

/-- Every `π`-Harris-recurrent stationary Markov chain is shift-ergodic on path space. -/
theorem IsHarrisRecurrent.ergodic_shift_markovChainLaw {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) : Ergodic (shift E) (markovChainLaw π κ) := by
  have := hharris.isIrreducible; exact hinv.ergodic_shift_markovChainLaw_of_isIrreducible

/-- **Pointwise strong-Markov lift of shift-invariant events** from `markovChainLaw π κ` to
`markovChainLaw (Measure.dirac x₀) κ` for every `x₀ : E`. -/
theorem IsHarrisRecurrent.markovChainLaw_dirac_eq_one_of_shift_invariant
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) {S : Set (ℕ → E)} (hS : MeasurableSet S)
    (hshift : shift E ⁻¹' S = S) (hπS : markovChainLaw π κ S = 1) (x₀ : E) :
    markovChainLaw (Measure.dirac x₀) κ S = 1 := by
  let G : Set E := {x : E | κ.markovChainKernel x S = 1}; have hG_meas : MeasurableSet G :=
    (measurableSet_singleton 1).preimage (κ.markovChainKernel.measurable_coe hS)
  have hπG_one : π G = 1 := by
    have hae := (lintegral_eq_zero_iff (κ.markovChainKernel.measurable_coe hS.compl)).mp <| by
      rw [← Measure.bind_apply hS.compl κ.markovChainKernel.aemeasurable,
        ← Measure.markovChainLaw_eq_comp]
      exact (prob_compl_eq_zero_iff hS).mpr hπS
    exact (prob_compl_eq_zero_iff hG_meas).mp
      (ae_iff.mp <| hae.mono fun _ hx ↦ (prob_compl_eq_zero_iff hS).mp hx)
  let τ : (ℕ → E) → WithTop ℕ := fun ω ↦ Function.hittingAfter (fun n ↦ ω n) G 0
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter hG_meas
  have hhit_one : markovChainLaw (Measure.dirac x₀) κ {ω : ℕ → E | τ ω ≠ ⊤} = 1 := by
    refine le_antisymm prob_le_one (((isHarrisRecurrent_iff.mp hharris) x₀ hG_meas
      (hπG_one ▸ zero_lt_one)).symm.trans_le (measure_mono fun ω hω ↦ ?_))
    obtain ⟨n, _, hnG⟩ := (Filter.frequently_atTop.mp hω) 0
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (Function.hittingAfter_le_iff.mpr ⟨n, ⟨Nat.zero_le n, le_rfl⟩, hnG⟩)
  have h_eq : ({ω : ℕ → E | τ ω ≠ ⊤} ∩ S) =
      ({ω : ℕ → E | τ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift E)^[n]) τ ⁻¹' S) := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, stoppedValue]
    refine ⟨fun ⟨hfin, hωS⟩ ↦ ⟨hfin, ?_⟩, fun ⟨hfin, hωS⟩ ↦ ⟨hfin, ?_⟩⟩
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [show (τ ω).untopA = n by rw [← hn]; rfl]
      change ω ∈ (shift E)^[n] ⁻¹' S; rwa [Function.IsFixedPt.preimage_iterate hshift n]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [show (τ ω).untopA = n by rw [← hn]; rfl] at hωS
      exact (Function.IsFixedPt.preimage_iterate hshift n) ▸ hωS
  have hfin_m : MeasurableSet {x : ℕ → E | τ x ≠ ⊤} :=
    (measurableSet_singleton ⊤).compl.preimage hτ.measurable'
  have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac x₀) κ hτ MeasurableSet.univ hS
  rw [setLIntegral_congr_fun (MeasurableSet.univ.inter hfin_m) (fun ω ⟨_, hfin⟩ ↦
      (by rw [stoppedValue, ← Kernel.markovChainKernel_apply]
          exact Function.hittingAfter_mem_of_ne_top hfin :
        markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ ω)) κ S = 1)),
    MeasureTheory.setLIntegral_const, univ_inter, hhit_one, one_mul] at hsm
  exact le_antisymm prob_le_one ((hsm.symm.trans (congrArg _ h_eq.symm)).le.trans
    (measure_mono inter_subset_right))

/-- General initial-distribution lift of shift-invariant events under `IsHarrisRecurrent`. -/
theorem IsHarrisRecurrent.markovChainLaw_eq_one_of_shift_invariant
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) {S : Set (ℕ → E)} (hS : MeasurableSet S)
    (hshift : shift E ⁻¹' S = S) (hπS : markovChainLaw π κ S = 1)
    (μ : Measure E) [IsProbabilityMeasure μ] : markovChainLaw μ κ S = 1 := by
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS κ.markovChainKernel.aemeasurable]
  simp_rw [Kernel.markovChainKernel_apply,
    hharris.markovChainLaw_dirac_eq_one_of_shift_invariant hS hshift hπS]
  rw [MeasureTheory.lintegral_const, measure_univ, mul_one]

private lemma measurableSet_cesaro_tendsto {g : E → ℝ} (hg : Measurable g) (c : ℝ) :
    MeasurableSet {ω : ℕ → E |
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)} := by
  have hm (N : ℕ) : Measurable fun ω : ℕ → E ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n) :=
    measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ hg.comp (measurable_pi_apply n))
  rw [show {ω : ℕ → E |
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ N ≥ M,
        {ω : ℕ → E | |((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) - c| < ((k : ℝ) + 1)⁻¹} by
    ext ω; simp only [mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq, mem_iInter, mem_iUnion]
    refine ⟨fun h k ↦ h ((k + 1 : ℝ)⁻¹) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹; obtain ⟨M, hM⟩ := h k
    exact ⟨M, fun N hN ↦ (hM N hN).trans (by rw [inv_lt_comm₀ (by positivity) hε]; linarith)⟩]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt
      (continuous_abs.measurable.comp ((hm N).sub measurable_const)) measurable_const

/-- **General-State-Space Harris Ergodic Theorem (`0`-indexed, arbitrary initial law)**. -/
theorem IsHarrisRecurrent.ae_tendsto_cesaro {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) {f : E → ℝ} (hf : Integrable f π)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n)) atTop (𝓝 (∫ x, f x ∂π)) := by
  let g : E → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[π] g := hf.aestronglyMeasurable.ae_eq_mk; let c : ℝ := ∫ x, f x ∂π
  let S_g := {ω : ℕ → E |
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)}
  have hSg_meas : MeasurableSet S_g := measurableSet_cesaro_tendsto hg_meas c
  have hSg_shift : shift E ⁻¹' S_g = S_g := Set.ext fun ω ↦ cesaro_tendsto_shift_iff g c ω
  have hSg_pi : markovChainLaw π κ S_g = 1 := by
    let P_π := markovChainLaw π κ
    have hmap0 : P_π.map (fun ω : ℕ → E ↦ ω 0) = π := markovChainLaw_map_eval_zero π κ
    have hG_int : Integrable (fun ω : ℕ → E ↦ g (ω 0)) P_π :=
      (hmap0 ▸ hf.congr hfg_ae).comp_measurable (measurable_pi_apply 0)
    have hG_eq : ∫ ω, g (ω 0) ∂P_π = c :=
      (integral_map (μ := P_π) (measurable_pi_apply 0).aemeasurable
        (hmap0.symm ▸ (hf.congr hfg_ae).aestronglyMeasurable)).symm.trans
        ((by rw [hmap0] : ∫ x, g x ∂(P_π.map _) = _).trans (integral_congr_ae hfg_ae.symm))
    refine (prob_compl_eq_zero_iff hSg_meas).mp (ae_iff.mp <|
      ((hharris.ergodic_shift_markovChainLaw hinv).ae_tendsto_birkhoffAverage_integral hG_int).mono
        fun ω hω ↦ ?_)
    rw [hG_eq] at hω
    exact hω.congr fun _ ↦ by simp [birkhoffAverage, birkhoffSum, shift_iterate_apply]
  let N_null : Set E := toMeasurable π {x : E | f x ≠ g x}
  have hN_meas : MeasurableSet N_null := measurableSet_toMeasurable π _
  have hπN : π N_null = 0 := (measure_toMeasurable _).trans (ae_iff.mp hfg_ae)
  let E_ev : Set (ℕ → E) := {ω : ℕ → E | ∀ᶠ n in atTop, ω n ∉ N_null}
  have hEev_meas : MeasurableSet E_ev := by
    rw [show E_ev = ⋃ M : ℕ, ⋂ n ≥ M, (fun ω : ℕ → E ↦ ω n) ⁻¹' N_nullᶜ by
      ext ω; simp [E_ev, eventually_atTop]]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ hN_meas.compl.preimage (measurable_pi_apply n)
  have hEev_shift : shift E ⁻¹' E_ev = E_ev := by
    ext ω; simp only [E_ev, mem_preimage, mem_ofPred_eq, shift_apply, eventually_atTop]
    exact ⟨fun ⟨M, hM⟩ ↦ ⟨M + 1, fun n hn ↦ by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hM (n - 1) (by omega)⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ hM (n + 1) (by omega)⟩⟩
  have hEev_pi : markovChainLaw π κ E_ev = 1 := by
    have hall_null : markovChainLaw π κ (⋃ n : ℕ, (fun ω : ℕ → E ↦ ω n) ⁻¹' N_null) = 0 :=
      measure_iUnion_null_iff.mpr fun n ↦ by
        rw [← Measure.map_apply (measurable_pi_apply n) hN_meas,
          Measure.markovChainLaw_map_eval, hinv.pow_comp n, hπN]
    refine le_antisymm prob_le_one (((prob_compl_eq_zero_iff
      (MeasurableSet.iUnion fun n ↦ hN_meas.preimage (measurable_pi_apply n)).compl).mp
      (by rwa [compl_compl])).symm.trans_le (measure_mono fun ω hω ↦ ?_))
    rw [mem_compl_iff, mem_iUnion, not_exists] at hω; exact eventually_atTop.mpr ⟨0, fun n _ ↦ hω n⟩
  filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hSg_meas).mpr
      (hharris.markovChainLaw_eq_one_of_shift_invariant hSg_meas hSg_shift hSg_pi μ)),
    ae_iff.mpr ((prob_compl_eq_zero_iff hEev_meas).mpr
      (hharris.markovChainLaw_eq_one_of_shift_invariant hEev_meas hEev_shift hEev_pi μ))]
    with ω hωg hωev
  exact tendsto_cesaro_of_eventually_eq (hωev.mono fun n hn ↦
    Classical.byContradiction fun hne ↦ hn (subset_toMeasurable π {x : E | f x ≠ g x} hne)) hωg

/-- **General-State-Space Harris Ergodic Theorem (`1`-indexed, arbitrary initial law)**. -/
theorem IsHarrisRecurrent.ae_tendsto_cesaro_succ {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) {f : E → ℝ} (hf : Integrable f π)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω (n + 1)))
        atTop (𝓝 (∫ x, f x ∂π)) :=
  (hharris.ae_tendsto_cesaro hinv hf μ).mono fun ω hω ↦
    (cesaro_tendsto_shift_iff f (∫ x, f x ∂π) ω).mpr hω

/-- **General-State-Space Harris Ergodic Theorem (`0`-indexed, Dirac start)**. -/
theorem IsHarrisRecurrent.ae_tendsto_cesaro_dirac {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) {f : E → ℝ} (hf : Integrable f π) (x₀ : E) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n)) atTop (𝓝 (∫ x, f x ∂π)) :=
  hharris.ae_tendsto_cesaro hinv hf (Measure.dirac x₀)

/-- **General-State-Space Harris Ergodic Theorem (`1`-indexed, Dirac start)**
(Meyn–Tweedie 2009). -/
theorem IsHarrisRecurrent.ae_tendsto_cesaro_succ_dirac {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) {f : E → ℝ} (hf : Integrable f π) (x₀ : E) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω (n + 1)))
        atTop (𝓝 (∫ x, f x ∂π)) :=
  hharris.ae_tendsto_cesaro_succ hinv hf (Measure.dirac x₀)

/-- **Uniqueness of the invariant probability measure** for a Harris-recurrent Markov chain. -/
theorem IsHarrisRecurrent.eq_of_invariant {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hharris : κ.IsHarrisRecurrent π) (hπ : κ.Invariant π) (hμ : κ.Invariant μ) : μ = π := by
  refine Measure.ext fun A hA ↦ ?_; let f : E → ℝ := A.indicator fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hae := hharris.ae_tendsto_cesaro hπ ((integrable_const (1 : ℝ)).indicator hA) μ
  let P := markovChainLaw μ κ
  let F : ℕ → (ℕ → E) → ℝ := fun N ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n)
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) P := (measurable_const.mul
    (Finset.measurable_sum _ fun n _ ↦ hf_meas.comp (measurable_pi_apply n))).aestronglyMeasurable
  have hF_bnd (N : ℕ) : ∀ᵐ ω ∂P, ‖F N ω‖ ≤ 1 := ae_of_all P fun ω ↦ by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [F]
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun n _ ↦ by by_cases h : ω n ∈ A <;> simp [f, h]))]
      have hsum1 : ∑ n ∈ Finset.range N, f (ω n) ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ by
          dsimp only [f]; by_cases h : ω n ∈ A <;> simp [h]
      exact (mul_le_mul_of_nonneg_left (hsum1.trans_eq (by simp))
        (inv_nonneg.mpr hN_pos.le)).trans_eq (inv_mul_cancel₀ hN_pos.ne')
  have hlim1 := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas (integrable_const (1 : ℝ)) hF_bnd hae
  rw [integral_const, probReal_univ, one_smul] at hlim1
  change Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 (∫ x, f x ∂π)) at hlim1
  rw [show ∫ x, f x ∂π = π.real A by
    dsimp only [f]; rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]] at hlim1
  have hconst : (fun _ : ℕ ↦ μ.real A) =ᶠ[atTop] fun N ↦ ∫ ω, F N ω ∂P := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); symm; dsimp only [F]
    rw [integral_const_mul, integral_finsetSum _ fun n _ ↦
      ((integrable_const (1 : ℝ)).indicator (hA.preimage (measurable_pi_apply n))).congr
        (ae_of_all P fun ω ↦ by by_cases h : ω n ∈ A <;> simp [f, h])]
    have heach (n : ℕ) : ∫ ω, f (ω n) ∂P = μ.real A := by
      rw [show (fun ω : ℕ → E ↦ f (ω n)) = ((fun ω : ℕ → E ↦ ω n) ⁻¹' A).indicator fun _ ↦ 1 by
          ext ω; by_cases h : ω n ∈ A <;> simp [f, h],
        integral_indicator (hA.preimage (measurable_pi_apply n)), setIntegral_const, smul_eq_mul,
        mul_one, measureReal_def, ← Measure.map_apply (measurable_pi_apply n) hA,
        Measure.markovChainLaw_map_eval, hμ.pow_comp n, ← measureReal_def]
    simp_rw [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN0, one_mul]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top π A)).mp
    (tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) hlim1)
end HarrisErgodicTheorem
end Kernel

/-! ### 3. Total-Variation Convergence: Integral Lift and Nummelin–Orey Theorem -/

section TotalVariationIntegralLift
variable {E : Type*} [MeasurableSpace E] [MeasurableSpace.CountableOrCountablyGenerated E E]

/-- **Extended total-variation convexity under kernel composition**. -/
theorem etvDist_comp_le_lintegral_etvDist (η : Kernel E E) [IsMarkovKernel η]
    (μ π : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure π] :
    etvDist (η ∘ₘ μ) π ≤ ∫⁻ x, etvDist (η x) π ∂μ := by
  have htwo : 2 * ∫⁻ x, etvDist (η x) π / 2 ∂μ = ∫⁻ x, etvDist (η x) π ∂μ :=
    (lintegral_const_mul 2 ((measurable_etvDist_kernel η π).div_const 2)).symm.trans
      (lintegral_congr fun _ ↦ by
        rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top])
  rw [← htwo, etvDist_le_two_mul_iff (by simp [measure_univ])]; intro A hA
  have hpt (x : E) : (η x) A ≤ π A + etvDist (η x) π / 2 :=
    (etvDist_le_two_mul_iff (by simp [measure_univ])).mp
      (by rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]) A hA
  calc (η ∘ₘ μ) A = ∫⁻ x, (η x) A ∂μ := Measure.bind_apply hA η.aemeasurable
    _ ≤ ∫⁻ x, (π A + etvDist (η x) π / 2) ∂μ := lintegral_mono hpt
    _ = π A + ∫⁻ x, etvDist (η x) π / 2 ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Total-variation convexity under kernel composition**. -/
theorem tvDist_comp_le_integral_tvDist (η : Kernel E E) [IsMarkovKernel η]
    (μ π : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure π] :
    tvDist (η ∘ₘ μ) π ≤ ∫ x, tvDist (η x) π ∂μ := by
  have h2 (x : E) : etvDist (η x) π ≤ 2 :=
    etvDist_le_add.trans_eq (by rw [measure_univ, measure_univ]; norm_num)
  simp_rw [tvDist]; rw [integral_toReal (measurable_etvDist_kernel η π).aemeasurable
    (ae_of_all μ fun x ↦ (h2 x).trans_lt ENNReal.ofNat_lt_top)]
  exact ENNReal.toReal_mono (ne_of_lt ((lintegral_mono h2).trans_lt (by simp [measure_univ])))
    (etvDist_comp_le_lintegral_etvDist η μ π)

/-- **Dominated `μ`-integral lift of pointwise total-variation convergence** (`μ`-a.e. form). -/
theorem tendsto_tvDist_pow_comp_of_ae_tendsto {κ : Kernel E E} [IsMarkovKernel κ]
    {μ π : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (htv : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ μ) π) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ tvDist_comp_le_integral_tvDist (κ ^ n) μ π) <| by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : E ↦ (2 : ℝ))
      (fun n ↦ (measurable_tvDist_kernel (κ ^ n) π).aestronglyMeasurable) (integrable_const (2 : ℝ))
      (fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg tvDist_nonneg]
        exact tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num)) htv

/-- **General `μ`-integral lift of everywhere pointwise total-variation convergence**. -/
theorem tendsto_tvDist_pow_comp_of_forall_tendsto {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π]
    (htv : ∀ x : E, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0))
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ μ) π) atTop (𝓝 0) :=
  tendsto_tvDist_pow_comp_of_ae_tendsto (ae_of_all μ htv)
end TotalVariationIntegralLift

section NummelinOreyPure

private abbrev splitHitAux (S : Type*) : (ℕ → S × Bool) → WithTop ℕ :=
  fun w ↦ Function.hittingAfter (fun n ↦ (w n).2) {true} 0

private lemma lt_splitRegenTime_iff_forall_false {S : Type*} {ω : ℕ → S × Bool} {r : ℕ} :
    (r : WithTop ℕ) < splitRegenTime ω ↔ ∀ j < r, (ω j).2 = false := by
  rw [splitRegenTime_def]; change (r : WithTop ℕ) < splitHitAux S ω + 1 ↔ _
  cases hm : splitHitAux S ω with
  | top =>
    refine ⟨fun _ j _ ↦ Classical.byContradiction fun hnf ↦ ?_, fun _ ↦ WithTop.coe_lt_top r⟩
    have hle : splitHitAux S ω ≤ (j : WithTop ℕ) := Function.hittingAfter_le_iff.mpr
      ⟨j, ⟨Nat.zero_le j, le_rfl⟩, Bool.eq_true_of_not_eq_false hnf⟩
    exact WithTop.coe_ne_top (top_unique (hm ▸ hle))
  | coe m =>
    have hlt_iff : ((r : WithTop ℕ) < (m : WithTop ℕ) + 1) ↔ r ≤ m :=
      WithTop.coe_lt_coe.trans Nat.lt_succ_iff
    change (r : WithTop ℕ) < (m : WithTop ℕ) + 1 ↔ _; rw [hlt_iff]
    refine ⟨fun hrm j hj ↦ Classical.byContradiction fun hnf ↦ ?_, fun hall ↦ ?_⟩
    · have hle : splitHitAux S ω ≤ (j : WithTop ℕ) := Function.hittingAfter_le_iff.mpr
        ⟨j, ⟨Nat.zero_le j, le_rfl⟩, Bool.eq_true_of_not_eq_false hnf⟩
      rw [hm] at hle; have := (WithTop.coe_le_coe (a := j) (b := m)).mp hle; omega
    · by_contra hgt; have hne : splitHitAux S ω ≠ ⊤ := hm ▸ WithTop.coe_ne_top
      have hu : (splitHitAux S ω).untopA = m := by rw [hm]; rfl
      exact Bool.false_ne_true ((hall m (by omega)).symm.trans
        (mem_singleton_iff.mp (hu ▸ Function.hittingAfter_mem_of_ne_top hne)))

private lemma splitRegenTime_eq_top_iff_forall_false {S : Type*} {ω : ℕ → S × Bool} :
    splitRegenTime ω = ⊤ ↔ ∀ n : ℕ, (ω n).2 = false := by
  refine ⟨fun htop n ↦ (lt_splitRegenTime_iff_forall_false.mp
    (htop ▸ WithTop.coe_lt_top (n + 1))) n (Nat.lt_succ_self n), fun hall ↦ ?_⟩
  by_contra hne; obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
  exact lt_irrefl _ (hr ▸ lt_splitRegenTime_iff_forall_false.mpr fun j (_ : j < r) ↦ hall j)

private lemma splitRegenTime_eq_succ_of_splitHit_ne_top {S : Type*} {ω : ℕ → S × Bool}
    (hfin : splitHitAux S ω ≠ ⊤) :
    ∃ j : ℕ, (j : WithTop ℕ) = splitHitAux S ω ∧ splitRegenTime ω = ((j + 1 : ℕ) : WithTop ℕ) :=
  let ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hfin
  ⟨j, hj, by rw [splitRegenTime_def]; exact congrArg (· + 1) hj.symm⟩

private lemma tendsto_finset_conv_zero {d g : ℕ → ℝ} {M : ℝ}
    (hd_nonneg : ∀ n, 0 ≤ d n) (hd_bdd : ∀ n, d n ≤ M) (hd0 : Tendsto d atTop (𝓝 0))
    (hg_nonneg : ∀ n, 0 ≤ g n) (hg_sum : Summable g) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (n + 1), d (n - r) * g r) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hM : 0 ≤ M := (hd_nonneg 0).trans (hd_bdd 0)
  have htail0 : Tendsto (fun K : ℕ ↦ ∑' r, g (r + K)) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := ∑' r, g r)).sub hg_sum.hasSum.tendsto_sum_nat
    rwa [sub_self, show (fun K : ℕ ↦ (∑' r, g r) - ∑ r ∈ Finset.range K, g r) =
      fun K ↦ ∑' r, g (r + K) from funext fun K ↦
        sub_eq_iff_eq_add.mpr ((hg_sum.sum_add_tsum_nat_add K).symm.trans (add_comm _ _))] at ht
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail0) (ε / (2 * (M + 1))) (by positivity)
  have htail_le : ∑' r, g (r + K) < ε / (2 * (M + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg (tsum_nonneg fun r ↦ hg_nonneg (r + K))] using hK K le_rfl
  have hden_pos : 0 < (∑ r ∈ Finset.range K, g r) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun r _ ↦ hg_nonneg r) zero_lt_one
  let δ₀ := ε / (2 * ((∑ r ∈ Finset.range K, g r) + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos hε (mul_pos two_pos hden_pos)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hd0) δ₀ hδ₀_pos; refine ⟨N₀ + K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hd_nonneg _) (hg_nonneg _)),
    ← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ n + 1)]
  have hhead : ∑ r ∈ Finset.range K, d (n - r) * g r < ε / 2 :=
    (Finset.sum_le_sum fun r hr ↦ by
      have hrK := Finset.mem_range.mp hr; have hd_lt := hN₀ (n - r) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg _)] at hd_lt
      exact mul_le_mul_of_nonneg_right hd_lt.le (hg_nonneg r)).trans_lt
      (((Finset.mul_sum _ _ _).symm.trans_lt (mul_lt_mul_of_pos_left (lt_add_one _) hδ₀_pos)
        ).trans_eq (by dsimp only [δ₀]; field_simp [hden_pos.ne']))
  have htail : ∑ r ∈ Finset.Ico K (n + 1), d (n - r) * g r ≤ ε / 2 := by
    calc ∑ r ∈ Finset.Ico K (n + 1), d (n - r) * g r ≤ ∑ r ∈ Finset.Ico K (n + 1), M * g r :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hd_bdd _) (hg_nonneg r)
      _ = M * ∑ r ∈ Finset.Ico K (n + 1), g r := (Finset.mul_sum _ _ _).symm
      _ = M * ∑ r ∈ Finset.range (n + 1 - K), g (r + K) := by
          congr 1; simpa [add_comm] using Finset.sum_Ico_eq_sum_range g K (n + 1)
      _ ≤ (M + 1) * ∑' r : ℕ, g (r + K) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
          ((hg_sum.comp_injective (add_left_injective K)).sum_le_tsum _ fun _ _ ↦ hg_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ hg_nonneg _) (by positivity)
      _ ≤ (M + 1) * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left htail_le.le (by positivity)
      _ = ε / 2 := by field_simp
  linarith
end NummelinOreyPure

section NummelinOreyTV
variable {E : Type*} [MeasurableSpace E]

/-- **Split regeneration gap law** on `ℕ`: distribution of `(splitRegenTime ω).untopD 0`. -/
def nummelinGapLaw (κ : Kernel E E) {C : Set E} (hC : MeasurableSet C) (δ : ℝ)
    (ν : Measure E) (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] : Measure ℕ :=
  (markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)).map
    (fun ω ↦ (splitRegenTime ω).untopD 0)

theorem nummelinGapLaw_def (κ : Kernel E E) {C : Set E} (hC : MeasurableSet C) (δ : ℝ)
    (ν : Measure E) (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] :
    nummelinGapLaw κ hC δ ν hmin =
      (markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)).map
        (fun ω ↦ (splitRegenTime ω).untopD 0) := rfl

@[simp, grind =] theorem nummelinGapLaw_apply (κ : Kernel E E) {C : Set E} (hC : MeasurableSet C)
    (δ : ℝ) (ν : Measure E) (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] (s : Set ℕ) :
    nummelinGapLaw κ hC δ ν hmin s =
      markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)
        {ω | (splitRegenTime ω).untopD 0 ∈ s} := by
  have hm : Measurable fun ω : ℕ → E × Bool ↦ (splitRegenTime ω).untopD 0 :=
    (measurable_of_countable (f := fun t : WithTop ℕ ↦ t.untopD 0)).comp measurable_splitRegenTime
  rw [nummelinGapLaw_def, Measure.map_apply hm (to_countable s).measurableSet]; rfl

/-- When `0 < δ ≤ 1` and `0 < ν C`, `Nat.setGcd` of `{n | 0 < nummelinGapLaw {n}}` equals `1`. -/
theorem setGcd_nummelinGapLaw_eq_one_of_pos {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hνC : 0 < ν C) :
    have : IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin) :=
      isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
    Nat.setGcd {n : ℕ | 0 < nummelinGapLaw κ hC δ ν hmin {n}} = 1 := by
  have := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1; have := hmin.isProbabilityMeasure
  suffices h1 : 0 < nummelinGapLaw κ hC δ ν hmin {1} from Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem h1)
  rw [nummelinGapLaw_apply]; let S_true : Set (E × Bool) := (univ : Set E) ×ˢ ({true} : Set Bool)
  have htrue_m : MeasurableSet S_true := MeasurableSet.univ.prod (measurableSet_singleton true)
  set P_ν := markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)
  calc 0 < ENNReal.ofReal δ * ν C := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hνC.ne'
    _ = nummelinLiftMeasure ν hC δ S_true := (nummelinLiftMeasure_atom ν hC δ).symm
    _ = P_ν ((fun ω ↦ ω 0) ⁻¹' S_true) := by
        rw [← Measure.map_apply (measurable_pi_apply 0) htrue_m, markovChainLaw_map_eval_zero]
    _ ≤ P_ν {ω | (splitRegenTime ω).untopD 0 ∈ ({1} : Set ℕ)} := measure_mono fun ω hω ↦ by
        have hhit : splitHitAux E ω = 0 :=
          le_antisymm (Function.hittingAfter_le_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hω.2⟩) bot_le
        simp [splitRegenTime_def, show Function.hittingAfter (fun n ↦ (ω n).2) {true} 0
          = splitHitAux E ω from rfl, hhit]

private lemma stationary_split_atom_prob {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (hπ : κ.Invariant π) {C : Set E} (hC : MeasurableSet C) {δ : ℝ}
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] (m : ℕ) :
    markovChainLaw (nummelinLiftMeasure π hC δ) (nummelinSplitKernel κ hC δ ν hmin)
        {ω | (ω m).2 = true} = ENNReal.ofReal δ * π C := by
  rw [show {ω : ℕ → E × Bool | (ω m).2 = true} = (fun ω ↦ ω m) ⁻¹' (univ ×ˢ ({true} : Set Bool))
      by ext; simp, ← Measure.map_apply (measurable_pi_apply m)
      (MeasurableSet.univ.prod (measurableSet_singleton true)), Measure.markovChainLaw_map_eval,
    (invariant_nummelinSplitKernel_liftMeasure κ hC hmin hπ).pow_comp m, nummelinLiftMeasure_atom]

private lemma markovChainLaw_atom_inter_shift_succ {κ : Kernel E E} {C : Set E}
    (hC : MeasurableSet C) {δ : ℝ} {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    (μ₀ : Measure (E × Bool)) [IsProbabilityMeasure μ₀] (m : ℕ)
    {H : Set (ℕ → E × Bool)} (hH : MeasurableSet[Filtration.piLE m] H)
    (htrue : ∀ ω ∈ H, (ω m).2 = true) {B : Set (ℕ → E × Bool)} (hB : MeasurableSet B) :
    let K := nummelinSplitKernel κ hC δ ν hmin
    markovChainLaw μ₀ K (H ∩ (shift (E × Bool))^[m + 1] ⁻¹' B) =
      markovChainLaw μ₀ K H * markovChainLaw (nummelinLiftMeasure ν hC δ) K B := by
  set K := nummelinSplitKernel κ hC δ ν hmin; set P := markovChainLaw μ₀ K
  have hH_amb : MeasurableSet H := Filtration.le _ m _ hH
  rw [Filtration.piLE_eq_comap_prefix] at hH; obtain ⟨A, hA, rfl⟩ := hH
  set H' : Set (ℕ → E × Bool) := (fun (x : ℕ → E × Bool) (i : Fin (m + 1)) ↦ x i.val) ⁻¹' A
  have hcomp_eq : K ∘ₘ ((P.restrict H').map fun ω ↦ ω m) = P H' • nummelinLiftMeasure ν hC δ :=
    Measure.ext fun D hD ↦ by
      rw [Measure.bind_apply hD K.aemeasurable,
        MeasureTheory.lintegral_map (K.measurable_coe hD) (measurable_pi_apply m),
        setLIntegral_congr_fun hH_amb (fun ω hω ↦ congrArg (· D)
          ((congrArg K (Prod.ext rfl (htrue ω hω) : ω m = ((ω m).1, true))).trans
            (nummelinSplitKernel_apply_true κ hC hmin (ω m).1))),
        setLIntegral_const, _root_.smul_apply, smul_eq_mul, mul_comm]
  have hmap_succ : (P.restrict H').map (shift (E × Bool))^[m + 1] =
      P H' • markovChainLaw (nummelinLiftMeasure ν hC δ) K := by
    rw [Function.iterate_succ', ← Measure.map_map measurable_shift (measurable_shift_iterate m),
      Measure.markovChainLaw_restrict_map_shift_iterate μ₀ K m hA,
      ← Function.iterate_one (shift (E × Bool)), Measure.markovChainLaw_map_shift_iterate _ K 1,
      pow_one, hcomp_eq, Measure.markovChainLaw_eq_comp, Measure.comp_smul,
      ← Measure.markovChainLaw_eq_comp]
  have hev := congrArg (fun M : Measure (ℕ → E × Bool) ↦ M B) hmap_succ
  rwa [Measure.map_apply (measurable_shift_iterate (m + 1)) hB,
    Measure.restrict_apply (hB.preimage (measurable_shift_iterate (m + 1))), inter_comm,
    _root_.smul_apply, smul_eq_mul] at hev

private lemma nummelin_last_regen_decomp {κ : Kernel E E} {C : Set E} (hC : MeasurableSet C)
    {δ : ℝ} (hδ1 : δ ≤ 1) {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    (n : ℕ) {S_set : Set E} (hSm : MeasurableSet S_set) (ξ : Measure E) [IsProbabilityMeasure ξ] :
    have := isProbabilityMeasure_nummelinLiftMeasure ξ hC hmin.eps_nonneg hδ1
    let K := nummelinSplitKernel κ hC δ ν hmin
    markovChainLaw (nummelinLiftMeasure ξ hC δ) K {ω | (ω (n + 1)).1 ∈ S_set} =
      markovChainLaw (nummelinLiftMeasure ξ hC δ) K
        {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧ (ω (n + 1)).1 ∈ S_set} +
      ∑ r ∈ Finset.range (n + 1),
        markovChainLaw (nummelinLiftMeasure ξ hC δ) K {ω | (ω (n - r)).2 = true} *
        markovChainLaw (nummelinLiftMeasure ν hC δ) K
          {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set} := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_nummelinLiftMeasure ξ hC hmin.eps_nonneg hδ1
  have hatom_m (m : ℕ) : MeasurableSet[Filtration.piLE m] {ω : ℕ → E × Bool | (ω m).2 = true} :=
    (measurableSet_singleton true).preimage (adapted_snd_piLE m)
  have hlt_meas (r : ℕ) : MeasurableSet {w : ℕ → E × Bool | (r : WithTop ℕ) < splitRegenTime w} :=
    ((to_countable {t : WithTop ℕ | (r : WithTop ℕ) < t}).measurableSet).preimage
      measurable_splitRegenTime
  let B_set (r : ℕ) : Set (ℕ → E × Bool) :=
    {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set}
  let L_ev (r : ℕ) : Set (ℕ → E × Bool) :=
    {ω | (ω (n - r)).2 = true} ∩ (shift (E × Bool))^[n - r + 1] ⁻¹' B_set r
  have hL_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) L_ev := by
    have aux {r₁ r₂ : ℕ} (hr₂ : r₂ < n + 1) (hlt : r₁ < r₂) : Disjoint (L_ev r₁) (L_ev r₂) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have hf := (lt_splitRegenTime_iff_forall_false.mp h2.2.1) (n - r₁ - (n - r₂ + 1)) (by omega)
        rw [shift_iterate_apply, show n - r₁ - (n - r₂ + 1) + (n - r₂ + 1) = n - r₁ by omega] at hf
        exact Bool.false_ne_true (hf.symm.trans h1.1)
    intro r₁ hr₁ r₂ hr₂ hne; rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    exact (lt_or_gt_of_ne hne).elim (aux hr₂) fun hlt ↦ (aux hr₁ hlt).symm
  let E0 := B_set (n + 1); have hB_m (r : ℕ) : MeasurableSet (B_set r) :=
    (hlt_meas r).inter (hSm.preimage (measurable_fst.comp (measurable_pi_apply r)))
  have hLr_m (r : ℕ) : MeasurableSet (L_ev r) :=
    (Filtration.le _ (n - r) _ (hatom_m (n - r))).inter
      ((hB_m r).preimage (measurable_shift_iterate (n - r + 1)))
  have hdisj0 : Disjoint E0 (⋃ r ∈ Finset.range (n + 1), L_ev r) :=
    Set.disjoint_left.mpr fun ω h0 hr ↦ by
      rw [mem_iUnion₂] at hr; obtain ⟨r, hr_mem, hrL⟩ := hr; have := Finset.mem_range.mp hr_mem
      exact Bool.false_ne_true
        (((lt_splitRegenTime_iff_forall_false.mp h0.1) (n - r) (by omega)).symm.trans hrL.1)
  have hunion : {ω : ℕ → E × Bool | (ω (n + 1)).1 ∈ S_set} =
      E0 ∪ ⋃ r ∈ Finset.range (n + 1), L_ev r := by
    ext ω; simp only [E0, B_set, L_ev, mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_range]
    refine ⟨fun hS ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0.2) fun ⟨r, _, hrL⟩ ↦ by
      simpa only [shift_iterate_apply, show r + (n - r + 1) = n + 1 by omega] using hrL.2.2⟩
    by_cases hall : ∀ j < n + 1, (ω j).2 = false
    · exact Or.inl ⟨lt_splitRegenTime_iff_forall_false.mpr hall, hS⟩
    · push Not at hall; obtain ⟨j₀, hj₀, hnf₀⟩ := hall
      let s := (Finset.range (n + 1)).filter fun j ↦ (ω j).2 = true; have hs_ne : s.Nonempty :=
        ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀, Bool.eq_true_of_not_eq_false hnf₀⟩⟩
      let m := s.max' hs_ne; have hm_mem := Finset.max'_mem s hs_ne
      have hm_lt : m < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hnm : n - (n - m) = m := by omega
      refine Or.inr ⟨n - m, by omega, by change (ω (n - (n - m))).2 = true; rw [hnm]
                                         exact (Finset.mem_filter.mp hm_mem).2, ?_,
        by simpa only [shift_iterate_apply, hnm, show n - m + (m + 1) = n + 1 by omega] using hS⟩
      refine lt_splitRegenTime_iff_forall_false.mpr fun j hj ↦ ?_
      rw [shift_iterate_apply, hnm]; by_contra hnf
      have := Finset.le_max' s (j + (m + 1)) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Bool.eq_true_of_not_eq_false hnf⟩); omega
  let K := nummelinSplitKernel κ hC δ ν hmin
  let P_ξ := markovChainLaw (nummelinLiftMeasure ξ hC δ) K
  let P_ν := markovChainLaw (nummelinLiftMeasure ν hC δ) K
  change P_ξ {ω | (ω (n + 1)).1 ∈ S_set} =
    P_ξ {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧ (ω (n + 1)).1 ∈ S_set} +
    ∑ r ∈ Finset.range (n + 1), P_ξ {ω | (ω (n - r)).2 = true} *
      P_ν {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set}
  rw [hunion, measure_union hdisj0 (Finset.measurableSet_biUnion _ fun r _ ↦ hLr_m r),
    measure_biUnion_finset hL_disj fun r _ ↦ hLr_m r]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦
    markovChainLaw_atom_inter_shift_succ hC hmin _ (n - r) (hatom_m (n - r)) (fun _ hω ↦ hω)
      (hB_m r))

private lemma nummelin_regen_never_zero {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hπC : 0 < π C)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    (hPπ_never : markovChainLaw (nummelinLiftMeasure π hC δ) (nummelinSplitKernel κ hC δ ν hmin)
      {ω | splitRegenTime ω = ⊤} = 0) (ξ : Measure E) :
    markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin)
      {ω | splitRegenTime ω = ⊤} = 0 := by
  set K := nummelinSplitKernel κ hC δ ν hmin; let E_never : Set (ℕ → E × Bool) :=
    {ω | splitRegenTime ω = ⊤}
  have hEn_meas : MeasurableSet E_never :=
    (measurableSet_singleton ⊤).preimage measurable_splitRegenTime
  have hEn_eq_all : E_never = {ω | ∀ n : ℕ, (ω n).2 = false} :=
    Set.ext fun _ ↦ splitRegenTime_eq_top_iff_forall_false
  let η := K.markovChainKernel ∘ₖ nummelinCoinKernel hC δ
  have hη_comp (ζ : Measure E) : η ∘ₘ ζ = markovChainLaw (nummelinLiftMeasure ζ hC δ) K := by
    dsimp only [η]
    rw [← Measure.comp_assoc, ← nummelinLiftMeasure_def, ← Measure.markovChainLaw_eq_comp]
  suffices hdirac : ∀ x₀ : E,
      markovChainLaw (nummelinLiftMeasure (Measure.dirac x₀) hC δ) K E_never = 0 by
    rw [← hη_comp ξ, Measure.bind_apply hEn_meas η.aemeasurable]
    exact (lintegral_eq_zero_iff (η.measurable_coe hEn_meas)).mpr (ae_of_all ξ fun x ↦ by
      simp only [Pi.zero_apply]; rw [← Measure.dirac_bind η.measurable, hη_comp]; exact hdirac x)
  let proj_fst : (ℕ → E × Bool) → (ℕ → E) := fun ω k ↦ (ω k).1
  have hproj_m : Measurable proj_fst :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  by_cases hδ_lt : δ < 1
  · have hη_zero : ∫⁻ x, η x E_never ∂π = 0 := by
      rw [← Measure.bind_apply hEn_meas η.aemeasurable, hη_comp π, hPπ_never]
    let Z : Set E := {x : E | η x E_never = 0}; have hZ_meas : MeasurableSet Z :=
      (measurableSet_singleton 0).preimage (η.measurable_coe hEn_meas)
    have hπZ_pos : 0 < π Z := by
      rw [(prob_compl_eq_zero_iff hZ_meas).mp (ae_iff.mp
        ((lintegral_eq_zero_iff (η.measurable_coe hEn_meas)).mp hη_zero))]; exact zero_lt_one
    have hK_zero : ∀ x ∈ Z, ∀ b : Bool, K.markovChainKernel (x, b) E_never = 0 := by
      rintro x hx (_ | _)
      · have h0 : η x E_never = 0 := hx; rw [Kernel.comp_apply' _ _ _ hEn_meas] at h0
        have hKm := K.markovChainKernel.measurable_coe hEn_meas
        by_cases hxC : x ∈ C
        · rw [nummelinCoinKernel_apply_of_mem hC δ hxC, lintegral_add_measure,
            lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hKm,
            lintegral_dirac' _ hKm, smul_eq_mul] at h0
          exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp (le_add_right le_rfl |>.trans h0.le))
            ).resolve_left (ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ_lt)).ne'
        · rwa [nummelinCoinKernel_apply_of_notMem hC δ hxC, lintegral_dirac' _ hKm] at h0
      · rw [Kernel.markovChainKernel_apply]
        let S_false : Set (E × Bool) := (univ : Set E) ×ˢ ({false} : Set Bool)
        have hSf_m : MeasurableSet S_false :=
          MeasurableSet.univ.prod (measurableSet_singleton false)
        refine measure_mono_null (t := (fun ω : ℕ → E × Bool ↦ ω 0) ⁻¹' S_false)
          (fun ω (hω : ω ∈ E_never) ↦ ?_) ?_
        · rw [hEn_eq_all] at hω; exact Set.mem_prod.mpr ⟨mem_univ _, hω 0⟩
        · rw [← Measure.map_apply (measurable_pi_apply 0) hSf_m,
            markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hSf_m]; simp [S_false]
    intro x₀
    have := isProbabilityMeasure_nummelinLiftMeasure (Measure.dirac x₀) hC hmin.eps_nonneg hδ1
    set P₀ := markovChainLaw (nummelinLiftMeasure (Measure.dirac x₀) hC δ) K
    have hadapt_fst : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ E × Bool)) (fun n w ↦ (w n).1) :=
      fun n ↦ measurable_fst.comp (Filtration.adapted_piLE (X := fun _ : ℕ ↦ E × Bool) n)
    let τZ := fun w : ℕ → E × Bool ↦ Function.hittingAfter (fun n ↦ (w n).1) Z 0
    have hτZ := hadapt_fst.isStoppingTime_hittingAfter (n := 0) hZ_meas
    have hhitZ : P₀ {ω | τZ ω ≠ ⊤} = 1 := by
      have hmap_f : P₀ (proj_fst ⁻¹' {w : ℕ → E | ∃ᶠ n in atTop, w n ∈ Z}) = 1 := by
        rw [← Measure.map_apply hproj_m (measurableSet_frequently_eval hZ_meas),
          markovChainLaw_nummelinSplitKernel_map_fst κ hC hδ1 hmin (Measure.dirac x₀)]
        exact (Kernel.isHarrisRecurrent_iff.mp hharris) x₀ hZ_meas hπZ_pos
      refine le_antisymm prob_le_one (hmap_f.symm.trans_le (measure_mono fun ω hω ↦ ?_))
      obtain ⟨n, _, hnZ⟩ := (Filter.frequently_atTop.mp hω) 0
      exact ne_top_of_le_ne_top WithTop.coe_ne_top
        (Function.hittingAfter_le_iff.mpr ⟨n, ⟨Nat.zero_le n, le_rfl⟩, hnZ⟩)
    have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (nummelinLiftMeasure (Measure.dirac x₀) hC δ) K hτZ MeasurableSet.univ hEn_meas
    have hfin_m : MeasurableSet {ω | τZ ω ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage hτZ.measurable'
    rw [setLIntegral_congr_fun (MeasurableSet.univ.inter hfin_m) (fun ω ⟨_, hfin⟩ ↦
        (by rw [stoppedValue, ← Kernel.markovChainKernel_apply]
            exact hK_zero (ω (τZ ω).untopA).1 (Function.hittingAfter_mem_of_ne_top hfin)
              (ω (τZ ω).untopA).2 :
          markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τZ ω)) K E_never = 0)),
      lintegral_zero, univ_inter] at hsm
    have h0_inter : P₀ (E_never ∩ {ω | τZ ω ≠ ⊤}) = 0 := measure_mono_null (fun ω ⟨hω, hfin⟩ ↦ by
      refine ⟨hfin, ?_⟩; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [mem_preimage, stoppedValue, show (τZ ω).untopA = n by rw [← hn]; rfl, hEn_eq_all]
      rw [hEn_eq_all] at hω; intro k; rw [shift_iterate_apply]; exact hω (k + n)) hsm
    rw [← inter_union_sdiff E_never {ω | τZ ω ≠ ⊤},
      measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hEn_meas.diff hfin_m),
      h0_inter, measure_mono_null (fun _ (h : _ ∈ E_never \ {ω | τZ ω ≠ ⊤}) ↦ h.2)
        ((prob_compl_eq_zero_iff hfin_m).mpr hhitZ), add_zero]
  · have hδ_eq : δ = 1 := le_antisymm hδ1 (not_lt.mp hδ_lt); intro x₀
    have := isProbabilityMeasure_nummelinLiftMeasure (Measure.dirac x₀) hC hmin.eps_nonneg hδ1
    set P₀ := markovChainLaw (nummelinLiftMeasure (Measure.dirac x₀) hC δ) K
    have hpow_lift (n : ℕ) : (K ^ n) ∘ₘ nummelinLiftMeasure (Measure.dirac x₀) hC δ =
        nummelinLiftMeasure ((κ ^ n) ∘ₘ Measure.dirac x₀) hC δ := by
      induction n with | zero => simp [Kernel.one_def] | succ n ih =>
        rw [Nat.add_comm n 1, Kernel.pow_add K 1 n, pow_one, ← Measure.comp_assoc, ih,
          nummelinSplitKernel_comp_liftMeasure, Measure.comp_assoc]
        conv_rhs => rw [Kernel.pow_add κ 1 n, pow_one]
    have hCf_null (n : ℕ) : P₀ ((fun ω ↦ ω n) ⁻¹' (C ×ˢ ({false} : Set Bool))) = 0 := by
      have hCf_m : MeasurableSet (C ×ˢ ({false} : Set Bool)) :=
        hC.prod (measurableSet_singleton false)
      rw [← Measure.map_apply (measurable_pi_apply n) hCf_m, Measure.markovChainLaw_map_eval,
        hpow_lift, nummelinLiftMeasure_def,
        Measure.bind_apply hCf_m (nummelinCoinKernel hC δ).aemeasurable]
      refine (lintegral_eq_zero_iff ((nummelinCoinKernel hC δ).measurable_coe hCf_m)).mpr
        (ae_of_all _ fun x ↦ ?_); simp only [Pi.zero_apply]; by_cases hx : x ∈ C
      · rw [nummelinCoinKernel_apply_of_mem hC δ hx, hδ_eq]; simp [Measure.dirac_apply' _ hCf_m]
      · rw [nummelinCoinKernel_apply_of_notMem hC δ hx]; simp [Measure.dirac_apply' _ hCf_m, hx]
    have hC_io : P₀ (proj_fst ⁻¹' {w : ℕ → E | ∃ᶠ n in atTop, w n ∈ C}) = 1 := by
      rw [← Measure.map_apply hproj_m (measurableSet_frequently_eval hC),
        markovChainLaw_nummelinSplitKernel_map_fst κ hC hδ1 hmin (Measure.dirac x₀)]
      exact (Kernel.isHarrisRecurrent_iff.mp hharris) x₀ hC hπC
    refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_union_null (measure_iUnion_null_iff.mpr hCf_null) ((prob_compl_eq_zero_iff
        ((measurableSet_frequently_eval hC).preimage hproj_m)).mpr hC_io))
    by_cases hmem : ω ∈ proj_fst ⁻¹' {w : ℕ → E | ∃ᶠ n in atTop, w n ∈ C}
    · left; obtain ⟨n, _, hnC⟩ := (Filter.frequently_atTop.mp hmem) 0
      rw [hEn_eq_all] at hω; exact mem_iUnion.mpr ⟨n, hnC, hω n⟩
    · exact Or.inr hmem

private lemma nummelin_mean_and_never_zero {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hπ : κ.Invariant π) {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hπC : 0 < π C)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] :
    let K := nummelinSplitKernel κ hC δ ν hmin
    (∫⁻ ω, ENat.toENNReal (splitRegenTime ω) ∂markovChainLaw (nummelinLiftMeasure ν hC δ) K =
      (ENNReal.ofReal δ * π C)⁻¹) ∧ (∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
      markovChainLaw (nummelinLiftMeasure ξ hC δ) K {ω | splitRegenTime ω = ⊤} = 0) := by
  have := hmin.isProbabilityMeasure; have := hharris.isIrreducible
  have := isProbabilityMeasure_nummelinLiftMeasure π hC hmin.eps_nonneg hδ1
  have := isProbabilityMeasure_nummelinLiftMeasure ν hC hmin.eps_nonneg hδ1
  have hacc : IsAccessibleSmallSetMinorized κ 1 C δ ν := ⟨zero_lt_one, hδ, hC,
    by simpa only [pow_one] using hmin,
    fun x ↦ by simpa only [mul_one] using Kernel.IsIrreducible.irreducible hC hπC x⟩
  let K := nummelinSplitKernel κ hC δ ν hmin
  let P_ν := markovChainLaw (nummelinLiftMeasure ν hC δ) K
  let P_π := markovChainLaw (nummelinLiftMeasure π hC δ) K
  have hc_pos : 0 < ENNReal.ofReal δ * π C :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hπC.ne'
  have hc_top : ENNReal.ofReal δ * π C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top π C)
  have hpi_decomp (n : ℕ) : 1 = P_π {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} +
      (ENNReal.ofReal δ * π C) *
        ∑ r ∈ Finset.range (n + 1), P_ν {w | (r : WithTop ℕ) < splitRegenTime w} := by
    simpa only [mem_univ, and_true, ofPred_true, measure_univ,
      stationary_split_atom_prob hπ hC hmin, ← Finset.mul_sum] using
      nummelin_last_regen_decomp hC hδ1 hmin n MeasurableSet.univ π
  have hmean_lt : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω) ∂P_ν < ⊤ := by
    rw [← nummelinExcursionMeasure_univ κ hC δ ν hmin,
      nummelinExcursionMeasure_apply κ hC δ ν hmin MeasurableSet.univ]; simp_rw [mem_univ, and_true]
    let S_tsum := ∑' r : ℕ, P_ν {w | (r : WithTop ℕ) < splitRegenTime w}
    have htsum : (ENNReal.ofReal δ * π C) * S_tsum ≤ 1 := by
      dsimp only [S_tsum]; rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      refine iSup_le fun i ↦ ?_; rcases i with _ | n
      · simp
      · exact le_add_self.trans (hpi_decomp n).symm.le
    calc S_tsum = (ENNReal.ofReal δ * π C)⁻¹ * ((ENNReal.ofReal δ * π C) * S_tsum) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]
      _ ≤ (ENNReal.ofReal δ * π C)⁻¹ * 1 := mul_le_mul_right htsum _
      _ < ⊤ := by rw [mul_one]; exact ENNReal.inv_lt_top.mpr hc_pos
  have hmean_eq : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω) ∂P_ν = (ENNReal.ofReal δ * π C)⁻¹ :=
    nummelinMeanRegenTime_eq_inv κ hacc hπ hmin hmean_lt
  have hPπ_never : P_π {ω | splitRegenTime ω = ⊤} = 0 := by
    have hu := nummelinExcursionMeasure_univ κ hC δ ν hmin
    rw [nummelinExcursionMeasure_apply κ hC δ ν hmin MeasurableSet.univ] at hu
    simp_rw [mem_univ, and_true] at hu
    have htend : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal δ * π C) *
        ∑ r ∈ Finset.range (n + 1), P_ν {w | (r : WithTop ℕ) < splitRegenTime w}) atTop (𝓝 1) := by
      rw [← ENNReal.mul_inv_cancel hc_pos.ne' hc_top, ← hu.trans hmean_eq]
      exact (ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum _) (Or.inr hc_top)).comp
        (tendsto_add_atTop_nat 1)
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_)
    rw [zero_add]; refine le_of_tendsto' (tendsto_const_nhds.add htend) fun n ↦
      (add_le_add_left (measure_mono fun ω hω ↦ ?_) _).trans (hpi_decomp n).symm.le
    rw [mem_ofPred_eq, show splitRegenTime ω = ⊤ from hω]; exact WithTop.coe_lt_top _
  exact ⟨hmean_eq, fun ξ _ ↦ nummelin_regen_never_zero hharris hC hδ1 hmin hπC hPπ_never ξ⟩

private lemma nummelin_first_hit_decomp {κ : Kernel E E} {C : Set E} (hC : MeasurableSet C)
    {δ : ℝ} (hδ1 : δ ≤ 1) {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    (ξ : Measure E) [IsProbabilityMeasure ξ] (m : ℕ) :
    let K := nummelinSplitKernel κ hC δ ν hmin
    have := hmin.isProbabilityMeasure
    have := isProbabilityMeasure_nummelinLiftMeasure ξ hC hmin.eps_nonneg hδ1
    have := isProbabilityMeasure_nummelinLiftMeasure ν hC hmin.eps_nonneg hδ1
    (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real {ω | (ω m).2 = true} =
      (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real
        {ω | splitHitAux E ω = (m : WithTop ℕ)} +
      ∑ k ∈ Finset.range m,
        (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real
          {ω | splitHitAux E ω = (k : WithTop ℕ)} *
        (markovChainLaw (nummelinLiftMeasure ν hC δ) K).real {w | (w (m - 1 - k)).2 = true} := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_nummelinLiftMeasure ξ hC hmin.eps_nonneg hδ1
  have := isProbabilityMeasure_nummelinLiftMeasure ν hC hmin.eps_nonneg hδ1
  set K := nummelinSplitKernel κ hC δ ν hmin
  set P_ξ := markovChainLaw (nummelinLiftMeasure ξ hC δ) K
  set P_ν := markovChainLaw (nummelinLiftMeasure ν hC δ) K
  have hhitE_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E × Bool)) (splitHitAux E) :=
    adapted_snd_piLE.isStoppingTime_hittingAfter (n := 0) (measurableSet_singleton true)
  have hatom_m (k : ℕ) : MeasurableSet[Filtration.piLE k] {ω : ℕ → E × Bool | (ω k).2 = true} :=
    (measurableSet_singleton true).preimage (adapted_snd_piLE k)
  let Hk (k : ℕ) : Set (ℕ → E × Bool) := {ω | splitHitAux E ω = (k : WithTop ℕ)}
  have hHk_pi (k : ℕ) : MeasurableSet[Filtration.piLE k] (Hk k) :=
    hhitE_st.measurableSet_eq_of_countable k
  have hHk_true (k : ℕ) : ∀ ω ∈ Hk k, (ω k).2 = true := fun ω hω ↦ by
    have hm := Function.hittingAfter_mem_of_ne_top (hω ▸ WithTop.coe_ne_top : splitHitAux E ω ≠ ⊤)
    have hu : (splitHitAux E ω).untopA = k := by rw [show splitHitAux E ω = k from hω]; rfl
    exact mem_singleton_iff.mp (hu ▸ hm)
  have hpart : {ω : ℕ → E × Bool | (ω m).2 = true} =
      ⋃ k ∈ Finset.range (m + 1), (Hk k ∩ {ω | (ω m).2 = true}) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_inter_iff]
    refine ⟨fun htm ↦ ?_, fun ⟨_, _, _, htm⟩ ↦ htm⟩
    have hle : splitHitAux E ω ≤ (m : WithTop ℕ) :=
      Function.hittingAfter_le_iff.mpr ⟨m, ⟨Nat.zero_le m, le_rfl⟩, htm⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    exact ⟨k, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hk ▸ hle)), hk.symm, htm⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun k ↦ Hk k ∩ {ω | (ω m).2 = true}) := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ hij (WithTop.coe_inj.mp (hi.1.symm.trans hj.1))
  have henn : P_ξ {ω | (ω m).2 = true} =
      P_ξ (Hk m) + ∑ k ∈ Finset.range m, P_ξ (Hk k) * P_ν {w | (w (m - 1 - k)).2 = true} := by
    conv_lhs => rw [hpart]; rw [measure_biUnion_finset hdisj fun k _ ↦
        (Filtration.le _ k _ (hHk_pi k)).inter (Filtration.le _ m _ (hatom_m m)),
      Finset.sum_range_succ, add_comm]
    refine congrArg₂ (· + ·) (congrArg P_ξ (Set.ext fun ω ↦
        ⟨fun (h : ω ∈ Hk m ∩ {ω | (ω m).2 = true}) ↦ h.1, fun h ↦ ⟨h, hHk_true m ω h⟩⟩))
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    have := Finset.mem_range.mp hk; rw [show Hk k ∩ {ω | (ω m).2 = true} =
        Hk k ∩ (shift (E × Bool))^[k + 1] ⁻¹' {w | (w (m - 1 - k)).2 = true} by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, shift_iterate_apply]
      rw [show m - 1 - k + (k + 1) = m by omega]]
    exact markovChainLaw_atom_inter_shift_succ hC hmin _ k (hHk_pi k) (hHk_true k)
      (Filtration.le _ _ _ (hatom_m (m - 1 - k)))
  change P_ξ.real {ω | (ω m).2 = true} = P_ξ.real (Hk m) +
    ∑ k ∈ Finset.range m, P_ξ.real (Hk k) * P_ν.real {w | (w (m - 1 - k)).2 = true}
  rw [measureReal_def, henn, ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, measureReal_def]

private lemma nummelin_tendsto_atom_prob {κ : Kernel E E}
    {π : Measure E} [IsProbabilityMeasure π] {C : Set E} (hC : MeasurableSet C)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    (hgcd : Nat.setGcd {n : ℕ | 0 < nummelinGapLaw κ hC δ ν hmin {n}} = 1)
    (hmean_eq : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω)
      ∂markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin) =
      (ENNReal.ofReal δ * π C)⁻¹) (hEn_zero : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
      markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin)
        {ω | splitRegenTime ω = ⊤} = 0) (μ : Measure E) [IsProbabilityMeasure μ] :
    have := isProbabilityMeasure_nummelinLiftMeasure μ hC hmin.eps_nonneg hδ1
    Tendsto (fun m : ℕ ↦ (markovChainLaw (nummelinLiftMeasure μ hC δ)
      (nummelinSplitKernel κ hC δ ν hmin)).real {ω | (ω m).2 = true}) atTop (𝓝 (δ * π.real C)) := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_nummelinLiftMeasure ν hC hmin.eps_nonneg hδ1
  have := isProbabilityMeasure_nummelinLiftMeasure μ hC hmin.eps_nonneg hδ1
  let K := nummelinSplitKernel κ hC δ ν hmin
  let P_ν := markovChainLaw (nummelinLiftMeasure ν hC δ) K
  let P_μ := markovChainLaw (nummelinLiftMeasure μ hC δ) K
  have hm_untop : Measurable fun ω : ℕ → E × Bool ↦ (splitRegenTime ω).untopD 0 :=
    (measurable_of_countable (f := fun t : WithTop ℕ ↦ t.untopD 0)).comp measurable_splitRegenTime
  let gap := nummelinGapLaw κ hC δ ν hmin
  have : IsProbabilityMeasure gap := ⟨by rw [nummelinGapLaw_apply]; simp⟩
  have hhitE_st : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E × Bool)) (splitHitAux E) :=
    adapted_snd_piLE.isStoppingTime_hittingAfter (n := 0) (measurableSet_singleton true)
  have hhit_ne_top {ω : ℕ → E × Bool} (hfin : splitRegenTime ω ≠ ⊤) : splitHitAux E ω ≠ ⊤ :=
    fun ht ↦ hfin (by rw [splitRegenTime_def]; change splitHitAux E ω + 1 = ⊤; rw [ht]; rfl)
  have hgap0 : gap {0} = 0 := by
    rw [nummelinGapLaw_apply]
    refine measure_mono_null (fun ω hω ↦ Classical.byContradiction fun hfin ↦ ?_) (hEn_zero ν)
    obtain ⟨j, _, hsr⟩ := splitRegenTime_eq_succ_of_splitHit_ne_top (hhit_ne_top hfin)
    exact Nat.succ_ne_zero j (by rw [mem_ofPred_eq, hsr] at hω; exact hω)
  have hgap_mean : ∫⁻ j, (j : ℝ≥0∞) ∂gap = (ENNReal.ofReal δ * π C)⁻¹ := by
    rw [show gap = nummelinGapLaw κ hC δ ν hmin from rfl, nummelinGapLaw_def,
      MeasureTheory.lintegral_map (measurable_of_countable _) hm_untop, ← hmean_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simpa using hEn_zero ν :
      P_ν {ω | ¬ splitRegenTime ω ≠ ⊤} = 0)] with ω hfin
    cases h : splitRegenTime ω with | top => exact absurd h hfin | coe _ => rfl
  let u₀ : ℕ → ℝ := fun n ↦ (((gap.map Nat.pred).countdownKernel ^ n) 0).real {0}
  let c : ℝ := δ * π.real C; have hu₀_lim : Tendsto u₀ atTop (𝓝 c) := by
    have h := gap.tendsto_countdownKernel_map_pred_pow_apply_zero hgap0 hgcd
    rwa [hgap_mean, inv_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
      ← measureReal_def] at h
  have hu₀_zero : u₀ 0 = 1 := by simp [u₀, Kernel.one_def, Kernel.id_apply, Measure.real]
  have hgap_pred (k : ℕ) :
      P_ν {ω | splitHitAux E ω = (k : WithTop ℕ)} = (gap.map Nat.pred) {k} := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
      nummelinGapLaw_apply]
    have hpre_eq : {ω | (splitRegenTime ω).untopD 0 ∈ Nat.pred ⁻¹' {k}} \
          {ω | splitRegenTime ω = ⊤} = {ω | splitHitAux E ω = (k : WithTop ℕ)} := by
      ext ω; simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hp, hfin⟩ ↦ ?_, fun hhk ↦ ?_⟩
      · obtain ⟨j, hj, hsr⟩ := splitRegenTime_eq_succ_of_splitHit_ne_top (hhit_ne_top hfin)
        rw [hsr] at hp; exact hj.symm.trans (congrArg _ hp)
      · have hsr : splitRegenTime ω = ((k + 1 : ℕ) : WithTop ℕ) := by
          rw [splitRegenTime_def]; exact congrArg (· + 1) hhk
        exact ⟨by rw [hsr]; rfl, by rw [hsr]; exact WithTop.coe_ne_top⟩
    rw [← hpre_eq, MeasureTheory.measure_sdiff_null (hEn_zero ν)]
  have hu_ν_eq (m : ℕ) : P_ν.real {ω | (ω m).2 = true} = u₀ (m + 1) := by
    induction m using Nat.strong_induction_on with | ind m ih =>
      rw [nummelin_first_hit_decomp hC hδ1 hmin ν m]; have hreal_cd :=
        congrArg ENNReal.toReal ((gap.map Nat.pred).countdownKernel_pow_succ_apply_zero m)
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
        at hreal_cd; simp only [ENNReal.toReal_mul] at hreal_cd; change u₀ (m + 1) = _ at hreal_cd
      rw [hreal_cd, Finset.sum_range_succ, add_comm (∑ x ∈ Finset.range m, _)]; congr 1
      · have hu0_def : (((gap.map Nat.pred).countdownKernel ^ 0) 0 {0}).toReal = u₀ 0 := rfl
        rw [Nat.sub_self, hu0_def, hu₀_zero, mul_one, measureReal_def, hgap_pred m]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_; have := Finset.mem_range.mp hk
        rw [ih (m - 1 - k) (by omega), show m - 1 - k + 1 = m - k by omega,
          measureReal_def, hgap_pred k]; rfl
  let p_hit (k : ℕ) : ℝ := P_μ.real {ω | splitHitAux E ω = (k : WithTop ℕ)}
  have hp_nonneg (k : ℕ) : 0 ≤ p_hit k := measureReal_nonneg; have hp_hasSum : HasSum p_hit 1 := by
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint {ω : ℕ → E × Bool | splitHitAux E ω = (i : WithTop ℕ)}
          {ω : ℕ → E × Bool | splitHitAux E ω = (j : WithTop ℕ)} :=
      fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (WithTop.coe_inj.mp (hi.symm.trans hj))
    have hiU : (⋃ k : ℕ, {ω : ℕ → E × Bool | splitHitAux E ω = (k : WithTop ℕ)}) =
        {ω | splitRegenTime ω = ⊤}ᶜ := by
      ext ω; simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_,
        fun hne ↦ let ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hhit_ne_top hne); ⟨k, hk.symm⟩⟩
      rw [splitRegenTime_def]; change splitHitAux E ω + 1 ≠ ⊤; rw [hk]; exact WithTop.coe_ne_top
    have hEn_m : MeasurableSet {ω : ℕ → E × Bool | splitRegenTime ω = ⊤} :=
      (measurableSet_singleton ⊤).preimage measurable_splitRegenTime
    have htsum_enn : ∑' k : ℕ, P_μ {ω | splitHitAux E ω = (k : WithTop ℕ)} = 1 := by
      rw [← measure_iUnion hdisj fun k ↦
          Filtration.le _ k _ (hhitE_st.measurableSet_eq_of_countable k),
        hiU, (prob_compl_eq_zero_iff hEn_m.compl).mp (by rw [compl_compl]; exact hEn_zero μ)]
    have hsum_real : Summable p_hit := ENNReal.summable_toReal (htsum_enn ▸ ENNReal.one_ne_top)
    rw [← show ∑' k : ℕ, p_hit k = 1 by
      dsimp only [p_hit, Measure.real]
      rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, htsum_enn, ENNReal.toReal_one]]
    exact hsum_real.hasSum
  have hu_μ_conv (m : ℕ) : P_μ.real {ω | (ω m).2 = true} =
      ∑ k ∈ Finset.range (m + 1), u₀ (m - k) * p_hit k := by
    rw [nummelin_first_hit_decomp hC hδ1 hmin μ m,
      Finset.sum_range_succ (fun k ↦ u₀ (m - k) * p_hit k) m,
      add_comm (∑ k ∈ Finset.range m, u₀ (m - k) * p_hit k)]
    refine congrArg₂ (· + ·) (by rw [Nat.sub_self, hu₀_zero, one_mul])
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    have := Finset.mem_range.mp hk
    rw [hu_ν_eq (m - 1 - k), show m - 1 - k + 1 = m - k by omega, mul_comm]
  have hc_nn : 0 ≤ c := mul_nonneg hδ.le measureReal_nonneg
  have hc_1 : c ≤ 1 := (mul_le_mul hδ1 (measureReal_le_one_of_prob π C) measureReal_nonneg
    zero_le_one).trans_eq (one_mul 1); rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_finset_conv_zero (d := fun n ↦ |u₀ n - c|) (g := p_hit) (M := 2)
    (fun _ ↦ abs_nonneg _) (fun n ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (measureReal_nonneg : 0 ≤ u₀ n), abs_of_nonneg hc_nn]
      linarith [measureReal_le_one_of_prob (((gap.map Nat.pred).countdownKernel ^ n) 0) {0},
        hc_1]))
    (by simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hu₀_lim)
    hp_nonneg hp_hasSum.summable
  have h2 : Tendsto (fun m : ℕ ↦ c * (1 - ∑ k ∈ Finset.range (m + 1), p_hit k)) atTop (𝓝 0) :=
    by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hp_hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul c)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using h1.add h2)
  rw [Real.norm_eq_abs, hu_μ_conv m, show (∑ k ∈ Finset.range (m + 1), u₀ (m - k) * p_hit k) - c =
      (∑ k ∈ Finset.range (m + 1), (u₀ (m - k) - c) * p_hit k) -
        c * (1 - ∑ k ∈ Finset.range (m + 1), p_hit k) by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring]
  exact (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg k)]))
    (by rw [abs_of_nonneg (mul_nonneg hc_nn (sub_nonneg.mpr
      ((hp_hasSum.summable.sum_le_tsum _ fun k _ ↦ hp_nonneg k).trans_eq hp_hasSum.tsum_eq)))]))

/-- **Nummelin–Orey Total-Variation Convergence Theorem** (`μ`-averaged form, Nummelin 1984;
Orey 1971). -/
theorem Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_comp_of_setGcd_eq_one
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hπ : κ.Invariant π)
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hπC : 0 < π C)
    (hgcd : have : IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin) :=
        isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
      Nat.setGcd {n : ℕ | 0 < nummelinGapLaw κ hC δ ν hmin {n}} = 1)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ μ) π) atTop (𝓝 0) := by
  have := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1; have := hmin.isProbabilityMeasure
  have hlp (ξ : Measure E) [IsProbabilityMeasure ξ] :
      IsProbabilityMeasure (nummelinLiftMeasure ξ hC δ) :=
    isProbabilityMeasure_nummelinLiftMeasure ξ hC hmin.eps_nonneg hδ1
  have := hlp ν; have := hlp π; have := hlp μ
  obtain ⟨hmean_eq, hEn_zero⟩ := nummelin_mean_and_never_zero hharris hπ hC hδ hδ1 hmin hπC
  let K := nummelinSplitKernel κ hC δ ν hmin
  let P_ν := markovChainLaw (nummelinLiftMeasure ν hC δ) K
  let P_π := markovChainLaw (nummelinLiftMeasure π hC δ) K
  let P_μ := markovChainLaw (nummelinLiftMeasure μ hC δ) K
  have hatom_π := stationary_split_atom_prob hπ hC hmin
  let c : ℝ := δ * π.real C; let u_μ (m : ℕ) : ℝ := P_μ.real {ω | (ω m).2 = true}
  have hu_μ_lim := nummelin_tendsto_atom_prob hC hδ hδ1 hmin hgcd hmean_eq hEn_zero μ
  have hlt_meas (r : ℕ) :
      MeasurableSet {w : ℕ → E × Bool | (r : WithTop ℕ) < splitRegenTime w} :=
    ((to_countable {t : WithTop ℕ | (r : WithTop ℕ) < t}).measurableSet).preimage
      measurable_splitRegenTime
  have htail_regen (ξ : Measure E) [IsProbabilityMeasure ξ] : have := hlp ξ
      Tendsto (fun n : ℕ ↦ (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real
        {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}) atTop (𝓝 0) := by
    have := hlp ξ; let T_ev (n : ℕ) : Set (ℕ → E × Bool) :=
      {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}
    have ht_enn := tendsto_measure_iInter_atTop
      (μ := markovChainLaw (nummelinLiftMeasure ξ hC δ) K)
      (s := T_ev) (fun n ↦ (hlt_meas (n + 1)).nullMeasurableSet)
      (fun _ _ hij _ hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.succ_le_succ hij)) hω)
      ⟨0, measure_ne_top _ _⟩
    have hInter_eq : (⋂ n : ℕ, T_ev n) = {ω | splitRegenTime ω = ⊤} := by
      ext ω; simp only [T_ev, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hall ↦ Classical.byContradiction fun hne ↦ ?_,
        fun htop n ↦ by rw [htop]; exact WithTop.coe_lt_top _⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      exact not_lt_of_ge (hr ▸ WithTop.coe_le_coe.mpr (Nat.le_succ r)) (hall r)
    rw [hInter_eq, hEn_zero ξ] at ht_enn
    exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_enn
  let g_u (r : ℕ) : ℝ := P_ν.real {w | (r : WithTop ℕ) < splitRegenTime w}
  have hgu_sum : Summable g_u := ENNReal.summable_toReal <| by
    have hu := nummelinExcursionMeasure_univ κ hC δ ν hmin
    rw [nummelinExcursionMeasure_apply κ hC δ ν hmin MeasurableSet.univ] at hu
    simp_rw [mem_univ, and_true] at hu; exact (hu.trans hmean_eq).trans_lt (ENNReal.inv_lt_top.mpr
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hπC.ne')) |>.ne
  have hc_nn : 0 ≤ c := mul_nonneg hδ.le measureReal_nonneg
  have hc_1 : c ≤ 1 := (mul_le_mul hδ1 (measureReal_le_one_of_prob π C) measureReal_nonneg
    zero_le_one).trans_eq (one_mul 1)
  have hconv_err := tendsto_finset_conv_zero (d := fun n ↦ |u_μ n - c|) (g := g_u) (M := 2)
    (fun _ ↦ abs_nonneg _) (fun n ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (measureReal_nonneg : 0 ≤ u_μ n), abs_of_nonneg hc_nn]
      linarith [measureReal_le_one_of_prob P_μ {ω | (ω n).2 = true}, hc_1]))
    (by simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hu_μ_lim)
    (fun _ ↦ measureReal_nonneg) hgu_sum
  suffices hsucc : Tendsto (fun n : ℕ ↦ tvDist ((κ ^ (n + 1)) ∘ₘ μ) π) atTop (𝓝 0) by
    rwa [← tendsto_add_atTop_iff_nat 1]
  let B_err (n : ℕ) : ℝ := P_μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} +
    P_π.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} +
    ∑ r ∈ Finset.range (n + 1), |u_μ (n - r) - c| * g_u r
  have hB_lim : Tendsto (fun n : ℕ ↦ 2 * B_err n) atTop (𝓝 0) := by
    have h0 := ((htail_regen μ).add (htail_regen π)).add hconv_err
    rw [add_zero, add_zero] at h0; simpa only [mul_zero] using h0.const_mul 2
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hB_lim
  have hB_nn : 0 ≤ B_err n := add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) measureReal_nonneg)
  let proj_fst : (ℕ → E × Bool) → (ℕ → E) := fun ω k ↦ (ω k).1
  have hproj_m : Measurable proj_fst :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hev_le : etvDist ((κ ^ (n + 1)) ∘ₘ μ) π ≤ 2 * ENNReal.ofReal (B_err n) := by
    rw [etvDist_le_two_mul_iff (by simp [measure_univ])]; intro S_set hSm
    have hm_eval (ξ : Measure E) [IsProbabilityMeasure ξ] : have := hlp ξ
        ((κ ^ (n + 1)) ∘ₘ ξ).real S_set =
          (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real {ω | (ω (n + 1)).1 ∈ S_set} := by
      have := hlp ξ; have hev_n := measurable_pi_apply (a := n + 1) (X := fun _ ↦ E)
      rw [← Measure.markovChainLaw_map_eval, measureReal_def, Measure.map_apply hev_n hSm,
        ← markovChainLaw_nummelinSplitKernel_map_fst κ hC hδ1 hmin ξ,
        Measure.map_apply hproj_m (hSm.preimage hev_n), ← measureReal_def]; rfl
    have hreal_decomp (ξ : Measure E) [IsProbabilityMeasure ξ] : have := hlp ξ
        (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real {ω | (ω (n + 1)).1 ∈ S_set} =
          (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real
            {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧ (ω (n + 1)).1 ∈ S_set} +
          ∑ r ∈ Finset.range (n + 1),
            (markovChainLaw (nummelinLiftMeasure ξ hC δ) K).real {ω | (ω (n - r)).2 = true} *
            P_ν.real {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set} := by
      have := hlp ξ; have henn := congrArg ENNReal.toReal
        (nummelin_last_regen_decomp hC hδ1 hmin n hSm ξ)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ ↦
            ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_sum
        fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)] at henn
      simpa only [ENNReal.toReal_mul, ← measureReal_def] using henn
    have hπ_eq : P_π.real {ω | (ω (n + 1)).1 ∈ S_set} =
        P_π.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧ (ω (n + 1)).1 ∈ S_set} +
        ∑ r ∈ Finset.range (n + 1), c *
          P_ν.real {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set} :=
      (hreal_decomp π).trans (congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦ by
        rw [measureReal_def, hatom_π, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
          ← measureReal_def]))
    have hdiff : ((κ ^ (n + 1)) ∘ₘ μ).real S_set - π.real S_set ≤ B_err n := by
      rw [hm_eval μ, (by rw [hπ.pow_comp] : ((κ ^ (n + 1)) ∘ₘ π).real S_set = π.real S_set
          ).symm.trans (hm_eval π), hreal_decomp μ, hπ_eq]
      have he0_μ : P_μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧
            (ω (n + 1)).1 ∈ S_set} ≤
          P_μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} :=
        measureReal_mono fun _ h ↦ h.1
      have hsum_diff : (∑ r ∈ Finset.range (n + 1), u_μ (n - r) *
            P_ν.real {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set}) -
          (∑ r ∈ Finset.range (n + 1), c *
            P_ν.real {w | (r : WithTop ℕ) < splitRegenTime w ∧ (w r).1 ∈ S_set}) ≤
          ∑ r ∈ Finset.range (n + 1), |u_μ (n - r) - c| * g_u r := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun r _ ↦ ?_; rw [← sub_mul]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
          (mul_le_mul_of_nonneg_left (measureReal_mono fun _ h ↦ h.1) (abs_nonneg _))
      dsimp only [B_err, u_μ, c] at he0_μ hsum_diff ⊢; linarith [measureReal_nonneg (μ := P_π)
        (s := {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧ (ω (n + 1)).1 ∈ S_set}),
        measureReal_nonneg (μ := P_π) (s := {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω})]
    calc ((κ ^ (n + 1)) ∘ₘ μ) S_set = ENNReal.ofReal (((κ ^ (n + 1)) ∘ₘ μ).real S_set) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (π.real S_set + B_err n) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = π S_set + ENNReal.ofReal (B_err n) := by
          rw [ENNReal.ofReal_add measureReal_nonneg hB_nn, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [tvDist]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hev_le).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hB_nn])

/-- **Nummelin–Orey Total-Variation Convergence Theorem** (pointwise form). -/
theorem Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_of_setGcd_eq_one
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hπ : κ.Invariant π)
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (hπC : 0 < π C)
    (hgcd : have : IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin) :=
        isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
      Nat.setGcd {n : ℕ | 0 < nummelinGapLaw κ hC δ ν hmin {n}} = 1) (x : E) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0) := by
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using
    hharris.tendsto_tvDist_pow_comp_of_setGcd_eq_one hπ hC hδ hδ1 hmin hπC hgcd (Measure.dirac x)

/-- **Nummelin–Orey Total-Variation Convergence Theorem (`0 < ν C`, `μ`-averaged form)**. -/
theorem Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_comp_of_smallSet_pos
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hπ : κ.Invariant π)
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    (hπC : 0 < π C) (hνC : 0 < ν C) (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ μ) π) atTop (𝓝 0) :=
  hharris.tendsto_tvDist_pow_comp_of_setGcd_eq_one hπ hC hδ hδ1 hmin hπC
    (setGcd_nummelinGapLaw_eq_one_of_pos hC hδ hδ1 hmin hνC) μ

/-- **Nummelin–Orey Total-Variation Convergence Theorem (`0 < ν C`, pointwise form)**. -/
theorem Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_of_smallSet_pos
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hπ : κ.Invariant π)
    {C : Set E} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure E} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    (hπC : 0 < π C) (hνC : 0 < ν C) (x : E) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0) :=
  hharris.tendsto_tvDist_pow_of_setGcd_eq_one hπ hC hδ hδ1 hmin hπC
    (setGcd_nummelinGapLaw_eq_one_of_pos hC hδ hδ1 hmin hνC) x
end NummelinOreyTV
end ProbabilityTheory

