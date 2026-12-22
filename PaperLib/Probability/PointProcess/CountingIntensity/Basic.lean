module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.SpecificEntropy
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Orderly Counting Processes, Stochastic Intensities, and Poisson Compensator Martingales

Connects half-line point processes to filtrations and martingales: orderly jump sequences and
stopping-time counting processes, Doob–Meyer stochastic intensities with compensator uniqueness,
natural restriction filtrations, and linear and quadratic compensator martingales for inhomogeneous
Poisson random measures.

## Main declarations

- `ProbabilityTheory.IsOrderlyJumpSeq`, `ProbabilityTheory.epochCount`,
  `ProbabilityTheory.IsAdaptedStoppingSeq`, `ProbabilityTheory.seqCountingProcess`,
  `ProbabilityTheory.integratedIntensity`, `ProbabilityTheory.compensatedCount`,
  `ProbabilityTheory.IsStochasticIntensity`, `ProbabilityTheory.poissonRestrictionFiltration`
- `TauCeti.Probability.IsPoissonRandomMeasure.martingale_measureReal_Ioc_sub`,
  `TauCeti.Probability.IsPoissonRandomMeasure.martingale_sq_measureReal_Ioc_sub`,
  `TauCeti.Probability.IsPoissonRandomMeasure.isStochasticIntensity_withDensity`,
  `TauCeti.Probability.IsPoissonRandomMeasure.martingale_sq_compensatedCount_withDensity`
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma martingale_of_nonpos_ae_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ m} {X : ℝ → Ω → ℝ} (hadap : StronglyAdapted ℱ X)
    (hzero : ∀ r ≤ 0, X r =ᵐ[P] 0) (hstep : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → P[X t | ℱ s] =ᵐ[P] X s) :
    Martingale X ℱ P := ⟨hadap, fun {s t} hst ↦ by
  rcases le_or_gt t 0 with ht | ht
  · exact (condExp_congr_ae (hzero t ht)).trans
      ((EventuallyEq.of_eq condExp_zero).trans (hzero s (hst.trans ht)).symm)
  · rcases le_or_gt 0 s with hs | hs; · exact hstep hs hst
    exact (condExp_condExp_of_le (ℱ.mono hs.le) (ℱ.le 0)).symm.trans <|
      (condExp_congr_ae (hstep le_rfl ht.le)).trans <| (condExp_congr_ae (hzero 0 le_rfl)).trans <|
      (EventuallyEq.of_eq condExp_zero).trans (hzero s hs.le).symm⟩

private lemma martingale_of_centered_indep_inc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {X : ℝ → Ω → ℝ} (hadap : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hzero : ∀ r ≤ 0, X r =ᵐ[P] 0)
    (hinc : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∃ (mY : MeasurableSpace Ω) (Y : Ω → ℝ), mY ≤ m ∧
      Indep mY (ℱ s) P ∧ StronglyMeasurable[mY] Y ∧ Integrable Y P ∧
      (∫ ω, Y ω ∂P = 0) ∧ X t =ᵐ[P] X s + Y) : Martingale X ℱ P :=
  martingale_of_nonpos_ae_zero hadap hzero fun s t hs hst ↦ by
    obtain ⟨mY, Y, hmY, hind, hY_sm, hY_int, hY_mean, hXY⟩ := hinc hs hst
    have hXs := condExp_of_stronglyMeasurable (ℱ.le s) (hadap s) (hint s)
    have hY_cond : P[Y | ℱ s] =ᵐ[P] 0 :=
      (condExp_indep_eq hmY (ℱ.le s) hY_sm hind).trans (by rw [hY_mean]; rfl)
    filter_upwards [(condExp_congr_ae hXY).trans (condExp_add (hint s) hY_int (ℱ s)),
      hY_cond] with ω h1 h2
    rw [h1, Pi.add_apply, hXs, h2, Pi.zero_apply, add_zero]

private lemma setIntegral_Ioc_sub {r₀ : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hint : IntegrableOn r₀ (Ioc 0 t)) :
    (∫ u in Ioc 0 t, r₀ u) - (∫ u in Ioc 0 s, r₀ u) = ∫ u in Ioc s t, r₀ u := by
  rw [← Ioc_union_Ioc_eq_Ioc hs hst, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hint.mono_set (Ioc_subset_Ioc_right hst))
    (hint.mono_set (Ioc_subset_Ioc_left hs)), add_sub_cancel_left]

private lemma hasLaw_cast_memLp_and_mean {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {X : Ω → ℝ} {r : ℝ≥0} (hlaw : HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P₀)
    (p : ℝ≥0) : MemLp X p P₀ ∧ ∫ ω, X ω ∂P₀ = (r : ℝ) := by
  have hm := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r p; rw [← hlaw.map_eq] at hm
  exact ⟨(memLp_map_measure_iff hm.aestronglyMeasurable hlaw.aemeasurable).mp hm,
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw⟩

namespace ProbabilityTheory
section OrderlyJumpCounting
/-- Orderly jump sequence `τ : ℕ → ℝ`: `0 ≤ τ 0`, `StrictMono τ`, and `Tendsto τ atTop atTop`. -/
def IsOrderlyJumpSeq (τ : ℕ → ℝ) : Prop := 0 ≤ τ 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop

/-- Defining equation for `IsOrderlyJumpSeq`. -/
theorem isOrderlyJumpSeq_def (τ : ℕ → ℝ) :
    IsOrderlyJumpSeq τ = (0 ≤ τ 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop) := rfl

/-- Characterization of an orderly jump sequence `τ`. -/
@[simp, grind =] theorem isOrderlyJumpSeq_iff {τ : ℕ → ℝ} :
    IsOrderlyJumpSeq τ ↔ 0 ≤ τ 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop := Iff.rfl

/-- Initial epoch non-negativity `0 ≤ τ 0` for an orderly jump sequence `τ`. -/
theorem IsOrderlyJumpSeq.zero_nonneg {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) : 0 ≤ τ 0 := hτ.1

/-- Strict monotonicity of an orderly jump sequence `τ`. -/
theorem IsOrderlyJumpSeq.strictMono {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) : StrictMono τ := hτ.2.1

/-- Every epoch `τ n` of an orderly jump sequence `τ` is non-negative. -/
theorem IsOrderlyJumpSeq.nonneg {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (n : ℕ) : 0 ≤ τ n :=
  hτ.zero_nonneg.trans (hτ.strictMono.monotone (Nat.zero_le n))

/-- Divergence `τ n → +∞` as `n → ∞` for an orderly jump sequence `τ`. -/
theorem IsOrderlyJumpSeq.tendsto_atTop {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) :
    Tendsto τ atTop atTop := hτ.2.2

/-- For an orderly jump sequence `τ` and any `t ∈ ℝ`, eventually `t < τ n`. -/
theorem IsOrderlyJumpSeq.exists_forall_gt {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (t : ℝ) :
    ∃ M : ℕ, ∀ n ≥ M, t < τ n := by
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp hτ.tendsto_atTop) (t + 1)
  exact ⟨M, fun n hn ↦ (by linarith [hM M le_rfl] : t < τ M).trans_le (hτ.strictMono.monotone hn)⟩

private lemma IsOrderlyJumpSeq.bddAbove_succ_set {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (t : ℝ) :
    BddAbove {k : ℕ | ∃ n : ℕ, τ n ≤ t ∧ k = n + 1} := by
  obtain ⟨M, hM⟩ := hτ.exists_forall_gt t; refine ⟨M, fun k ⟨n, hn, hk⟩ ↦ ?_⟩; subst hk
  by_contra hgt; push Not at hgt; exact (hM n (Nat.le_of_lt_succ hgt)).not_ge hn

/-- Positive witness: `n ↦ (n : ℝ)` is an orderly jump sequence. -/
theorem exists_isOrderlyJumpSeq : ∃ τ : ℕ → ℝ, IsOrderlyJumpSeq τ :=
  ⟨fun n ↦ (n : ℝ), by simp, Nat.strictMono_cast, tendsto_natCast_atTop_atTop⟩

/-- Negative witness: `n ↦ 1 - 1 / ((n : ℝ) + 1)` is bounded, hence not an orderly jump sequence. -/
theorem exists_not_isOrderlyJumpSeq : ∃ τ : ℕ → ℝ, ¬ IsOrderlyJumpSeq τ :=
  ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 1), fun h ↦ by
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h.tendsto_atTop) 1
    linarith [hN N le_rfl, sub_lt_self (1 : ℝ) (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))]⟩

/-- Epoch counting function `N_τ(t) = sup {n + 1 : τ n ≤ t}` in `ℕ` (`sup ∅ = 0`). -/
def epochCount (τ : ℕ → ℝ) (t : ℝ) : ℕ := sSup {k : ℕ | ∃ n : ℕ, τ n ≤ t ∧ k = n + 1}

/-- Defining equation for `epochCount` as a function of time `t`. -/
theorem epochCount_def (τ : ℕ → ℝ) :
    epochCount τ = fun t ↦ sSup {k : ℕ | ∃ n : ℕ, τ n ≤ t ∧ k = n + 1} := rfl

/-- Pointwise evaluation of `epochCount τ` at time `t`. -/
@[simp, grind =] theorem epochCount_apply (τ : ℕ → ℝ) (t : ℝ) :
    epochCount τ t = sSup {k : ℕ | ∃ n : ℕ, τ n ≤ t ∧ k = n + 1} := rfl

/-- Lower Galois correspondence for orderly `τ`: `n + 1 ≤ epochCount τ t ↔ τ n ≤ t`. -/
theorem add_one_le_epochCount_iff {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (n : ℕ) (t : ℝ) :
    n + 1 ≤ epochCount τ t ↔ τ n ≤ t := by
  rw [epochCount_apply]
  refine ⟨fun hle ↦ ?_, fun h ↦ le_csSup (hτ.bddAbove_succ_set t) ⟨n, h, rfl⟩⟩
  have hne : {k : ℕ | ∃ m : ℕ, τ m ≤ t ∧ k = m + 1}.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty.mp he, sSup_empty, Nat.bot_eq_zero] at hle
    omega
  obtain ⟨m, hm_le, _⟩ := Nat.sSup_mem hne (hτ.bddAbove_succ_set t)
  exact (hτ.strictMono.monotone (by omega : n ≤ m)).trans hm_le

/-- Upper Galois correspondence for orderly `τ`: `epochCount τ t ≤ n ↔ t < τ n`. -/
theorem epochCount_le_iff_lt {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (n : ℕ) (t : ℝ) :
    epochCount τ t ≤ n ↔ t < τ n := by
  rw [← not_lt, ← Nat.add_one_le_iff, add_one_le_epochCount_iff hτ, not_le]

/-- Zero-count characterization for orderly `τ`: `epochCount τ t = 0 ↔ t < τ 0`. -/
@[grind =] theorem epochCount_eq_zero_iff {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (t : ℝ) :
    epochCount τ t = 0 ↔ t < τ 0 := by rw [← Nat.le_zero, epochCount_le_iff_lt hτ 0 t]

/-- If `0 < τ 0` for an orderly jump sequence `τ`, then `epochCount τ 0 = 0`. -/
theorem epochCount_zero_of_pos {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) :
    epochCount τ 0 = 0 := (epochCount_eq_zero_iff hτ 0).mpr hτ0

/-- Monotonicity of `epochCount τ` on `ℝ` for an orderly jump sequence `τ`. -/
theorem epochCount_mono {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) : Monotone (epochCount τ) := by
  intro s t hst; rcases eq_or_ne (epochCount τ s) 0 with h0 | hpos; · omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  exact hm ▸ (add_one_le_epochCount_iff hτ m t).mpr
    (((add_one_le_epochCount_iff hτ m s).mp (hm ▸ le_rfl)).trans hst)

/-- Right-continuity of `epochCount τ` at every `t ∈ ℝ` for an orderly jump sequence `τ`. -/
theorem continuousWithinAt_Ici_epochCount {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (t : ℝ) :
    ContinuousWithinAt (epochCount τ) (Ici t) t := by
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds ((epochCount_le_iff_lt hτ _ t).mp le_rfl)] with s hs hts
  exact le_antisymm ((epochCount_le_iff_lt hτ _ s).mpr hs) (epochCount_mono hτ hts)

/-- Left-hand unit-jump bound for an orderly jump sequence `τ` at `t ∈ ℝ`. -/
theorem exists_unit_jump_epochCount {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (t : ℝ) :
    ∃ δ > 0, ∀ s, t - δ < s → s < t → epochCount τ t - epochCount τ s ≤ 1 := by
  cases hk : epochCount τ t with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ ↦ by omega⟩
  | succ m =>
    rcases lt_or_eq_of_le ((add_one_le_epochCount_iff hτ m t).mp (by omega)) with hlt | rfl
    · exact ⟨t - τ m, sub_pos.mpr hlt, fun s hs _ ↦ by
        have := (add_one_le_epochCount_iff hτ m s).mpr (by linarith); omega⟩
    · cases m with
      | zero => exact ⟨1, zero_lt_one, fun _ _ _ ↦ by omega⟩
      | succ j => exact ⟨τ (j + 1) - τ j, sub_pos.mpr (hτ.strictMono (Nat.lt_succ_self j)),
          fun s hs _ ↦ by have := (add_one_le_epochCount_iff hτ j s).mpr (by linarith); omega⟩
end OrderlyJumpCounting

section AdaptedStoppingCounting
variable {Ω : Type*}
/-- Adapted stopping-time sequence: `{ω | τ n ω ≤ t}` is `ℱ t`-measurable for all `n, t`. -/
def IsAdaptedStoppingSeq {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m) (τ : ℕ → Ω → ℝ) : Prop :=
  ∀ n t, MeasurableSet[ℱ t] {ω | τ n ω ≤ t}

/-- Defining equation for `IsAdaptedStoppingSeq`. -/
theorem isAdaptedStoppingSeq_def {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m) (τ : ℕ → Ω → ℝ) :
    IsAdaptedStoppingSeq ℱ τ = ∀ n t, MeasurableSet[ℱ t] {ω | τ n ω ≤ t} := rfl

/-- Characterization of an `ℱ`-adapted stopping-time sequence `τ`. -/
@[simp, grind =] theorem isAdaptedStoppingSeq_iff {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {τ : ℕ → Ω → ℝ} : IsAdaptedStoppingSeq ℱ τ ↔ ∀ n t, MeasurableSet[ℱ t] {ω | τ n ω ≤ t} :=
  Iff.rfl

/-- Positive witness on `ℝ`: a non-constant orderly jump sequence adapted to the top filtration. -/
theorem exists_isAdaptedStoppingSeq : ∃ (ℱ : Filtration ℝ Real.measurableSpace) (τ : ℕ → ℝ → ℝ),
    (∀ ω, IsOrderlyJumpSeq fun n ↦ τ n ω) ∧ (∃ x y, τ 0 x ≠ τ 0 y) ∧ IsAdaptedStoppingSeq ℱ τ := by
  refine ⟨⊤, fun n ω ↦ max ω 0 + (n : ℝ), fun ω ↦ ⟨by simp, fun a b h ↦ by
    linarith [Nat.cast_lt (α := ℝ).mpr h], Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩,
    ⟨1, 2, by norm_num⟩, fun n t ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_natCast_atTop_atTop b
    exact ⟨N, fun k hk ↦ by linarith [hN k hk, le_max_right ω 0]⟩
  · change MeasurableSet ((fun ω : ℝ ↦ max ω 0 + (n : ℝ)) ⁻¹' Iic t)
    exact ((measurable_id.max measurable_const).add measurable_const) measurableSet_Iic

/-- Negative witness on `ℝ`: Borel-measurable maps failing adaptedness to the bottom filtration. -/
theorem exists_not_isAdaptedStoppingSeq : ∃ (ℱ : Filtration ℝ Real.measurableSpace) (τ : ℕ → ℝ → ℝ),
    (∀ n, Measurable (τ n)) ∧ ¬ IsAdaptedStoppingSeq ℱ τ := by
  refine ⟨⊥, fun _ ω ↦ ω, fun _ ↦ measurable_id, fun h ↦ ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp (h 0 0) with he | hu
  · exact Set.eq_empty_iff_forall_notMem.mp he 0 (le_rfl : (0 : ℝ) ≤ 0)
  · exact absurd (Set.eq_univ_iff_forall.mp hu 1 : (1 : ℝ) ≤ 0) (by norm_num)

/-- Sequential counting process `N_t(ω) = ∑' n : ℕ, 1_{[τ_n(ω), ∞)}(t)`. -/
def seqCountingProcess (τ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' n : ℕ, (Ici (τ n ω)).indicator (1 : ℝ → ℝ) t

/-- Defining equation for `seqCountingProcess` as a stochastic process `(t, ω) ↦ N_t(ω)`. -/
theorem seqCountingProcess_def (τ : ℕ → Ω → ℝ) :
    seqCountingProcess τ = fun t ω ↦ ∑' n : ℕ, (Ici (τ n ω)).indicator (1 : ℝ → ℝ) t := rfl

/-- Pointwise evaluation of `seqCountingProcess τ` at time `t` and outcome `ω`. -/
@[simp, grind =] theorem seqCountingProcess_apply (τ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    seqCountingProcess τ t ω = ∑' n : ℕ, (Ici (τ n ω)).indicator (1 : ℝ → ℝ) t := rfl

/-- Local finite-sum truncation of `seqCountingProcess` when `τ n ω > t` for all `n ≥ M`. -/
theorem seqCountingProcess_eq_sum_range_of_gt {τ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω} {M : ℕ}
    (hM : ∀ n ≥ M, t < τ n ω) : seqCountingProcess τ t ω =
      ∑ n ∈ Finset.range M, ({ω' : Ω | τ n ω' ≤ t}.indicator (1 : Ω → ℝ) ω) := by
  rw [seqCountingProcess_apply, tsum_eq_sum (s := Finset.range M)]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_; by_cases h : τ n ω ≤ t <;> simp [Set.indicator, h]
  · intro n hn
    exact Set.indicator_of_notMem (not_le.mpr (hM n (not_lt.mp (Finset.mem_range.not.mp hn)))) _

/-- Along any orderly jump trajectory `n ↦ τ n ω`, `seqCountingProcess` agrees with `epochCount`. -/
theorem seqCountingProcess_eq_epochCount {τ : ℕ → Ω → ℝ} {ω : Ω}
    (hτ : IsOrderlyJumpSeq fun n ↦ τ n ω) (t : ℝ) :
    seqCountingProcess τ t ω = (epochCount (fun n ↦ τ n ω) t : ℝ) := by
  let k := epochCount (fun n ↦ τ n ω) t
  rw [seqCountingProcess_eq_sum_range_of_gt fun n hn ↦
    ((epochCount_le_iff_lt hτ k t).mp le_rfl).trans_le (hτ.strictMono.monotone hn)]
  have h1 (n : ℕ) (hn : n ∈ Finset.range k) : ({ω' : Ω | τ n ω' ≤ t}.indicator (1 : Ω → ℝ) ω) = 1 :=
    Set.indicator_of_mem
      ((add_one_le_epochCount_iff hτ n t).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) _
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Adaptedness of `seqCountingProcess τ` for `ℱ`-adapted `τ` locally finite in time. -/
theorem IsAdaptedStoppingSeq.adapted_seqCountingProcess {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {τ : ℕ → Ω → ℝ} (hτ : IsAdaptedStoppingSeq ℱ τ)
    (hloc : ∀ t ω, ∃ M : ℕ, ∀ n ≥ M, t < τ n ω) : Adapted ℱ (seqCountingProcess τ) := by
  intro t; let : MeasurableSpace Ω := ℱ t; refine measurable_of_tendsto_metrizable'
    (f := fun M ω ↦ ∑ n ∈ Finset.range M, ({ω' : Ω | τ n ω' ≤ t}.indicator (1 : Ω → ℝ) ω))
    atTop (fun M ↦ Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (hτ n t))
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨M, hM⟩ := hloc t ω; exact tendsto_atTop_of_eventually_const (i₀ := M) fun K hK ↦
    (seqCountingProcess_eq_sum_range_of_gt fun n hn ↦ hM n (hK.trans hn)).symm

/-- Strong adaptedness of `seqCountingProcess τ` for `ℱ`-adapted `τ` locally finite in time. -/
theorem IsAdaptedStoppingSeq.stronglyAdapted_seqCountingProcess {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {τ : ℕ → Ω → ℝ} (hτ : IsAdaptedStoppingSeq ℱ τ)
    (hloc : ∀ t ω, ∃ M : ℕ, ∀ n ≥ M, t < τ n ω) : StronglyAdapted ℱ (seqCountingProcess τ) :=
  (hτ.adapted_seqCountingProcess hloc).stronglyAdapted
end AdaptedStoppingCounting

section StochasticIntensity
variable {Ω : Type*}
/-- Integrated intensity `Λ_t(ω) = ∫ s in Ioc 0 t, r s ω` on `(0, t]`. -/
def integratedIntensity (r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := ∫ s in Ioc 0 t, r s ω

/-- Defining equation for `integratedIntensity` as a stochastic process. -/
theorem integratedIntensity_def (r : ℝ → Ω → ℝ) :
    integratedIntensity r = fun t ω ↦ ∫ s in Ioc 0 t, r s ω := rfl

/-- Pointwise evaluation of `integratedIntensity r` at time `t` and outcome `ω`. -/
@[simp, grind =] theorem integratedIntensity_apply (r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    integratedIntensity r t ω = ∫ s in Ioc 0 t, r s ω := rfl

/-- For `t ≤ 0`, `integratedIntensity r t ω` vanishes because `(0, t] = ∅`. -/
theorem integratedIntensity_eq_zero_of_nonpos (r : ℝ → Ω → ℝ) {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    integratedIntensity r t ω = 0 := by simp [Ioc_eq_empty (not_lt.mpr ht)]

/-- At `t = 0`, `integratedIntensity r 0 ω = 0`. -/
@[grind =] theorem integratedIntensity_zero (r : ℝ → Ω → ℝ) (ω : Ω) :
    integratedIntensity r 0 ω = 0 := integratedIntensity_eq_zero_of_nonpos r le_rfl ω

/-- The difference of two integrated intensities vanishes on `(-∞, 0]`. -/
theorem integratedIntensity_sub_eq_zero_of_nonpos (r₁ r₂ : ℝ → Ω → ℝ) {t : ℝ} (ht : t ≤ 0) :
    (integratedIntensity r₁ - integratedIntensity r₂) t = 0 := by
  ext ω; simp [Ioc_eq_empty (not_lt.mpr ht)]

/-- Pathwise interval splitting `Λ_t(ω) - Λ_s(ω) = ∫ u in Ioc s t, r u ω` for `0 ≤ s ≤ t`. -/
theorem integratedIntensity_sub_eq_setIntegral_Ioc {r : ℝ → Ω → ℝ} {s t : ℝ} {ω : Ω} (hs : 0 ≤ s)
    (hst : s ≤ t) (hint : IntegrableOn (fun u ↦ r u ω) (Ioc 0 t)) :
    integratedIntensity r t ω - integratedIntensity r s ω = ∫ u in Ioc s t, r u ω :=
  setIntegral_Ioc_sub hs hst hint

/-- Compensated counting process `compensatedCount N r t ω = N t ω - integratedIntensity r t ω`. -/
def compensatedCount (N r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := N t ω - integratedIntensity r t ω

/-- Defining equation for `compensatedCount` as a stochastic process. -/
theorem compensatedCount_def (N r : ℝ → Ω → ℝ) :
    compensatedCount N r = fun t ω ↦ N t ω - integratedIntensity r t ω := rfl

/-- Pointwise evaluation of `compensatedCount N r` at time `t` and outcome `ω`. -/
@[simp, grind =] theorem compensatedCount_apply (N r : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    compensatedCount N r t ω = N t ω - integratedIntensity r t ω := rfl

/-- At `t = 0`, `compensatedCount N r 0 ω = N 0 ω`. -/
@[grind =] theorem compensatedCount_zero (N r : ℝ → Ω → ℝ) (ω : Ω) :
    compensatedCount N r 0 ω = N 0 ω := by simp

/-- `(ℱ, P)`-stochastic intensity of `N`: non-negative locally integrable `r` with adapted
integrable `integratedIntensity r` and `(ℱ, P)`-martingale `compensatedCount N r`. -/
def IsStochasticIntensity {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m) (P : Measure Ω)
    (N r : ℝ → Ω → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ ω, 0 ≤ r t ω) ∧ (∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Ioc 0 t)) ∧
    Adapted ℱ (integratedIntensity r) ∧ (∀ t, Integrable (integratedIntensity r t) P) ∧
    Martingale (compensatedCount N r) ℱ P

/-- Defining equation for `IsStochasticIntensity`. -/
theorem isStochasticIntensity_def {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m) (P : Measure Ω)
    (N r : ℝ → Ω → ℝ) : IsStochasticIntensity ℱ P N r =
      ((∀ t ≥ 0, ∀ ω, 0 ≤ r t ω) ∧ (∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Ioc 0 t)) ∧
      Adapted ℱ (integratedIntensity r) ∧ (∀ t, Integrable (integratedIntensity r t) P) ∧
      Martingale (compensatedCount N r) ℱ P) := rfl

/-- Characterization of an `(ℱ, P)`-stochastic intensity `r` for `N`. -/
@[simp, grind =] theorem isStochasticIntensity_iff {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {P : Measure Ω} {N r : ℝ → Ω → ℝ} : IsStochasticIntensity ℱ P N r ↔
      (∀ t ≥ 0, ∀ ω, 0 ≤ r t ω) ∧ (∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Ioc 0 t)) ∧
      Adapted ℱ (integratedIntensity r) ∧ (∀ t, Integrable (integratedIntensity r t) P) ∧
      Martingale (compensatedCount N r) ℱ P := Iff.rfl

namespace IsStochasticIntensity
variable {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m} {P : Measure Ω} {N r : ℝ → Ω → ℝ}
/-- Pointwise non-negativity `0 ≤ r t ω` for `t ≥ 0` under `IsStochasticIntensity`. -/
theorem nonneg (hr : IsStochasticIntensity ℱ P N r) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : 0 ≤ r t ω :=
  hr.1 t ht ω

/-- Pathwise Lebesgue integrability of `s ↦ r s ω` on `(0, t]` for `t ≥ 0`. -/
theorem integrableOn_Ioc (hr : IsStochasticIntensity ℱ P N r) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    IntegrableOn (fun s ↦ r s ω) (Ioc 0 t) := hr.2.1 t ht ω

/-- Pathwise Lebesgue integrability of `u ↦ r u ω` on `(s, t]` for `0 ≤ s ≤ t`. -/
theorem integrableOn_Ioc_of_nonneg (hr : IsStochasticIntensity ℱ P N r) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ω : Ω) : IntegrableOn (fun u ↦ r u ω) (Ioc s t) :=
  (hr.integrableOn_Ioc (hs.trans hst) ω).mono_set (Ioc_subset_Ioc_left hs)

/-- Filtration adaptedness of `integratedIntensity r` under `IsStochasticIntensity`. -/
theorem adapted_integratedIntensity (hr : IsStochasticIntensity ℱ P N r) :
    Adapted ℱ (integratedIntensity r) := hr.2.2.1

/-- Strong adaptedness of `integratedIntensity r` under `IsStochasticIntensity`. -/
theorem stronglyAdapted_integratedIntensity (hr : IsStochasticIntensity ℱ P N r) :
    StronglyAdapted ℱ (integratedIntensity r) := hr.adapted_integratedIntensity.stronglyAdapted

/-- `P`-integrability of `integratedIntensity r t` for every `t ∈ ℝ`. -/
theorem integrable_integratedIntensity (hr : IsStochasticIntensity ℱ P N r) (t : ℝ) :
    Integrable (integratedIntensity r t) P := hr.2.2.2.1 t

/-- Martingale property of `compensatedCount N r` under `IsStochasticIntensity`. -/
theorem martingale_compensatedCount (hr : IsStochasticIntensity ℱ P N r) :
    Martingale (compensatedCount N r) ℱ P := hr.2.2.2.2

/-- `P`-integrability of `N t` for every `t ∈ ℝ` when `N` admits a stochastic intensity. -/
theorem integrable_process (hr : IsStochasticIntensity ℱ P N r) (t : ℝ) : Integrable (N t) P :=
  (show N t = compensatedCount N r t + integratedIntensity r t by ext ω; simp) ▸
    (hr.martingale_compensatedCount.integrable t).add (hr.integrable_integratedIntensity t)

/-- Strong adaptedness of `N` when `N` admits an `(ℱ, P)`-stochastic intensity. -/
theorem stronglyAdapted_process (hr : IsStochasticIntensity ℱ P N r) : StronglyAdapted ℱ N :=
  (show N = compensatedCount N r + integratedIntensity r by ext t ω; simp) ▸
    hr.martingale_compensatedCount.stronglyAdapted.add hr.stronglyAdapted_integratedIntensity

/-- `P`-integrability of `N t - N s` under `IsStochasticIntensity`. -/
theorem integrable_sub (hr : IsStochasticIntensity ℱ P N r) (s t : ℝ) : Integrable (N t - N s) P :=
  (hr.integrable_process t).sub (hr.integrable_process s)

/-- `P`-integrability of `ω ↦ ∫ u in Ioc s t, r u ω` for `0 ≤ s ≤ t`. -/
theorem integrable_setIntegral_Ioc (hr : IsStochasticIntensity ℱ P N r) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : Integrable (fun ω ↦ ∫ u in Ioc s t, r u ω) P :=
  (show (fun ω ↦ ∫ u in Ioc s t, r u ω) = integratedIntensity r t - integratedIntensity r s from
    funext fun ω ↦ (integratedIntensity_sub_eq_setIntegral_Ioc hs hst
      (hr.integrableOn_Ioc (hs.trans hst) ω)).symm) ▸
    (hr.integrable_integratedIntensity t).sub (hr.integrable_integratedIntensity s)

private lemma condExp_sub_eq_of_martingale_sub [SigmaFiniteFiltration P ℱ] {A B : ℝ → Ω → ℝ}
    (hA_sm : StronglyAdapted ℱ A) (hB_sm : StronglyAdapted ℱ B) (hA_int : ∀ u, Integrable (A u) P)
    (hB_int : ∀ u, Integrable (B u) P) (hm : Martingale (A - B) ℱ P) {s t : ℝ} (hst : s ≤ t) :
    P[A t - A s | ℱ s] =ᵐ[P] P[B t - B s | ℱ s] := by
  have hAs := condExp_of_stronglyMeasurable (ℱ.le s) (hA_sm s) (hA_int s)
  have hBs := condExp_of_stronglyMeasurable (ℱ.le s) (hB_sm s) (hB_int s)
  filter_upwards [hm.condExp_ae_eq hst, condExp_sub (hA_int t) (hB_int t) (ℱ s),
    condExp_sub (hA_int t) (hA_int s) (ℱ s), condExp_sub (hB_int t) (hB_int s) (ℱ s)]
    with ω h1 h2 h3 h4; change P[A t - B t | ℱ s] ω = (A s - B s) ω at h1
  simp only [Pi.sub_apply, hAs, hBs] at h1 h2 h3 h4 ⊢; linarith

/-- Conditional increment identity `P[N t - N s | ℱ s] =ᵐ[P] P[∫ u in Ioc s t, r u · | ℱ s]`
for `0 ≤ s ≤ t` on a `σ`-finite filtration. -/
theorem condExp_sub_ae_eq [SigmaFiniteFiltration P ℱ] (hr : IsStochasticIntensity ℱ P N r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[N t - N s | ℱ s] =ᵐ[P] P[fun ω ↦ ∫ u in Ioc s t, r u ω | ℱ s] := by
  rw [show (fun ω ↦ ∫ u in Ioc s t, r u ω) = integratedIntensity r t - integratedIntensity r s from
    funext fun ω ↦ (integratedIntensity_sub_eq_setIntegral_Ioc hs hst
      (hr.integrableOn_Ioc (hs.trans hst) ω)).symm]
  exact condExp_sub_eq_of_martingale_sub hr.stronglyAdapted_process
    hr.stronglyAdapted_integratedIntensity hr.integrable_process hr.integrable_integratedIntensity
    ((show N - integratedIntensity r = compensatedCount N r by ext u ω; simp) ▸
      hr.martingale_compensatedCount) hst

/-- Mean identity on a `σ`-finite filtration: if `N 0 =ᵐ[P] 0`, then
`∫ N t ∂P = ∫ (∫ s in Ioc 0 t, r s ·) ∂P` for `t ≥ 0`. -/
theorem integral_eq_integral_setIntegral_Ioc [SigmaFiniteFiltration P ℱ]
    (hr : IsStochasticIntensity ℱ P N r) (hN0 : N 0 =ᵐ[P] 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, N t ω ∂P = ∫ ω, (∫ s in Ioc 0 t, r s ω) ∂P := by
  have hmart := hr.martingale_compensatedCount.setIntegral_eq ht (@MeasurableSet.univ Ω (ℱ 0))
  simp only [Measure.restrict_univ, compensatedCount_zero] at hmart
  have ht_eq : ∫ ω, compensatedCount N r t ω ∂P = 0 := by
    rw [← hmart, integral_congr_ae hN0, Pi.zero_def, integral_zero]
  simp_rw [compensatedCount_apply] at ht_eq
  rwa [integral_sub (hr.integrable_process t) (hr.integrable_integratedIntensity t),
    sub_eq_zero] at ht_eq

/-- For two `(ℱ, P)`-stochastic intensities `r₁, r₂` of `N`,
`integratedIntensity r₁ - integratedIntensity r₂` is an `(ℱ, P)`-martingale. -/
theorem martingale_integratedIntensity_sub {r₁ r₂ : ℝ → Ω → ℝ}
    (hr₁ : IsStochasticIntensity ℱ P N r₁) (hr₂ : IsStochasticIntensity ℱ P N r₂) :
    Martingale (integratedIntensity r₁ - integratedIntensity r₂) ℱ P :=
  (show integratedIntensity r₁ - integratedIntensity r₂ =
      compensatedCount N r₂ - compensatedCount N r₁ by ext t ω; simp) ▸
    hr₂.martingale_compensatedCount.sub hr₁.martingale_compensatedCount

/-- Conditional compensator increment uniqueness for two stochastic intensities `r₁, r₂` of `N`
on a `σ`-finite filtration and `s ≤ t`. -/
theorem condExp_integratedIntensity_sub_ae_eq [SigmaFiniteFiltration P ℱ] {r₁ r₂ : ℝ → Ω → ℝ}
    (hr₁ : IsStochasticIntensity ℱ P N r₁) (hr₂ : IsStochasticIntensity ℱ P N r₂) {s t : ℝ}
    (hst : s ≤ t) : P[integratedIntensity r₁ t - integratedIntensity r₁ s | ℱ s] =ᵐ[P]
      P[integratedIntensity r₂ t - integratedIntensity r₂ s | ℱ s] :=
  condExp_sub_eq_of_martingale_sub hr₁.stronglyAdapted_integratedIntensity
    hr₂.stronglyAdapted_integratedIntensity hr₁.integrable_integratedIntensity
    hr₂.integrable_integratedIntensity (hr₁.martingale_integratedIntensity_sub hr₂) hst

/-- For two stochastic intensities `r₁, r₂` of `N` on a `σ`-finite filtration, an `ℱ 0`-measurable
difference `integratedIntensity r₁ t - integratedIntensity r₂ t` (`t ≥ 0`) vanishes `P`-a.e. -/
theorem integratedIntensity_ae_eq_of_measurable_zero [SigmaFiniteFiltration P ℱ] {r₁ r₂ : ℝ → Ω → ℝ}
    (hr₁ : IsStochasticIntensity ℱ P N r₁) (hr₂ : IsStochasticIntensity ℱ P N r₂) {t : ℝ}
    (ht : 0 ≤ t) (hm : Measurable[ℱ 0] (integratedIntensity r₁ t - integratedIntensity r₂ t)) :
    integratedIntensity r₁ t =ᵐ[P] integratedIntensity r₂ t := by
  let D := integratedIntensity r₁ - integratedIntensity r₂
  have hmart : Martingale D ℱ P := hr₁.martingale_integratedIntensity_sub hr₂
  have hDt : P[D t | ℱ 0] = D t :=
    condExp_of_stronglyMeasurable (ℱ.le 0) hm.stronglyMeasurable (hmart.integrable t)
  filter_upwards [hmart.condExp_ae_eq ht] with ω hω
  rw [hDt, show D 0 = 0 from integratedIntensity_sub_eq_zero_of_nonpos r₁ r₂ le_rfl,
    Pi.zero_apply] at hω; exact sub_eq_zero.mp hω

/-- Deterministic compensator uniqueness when `P ≠ 0` on a `σ`-finite filtration. -/
theorem setIntegral_Ioc_eq_of_deterministic [SigmaFiniteFiltration P ℱ] {r₁ r₂ : ℝ → ℝ} (hP : P ≠ 0)
    (hr₁ : IsStochasticIntensity ℱ P N fun t _ ↦ r₁ t)
    (hr₂ : IsStochasticIntensity ℱ P N fun t _ ↦ r₂ t) (t : ℝ) :
    ∫ s in Ioc 0 t, r₁ s = ∫ s in Ioc 0 t, r₂ s := by
  rcases le_or_gt t 0 with ht | ht; · simp [Ioc_eq_empty (not_lt.mpr ht)]
  have : (ae P).NeBot := ae_neBot.mpr hP
  obtain ⟨ω, hω⟩ := (hr₁.integratedIntensity_ae_eq_of_measurable_zero hr₂ ht.le
    ((@measurable_const ℝ Ω _ (ℱ 0) _).sub (@measurable_const ℝ Ω _ (ℱ 0) _))).exists
  simpa [integratedIntensity_apply] using hω
end IsStochasticIntensity

/-- Positive witness on `ℝ` for `IsStochasticIntensity` with `¬ (N 1 =ᵐ[P] 0)`. -/
theorem exists_isStochasticIntensity : ∃ (ℱ : Filtration ℝ Real.measurableSpace) (P : Measure ℝ)
    (_ : IsProbabilityMeasure P) (_ : SigmaFiniteFiltration P ℱ) (N r : ℝ → ℝ → ℝ),
    ¬ (N 1 =ᵐ[P] 0) ∧ IsStochasticIntensity ℱ P N r := by
  let P : Measure ℝ := Measure.dirac 1; let ℱ : Filtration ℝ Real.measurableSpace := ⊤
  let N (t ω : ℝ) : ℝ := max t 0 + ω; let r (_ _ : ℝ) : ℝ := 1
  have hΛ (t ω : ℝ) : integratedIntensity r t ω = max t 0 := by simp [r, Real.volume_real_Ioc]
  refine ⟨ℱ, P, inferInstance, inferInstance, N, r, fun h0 ↦ ?_, fun _ _ _ ↦ zero_le_one,
    fun _ _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne, fun t ↦ (funext (hΛ t)) ▸
      @measurable_const ℝ ℝ _ (ℱ t) _, fun _ ↦ integrable_dirac (by simp), ?_⟩
  · have heq := integral_congr_ae h0; simp [P, N] at heq
  · rw [show compensatedCount N r = fun _ ω ↦ ω by
      ext t ω; rw [compensatedCount_apply, hΛ]; simp [N]]
    have hid : StronglyMeasurable[Real.measurableSpace] (id : ℝ → ℝ) :=
      measurable_id.stronglyMeasurable
    exact ⟨fun _ ↦ hid, fun {s _} _ ↦ EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le s) hid (integrable_dirac (by simp)))⟩

/-- Negative witness on `ℝ`: adapted integrable `N` and non-negative `r` failing
`IsStochasticIntensity`. -/
theorem exists_not_isStochasticIntensity : ∃ (ℱ : Filtration ℝ Real.measurableSpace)
    (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : SigmaFiniteFiltration P ℱ) (N r : ℝ → ℝ → ℝ),
    Adapted ℱ N ∧ (∀ t, Integrable (N t) P) ∧ (∀ t ≥ 0, ∀ ω, 0 ≤ r t ω) ∧
      ¬ IsStochasticIntensity ℱ P N r := by
  let P : Measure ℝ := Measure.dirac 1; let ℱ : Filtration ℝ Real.measurableSpace := ⊤
  let N (t _ : ℝ) : ℝ := max t 0; let r (_ _ : ℝ) : ℝ := 2
  refine ⟨ℱ, P, inferInstance, inferInstance, N, r, fun t ↦ @measurable_const ℝ ℝ _ (ℱ t) _,
    fun _ ↦ integrable_const _, fun _ _ _ ↦ by norm_num, fun h ↦ ?_⟩
  have hm := h.integral_eq_integral_setIntegral_Ioc
    (EventuallyEq.of_eq (by ext; simp [N])) zero_le_one; simp [P, N, r, Real.volume_real_Ioc] at hm
end StochasticIntensity

section RestrictionFiltration
variable {Ω : Type*} {m : MeasurableSpace Ω}
private lemma measurable_measureReal_restrict_comap (M : Ω → Measure ℝ) (s t : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s t)) inferInstance]
      (fun ω ↦ (M ω).real (Ioc s t)) := by
  rw [show (fun ω ↦ (M ω).real (Ioc s t)) = (fun ν : Measure ℝ ↦ (ν univ).toReal) ∘
    (fun ω ↦ (M ω).restrict (Ioc s t)) by ext; simp [measureReal_def, Measure.restrict_apply .univ]]
  exact ((Measure.measurable_coe MeasurableSet.univ).ennreal_toReal).comp (comap_measurable _)

/-- Natural restriction filtration `ℱ_t^M = σ(ω ↦ M(ω)|_{(0, t]}) ⊓ m` on `(Ω, m)`. -/
def poissonRestrictionFiltration (M : Ω → Measure ℝ) : Filtration ℝ m where
  seq t := MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc 0 t)) inferInstance ⊓ m
  mono' s t hst := inf_le_inf_right m <| by
    change MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc 0 s)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc 0 t)) inferInstance
    rw [show (fun ω ↦ (M ω).restrict (Ioc 0 s)) = (fun μ : Measure ℝ ↦ μ.restrict (Ioc 0 s)) ∘
      (fun ω ↦ (M ω).restrict (Ioc 0 t)) by
        ext; rw [Function.comp_apply, Measure.restrict_restrict measurableSet_Ioc,
          Set.Ioc_inter_Ioc, max_self, min_eq_left hst], ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measure.measurable_restrict measurableSet_Ioc).comap_le
  le' _ := inf_le_right

/-- Evaluation of `poissonRestrictionFiltration M` at time `t`: the meet of `m` with the pullback
`σ`-algebra generated by `ω ↦ (M ω).restrict (Ioc 0 t)`. -/
@[simp, grind =] theorem poissonRestrictionFiltration_apply (M : Ω → Measure ℝ) (t : ℝ) :
    poissonRestrictionFiltration (m := m) M t =
      MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc 0 t)) inferInstance ⊓ m := rfl

/-- When `M` is `m`-measurable, `poissonRestrictionFiltration M t` is the pullback `σ`-algebra
generated by `ω ↦ (M ω).restrict (Ioc 0 t)`. -/
theorem poissonRestrictionFiltration_apply_of_measurable {M : Ω → Measure ℝ} (hM : Measurable[m] M)
    (t : ℝ) : poissonRestrictionFiltration (m := m) M t =
      MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc 0 t)) inferInstance :=
  inf_eq_left.mpr (((Measure.measurable_restrict measurableSet_Ioc).comp hM).comap_le)

/-- Adaptedness of `t ↦ (M ·).real (Ioc 0 t)` to `poissonRestrictionFiltration M` for measurable
`M`. -/
theorem adapted_measureReal_Ioc_poissonRestrictionFiltration {M : Ω → Measure ℝ}
    (hM : Measurable[m] M) :
    Adapted (poissonRestrictionFiltration (m := m) M) (fun t ω ↦ (M ω).real (Ioc 0 t)) :=
  fun t ↦ poissonRestrictionFiltration_apply_of_measurable hM t ▸
    measurable_measureReal_restrict_comap M 0 t
end RestrictionFiltration
end ProbabilityTheory

namespace TauCeti.Probability
section PoissonCompensatorMartingales
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℝ} {μ : Measure ℝ}
private lemma hasLaw_measureReal_of_isPoissonRandomMeasure (hM : IsPoissonRandomMeasure P M μ)
    {A : Set ℝ} (hA : MeasurableSet A) (hfin : μ A < ∞) :
    HasLaw (fun ω ↦ (M ω).real A) Po(ℝ, (μ A).toNNReal) P :=
  ((hasLaw_map (P := poissonMeasure (μ A).toNNReal) (X := (Nat.cast : ℕ → ℝ))
    Measurable.of_discrete.aemeasurable).comp (hM.hasLaw_natFloor hA hfin)).congr
    (by filter_upwards [hM.ae_exists_eq_natCast hA hfin] with ω ⟨n, hn⟩; simp [measureReal_def, hn])

private lemma memLp_centered_measureReal (hM : IsPoissonRandomMeasure P M μ) {A : Set ℝ}
    (hA : MeasurableSet A) (hfin : μ A < ∞) (p : ℝ≥0) :
    MemLp (fun ω ↦ (M ω).real A - μ.real A) p P := by
  have := hM.isProbabilityMeasure
  exact ((hasLaw_cast_memLp_and_mean
    (hasLaw_measureReal_of_isPoissonRandomMeasure hM hA hfin) p).1).sub (memLp_const (μ.real A))

private lemma integral_centered_measureReal (hM : IsPoissonRandomMeasure P M μ) {A : Set ℝ}
    (hA : MeasurableSet A) (hfin : μ A < ∞) : ∫ ω, ((M ω).real A - μ.real A) ∂P = 0 := by
  have := hM.isProbabilityMeasure
  obtain ⟨hLp, hmean⟩ := hasLaw_cast_memLp_and_mean
    (hasLaw_measureReal_of_isPoissonRandomMeasure hM hA hfin) 1
  rw [integral_sub (hLp.integrable le_rfl) (integrable_const _), hmean, integral_const,
    probReal_univ, one_smul]
  exact sub_self _

private lemma integral_sq_centered_measureReal (hM : IsPoissonRandomMeasure P M μ) {A : Set ℝ}
    (hA : MeasurableSet A) (hfin : μ A < ∞) : ∫ ω, ((M ω).real A - μ.real A) ^ 2 ∂P = μ.real A := by
  have := hM.isProbabilityMeasure
  have hlaw := hasLaw_measureReal_of_isPoissonRandomMeasure hM hA hfin
  obtain ⟨hLp2, hmean⟩ := hasLaw_cast_memLp_and_mean hlaw 2
  have hvar := variance_of_hasLaw_map_cast_poissonMeasure hlaw
  rwa [variance_eq_integral hLp2.aemeasurable, show ∫ ω, (M ω).real A ∂P = μ.real A from hmean]
    at hvar

private lemma centered_inc_data (hM : IsPoissonRandomMeasure P M μ)
    (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s t)) inferInstance ≤ m ∧
    StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s t)) inferInstance]
      (fun ω ↦ (M ω).real (Ioc s t) - μ.real (Ioc s t)) ∧
    MemLp (fun ω ↦ (M ω).real (Ioc s t) - μ.real (Ioc s t)) 2 P ∧
    (∫ ω, ((M ω).real (Ioc s t) - μ.real (Ioc s t)) ∂P = 0) ∧
    (∫ ω, ((M ω).real (Ioc s t) - μ.real (Ioc s t)) ^ 2 ∂P = μ.real (Ioc 0 t) - μ.real (Ioc 0 s)) ∧
    ((fun ω ↦ (M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) =ᵐ[P]
      (fun ω ↦ (M ω).real (Ioc 0 s) - μ.real (Ioc 0 s)) +
        fun ω ↦ (M ω).real (Ioc s t) - μ.real (Ioc s t)) := by
  have hft := hfin t (hs.trans hst)
  have hfs := (measure_mono (Ioc_subset_Ioc_right hst)).trans_lt hft
  have hfst := (measure_mono (Ioc_subset_Ioc_left hs)).trans_lt hft
  have hμ : μ.real (Ioc 0 t) = μ.real (Ioc 0 s) + μ.real (Ioc s t) := by
    rw [← Ioc_union_Ioc_eq_Ioc hs hst,
      measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfs.ne hfst.ne]
  refine ⟨((Measure.measurable_restrict measurableSet_Ioc).comp hM.measurable).comap_le,
    ((measurable_measureReal_restrict_comap M s t).sub
      (@measurable_const ℝ Ω _ _ _)).stronglyMeasurable,
    memLp_centered_measureReal hM measurableSet_Ioc hfst 2,
    integral_centered_measureReal hM measurableSet_Ioc hfst,
    (integral_sq_centered_measureReal hM measurableSet_Ioc hfst).trans (by linarith), ?_⟩
  filter_upwards [hM.ae_lt_top measurableSet_Ioc hfs, hM.ae_lt_top measurableSet_Ioc hfst]
    with ω hωs hωst
  have hω : (M ω).real (Ioc 0 t) = (M ω).real (Ioc 0 s) + (M ω).real (Ioc s t) := by
    rw [← Ioc_union_Ioc_eq_Ioc hs hst,
      measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hωs.ne hωst.ne]
  simp only [Pi.add_apply, hω, hμ]; ring

/-- Almost-sure simultaneous finiteness `M ω (Ioc 0 t) < ∞` for all `t ∈ ℝ` when `μ (Ioc 0 t) < ∞`
for all `t ≥ 0`. -/
theorem IsPoissonRandomMeasure.ae_forall_lt_top_Ioc
    (hM : IsPoissonRandomMeasure P M μ) (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, M ω (Ioc 0 t) < ∞ := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦
    hM.ae_lt_top measurableSet_Ioc (hfin n (Nat.cast_nonneg n))] with ω hω t
  rcases le_or_gt t 0 with ht | ht; · simp [Ioc_eq_empty (not_lt.mpr ht)]
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact (measure_mono (Ioc_subset_Ioc_right hn.le)).trans_lt (hω n)

/-- Independence of `M|_{(s, t]}` from `poissonRestrictionFiltration M s` for any `s, t ∈ ℝ`. -/
theorem IsPoissonRandomMeasure.indep_restrict_poissonRestrictionFiltration
    (hM : IsPoissonRandomMeasure P M μ) (s t : ℝ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s t)) inferInstance)
      (poissonRestrictionFiltration (m := m) M s) P :=
  poissonRestrictionFiltration_apply_of_measurable hM.measurable s ▸ hM.indepFun_restrict
    measurableSet_Ioc measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl).symm

/-- `L²(P)` membership of `(M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)` when `μ (Ioc 0 t) < ∞` for all
`t ≥ 0`. -/
theorem IsPoissonRandomMeasure.memLp_measureReal_Ioc_sub
    (hM : IsPoissonRandomMeasure P M μ) (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞) (t : ℝ) :
    MemLp (fun ω ↦ (M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) 2 P := by
  rcases le_or_gt t 0 with ht | ht
  · exact (show (fun ω ↦ (M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) = 0 by
      ext; simp [Ioc_eq_empty (not_lt.mpr ht)]) ▸ MemLp.zero
  · simpa using memLp_centered_measureReal hM measurableSet_Ioc (hfin t ht.le) 2

/-- Linear compensator martingale `(M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)` on any filtration `ℱ`
to which the count is adapted with independent future restrictions `M|_{(s, t]}`. -/
theorem IsPoissonRandomMeasure.martingale_measureReal_Ioc_sub {ℱ : Filtration ℝ m}
    (hM : IsPoissonRandomMeasure P M μ) (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞)
    (hadap : Adapted ℱ (fun t ω ↦ (M ω).real (Ioc 0 t))) (hindep : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s t)) inferInstance) (ℱ s) P) :
    Martingale (fun t ω ↦ (M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) ℱ P := by
  have := hM.isProbabilityMeasure
  refine martingale_of_centered_indep_inc
    (hadap.stronglyAdapted.sub (stronglyAdapted_const' ℱ fun t ↦ μ.real (Ioc 0 t)))
    (fun t ↦ (hM.memLp_measureReal_Ioc_sub hfin t).integrable one_le_two)
    (fun r hr ↦ EventuallyEq.of_eq (by ext; simp [Ioc_eq_empty (not_lt.mpr hr)]))
    fun s t hs hst ↦ ?_
  obtain ⟨hle, hsm, hLp2, hm0, _, hadd⟩ := centered_inc_data hM hfin hs hst
  exact ⟨_, _, hle, hindep hs hst, hsm, hLp2.integrable one_le_two, hm0, hadd⟩

/-- Quadratic compensator martingale `((M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) ^ 2 -
μ.real (Ioc 0 t)` on any filtration `ℱ` with adapted counts and independent future restrictions. -/
theorem IsPoissonRandomMeasure.martingale_sq_measureReal_Ioc_sub {ℱ : Filtration ℝ m}
    (hM : IsPoissonRandomMeasure P M μ) (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞)
    (hadap : Adapted ℱ (fun t ω ↦ (M ω).real (Ioc 0 t))) (hindep : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s t)) inferInstance) (ℱ s) P) :
    Martingale (fun t ω ↦ ((M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) ^ 2 - μ.real (Ioc 0 t))
      ℱ P := by
  have := hM.isProbabilityMeasure
  let X (t : ℝ) (ω : Ω) : ℝ := (M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)
  let Q (t : ℝ) (ω : Ω) : ℝ := X t ω ^ 2 - μ.real (Ioc 0 t)
  have hX_adap : StronglyAdapted ℱ X :=
    hadap.stronglyAdapted.sub (stronglyAdapted_const' ℱ fun t ↦ μ.real (Ioc 0 t))
  have hQ_adap : StronglyAdapted ℱ Q := fun t ↦ ((hX_adap t).pow 2).sub stronglyMeasurable_const
  have hX_Lp2 (t : ℝ) : MemLp (X t) 2 P := hM.memLp_measureReal_Ioc_sub hfin t
  refine martingale_of_nonpos_ae_zero hQ_adap (fun r hr ↦ EventuallyEq.of_eq
    (by ext; simp [Ioc_eq_empty (not_lt.mpr hr)])) fun s t hs hst ↦ ?_
  obtain ⟨hle, hY_sm, hY_Lp2, hY_m0, hY_sq, hXY⟩ := centered_inc_data hM hfin hs hst
  let Y (ω : Ω) : ℝ := (M ω).real (Ioc s t) - μ.real (Ioc s t)
  have hY_int : Integrable Y P := hY_Lp2.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := hY_Lp2.integrable_sq
  have hXY_int : Integrable (X s * Y) P := (hX_Lp2 s).integrable_mul hY_Lp2
  have hY_cond : P[Y | ℱ s] =ᵐ[P] 0 :=
    (condExp_indep_eq hle (ℱ.le s) hY_sm (hindep hs hst)).trans (by rw [hY_m0]; rfl)
  have hY2_cond : P[fun ω ↦ Y ω ^ 2 | ℱ s] =ᵐ[P] fun _ ↦ μ.real (Ioc 0 t) - μ.real (Ioc 0 s) :=
    (condExp_indep_eq hle (ℱ.le s) (hY_sm.pow 2) (hindep hs hst)).trans
      (by rw [show (∫ ω, (Y ^ 2) ω ∂P) = μ.real (Ioc 0 t) - μ.real (Ioc 0 s) from hY_sq])
  have hXY_cond : P[X s * Y | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hX_adap s) hXY_int hY_int,
      hY_cond] with ω hp hy; rw [hp, Pi.mul_apply, hy, Pi.zero_apply, mul_zero]
  have hQs_int : Integrable (Q s) P :=
    (hX_Lp2 s).integrable_sq.sub (integrable_const (μ.real (Ioc 0 s)))
  have hQs_cond := condExp_of_stronglyMeasurable (ℱ.le s) (hQ_adap s) hQs_int
  have hQt_decomp : Q t =ᵐ[P] (Q s + (X s * Y + X s * Y)) +
      ((fun ω ↦ Y ω ^ 2) - fun _ ↦ μ.real (Ioc 0 t) - μ.real (Ioc 0 s)) := hXY.mono fun ω hω ↦ by
    change X t ω = X s ω + Y ω at hω
    simp only [Q, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hω]; ring
  have hrem_int := hY2_int.sub (integrable_const (μ.real (Ioc 0 t) - μ.real (Ioc 0 s)))
  have hrem_cond :
      P[(fun ω ↦ Y ω ^ 2) - fun _ ↦ μ.real (Ioc 0 t) - μ.real (Ioc 0 s) | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hY2_int (integrable_const _) (ℱ s), hY2_cond] with ω hsub hsq
    rw [hsub, Pi.sub_apply, hsq, condExp_const (ℱ.le s), sub_self, Pi.zero_apply]
  have hsum := (condExp_congr_ae hQt_decomp).trans <| (condExp_add (hQs_int.add (hXY_int.add
    hXY_int)) hrem_int (ℱ s)).trans <| ((condExp_add hQs_int (hXY_int.add hXY_int) (ℱ s)).trans
    (EventuallyEq.rfl.add (condExp_add hXY_int hXY_int (ℱ s)))).add EventuallyEq.rfl
  filter_upwards [hsum, hXY_cond, hrem_cond] with ω hs_eq hc hr; rw [hs_eq, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, hQs_cond, hc, hr, Pi.zero_apply, add_zero, add_zero, add_zero]

/-- Linear compensator martingale on `poissonRestrictionFiltration M` when `μ (Ioc 0 t) < ∞` for
all `t ≥ 0`. -/
theorem IsPoissonRandomMeasure.martingale_measureReal_Ioc_sub_poissonRestrictionFiltration
    (hM : IsPoissonRandomMeasure P M μ) (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞) :
    Martingale (fun t ω ↦ (M ω).real (Ioc 0 t) - μ.real (Ioc 0 t))
      (poissonRestrictionFiltration (m := m) M) P := hM.martingale_measureReal_Ioc_sub hfin
  (adapted_measureReal_Ioc_poissonRestrictionFiltration hM.measurable) fun s t _ _ ↦
  hM.indep_restrict_poissonRestrictionFiltration s t

/-- Quadratic compensator martingale on `poissonRestrictionFiltration M` when `μ (Ioc 0 t) < ∞`
for all `t ≥ 0`. -/
theorem IsPoissonRandomMeasure.martingale_sq_measureReal_Ioc_sub_poissonRestrictionFiltration
    (hM : IsPoissonRandomMeasure P M μ) (hfin : ∀ t ≥ 0, μ (Ioc 0 t) < ∞) :
    Martingale (fun t ω ↦ ((M ω).real (Ioc 0 t) - μ.real (Ioc 0 t)) ^ 2 - μ.real (Ioc 0 t))
      (poissonRestrictionFiltration (m := m) M) P := hM.martingale_sq_measureReal_Ioc_sub hfin
  (adapted_measureReal_Ioc_poissonRestrictionFiltration hM.measurable) fun s t _ _ ↦
  hM.indep_restrict_poissonRestrictionFiltration s t

private lemma withDensity_ofReal_Ioc_properties {r₀ : ℝ → ℝ}
    (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s) (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t)) :
    (∀ t ≥ 0, (volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s)) (Ioc 0 t) < ∞) ∧
    (∀ t : ℝ, (volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s)).real (Ioc 0 t) =
      ∫ s in Ioc 0 t, r₀ s) := by
  have heq (t : ℝ) (ht : 0 ≤ t) : (volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s)) (Ioc 0 t) =
      ENNReal.ofReal (∫ s in Ioc 0 t, r₀ s) := by
    rw [withDensity_apply _ measurableSet_Ioc, ofReal_integral_eq_lintegral_ofReal (hr_int t ht)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hr_nonneg s hs.1.le)]
  refine ⟨fun t ht ↦ heq t ht ▸ ENNReal.ofReal_lt_top, fun t ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht; · simp [Ioc_eq_empty (not_lt.mpr ht)]
  rw [measureReal_def, heq t ht.le,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hr_nonneg s hs.1.le)]

/-- Deterministic rate `(s, _) ↦ r₀ s` is an `(ℱ_t^M, P)`-stochastic intensity of
`(M ·).real (Ioc 0 t)` when `M` is a Poisson random measure with Lebesgue density `r₀`. -/
theorem IsPoissonRandomMeasure.isStochasticIntensity_withDensity {r₀ : ℝ → ℝ}
    (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s) (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t))
    (hM : IsPoissonRandomMeasure P M (volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s))) :
    IsStochasticIntensity (poissonRestrictionFiltration (m := m) M) P
      (fun t ω ↦ (M ω).real (Ioc 0 t)) (fun s _ ↦ r₀ s) := by
  have := hM.isProbabilityMeasure
  obtain ⟨hfin, hreal_eq⟩ := withDensity_ofReal_Ioc_properties hr_nonneg hr_int
  let μ₀ := volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s)
  exact ⟨fun t ht _ ↦ hr_nonneg t ht, fun t ht _ ↦ hr_int t ht, fun t ↦ @measurable_const ℝ Ω _
    (poissonRestrictionFiltration (m := m) M t) _, fun _ ↦ integrable_const _, (show
    compensatedCount (fun t ω ↦ (M ω).real (Ioc 0 t)) (fun s _ ↦ r₀ s) = fun t ω ↦
      (M ω).real (Ioc 0 t) - μ₀.real (Ioc 0 t) by ext t ω; simp [μ₀, hreal_eq t]) ▸
    hM.martingale_measureReal_Ioc_sub_poissonRestrictionFiltration hfin⟩

/-- `L²(P)` membership of the compensated count for a Poisson random measure `M` with non-negative
locally integrable Lebesgue density `r₀`. -/
theorem IsPoissonRandomMeasure.memLp_compensatedCount_withDensity {r₀ : ℝ → ℝ}
    (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s) (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t))
    (hM : IsPoissonRandomMeasure P M (volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s))) (t : ℝ) :
    MemLp (compensatedCount (fun u ω ↦ (M ω).real (Ioc 0 u)) (fun s _ ↦ r₀ s) t) 2 P := by
  obtain ⟨hfin, hreal_eq⟩ := withDensity_ofReal_Ioc_properties hr_nonneg hr_int
  let μ₀ := volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s)
  exact (show compensatedCount (fun u ω ↦ (M ω).real (Ioc 0 u)) (fun s _ ↦ r₀ s) t = fun ω ↦
      (M ω).real (Ioc 0 t) - μ₀.real (Ioc 0 t) by ext; simp [μ₀, hreal_eq t]) ▸
    hM.memLp_measureReal_Ioc_sub hfin t

/-- Quadratic compensator martingale on `poissonRestrictionFiltration M` for a Poisson random
measure `M` with non-negative locally integrable Lebesgue density `r₀`. -/
theorem IsPoissonRandomMeasure.martingale_sq_compensatedCount_withDensity {r₀ : ℝ → ℝ}
    (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s) (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t))
    (hM : IsPoissonRandomMeasure P M (volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s))) :
    Martingale (fun t ω ↦ ((M ω).real (Ioc 0 t) - ∫ s in Ioc 0 t, r₀ s) ^ 2 - ∫ s in Ioc 0 t, r₀ s)
      (poissonRestrictionFiltration (m := m) M) P := by
  obtain ⟨hfin, hreal_eq⟩ := withDensity_ofReal_Ioc_properties hr_nonneg hr_int
  let μ₀ := volume.withDensity fun s ↦ ENNReal.ofReal (r₀ s)
  exact (show (fun t ω ↦ ((M ω).real (Ioc 0 t) - ∫ s in Ioc 0 t, r₀ s) ^ 2 -
      ∫ s in Ioc 0 t, r₀ s) = fun t ω ↦ ((M ω).real (Ioc 0 t) - μ₀.real (Ioc 0 t)) ^ 2 -
        μ₀.real (Ioc 0 t) by ext t ω; simp [μ₀, hreal_eq t]) ▸
    hM.martingale_sq_measureReal_Ioc_sub_poissonRestrictionFiltration hfin
end PoissonCompensatorMartingales
end TauCeti.Probability
