module

public import PaperLib.Probability.PureJumpProcess.JumpChain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Domain-Stopped Pure-Jump Chains and Pre-Exit Path-Law Localization

Domain-stopped jump maps and channel rates (`stoppedJumpMap`, `stoppedJumpRate`), finite-prefix
and pre-exit trajectory stay events (`JumpChainStaysUpTo`, `JumpChainStaysBefore`), and exact
pre-exit path-law localization for countable-state pure-jump Markov processes realized via
`ProbabilityTheory.jumpChainLaw` under standard Lean axioms:

1. **Domain-stopped jump systems (`stoppedJumpMap`, `stoppedJumpRate`)**: freezing transitions and
   zeroing channel rates outside a subset `D : Set S`, together with `jumpChainLaw` invariance
   with respect to post-jump maps outside `D` (`jumpChainLaw_eq_of_stoppedJumpRate`,
   `jumpChainLaw_stoppedJumpMap_stoppedJumpRate`).
2. **Stay events and filtration measurability (`JumpChainStaysUpTo`, `JumpChainStaysBefore`)**:
   finite-step domain containment in `Filtration.piLE n` and continuous-time pre-exit
   non-explosion up to horizon `T : ℝ≥0`, partitioned by exact jump counts
   (`jumpChainStaysBefore_iff_exists_jumpCountAt`).
3. **Finite-prefix and pre-exit path-law localization**: congruence of `lintegral`, event
   probabilities, `IntegrableOn`, and Bochner integrals over `{ω | JumpChainStaysUpTo D n ω}` and
   `{ω | JumpChainStaysBefore D T ω}` whenever two jump systems `(Δ₁, Φ₁)` and `(Δ₂, Φ₂)` agree
   on `D`, specialized to point-in-time observables
   (`setIntegral_jumpChainStaysBefore_jumpProcess_congr`) and pathwise interval integrals
   (`setIntegral_jumpChainStaysBefore_intervalIntegral_congr`).
4. **Non-vacuity and sharpness witnesses**: exact pre-exit survival probability `exp (-T)` at
   `{0}` for the explosive `2 ^ n` pure-birth chain, contrasted with global non-explosion of its
   `{0}`-stopped counterpart (`jumpChainLaw_stoppedJumpRate_natExp_ne`).

## Main declarations

* `stoppedJumpMap`, `stoppedJumpRate`, `JumpChainStaysUpTo`, `JumpChainStaysBefore`,
  `jumpChainStaysBefore_iff_exists_jumpCountAt`.
* `measurableSet_piLE_jumpChainStaysUpTo`, `measurableSet_jumpChainStaysUpTo`,
  `measurableSet_jumpChainStaysBefore`.
* `jumpChainLaw_eq_of_stoppedJumpRate`, `jumpChainLaw_stoppedJumpMap_stoppedJumpRate`.
* `setLIntegral_jumpChainStaysUpTo_congr`, `jumpChainLaw_inter_staysUpTo_eq`,
  `setIntegral_jumpChainStaysUpTo_congr`.
* `setLIntegral_jumpChainStaysBefore_congr`, `jumpChainLaw_jumpChainStaysBefore_eq`,
  `jumpChainLaw_real_jumpChainStaysBefore_eq`, `jumpChainLaw_not_jumpChainStaysBefore_eq`,
  `jumpChainLaw_real_not_jumpChainStaysBefore_eq`, `integrableOn_jumpChainStaysBefore_iff`,
  `setIntegral_jumpChainStaysBefore_congr`, `setIntegral_jumpChainStaysBefore_jumpProcess_congr`,
  `setIntegral_jumpChainStaysBefore_intervalIntegral_congr`.
* `jumpChainLaw_real_staysBefore_natExp_zero`, `ae_tendsto_jumpTime_stoppedJumpRate_natExp_zero`,
  `jumpChainLaw_stoppedJumpRate_natExp_ne`.

## References

* Quentin Badolle, Ankit Gupta, Mustafa Khammash, *Unbiased Estimation of Second-Order Parameter
  Sensitivities for Stochastic Reaction Networks*, arXiv:2410.11471 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Domain-Stopped Jump Maps and Channel Rates -/

section StoppedRates
variable {S ι : Type*}

/-- Domain-stopped jump map coinciding with `Δ` on `D` and fixing points outside `D`. -/
def stoppedJumpMap (D : Set S) (Δ : ι → S → S) (i : ι) (x : S) : S := by
  classical exact if x ∈ D then Δ i x else x

/-- Definitional expansion of `ProbabilityTheory.stoppedJumpMap` under decidable membership. -/
lemma stoppedJumpMap_def (D : Set S) [DecidablePred (· ∈ D)] (Δ : ι → S → S) :
    stoppedJumpMap D Δ = fun i x ↦ if x ∈ D then Δ i x else x := by
  ext i x; unfold stoppedJumpMap; split_ifs <;> rfl

/-- Pointwise evaluation of `ProbabilityTheory.stoppedJumpMap` under decidable membership. -/
@[simp, grind =]
lemma stoppedJumpMap_apply (D : Set S) (Δ : ι → S → S) (i : ι) (x : S) [Decidable (x ∈ D)] :
    stoppedJumpMap D Δ i x = if x ∈ D then Δ i x else x := by
  unfold stoppedJumpMap; split_ifs <;> rfl

/-- On `D`, `ProbabilityTheory.stoppedJumpMap` agrees with `Δ`. -/
lemma stoppedJumpMap_of_mem {D : Set S} (Δ : ι → S → S) (i : ι) {x : S} (hx : x ∈ D) :
    stoppedJumpMap D Δ i x = Δ i x := by
  classical simp [hx]

/-- Outside `D`, `ProbabilityTheory.stoppedJumpMap` fixes `x`. -/
lemma stoppedJumpMap_of_notMem {D : Set S} (Δ : ι → S → S) (i : ι) {x : S} (hx : x ∉ D) :
    stoppedJumpMap D Δ i x = x := by
  classical simp [hx]

/-- Domain-stopped channel jump rate coinciding with `Φ` on `D` and vanishing outside `D`. -/
def stoppedJumpRate (D : Set S) (Φ : ι → S → ℝ) (i : ι) (x : S) : ℝ := by
  classical exact if x ∈ D then Φ i x else 0

/-- Definitional expansion of `ProbabilityTheory.stoppedJumpRate` under decidable membership. -/
lemma stoppedJumpRate_def (D : Set S) [DecidablePred (· ∈ D)] (Φ : ι → S → ℝ) :
    stoppedJumpRate D Φ = fun i x ↦ if x ∈ D then Φ i x else 0 := by
  ext i x; unfold stoppedJumpRate; split_ifs <;> rfl

/-- Pointwise evaluation of `ProbabilityTheory.stoppedJumpRate` under decidable membership. -/
@[simp, grind =]
lemma stoppedJumpRate_apply (D : Set S) (Φ : ι → S → ℝ) (i : ι) (x : S) [Decidable (x ∈ D)] :
    stoppedJumpRate D Φ i x = if x ∈ D then Φ i x else 0 := by
  unfold stoppedJumpRate; split_ifs <;> rfl

/-- On `D`, `ProbabilityTheory.stoppedJumpRate` agrees with `Φ`. -/
lemma stoppedJumpRate_of_mem {D : Set S} (Φ : ι → S → ℝ) (i : ι) {x : S} (hx : x ∈ D) :
    stoppedJumpRate D Φ i x = Φ i x := by
  classical simp [hx]

/-- Outside `D`, `ProbabilityTheory.stoppedJumpRate` vanishes. -/
lemma stoppedJumpRate_of_notMem {D : Set S} (Φ : ι → S → ℝ) (i : ι) {x : S} (hx : x ∉ D) :
    stoppedJumpRate D Φ i x = 0 := by
  classical simp [hx]

/-- Nonnegativity of `ProbabilityTheory.stoppedJumpRate` for nonnegative channel rates. -/
lemma stoppedJumpRate_nonneg {D : Set S} {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x)
    (i : ι) (x : S) : 0 ≤ stoppedJumpRate D Φ i x := by
  classical
  rw [stoppedJumpRate_apply]; split_ifs; exacts [hΦ i x, le_rfl]

section FintypeChannel
variable [Fintype ι]

/-- On `D`, the total jump rate of `stoppedJumpRate D Φ` equals `totalJumpRate Φ`. -/
lemma totalJumpRate_stoppedJumpRate_of_mem {D : Set S} (Φ : ι → S → ℝ) {x : S} (hx : x ∈ D) :
    totalJumpRate (stoppedJumpRate D Φ) x = totalJumpRate Φ x := by
  classical simp [totalJumpRate_apply, hx]

/-- Outside `D`, the total jump rate of `stoppedJumpRate D Φ` vanishes. -/
lemma totalJumpRate_stoppedJumpRate_of_notMem {D : Set S} (Φ : ι → S → ℝ) {x : S} (hx : x ∉ D) :
    totalJumpRate (stoppedJumpRate D Φ) x = 0 := by
  classical simp [totalJumpRate_apply, hx]

/-- On `D`, the jump generator under `stoppedJumpRate D Φ` agrees with `jumpOp Δ₂ Φ` whenever
`Δ₁` and `Δ₂` agree on `D`. -/
lemma jumpOp_stoppedJumpRate_of_mem {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x) (Φ : ι → S → ℝ) (f : S → ℝ) {x : S} (hx : x ∈ D) :
    jumpOp Δ₁ (stoppedJumpRate D Φ) f x = jumpOp Δ₂ Φ f x := by
  classical
  simp only [jumpOp_apply, stoppedJumpRate_apply, ite_eq_left hx]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hΔ i x hx]

/-- Outside `D`, the jump generator under `stoppedJumpRate D Φ` vanishes. -/
lemma jumpOp_stoppedJumpRate_of_notMem {D : Set S} (Δ : ι → S → S) (Φ : ι → S → ℝ)
    (f : S → ℝ) {x : S} (hx : x ∉ D) :
    jumpOp Δ (stoppedJumpRate D Φ) f x = 0 := by
  classical simp [jumpOp_apply, hx]

end FintypeChannel
end StoppedRates

/-! ### 2. Finite-Step and Pre-Exit Trajectory Stay Events -/

section StayEvents
variable {S : Type*}

/-- Predicate asserting that the embedded jump chain visits only states in `D` up to jump `n`. -/
def JumpChainStaysUpTo (D : Set S) (n : ℕ) (ω : ℕ → S × ℝ≥0∞) : Prop :=
  ∀ k ≤ n, (ω k).1 ∈ D

/-- Definitional expansion of `ProbabilityTheory.JumpChainStaysUpTo`. -/
lemma jumpChainStaysUpTo_def (D : Set S) (n : ℕ) :
    JumpChainStaysUpTo D n = fun ω ↦ ∀ k ≤ n, (ω k).1 ∈ D := by rfl

/-- Pointwise characterization of `ProbabilityTheory.JumpChainStaysUpTo`. -/
@[simp, grind =]
lemma jumpChainStaysUpTo_iff {D : Set S} {n : ℕ} {ω : ℕ → S × ℝ≥0∞} :
    JumpChainStaysUpTo D n ω ↔ ∀ k ≤ n, (ω k).1 ∈ D := by rfl

/-- Zero-step characterization of `ProbabilityTheory.JumpChainStaysUpTo`. -/
lemma jumpChainStaysUpTo_zero {D : Set S} {ω : ℕ → S × ℝ≥0∞} :
    JumpChainStaysUpTo D 0 ω ↔ (ω 0).1 ∈ D := by simp

/-- Stepwise recurrence for `ProbabilityTheory.JumpChainStaysUpTo` at `n + 1`. -/
lemma jumpChainStaysUpTo_succ {D : Set S} {n : ℕ} {ω : ℕ → S × ℝ≥0∞} :
    JumpChainStaysUpTo D (n + 1) ω ↔ JumpChainStaysUpTo D n ω ∧ (ω (n + 1)).1 ∈ D := by
  simp only [jumpChainStaysUpTo_iff]
  exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl⟩,
    fun ⟨h₁, h₂⟩ k hk ↦ by
      rcases hk.eq_or_lt with rfl | hlt; exacts [h₂, h₁ k (Nat.lt_succ_iff.mp hlt)]⟩

/-- Monotonicity of `ProbabilityTheory.JumpChainStaysUpTo` in the domain `D`. -/
lemma JumpChainStaysUpTo.mono {D₁ D₂ : Set S} (h : D₁ ⊆ D₂) {n : ℕ} {ω : ℕ → S × ℝ≥0∞}
    (hω : JumpChainStaysUpTo D₁ n ω) : JumpChainStaysUpTo D₂ n ω :=
  fun k hk ↦ h (hω k hk)

/-- Antitonicity of `ProbabilityTheory.JumpChainStaysUpTo` in the step count `n`. -/
lemma JumpChainStaysUpTo.anti_step {D : Set S} {m n : ℕ} (hmn : m ≤ n) {ω : ℕ → S × ℝ≥0∞}
    (hω : JumpChainStaysUpTo D n ω) : JumpChainStaysUpTo D m ω :=
  fun k hk ↦ hω k (hk.trans hmn)

/-- Pre-exit non-explosive event up to horizon `T`: finitely many jumps occur in `(0, T]` and
every jump state visited up to time `T` belongs to `D`. -/
def JumpChainStaysBefore (D : Set S) (T : ℝ≥0) (ω : ℕ → S × ℝ≥0∞) : Prop :=
  jumpCountAt ω T < ⊤ ∧ ∀ l : ℕ, jumpTime ω l ≤ (T : ℝ≥0∞) → (ω l).1 ∈ D

/-- Definitional expansion of `ProbabilityTheory.JumpChainStaysBefore`. -/
lemma jumpChainStaysBefore_def (D : Set S) (T : ℝ≥0) :
    JumpChainStaysBefore D T =
      fun ω ↦ jumpCountAt ω T < ⊤ ∧ ∀ l : ℕ, jumpTime ω l ≤ (T : ℝ≥0∞) → (ω l).1 ∈ D := by rfl

/-- Pointwise characterization of `ProbabilityTheory.JumpChainStaysBefore`. -/
@[simp, grind =]
lemma jumpChainStaysBefore_iff {D : Set S} {T : ℝ≥0} {ω : ℕ → S × ℝ≥0∞} :
    JumpChainStaysBefore D T ω ↔
      jumpCountAt ω T < ⊤ ∧ ∀ l : ℕ, jumpTime ω l ≤ (T : ℝ≥0∞) → (ω l).1 ∈ D := by rfl

/-- Monotonicity of `ProbabilityTheory.JumpChainStaysBefore` in the domain `D`. -/
lemma JumpChainStaysBefore.mono {D₁ D₂ : Set S} (h : D₁ ⊆ D₂) {T : ℝ≥0} {ω : ℕ → S × ℝ≥0∞}
    (hω : JumpChainStaysBefore D₁ T ω) : JumpChainStaysBefore D₂ T ω :=
  ⟨hω.1, fun l hl ↦ h (hω.2 l hl)⟩

/-- Antitonicity of `ProbabilityTheory.JumpChainStaysBefore` in the time horizon. -/
lemma JumpChainStaysBefore.anti_time {D : Set S} {s t : ℝ≥0} (hst : s ≤ t) {ω : ℕ → S × ℝ≥0∞}
    (hω : JumpChainStaysBefore D t ω) : JumpChainStaysBefore D s ω := by
  obtain ⟨n, hn⟩ := jumpCountAt_lt_top_iff.mp hω.1
  exact ⟨jumpCountAt_lt_top_iff.mpr ⟨n, (ENNReal.coe_le_coe.mpr hst).trans_lt hn⟩,
    fun l hl ↦ hω.2 l (hl.trans (ENNReal.coe_le_coe.mpr hst))⟩

/-- Under `JumpChainStaysBefore D T ω`, the continuous-time trajectory `jumpProcess ω t` lies in
`D` for every `t ≤ T`. -/
lemma JumpChainStaysBefore.jumpProcess_mem {D : Set S} {t T : ℝ≥0} (ht : t ≤ T)
    {ω : ℕ → S × ℝ≥0∞} (hω : JumpChainStaysBefore D T ω) : jumpProcess ω t ∈ D := by
  have ht' := hω.anti_time ht
  obtain ⟨l, hl⟩ := exists_jumpCountAt_eq_natCast ht'.1.ne
  obtain ⟨h₁, h₂⟩ := jumpCountAt_eq_natCast_iff.mp hl
  rw [jumpProcess_eq_of_mem h₁ h₂]
  exact hω.2 l (h₁.trans (ENNReal.coe_le_coe.mpr ht))

/-- Exact partition of `JumpChainStaysBefore D T` by the jump count `n` at horizon `T`. -/
lemma jumpChainStaysBefore_iff_exists_jumpCountAt {D : Set S} {T : ℝ≥0} {ω : ℕ → S × ℝ≥0∞} :
    JumpChainStaysBefore D T ω ↔
      ∃ n : ℕ, jumpCountAt ω T = n ∧ JumpChainStaysUpTo D n ω := by
  rw [jumpChainStaysBefore_iff]
  refine ⟨fun ⟨hfin, hall⟩ ↦ ?_, fun ⟨n, hn, hstay⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_jumpCountAt_eq_natCast hfin.ne
    have hn_le := (jumpCountAt_eq_natCast_iff.mp hn).1
    exact ⟨n, hn, fun k hk ↦ hall k ((monotone_jumpTime ω hk).trans hn_le)⟩
  · refine ⟨hn ▸ ENNReal.natCast_lt_top n, fun l hl ↦ hstay l ?_⟩
    exact Nat.cast_le.mp (hn ▸ natCast_le_jumpCountAt_iff.mpr hl)

section Measurability
variable [MeasurableSpace S]

private lemma measurableSet_piLE_jumpCountAt_eq (T : ℝ≥0) (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)]
      {ω : ℕ → S × ℝ≥0∞ | jumpCountAt ω T = n} := by
  have heq : {ω : ℕ → S × ℝ≥0∞ | jumpCountAt ω T = n} =
      {ω | jumpTime ω n ≤ (T : ℝ≥0∞)} ∩ {ω | (T : ℝ≥0∞) < jumpTime ω (n + 1)} := by
    ext ω; simp [jumpCountAt_eq_natCast_iff]
  rw [heq]
  have hm_n : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)]
      (fun ω ↦ jumpTime ω n) :=
    (measurable_piLE_jumpTime n).mono (Filtration.piLE.mono (Nat.le_succ n)) le_rfl
  exact (@measurableSet_le _ _ _ _ _ (Filtration.piLE (n + 1)) _ _ _ _ _ hm_n
      measurable_const).inter
    (@measurableSet_lt _ _ _ _ _ (Filtration.piLE (n + 1)) _ _ _ _ _ measurable_const
      (measurable_piLE_jumpTime (n + 1)))

variable [Countable S] [MeasurableSingletonClass S]

/-- `JumpChainStaysUpTo D n` is measurable with respect to `Filtration.piLE n`. -/
lemma measurableSet_piLE_jumpChainStaysUpTo (D : Set S) (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) n]
      {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysUpTo D n ω} := by
  have hD : MeasurableSet D := D.to_countable.measurableSet
  have heq : {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysUpTo D n ω} =
      ⋂ k ∈ Finset.range (n + 1), {ω : ℕ → S × ℝ≥0∞ | (ω k).1 ∈ D} := by
    ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun k hk ↦
    ((measurable_fst.comp (Filtration.adapted_piLE k)).mono
      (Filtration.piLE.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) le_rfl) hD

/-- `JumpChainStaysUpTo D n` is measurable with respect to `Filtration.piLE (n + 1)`. -/
lemma measurableSet_piLE_succ_jumpChainStaysUpTo (D : Set S) (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)]
      {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysUpTo D n ω} :=
  Filtration.piLE.mono (Nat.le_succ n) _ (measurableSet_piLE_jumpChainStaysUpTo D n)

/-- `JumpChainStaysUpTo D n` is measurable on path space. -/
lemma measurableSet_jumpChainStaysUpTo (D : Set S) (n : ℕ) :
    MeasurableSet {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysUpTo D n ω} :=
  Filtration.le _ n _ (measurableSet_piLE_jumpChainStaysUpTo D n)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma staysBefore_eq_iUnion (D : Set S) (T : ℝ≥0) :
    {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysBefore D T ω} =
      ⋃ n : ℕ, ({ω | jumpCountAt ω T = n} ∩ {ω | JumpChainStaysUpTo D n ω}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, jumpChainStaysBefore_iff_exists_jumpCountAt,
    Set.mem_iUnion, Set.mem_inter_iff]

/-- `JumpChainStaysBefore D T` is measurable on path space. -/
lemma measurableSet_jumpChainStaysBefore (D : Set S) (T : ℝ≥0) :
    MeasurableSet {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysBefore D T ω} := by
  rw [staysBefore_eq_iUnion]
  exact MeasurableSet.iUnion fun n ↦ Filtration.le _ (n + 1) _
    ((measurableSet_piLE_jumpCountAt_eq T n).inter
      (measurableSet_piLE_succ_jumpChainStaysUpTo D n))

end Measurability
end StayEvents

/-! ### 3. Finite-Prefix and Pre-Exit Path-Law Localization -/

section Localization
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma jumpStepPMF_const_eq (Δ : ι → S → S) (Φ : ι → S → ℝ) (x : S) :
    jumpStepPMF Δ Φ x = jumpStepPMF (fun i _ ↦ Δ i x) (fun i _ ↦ Φ i x) x := rfl

private lemma jumpChainKernel_eq_of_mem {D : Set S} {Δ₁ Δ₂ : ι → S → S} {Φ₁ Φ₂ : ι → S → ℝ}
    (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x) (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x)
    {p : S × ℝ≥0∞} (hp : p.1 ∈ D) :
    jumpChainKernel Δ₁ Φ₁ p = jumpChainKernel Δ₂ Φ₂ p := by
  rw [jumpChainKernel_apply, jumpChainKernel_apply]
  have hstep : jumpStepKernel Δ₁ Φ₁ p.1 = jumpStepKernel Δ₂ Φ₂ p.1 := by
    rw [jumpStepKernel_def, jumpStepKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply,
      jumpStepPMF_const_eq Δ₁ Φ₁ p.1, jumpStepPMF_const_eq Δ₂ Φ₂ p.1,
      show (fun i (_ : S) ↦ Δ₁ i p.1) = fun i _ ↦ Δ₂ i p.1 from
        funext fun i ↦ funext fun _ ↦ hΔ i p.1 hp,
      show (fun i (_ : S) ↦ Φ₁ i p.1) = fun i _ ↦ Φ₂ i p.1 from
        funext fun i ↦ funext fun _ ↦ hΦ i p.1 hp]
  have hwait : waitingKernel Φ₁ p.1 = waitingKernel Φ₂ p.1 := by
    rw [waitingKernel_def, waitingKernel_def,
      show totalJumpRate Φ₁ p.1 = totalJumpRate Φ₂ p.1 from by
        simp only [totalJumpRate_apply]; exact Finset.sum_congr rfl fun i _ ↦ hΦ i p.1 hp]
  rw [hstep, hwait]

/-- Outside `D`, `stoppedJumpRate D Φ` vanishes, so `jumpChainLaw` depends on `Δ` only through its
values on `D`. -/
theorem jumpChainLaw_eq_of_stoppedJumpRate (D : Set S) {Δ₁ Δ₂ : ι → S → S}
    (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x) (Φ : ι → S → ℝ) (x₀ : S) :
    jumpChainLaw Δ₁ (stoppedJumpRate D Φ) x₀ = jumpChainLaw Δ₂ (stoppedJumpRate D Φ) x₀ := by
  classical
  rw [jumpChainLaw_def, jumpChainLaw_def]; congr 1; ext1 p
  by_cases hp : p.1 ∈ D
  · exact jumpChainKernel_eq_of_mem hΔ (fun _ _ _ ↦ rfl) hp
  · rw [jumpChainKernel_apply, jumpChainKernel_apply]; congr 1
    refine Measure.ext_of_singleton fun y ↦ ?_
    have h0 : ∀ i, 0 ≤ stoppedJumpRate D Φ i p.1 := fun i ↦ by simp [hp]
    rw [jumpStepKernel_apply_singleton h0 y, jumpStepKernel_apply_singleton h0 y,
      totalJumpRate_stoppedJumpRate_of_notMem Φ hp]; simp

/-- Replacing `Δ` by `stoppedJumpMap D Δ` does not change `jumpChainLaw` under
`stoppedJumpRate D Φ`. -/
theorem jumpChainLaw_stoppedJumpMap_stoppedJumpRate (D : Set S) (Δ : ι → S → S)
    (Φ : ι → S → ℝ) (x₀ : S) :
    jumpChainLaw (stoppedJumpMap D Δ) (stoppedJumpRate D Φ) x₀ =
      jumpChainLaw Δ (stoppedJumpRate D Φ) x₀ :=
  jumpChainLaw_eq_of_stoppedJumpRate D (fun i _ hx ↦ stoppedJumpMap_of_mem Δ i hx) Φ x₀

private def pathPref (m : ℕ) (ω : ℕ → S × ℝ≥0∞) : Fin (m + 1) → S × ℝ≥0∞ := fun i ↦ ω i.val

private def extPathPref (m : ℕ) (w : Fin (m + 1) → S × ℝ≥0∞) : ℕ → S × ℝ≥0∞ :=
  fun k ↦ if hk : k ≤ m then w ⟨k, Nat.lt_succ_of_le hk⟩ else w (Fin.last m)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι] in
private lemma pathPref_extPathPref (m : ℕ) (w : Fin (m + 1) → S × ℝ≥0∞) :
    pathPref m (extPathPref m w) = w := by
  ext i <;> simp [pathPref, extPathPref, Nat.lt_succ_iff.mp i.isLt]

omit [Countable S] [MeasurableSingletonClass S] [Fintype ι] in
private lemma measurable_pathPref (m : ℕ) : Measurable (pathPref (S := S) m) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

omit [Countable S] [MeasurableSingletonClass S] [Fintype ι] in
private lemma eq_comp_extPathPref_of_piLE {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (m : ℕ) {G : (ℕ → S × ℝ≥0∞) → β}
    (hG : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) m] G) (ω : ℕ → S × ℝ≥0∞) :
    G ω = G (extPathPref m (pathPref m ω)) := by
  have hG' : @Measurable _ _ (MeasurableSpace.comap (pathPref m) inferInstance) _ G := by
    have heq := Filtration.piLE_eq_comap_prefix (α := S × ℝ≥0∞) m
    change Filtration.piLE m = MeasurableSpace.comap (pathPref m) inferInstance at heq
    rwa [← heq]
  obtain ⟨U, _, hU⟩ := hG' (measurableSet_singleton (G ω))
  have hmem : ω ∈ pathPref m ⁻¹' U := by rw [hU]; exact Set.mem_singleton _
  have hmem' : extPathPref m (pathPref m ω) ∈ pathPref m ⁻¹' U := by
    simpa [Set.mem_preimage, pathPref_extPathPref] using hmem
  rw [hU] at hmem'; exact hmem'.symm

omit [Countable S] [MeasurableSingletonClass S] [Fintype ι] in
private lemma measurable_comp_extPathPref {β : Type*} [MeasurableSpace β] (m : ℕ)
    {G : (ℕ → S × ℝ≥0∞) → β}
    (hG : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) m] G) :
    Measurable (fun w : Fin (m + 1) → S × ℝ≥0∞ ↦ G (extPathPref m w)) := by
  refine hG.comp ?_
  have heq := Filtration.piLE_eq_comap_prefix (α := S × ℝ≥0∞) m
  change Filtration.piLE m = MeasurableSpace.comap (pathPref m) inferInstance at heq
  rw [heq, measurable_iff_comap_le, MeasurableSpace.comap_comp,
    show pathPref (S := S) m ∘ extPathPref m = id from funext (pathPref_extPathPref m),
    MeasurableSpace.comap_id]

private lemma restrict_staysUpTo_map_prefix_eq {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (n : ℕ) :
    ((jumpChainLaw Δ₁ Φ₁ x₀).restrict {ω | JumpChainStaysUpTo D n ω}).map (pathPref (n + 1)) =
      ((jumpChainLaw Δ₂ Φ₂ x₀).restrict
        {ω | JumpChainStaysUpTo D n ω}).map (pathPref (n + 1)) := by
  let P₁ := jumpChainLaw Δ₁ Φ₁ x₀; let P₂ := jumpChainLaw Δ₂ Φ₂ x₀
  have hD : MeasurableSet D := D.to_countable.measurableSet
  let Dfin : ∀ m : ℕ, Set (Fin (m + 1) → S × ℝ≥0∞) := fun m ↦ {w | ∀ k : Fin (m + 1), (w k).1 ∈ D}
  have hDfin_meas : ∀ m, MeasurableSet (Dfin m) := fun m ↦ by
    rw [show Dfin m = ⋂ k : Fin (m + 1), {w | (w k).1 ∈ D} from by ext; simp [Dfin]]
    exact MeasurableSet.iInter fun k ↦ (measurable_fst.comp (measurable_pi_apply k)) hD
  let Spref : ∀ m : ℕ, Set (Fin (m + 2) → S × ℝ≥0∞) :=
    fun m ↦ {w | ∀ k : Fin (m + 1), (w k.castSucc).1 ∈ D}
  have hSpref_meas : ∀ m, MeasurableSet (Spref m) := fun m ↦ by
    rw [show Spref m = ⋂ k : Fin (m + 1), {w | (w k.castSucc).1 ∈ D} from by ext; simp [Spref]]
    exact MeasurableSet.iInter fun k ↦ (measurable_fst.comp (measurable_pi_apply k.castSucc)) hD
  have hstep_from_Dfin : ∀ m : ℕ,
      (P₁.map (pathPref m)).restrict (Dfin m) = (P₂.map (pathPref m)).restrict (Dfin m) →
      (P₁.map (pathPref (m + 1))).restrict (Spref m) =
        (P₂.map (pathPref (m + 1))).restrict (Spref m) := by
    intro m ih
    let split : (Fin (m + 2) → S × ℝ≥0∞) → (Fin (m + 1) → S × ℝ≥0∞) × (S × ℝ≥0∞) :=
      fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last (m + 1)))
    let unsplit : (Fin (m + 1) → S × ℝ≥0∞) × (S × ℝ≥0∞) → (Fin (m + 2) → S × ℝ≥0∞) :=
      fun p ↦ Fin.snoc p.1 p.2
    have hsplit_m : Measurable split :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply (Fin.last (m + 1)))
    have hunsplit_m : Measurable unsplit := measurable_pi_iff.mpr fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [unsplit, Fin.snoc_last]; exact measurable_snd
      · simp only [unsplit, Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    have h_inv : unsplit ∘ split = id := funext fun w ↦ funext fun i ↦
      Fin.lastCases (by simp [split, unsplit]) (fun j ↦ by simp [split, unsplit]) i
    have h_comp : ∀ P : Measure (ℕ → S × ℝ≥0∞),
        ((P.map (pathPref (m + 1))).restrict (Spref m)).map split =
          ((P.map (fun ω ↦ (pathPref m ω, ω (m + 1)))).restrict (Dfin m ×ˢ Set.univ)) := by
      intro P
      have hpre_S : split ⁻¹' (Dfin m ×ˢ Set.univ) = Spref m := by ext; simp [split, Dfin, Spref]
      ext A hA
      rw [Measure.map_apply hsplit_m hA, Measure.restrict_apply (hsplit_m hA), ← hpre_S,
        ← Set.preimage_inter, ← Measure.map_apply hsplit_m
          (hA.inter ((hDfin_meas m).prod MeasurableSet.univ)),
        Measure.map_map hsplit_m (measurable_pathPref (m + 1)),
        show split ∘ pathPref (m + 1) = fun ω : ℕ → S × ℝ≥0∞ ↦ (pathPref m ω, ω (m + 1)) from rfl,
        Measure.restrict_apply hA]
    suffices hmap_eq : ((P₁.map (pathPref (m + 1))).restrict (Spref m)).map split =
        ((P₂.map (pathPref (m + 1))).restrict (Spref m)).map split by
      have := congrArg (fun μ ↦ μ.map unsplit) hmap_eq
      simpa [Measure.map_map hunsplit_m hsplit_m, h_inv] using this
    rw [h_comp P₁, h_comp P₂]; ext C hC
    rw [Measure.restrict_apply hC, Measure.restrict_apply hC]
    have hcp : ∀ (Δ : ι → S → S) (Φ : ι → S → ℝ),
        (jumpChainLaw Δ Φ x₀).map (fun ω ↦ (pathPref m ω, ω (m + 1))) =
          ((jumpChainLaw Δ Φ x₀).map (pathPref m)) ⊗ₘ
            (jumpChainKernel Δ Φ).comap (fun w : Fin (m + 1) → S × ℝ≥0∞ ↦ w (Fin.last m))
              (measurable_pi_apply _) := fun Δ Φ ↦ by
      rw [jumpChainLaw_def]
      exact TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd _ _ m
    dsimp only [P₁, P₂]
    rw [hcp Δ₁ Φ₁, hcp Δ₂ Φ₂,
      Measure.compProd_apply (hC.inter ((hDfin_meas m).prod MeasurableSet.univ)),
      Measure.compProd_apply (hC.inter ((hDfin_meas m).prod MeasurableSet.univ))]
    have h_ind : ∀ (κ : Kernel (S × ℝ≥0∞) (S × ℝ≥0∞)) [IsMarkovKernel κ]
        (μ : Measure (Fin (m + 1) → S × ℝ≥0∞)),
        (∫⁻ u, (κ.comap (fun w : Fin (m + 1) → S × ℝ≥0∞ ↦ w (Fin.last m))
            (measurable_pi_apply _)) u (Prod.mk u ⁻¹' (C ∩ (Dfin m ×ˢ Set.univ))) ∂μ) =
          ∫⁻ u in Dfin m, κ (u (Fin.last m)) (Prod.mk u ⁻¹' C) ∂μ := fun κ _ μ ↦ by
      rw [← lintegral_indicator (hDfin_meas m)]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Dfin m
      · rw [Set.indicator_of_mem hu, Kernel.comap_apply]; congr 1; ext q; simp [hu]
      · rw [Set.indicator_of_notMem hu, Kernel.comap_apply,
          show Prod.mk u ⁻¹' (C ∩ (Dfin m ×ˢ Set.univ)) = ∅ from by ext q; simp [hu],
          measure_empty]
    rw [h_ind, h_ind,
      setLIntegral_congr_fun (hDfin_meas m) fun u hu ↦ by
        rw [jumpChainKernel_eq_of_mem hΔ hΦ (hu (Fin.last m))],
      show P₁.map (pathPref m) = (jumpChainLaw Δ₁ Φ₁ x₀).map (pathPref m) from rfl]
    change ∫⁻ u in Dfin m, jumpChainKernel Δ₂ Φ₂ (u (Fin.last m)) (Prod.mk u ⁻¹' C)
        ∂(P₁.map (pathPref m)) =
      ∫⁻ u in Dfin m, jumpChainKernel Δ₂ Φ₂ (u (Fin.last m)) (Prod.mk u ⁻¹' C)
        ∂(P₂.map (pathPref m))
    rw [ih]
  have hDfin_eq : ∀ m : ℕ,
      (P₁.map (pathPref m)).restrict (Dfin m) = (P₂.map (pathPref m)).restrict (Dfin m) := by
    intro m; induction m with
    | zero =>
      have hm0 : ∀ P : Measure (ℕ → S × ℝ≥0∞),
          (P.map (fun ω : ℕ → S × ℝ≥0∞ ↦ ω 0)).map (fun (p : S × ℝ≥0∞) (_ : Fin 1) ↦ p) =
            P.map (pathPref 0) := fun P ↦ by
        have h1 : Measurable (fun (p : S × ℝ≥0∞) (_ : Fin 1) ↦ p) :=
          measurable_pi_iff.mpr fun _ ↦ measurable_id
        have h0 : Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ ω 0) := measurable_pi_apply 0
        rw [Measure.map_map h1 h0]
        congr 1; funext ω i; simp [pathPref, Fin.eq_zero i]
      rw [← hm0 P₁, ← hm0 P₂, jumpChainLaw_eval_zero, jumpChainLaw_eval_zero]
    | succ m ih =>
      have hS := hstep_from_Dfin m ih
      have hlast_m : MeasurableSet {w : Fin (m + 2) → S × ℝ≥0∞ | (w (Fin.last (m + 1))).1 ∈ D} :=
        (measurable_fst.comp (measurable_pi_apply (Fin.last (m + 1)))) hD
      have hinter : {w : Fin (m + 2) → S × ℝ≥0∞ | (w (Fin.last (m + 1))).1 ∈ D} ∩ Spref m =
          Dfin (m + 1) := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Spref, Dfin]
        exact ⟨fun ⟨h₁, h₂⟩ k ↦ Fin.lastCases h₁ h₂ k,
          fun h ↦ ⟨h (Fin.last (m + 1)), fun k ↦ h k.castSucc⟩⟩
      have := congrArg (fun μ ↦ μ.restrict {w | (w (Fin.last (m + 1))).1 ∈ D}) hS
      simpa only [Measure.restrict_restrict hlast_m, hinter] using this
  have hSn := hstep_from_Dfin n (hDfin_eq n)
  have hpre : pathPref (n + 1) ⁻¹' Spref n = {ω : ℕ → S × ℝ≥0∞ | JumpChainStaysUpTo D n ω} := by
    ext ω; simp only [Set.mem_preimage, Spref, pathPref, Set.mem_ofPred_eq, jumpChainStaysUpTo_iff]
    exact ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k ↦ h k.val (Nat.lt_succ_iff.mp k.isLt)⟩
  have hmap_res : ∀ P : Measure (ℕ → S × ℝ≥0∞),
      (P.restrict {ω | JumpChainStaysUpTo D n ω}).map (pathPref (n + 1)) =
        (P.map (pathPref (n + 1))).restrict (Spref n) := fun P ↦ by
    ext A hA
    rw [Measure.map_apply (measurable_pathPref (n + 1)) hA,
      Measure.restrict_apply (hA.preimage (measurable_pathPref (n + 1))), ← hpre,
      ← Set.preimage_inter,
      ← Measure.map_apply (measurable_pathPref (n + 1)) (hA.inter (hSpref_meas n)),
      Measure.restrict_apply hA]
  rw [hmap_res P₁, hmap_res P₂, hSn]

/-- Finite-prefix `lintegral` localization: if `(Δ₁, Φ₁)` and `(Δ₂, Φ₂)` agree on `D`, then every
`Filtration.piLE (n + 1)`-measurable functional `G` has identical `lintegral` over
`{ω | JumpChainStaysUpTo D n ω}`. -/
theorem setLIntegral_jumpChainStaysUpTo_congr {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (n : ℕ)
    {G : (ℕ → S × ℝ≥0∞) → ℝ≥0∞}
    (hG : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] G) :
    ∫⁻ ω in {ω | JumpChainStaysUpTo D n ω}, G ω ∂jumpChainLaw Δ₁ Φ₁ x₀ =
      ∫⁻ ω in {ω | JumpChainStaysUpTo D n ω}, G ω ∂jumpChainLaw Δ₂ Φ₂ x₀ := by
  have hGm := measurable_comp_extPathPref (n + 1) hG
  have hconv : ∀ P : Measure (ℕ → S × ℝ≥0∞),
      ∫⁻ ω in {ω | JumpChainStaysUpTo D n ω}, G ω ∂P =
        ∫⁻ w, G (extPathPref (n + 1) w)
          ∂((P.restrict {ω | JumpChainStaysUpTo D n ω}).map (pathPref (n + 1))) := fun P ↦ by
    rw [lintegral_map hGm (measurable_pathPref (n + 1))]
    exact lintegral_congr fun ω ↦ eq_comp_extPathPref_of_piLE (n + 1) hG ω
  rw [hconv, hconv, restrict_staysUpTo_map_prefix_eq hΔ hΦ x₀ n]

/-- Finite-prefix event localization for `Filtration.piLE (n + 1)`-measurable events. -/
theorem jumpChainLaw_inter_staysUpTo_eq {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (n : ℕ)
    {A : Set (ℕ → S × ℝ≥0∞)}
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] A) :
    jumpChainLaw Δ₁ Φ₁ x₀ (A ∩ {ω | JumpChainStaysUpTo D n ω}) =
      jumpChainLaw Δ₂ Φ₂ x₀ (A ∩ {ω | JumpChainStaysUpTo D n ω}) := by
  have hAm : MeasurableSet A := Filtration.le _ (n + 1) A hA
  have h := setLIntegral_jumpChainStaysUpTo_congr hΔ hΦ x₀ n
    (measurable_const.indicator hA :
      Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)]
        (A.indicator fun _ ↦ (1 : ℝ≥0∞)))
  simpa [lintegral_indicator hAm, Measure.restrict_apply hAm] using h

/-- Finite-prefix Bochner `integral` localization for `Filtration.piLE (n + 1)`-measurable
real-valued functionals. -/
theorem setIntegral_jumpChainStaysUpTo_congr {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (n : ℕ)
    {G : (ℕ → S × ℝ≥0∞) → ℝ}
    (hG : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] G) :
    ∫ ω in {ω | JumpChainStaysUpTo D n ω}, G ω ∂jumpChainLaw Δ₁ Φ₁ x₀ =
      ∫ ω in {ω | JumpChainStaysUpTo D n ω}, G ω ∂jumpChainLaw Δ₂ Φ₂ x₀ := by
  have hGm := measurable_comp_extPathPref (n + 1) hG
  have hconv : ∀ P : Measure (ℕ → S × ℝ≥0∞),
      ∫ ω in {ω | JumpChainStaysUpTo D n ω}, G ω ∂P =
        ∫ w, G (extPathPref (n + 1) w)
          ∂((P.restrict {ω | JumpChainStaysUpTo D n ω}).map (pathPref (n + 1))) := fun P ↦ by
    rw [integral_map (measurable_pathPref (n + 1)).aemeasurable hGm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall
      fun ω ↦ eq_comp_extPathPref_of_piLE (n + 1) hG ω)
  rw [hconv, hconv, restrict_staysUpTo_map_prefix_eq hΔ hΦ x₀ n]

/-- General pre-exit `lintegral` localization up to horizon `T`. -/
theorem setLIntegral_jumpChainStaysBefore_congr {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0)
    {H₁ H₂ : (ℕ → S × ℝ≥0∞) → ℝ≥0∞}
    (hloc : ∀ n : ℕ, ∃ G : (ℕ → S × ℝ≥0∞) → ℝ≥0∞,
      Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] G ∧
      ∀ ω, jumpCountAt ω T = n → JumpChainStaysUpTo D n ω → H₁ ω = G ω ∧ H₂ ω = G ω) :
    ∫⁻ ω in {ω | JumpChainStaysBefore D T ω}, H₁ ω ∂jumpChainLaw Δ₁ Φ₁ x₀ =
      ∫⁻ ω in {ω | JumpChainStaysBefore D T ω}, H₂ ω ∂jumpChainLaw Δ₂ Φ₂ x₀ := by
  let E : ℕ → Set (ℕ → S × ℝ≥0∞) :=
    fun n ↦ {ω | jumpCountAt ω T = n} ∩ {ω | JumpChainStaysUpTo D n ω}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    Filtration.le _ (n + 1) _ ((measurableSet_piLE_jumpCountAt_eq T n).inter
      (measurableSet_piLE_succ_jumpChainStaysUpTo D n))
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hij (Nat.cast_injective (h₁.1.symm.trans h₂.1))
  rw [staysBefore_eq_iUnion]
  change (∫⁻ ω in ⋃ n, E n, H₁ ω ∂jumpChainLaw Δ₁ Φ₁ x₀) =
    ∫⁻ ω in ⋃ n, E n, H₂ ω ∂jumpChainLaw Δ₂ Φ₂ x₀
  rw [lintegral_iUnion hE_meas hE_disj H₁, lintegral_iUnion hE_meas hE_disj H₂]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨G, hGm, hGeq⟩ := hloc n
  have hA_pi := measurableSet_piLE_jumpCountAt_eq (S := S) T n
  have hA_m : MeasurableSet {ω : ℕ → S × ℝ≥0∞ | jumpCountAt ω T = n} :=
    Filtration.le _ (n + 1) _ hA_pi
  have hslice : ∀ (P : Measure (ℕ → S × ℝ≥0∞)) (H : (ℕ → S × ℝ≥0∞) → ℝ≥0∞)
      (hHG : ∀ ω, jumpCountAt ω T = n → JumpChainStaysUpTo D n ω → H ω = G ω),
      ∫⁻ ω in E n, H ω ∂P = ∫⁻ ω in {ω | JumpChainStaysUpTo D n ω},
        ({ω | jumpCountAt ω T = n}.indicator G ω) ∂P := fun P H hHG ↦ by
    rw [← Measure.restrict_restrict hA_m, ← lintegral_indicator hA_m]
    refine setLIntegral_congr_fun (measurableSet_jumpChainStaysUpTo D n) fun ω hω ↦ ?_
    by_cases hc : jumpCountAt ω T = n
    · simp [hc, hHG ω hc hω]
    · simp [hc]
  rw [hslice _ H₁ fun ω hc hs ↦ (hGeq ω hc hs).1, hslice _ H₂ fun ω hc hs ↦ (hGeq ω hc hs).2]
  exact setLIntegral_jumpChainStaysUpTo_congr hΔ hΦ x₀ n (hGm.indicator hA_pi)

/-- Pre-exit trajectory probability localization up to horizon `T`. -/
theorem jumpChainLaw_jumpChainStaysBefore_eq {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0) :
    jumpChainLaw Δ₁ Φ₁ x₀ {ω | JumpChainStaysBefore D T ω} =
      jumpChainLaw Δ₂ Φ₂ x₀ {ω | JumpChainStaysBefore D T ω} := by
  simpa using setLIntegral_jumpChainStaysBefore_congr hΔ hΦ x₀ T
    (H₁ := fun _ ↦ 1) (H₂ := fun _ ↦ 1)
    (fun _ ↦ ⟨fun _ ↦ 1, measurable_const, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩)

/-- Real-valued pre-exit trajectory probability localization up to horizon `T`. -/
theorem jumpChainLaw_real_jumpChainStaysBefore_eq {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0) :
    (jumpChainLaw Δ₁ Φ₁ x₀).real {ω | JumpChainStaysBefore D T ω} =
      (jumpChainLaw Δ₂ Φ₂ x₀).real {ω | JumpChainStaysBefore D T ω} := by
  simp only [measureReal_def, jumpChainLaw_jumpChainStaysBefore_eq hΔ hΦ x₀ T]

/-- Exit-event probability localization up to horizon `T`. -/
theorem jumpChainLaw_not_jumpChainStaysBefore_eq {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0) :
    jumpChainLaw Δ₁ Φ₁ x₀ {ω | ¬ JumpChainStaysBefore D T ω} =
      jumpChainLaw Δ₂ Φ₂ x₀ {ω | ¬ JumpChainStaysBefore D T ω} := by
  have hm := measurableSet_jumpChainStaysBefore D T
  change jumpChainLaw Δ₁ Φ₁ x₀ {ω | JumpChainStaysBefore D T ω}ᶜ =
    jumpChainLaw Δ₂ Φ₂ x₀ {ω | JumpChainStaysBefore D T ω}ᶜ
  rw [prob_compl_eq_one_sub hm, prob_compl_eq_one_sub hm,
    jumpChainLaw_jumpChainStaysBefore_eq hΔ hΦ x₀ T]

/-- Real-valued exit-event probability localization up to horizon `T`. -/
theorem jumpChainLaw_real_not_jumpChainStaysBefore_eq {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0) :
    (jumpChainLaw Δ₁ Φ₁ x₀).real {ω | ¬ JumpChainStaysBefore D T ω} =
      (jumpChainLaw Δ₂ Φ₂ x₀).real {ω | ¬ JumpChainStaysBefore D T ω} := by
  simp only [measureReal_def, jumpChainLaw_not_jumpChainStaysBefore_eq hΔ hΦ x₀ T]

/-- Equivalence of `IntegrableOn` over `{JumpChainStaysBefore D T}` for localized functionals. -/
theorem integrableOn_jumpChainStaysBefore_iff {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0)
    {H₁ H₂ : (ℕ → S × ℝ≥0∞) → ℝ} (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hloc : ∀ n : ℕ, ∃ G : (ℕ → S × ℝ≥0∞) → ℝ,
      Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] G ∧
      ∀ ω, jumpCountAt ω T = n → JumpChainStaysUpTo D n ω → H₁ ω = G ω ∧ H₂ ω = G ω) :
    IntegrableOn H₁ {ω | JumpChainStaysBefore D T ω} (jumpChainLaw Δ₁ Φ₁ x₀) ↔
      IntegrableOn H₂ {ω | JumpChainStaysBefore D T ω} (jumpChainLaw Δ₂ Φ₂ x₀) := by
  simp only [IntegrableOn, Integrable, hH₁.aestronglyMeasurable, hH₂.aestronglyMeasurable,
    true_and, HasFiniteIntegral]
  rw [setLIntegral_jumpChainStaysBefore_congr hΔ hΦ x₀ T
    (H₁ := fun ω ↦ ‖H₁ ω‖ₑ) (H₂ := fun ω ↦ ‖H₂ ω‖ₑ) fun n ↦ by
      obtain ⟨G, hGm, hGeq⟩ := hloc n
      exact ⟨fun ω ↦ ‖G ω‖ₑ, measurable_eNorm.comp hGm,
        fun ω hc hs ↦ ⟨by rw [(hGeq ω hc hs).1], by rw [(hGeq ω hc hs).2]⟩⟩]

/-- General pre-exit Bochner `integral` localization up to horizon `T`. -/
theorem setIntegral_jumpChainStaysBefore_congr {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0)
    {H₁ H₂ : (ℕ → S × ℝ≥0∞) → ℝ} (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hloc : ∀ n : ℕ, ∃ G : (ℕ → S × ℝ≥0∞) → ℝ,
      Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] G ∧
      ∀ ω, jumpCountAt ω T = n → JumpChainStaysUpTo D n ω → H₁ ω = G ω ∧ H₂ ω = G ω) :
    ∫ ω in {ω | JumpChainStaysBefore D T ω}, H₁ ω ∂jumpChainLaw Δ₁ Φ₁ x₀ =
      ∫ ω in {ω | JumpChainStaysBefore D T ω}, H₂ ω ∂jumpChainLaw Δ₂ Φ₂ x₀ := by
  by_cases hint₁ : IntegrableOn H₁ {ω | JumpChainStaysBefore D T ω} (jumpChainLaw Δ₁ Φ₁ x₀)
  · have hint₂ := (integrableOn_jumpChainStaysBefore_iff hΔ hΦ x₀ T hH₁ hH₂ hloc).mp hint₁
    let E : ℕ → Set (ℕ → S × ℝ≥0∞) :=
      fun n ↦ {ω | jumpCountAt ω T = n} ∩ {ω | JumpChainStaysUpTo D n ω}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
      Filtration.le _ (n + 1) _ ((measurableSet_piLE_jumpCountAt_eq T n).inter
        (measurableSet_piLE_succ_jumpChainStaysUpTo D n))
    have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hij (Nat.cast_injective (h₁.1.symm.trans h₂.1))
    rw [staysBefore_eq_iUnion] at hint₁ hint₂ ⊢
    change (∫ ω in ⋃ n, E n, H₁ ω ∂jumpChainLaw Δ₁ Φ₁ x₀) =
      ∫ ω in ⋃ n, E n, H₂ ω ∂jumpChainLaw Δ₂ Φ₂ x₀
    rw [integral_iUnion hE_meas hE_disj hint₁, integral_iUnion hE_meas hE_disj hint₂]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨G, hGm, hGeq⟩ := hloc n
    have hA_pi := measurableSet_piLE_jumpCountAt_eq (S := S) T n
    have hA_m : MeasurableSet {ω : ℕ → S × ℝ≥0∞ | jumpCountAt ω T = n} :=
      Filtration.le _ (n + 1) _ hA_pi
    have hslice : ∀ (P : Measure (ℕ → S × ℝ≥0∞)) (H : (ℕ → S × ℝ≥0∞) → ℝ)
        (hHG : ∀ ω, jumpCountAt ω T = n → JumpChainStaysUpTo D n ω → H ω = G ω),
        ∫ ω in E n, H ω ∂P = ∫ ω in {ω | JumpChainStaysUpTo D n ω},
          ({ω | jumpCountAt ω T = n}.indicator G ω) ∂P := fun P H hHG ↦ by
      rw [← Measure.restrict_restrict hA_m, ← integral_indicator hA_m]
      refine setIntegral_congr_fun (measurableSet_jumpChainStaysUpTo D n) fun ω hω ↦ ?_
      by_cases hc : jumpCountAt ω T = n
      · simp [hc, hHG ω hc hω]
      · simp [hc]
    rw [hslice _ H₁ fun ω hc hs ↦ (hGeq ω hc hs).1, hslice _ H₂ fun ω hc hs ↦ (hGeq ω hc hs).2]
    exact setIntegral_jumpChainStaysUpTo_congr hΔ hΦ x₀ n (hGm.indicator hA_pi)
  · have hint₂ : ¬ IntegrableOn H₂ {ω | JumpChainStaysBefore D T ω} (jumpChainLaw Δ₂ Φ₂ x₀) :=
      fun h ↦ hint₁ ((integrableOn_jumpChainStaysBefore_iff hΔ hΦ x₀ T hH₁ hH₂ hloc).mpr h)
    rw [integral_undef hint₁, integral_undef hint₂]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι] in
private lemma jumpProcess_eq_sum_of_jumpCountAt (f : S → ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    {n : ℕ} {ω : ℕ → S × ℝ≥0∞} (hc : jumpCountAt ω T = n) :
    f (jumpProcess ω t) = ∑ k ∈ Finset.range (n + 1),
      if jumpTime ω k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < jumpTime ω (k + 1) then f (ω k).1 else 0 := by
  classical
  have ht_lt : (t : ℝ≥0∞) < jumpTime ω (n + 1) :=
    (ENNReal.coe_le_coe.mpr ht).trans_lt (jumpCountAt_eq_natCast_iff.mp hc).2
  obtain ⟨k₀, hk₀⟩ := exists_jumpCountAt_eq_natCast (jumpCountAt_lt_top_iff.mpr ⟨n + 1, ht_lt⟩).ne
  obtain ⟨hk₀_le, hk₀_lt⟩ := jumpCountAt_eq_natCast_iff.mp hk₀
  have hk₀_n : k₀ ≤ n := by
    by_contra! hgt
    exact ht_lt.not_ge ((monotone_jumpTime ω (Nat.succ_le_of_lt hgt)).trans hk₀_le)
  rw [jumpProcess_eq_of_mem hk₀_le hk₀_lt]
  have huniq : ∀ k ∈ Finset.range (n + 1),
      (if jumpTime ω k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < jumpTime ω (k + 1) then f (ω k).1 else 0) =
        if k = k₀ then f (ω k₀).1 else 0 := fun k _ ↦ by
    by_cases hkk : k = k₀
    · subst hkk; simp [hk₀_le, hk₀_lt]
    · rw [ite_eq_right hkk]
      refine ite_eq_right fun ⟨h₁, h₂⟩ ↦ hkk ?_
      exact Nat.cast_injective ((jumpCountAt_eq_natCast_iff.mpr ⟨h₁, h₂⟩).symm.trans hk₀)
  rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' (Finset.range (n + 1)) k₀]
  simp [Finset.mem_range, Nat.lt_succ_of_le hk₀_n]

/-- Pre-exit Bochner integral localization for point-in-time state observables
`ω ↦ f (jumpProcess ω t)` with `t ≤ T`. -/
theorem setIntegral_jumpChainStaysBefore_jumpProcess_congr {D : Set S} {Δ₁ Δ₂ : ι → S → S}
    {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) {t T : ℝ≥0} (ht : t ≤ T)
    {f₁ f₂ : S → ℝ} (hf : ∀ x ∈ D, f₁ x = f₂ x) :
    ∫ ω in {ω | JumpChainStaysBefore D T ω}, f₁ (jumpProcess ω t) ∂jumpChainLaw Δ₁ Φ₁ x₀ =
      ∫ ω in {ω | JumpChainStaysBefore D T ω}, f₂ (jumpProcess ω t) ∂jumpChainLaw Δ₂ Φ₂ x₀ := by
  classical
  refine setIntegral_jumpChainStaysBefore_congr hΔ hΦ x₀ T
    ((measurable_of_countable f₁).comp (measurable_jumpProcess t))
    ((measurable_of_countable f₂).comp (measurable_jumpProcess t)) fun n ↦ ?_
  let G : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦ ∑ k ∈ Finset.range (n + 1),
    if jumpTime ω k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < jumpTime ω (k + 1) then f₁ (ω k).1 else 0
  have hGm : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)] G := by
    refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hjt_k := (measurable_piLE_jumpTime (S := S) k).mono
      (Filtration.piLE.mono (hk_le.trans (Nat.le_succ n))) le_rfl
    have hjt_k1 := (measurable_piLE_jumpTime (S := S) (k + 1)).mono
      (Filtration.piLE.mono (Nat.succ_le_succ hk_le)) le_rfl
    have hst_k : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)]
        (fun ω : ℕ → S × ℝ≥0∞ ↦ f₁ (ω k).1) :=
      (measurable_of_countable f₁).comp ((measurable_fst.comp (Filtration.adapted_piLE k)).mono
        (Filtration.piLE.mono (hk_le.trans (Nat.le_succ n))) le_rfl)
    exact Measurable.ite
      ((@measurableSet_le _ _ _ _ _ (Filtration.piLE (n + 1)) _ _ _ _ _ hjt_k
          measurable_const).inter
        (@measurableSet_lt _ _ _ _ _ (Filtration.piLE (n + 1)) _ _ _ _ _ measurable_const hjt_k1))
      hst_k measurable_const
  refine ⟨G, hGm, fun ω hc hstay ↦ ⟨jumpProcess_eq_sum_of_jumpCountAt f₁ ht hc, ?_⟩⟩
  rw [jumpProcess_eq_sum_of_jumpCountAt f₂ ht hc]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [hf (ω k).1 (hstay k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]

omit [Fintype ι] in
private lemma measurable_uncurry_time_state {g : ℝ → S → ℝ}
    (hg : ∀ x : S, Measurable (fun s ↦ g s x)) :
    Measurable (Function.uncurry g) := by
  intro U hU
  rw [show Function.uncurry g ⁻¹' U = ⋃ x : S, {s : ℝ | g s x ∈ U} ×ˢ {x} from by
    ext ⟨s, x⟩; simp]
  exact MeasurableSet.iUnion fun x ↦ (hg x hU).prod (measurableSet_singleton x)

/-- Pre-exit Bochner integral localization for pathwise interval integrals
`ω ↦ ∫ s in (0 : ℝ)..(T : ℝ), g s (jumpProcess ω (Real.toNNReal s))`. -/
theorem setIntegral_jumpChainStaysBefore_intervalIntegral_congr {D : Set S}
    {Δ₁ Δ₂ : ι → S → S} {Φ₁ Φ₂ : ι → S → ℝ} (hΔ : ∀ i, ∀ x ∈ D, Δ₁ i x = Δ₂ i x)
    (hΦ : ∀ i, ∀ x ∈ D, Φ₁ i x = Φ₂ i x) (x₀ : S) (T : ℝ≥0)
    {g₁ g₂ : ℝ → S → ℝ} (hg₁ : ∀ x, Measurable (fun s ↦ g₁ s x))
    (hg₂ : ∀ x, Measurable (fun s ↦ g₂ s x)) (hg : ∀ s, ∀ x ∈ D, g₁ s x = g₂ s x) :
    ∫ ω in {ω | JumpChainStaysBefore D T ω},
        (∫ s in (0 : ℝ)..(T : ℝ), g₁ s (jumpProcess ω s.toNNReal)) ∂jumpChainLaw Δ₁ Φ₁ x₀ =
      ∫ ω in {ω | JumpChainStaysBefore D T ω},
        (∫ s in (0 : ℝ)..(T : ℝ), g₂ s (jumpProcess ω s.toNNReal)) ∂jumpChainLaw Δ₂ Φ₂ x₀ := by
  classical
  have hm_int : ∀ (g : ℝ → S → ℝ), (∀ x, Measurable (fun s ↦ g s x)) →
      Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦
        ∫ s in (0 : ℝ)..(T : ℝ), g s (jumpProcess ω s.toNNReal)) :=
    fun g hgm ↦ by
      rw [show (fun ω : ℕ → S × ℝ≥0∞ ↦ ∫ s in (0 : ℝ)..(T : ℝ), g s (jumpProcess ω s.toNNReal)) =
          fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), g s (jumpProcess ω s.toNNReal) from
        funext fun _ ↦ intervalIntegral.integral_of_le T.coe_nonneg]
      exact (((measurable_uncurry_time_state hgm).comp
        (measurable_snd.prodMk (measurable_uncurry_jumpProcess.comp
          ((measurable_real_toNNReal.comp measurable_snd).prodMk
            measurable_fst)))).stronglyMeasurable).integral_prod_right'.measurable
  refine setIntegral_jumpChainStaysBefore_congr hΔ hΦ x₀ T
    (hm_int g₁ hg₁) (hm_int g₂ hg₂) fun n ↦ ?_
  let m := Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) (n + 1)
  let mR : MeasurableSpace ℝ := inferInstance
  let G : (ℕ → S × ℝ≥0∞) → ℝ := fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (T : ℝ),
    ∑ k ∈ Finset.range (n + 1),
      if jumpTime ω k ≤ (s.toNNReal : ℝ≥0∞) ∧ (s.toNNReal : ℝ≥0∞) < jumpTime ω (k + 1)
        then g₁ s (ω k).1 else 0
  have hGm : Measurable[m] G := by
    have hker : @Measurable ((ℕ → S × ℝ≥0∞) × ℝ) ℝ (m.prod mR) mR
        (fun p ↦ ∑ k ∈ Finset.range (n + 1),
          if jumpTime p.1 k ≤ (p.2.toNNReal : ℝ≥0∞) ∧ (p.2.toNNReal : ℝ≥0∞) < jumpTime p.1 (k + 1)
            then g₁ p.2 (p.1 k).1 else 0) := by
      refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hjt_k := ((measurable_piLE_jumpTime (S := S) k).mono
        (Filtration.piLE.mono (hk_le.trans (Nat.le_succ n))) le_rfl).comp
          (@measurable_fst _ _ m mR)
      have hjt_k1 := ((measurable_piLE_jumpTime (S := S) (k + 1)).mono
        (Filtration.piLE.mono (Nat.succ_le_succ hk_le)) le_rfl).comp
          (@measurable_fst _ _ m mR)
      have hs_coe := measurable_coe_nnreal_ennreal.comp
        (measurable_real_toNNReal.comp (@measurable_snd _ _ m mR))
      have hadapt := Filtration.adapted_piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) k
      have hst_k := ((measurable_fst.comp hadapt).mono
        (Filtration.piLE.mono (hk_le.trans (Nat.le_succ n))) le_rfl).comp
          (@measurable_fst _ _ m mR)
      exact Measurable.ite
        ((@measurableSet_le _ _ _ _ _ (m.prod mR) _ _ _ _ _ hjt_k hs_coe).inter
          (@measurableSet_lt _ _ _ _ _ (m.prod mR) _ _ _ _ _ hs_coe hjt_k1))
        ((measurable_uncurry_time_state hg₁).comp ((@measurable_snd _ _ m mR).prodMk hst_k))
        measurable_const
    exact (@MeasureTheory.StronglyMeasurable.integral_prod_right' (ℕ → S × ℝ≥0∞) ℝ ℝ
      m mR (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) _ _ _ _ hker.stronglyMeasurable).measurable
  refine ⟨G, hGm, fun ω hc hstay ↦ ?_⟩
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]
  refine ⟨setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      jumpProcess_eq_sum_of_jumpCountAt (g₁ s) (Real.toNNReal_le_iff_le_coe.mpr hs.2) hc,
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_⟩
  rw [jumpProcess_eq_sum_of_jumpCountAt (g₂ s) (Real.toNNReal_le_iff_le_coe.mpr hs.2) hc]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [hg s (ω k).1 (hstay k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]

end Localization

/-! ### 4. Explosive vs. Stopped Non-Vacuity and Sharpness Witnesses -/

section StoppedWitness

/-- Stopping the explosive `2 ^ n` pure-birth chain outside `{0}` produces an almost surely
non-explosive pure-jump chain. -/
theorem ae_tendsto_jumpTime_stoppedJumpRate_natExp_zero :
    ∀ᵐ ω ∂jumpChainLaw natExpJumpMap (stoppedJumpRate ({0} : Set ℕ) natExpJumpRate) 0,
      Tendsto (jumpTime ω) atTop (𝓝 ⊤) := by
  have h1 : totalJumpRate (stoppedJumpRate ({0} : Set ℕ) natExpJumpRate) 0 = 1 := by
    rw [totalJumpRate_stoppedJumpRate_of_mem natExpJumpRate (Set.mem_singleton 0),
      totalJumpRate_apply, Fintype.sum_unique]
    exact pow_zero 2
  have hle : ∀ n : ℕ, totalJumpRate (stoppedJumpRate ({0} : Set ℕ) natExpJumpRate) n ≤ 1 := by
    intro n
    by_cases hn : n ∈ ({0} : Set ℕ)
    · rw [Set.mem_singleton_iff.mp hn, h1]
    · rw [totalJumpRate_stoppedJumpRate_of_notMem natExpJumpRate hn]; exact zero_le_one
  exact ae_tendsto_jumpTime_nhds_top natExpJumpMap (stoppedJumpRate ({0} : Set ℕ) natExpJumpRate) 0
    hle

/-- Even though `(natExpJumpMap, natExpJumpRate)` explodes almost surely, its localized pre-exit
probability on `{0}` up to horizon `T` equals `exp (-T)`. -/
theorem jumpChainLaw_real_staysBefore_natExp_zero (T : ℝ≥0) :
    (jumpChainLaw natExpJumpMap natExpJumpRate 0).real
        {ω | JumpChainStaysBefore ({0} : Set ℕ) T ω} =
      Real.exp (-(T : ℝ)) := by
  let D : Set ℕ := {0}
  let P_stop := jumpChainLaw natExpJumpMap (stoppedJumpRate D natExpJumpRate) 0
  have hrate0 : natExpJumpRate () 0 = 1 := pow_zero 2
  have hmap0 : natExpJumpMap () 0 = 1 := rfl
  have htot0 : totalJumpRate (stoppedJumpRate D natExpJumpRate) 0 = 1 := by
    rw [totalJumpRate_stoppedJumpRate_of_mem natExpJumpRate (Set.mem_singleton 0),
      totalJumpRate_apply, Fintype.sum_unique]
    exact pow_zero 2
  have htot_le : ∀ n : ℕ, totalJumpRate (stoppedJumpRate D natExpJumpRate) n ≤ 1 := by
    intro n
    by_cases hn : n ∈ D
    · rw [Set.mem_singleton_iff.mp hn, htot0]
    · rw [totalJumpRate_stoppedJumpRate_of_notMem natExpJumpRate hn]; exact zero_le_one
  rw [jumpChainLaw_real_jumpChainStaysBefore_eq (Δ₂ := natExpJumpMap)
    (Φ₂ := stoppedJumpRate D natExpJumpRate) (fun _ _ _ ↦ rfl)
    (fun i _ hx ↦ (stoppedJumpRate_of_mem natExpJumpRate i hx).symm) 0 T]
  have hae0 : ∀ᵐ ω ∂P_stop, ω 0 = (0, 0) := jumpChainLaw_ae_eval_zero _ _ 0
  have hae1 : ∀ᵐ ω ∂P_stop, (ω 1).1 = 1 := by
    rw [ae_iff, show {ω : ℕ → ℕ × ℝ≥0∞ | ¬ (ω 1).1 = 1} =
        ((Prod.fst ∘ fun ω : ℕ → ℕ × ℝ≥0∞ ↦ ω 1) ⁻¹' ({1}ᶜ : Set ℕ)) from by ext; simp,
      ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply 1))
        (measurableSet_singleton 1).compl,
      ← Measure.map_map measurable_fst (measurable_pi_apply 1), jumpChainLaw_eval_one]
    have h0D : (0 : ℕ) ∈ D := Set.mem_singleton 0
    have hnn : ∀ i : Unit, 0 ≤ stoppedJumpRate D natExpJumpRate i 0 := fun _ ↦ by
      rw [stoppedJumpRate_of_mem natExpJumpRate _ h0D, hrate0]; exact zero_le_one
    rw [Measure.map_apply measurable_fst (measurableSet_singleton 1).compl,
      show Prod.fst ⁻¹' ({1}ᶜ : Set ℕ) = ({1}ᶜ : Set ℕ) ×ˢ Set.univ from by ext; simp,
      Measure.prod_prod, measure_univ, mul_one,
      prob_compl_eq_zero_iff (measurableSet_singleton 1),
      jumpStepKernel_apply_singleton hnn 1,
      ite_eq_left (htot0.symm ▸ zero_lt_one), Fintype.sum_unique, htot0,
      stoppedJumpRate_of_mem natExpJumpRate () h0D, hrate0, hmap0]
    simp
  have hcnt : ∀ᵐ ω ∂P_stop, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ :=
    ae_jumpCountAt_lt_top _ _ 0 htot_le
  have hae_eq : ({ω | JumpChainStaysBefore D T ω} : Set (ℕ → ℕ × ℝ≥0∞)) =ᵐ[P_stop]
      {ω | ENNReal.ofReal (T : ℝ) < (ω 1).2} := by
    filter_upwards [hae0, hae1, hcnt] with ω h0 h1 hfin
    simp only [jumpChainStaysBefore_iff, ENNReal.ofReal_coe_nnreal]
    refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hgt ↦ ⟨hfin T, fun l hl ↦ ?_⟩⟩
    · by_contra! hle
      have hjt1 : jumpTime ω 1 ≤ (T : ℝ≥0∞) := by simpa [jumpTime_succ, jumpTime_zero] using hle
      have hmem := Set.mem_singleton_iff.mp (hall 1 hjt1)
      omega
    · rcases l with _ | l
      · simp [D, congrArg Prod.fst h0]
      · exfalso
        have hjt1 : jumpTime ω 1 ≤ jumpTime ω (l + 1) :=
          monotone_jumpTime ω (Nat.succ_le_succ l.zero_le)
        have h1_le : (ω 1).2 ≤ (T : ℝ≥0∞) := by
          simpa [jumpTime_succ, jumpTime_zero] using hjt1.trans hl
        exact not_lt_of_ge h1_le hgt
  rw [measureReal_congr hae_eq]
  dsimp only [P_stop]
  rw [jumpChainLaw_waiting_gt_real natExpJumpMap (stoppedJumpRate D natExpJumpRate)
    (htot0.symm ▸ zero_le_one) T.coe_nonneg, htot0, neg_one_mul]

/-- Sharpness of restricting path-law localization to `JumpChainStaysBefore D T`: on the full
path space, the `{0}`-stopped path law is distinct from the explosive unstopped `natExpJumpRate`
law. -/
theorem jumpChainLaw_stoppedJumpRate_natExp_ne :
    jumpChainLaw natExpJumpMap (stoppedJumpRate ({0} : Set ℕ) natExpJumpRate) 0 ≠
      jumpChainLaw natExpJumpMap natExpJumpRate 0 := by
  intro heq
  have h1 := ae_tendsto_jumpTime_stoppedJumpRate_natExp_zero
  rw [heq] at h1
  have hfalse : ∀ᵐ _ : ℕ → ℕ × ℝ≥0∞ ∂jumpChainLaw natExpJumpMap natExpJumpRate 0, False := by
    filter_upwards [h1, ae_not_tendsto_jumpTime_natExp] with _ ha hb using hb ha
  exact absurd (ae_iff.mp hfalse) (by simp)

end StoppedWitness

end ProbabilityTheory

end
