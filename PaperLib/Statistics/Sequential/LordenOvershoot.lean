module

public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.WaldIdentity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Lorden's Excess-Over-the-Boundary Inequality and Asymptotic Stopping Ratios

This module formalizes Gary Lorden's (1970) excess-over-the-boundary theorem for random walks with
positive drift and its consequences for one-sided sequential first-passage times and Page's
cumulative sum (CUSUM) stopping rule.

We introduce `cusumPosStoppingTime`, `firstPassageTime`, and `strictFirstPassageTime` starting at
horizon `1`, prove expectation finiteness under positive drift via upper truncation and optional
stopping, establish subadditivity and running-maximum excursion integration to derive Lorden's
Theorem 1 overshoot and delay bounds for `0 ≤ b`, and combine the upper bound with Etemadi's strong
law of large numbers to prove asymptotic ratio `1` as `b → ∞`.

## Main declarations

- `ProbabilityTheory.cusumPosStoppingTime`, `ProbabilityTheory.firstPassageTime`,
  `ProbabilityTheory.strictFirstPassageTime`.
- `ProbabilityTheory.cusumPosStoppingTime_le_firstPassageTime`,
  `ProbabilityTheory.firstPassageTime_le_strictFirstPassageTime`.
- `ProbabilityTheory.lintegral_strictFirstPassageTime_ne_top`,
  `ProbabilityTheory.lintegral_firstPassageTime_ne_top`,
  `ProbabilityTheory.lintegral_cusumPosStoppingTime_ne_top`,
  `ProbabilityTheory.integral_untopA_cusumPosStoppingTime_le_of_min_pos`,
  `ProbabilityTheory.exists_linear_bound_integral_untopA_cusumPosStoppingTime`.
- `ProbabilityTheory.integral_overshoot_strictFirstPassageTime_le`,
  `ProbabilityTheory.integral_untopA_strictFirstPassageTime_le`,
  `ProbabilityTheory.integral_untopA_firstPassageTime_le`,
  `ProbabilityTheory.integral_untopA_cusumPosStoppingTime_le`,
  `ProbabilityTheory.integral_overshoot_firstPassageTime_le`,
  `ProbabilityTheory.integral_overshoot_cusumPosStoppingTime_le`.
- `ProbabilityTheory.tendsto_integral_cusumPosStoppingTime_div`,
  `ProbabilityTheory.tendsto_integral_cusumStoppingTime_div`.

## References

* Wuxia Chen, Sean Moushegian, Vahid Tarokh, Taposh Banerjee, *Score-Based Quickest Change
  Detection and Fault Identification for Multi-Stream Signals*, arXiv:2511.03967 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Positive-time CUSUM and random-walk first-passage stopping times -/

section StoppingTimes
variable {Ω : Type*}

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma natCast_le_natCast {a b : ℕ} : (a : WithTop ℕ) ≤ (b : WithTop ℕ) ↔ a ≤ b := by
  rw [natCast_eq_some, natCast_eq_some]; exact WithTop.coe_le_coe

private lemma natCast_lt_natCast {a b : ℕ} : (a : WithTop ℕ) < (b : WithTop ℕ) ↔ a < b := by
  rw [natCast_eq_some, natCast_eq_some]; exact WithTop.coe_lt_coe

private lemma stoppedValue_coe {β : Type*} (u : ℕ → Ω → β) {τ : Ω → WithTop ℕ} {k : ℕ} {ω : Ω}
    (h : τ ω = (k : WithTop ℕ)) : stoppedValue u τ ω = u k ω := by
  change u (τ ω).untopA ω = u k ω; rw [h]; rfl

private lemma sInf_image_one_le_eq_hittingAfter (u : ℕ → Ω → ℝ) (S : Set ℝ) (ω : Ω) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ u n ω ∈ S}) =
      Function.hittingAfter (u · ω) S 1 := by
  classical
  rw [Function.hittingAfter_def]; split_ifs with h
  · refine le_antisymm (natCast_eq_some _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩; exact natCast_le_natCast.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | 1 ≤ n ∧ u n ω ∈ S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

private lemma sInf_image_one_le_le_iff {u : ℕ → Ω → ℝ} {S : Set ℝ} {n : ℕ} {ω : Ω} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ u k ω ∈ S}) ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ u k ω ∈ S := by
  rw [sInf_image_one_le_eq_hittingAfter, natCast_eq_some, Function.hittingAfter_le_iff]
  simp [and_assoc]

/-- Positive-time CUSUM stopping time `inf {n ≥ 1 | b ≤ cusumProcess Z n ω}` in `WithTop ℕ`. -/
noncomputable def cusumPosStoppingTime (Z : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ cusumProcess Z n ω})

/-- Definitional formula for `cusumPosStoppingTime`. -/
theorem cusumPosStoppingTime_def (Z : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    cusumPosStoppingTime Z b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ cusumProcess Z n ω}) := by rfl

/-- `cusumPosStoppingTime Z b` equals
`fun ω ↦ Function.hittingAfter (cusumProcess Z · ω) (Set.Ici b) 1`. -/
theorem cusumPosStoppingTime_eq_hittingAfter (Z : ℕ → Ω → ℝ) (b : ℝ) :
    cusumPosStoppingTime Z b =
      fun ω ↦ Function.hittingAfter (cusumProcess Z · ω) (Set.Ici b) 1 :=
  funext (sInf_image_one_le_eq_hittingAfter (cusumProcess Z) (Set.Ici b))

/-- `cusumPosStoppingTime Z b ω ≤ n` iff `cusumProcess Z` reaches `b` at some `1 ≤ k ≤ n`. -/
theorem cusumPosStoppingTime_le_iff {Z : ℕ → Ω → ℝ} {b : ℝ} {n : ℕ} {ω : Ω} :
    cusumPosStoppingTime Z b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ b ≤ cusumProcess Z k ω := by
  simpa only [cusumPosStoppingTime_def, mem_Ici] using
    sInf_image_one_le_le_iff (u := cusumProcess Z) (S := Set.Ici b) (n := n) (ω := ω)

/-- `cusumPosStoppingTime Z b ω = ⊤` iff `cusumProcess Z n ω < b` for all `1 ≤ n`. -/
@[simp, grind =] theorem cusumPosStoppingTime_eq_top_iff {Z : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} :
    cusumPosStoppingTime Z b ω = ⊤ ↔ ∀ n, 1 ≤ n → cusumProcess Z n ω < b := by
  rw [cusumPosStoppingTime_eq_hittingAfter, Function.hittingAfter_eq_top_iff]; simp

/-- `cusumPosStoppingTime Z b ω` is everywhere at least `1`. -/
theorem one_le_cusumPosStoppingTime (Z : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ cusumPosStoppingTime Z b ω := by
  refine le_sInf ?_; rintro _ ⟨k, ⟨hk, _⟩, rfl⟩; exact natCast_le_natCast.mpr hk

/-- For `0 < b`, `cusumPosStoppingTime Z b` coincides with `cusumStoppingTime Z b`. -/
theorem cusumPosStoppingTime_eq_cusumStoppingTime_of_pos {Z : ℕ → Ω → ℝ} {b : ℝ} (hb : 0 < b) :
    cusumPosStoppingTime Z b = cusumStoppingTime Z b := by
  ext ω; rw [cusumPosStoppingTime_def, cusumStoppingTime_def]; congr 2; ext n
  simp only [mem_ofPred_eq, and_iff_right_iff_imp]; intro hge
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (hge.trans_eq (cusumProcess_zero Z ω)) hb.not_ge
  · exact hn

/-- `cusumPosStoppingTime Z b` is an `ℱ`-stopping time when `Z n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_cusumPosStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (b : ℝ) :
    IsStoppingTime ℱ (cusumPosStoppingTime Z b) :=
  cusumPosStoppingTime_eq_hittingAfter Z b ▸
    (stronglyAdapted_cusumProcess hZ).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- On `{cusumPosStoppingTime Z b ≠ ⊤}`, the stopped CUSUM process is at least `b`. -/
theorem stoppedValue_cusumProcess_cusumPosStoppingTime_ge_of_ne_top
    {Z : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} (hne : cusumPosStoppingTime Z b ω ≠ ⊤) :
    b ≤ stoppedValue (cusumProcess Z) (cusumPosStoppingTime Z b) ω := by
  rw [cusumPosStoppingTime_eq_hittingAfter] at hne ⊢
  exact Function.hittingAfter_mem_of_ne_top hne

/-- For `1 ≤ k` strictly before `cusumPosStoppingTime Z b ω`, `cusumProcess Z k ω < b`. -/
theorem cusumProcess_lt_of_lt_cusumPosStoppingTime {Z : ℕ → Ω → ℝ} {b : ℝ} {k : ℕ} {ω : Ω}
    (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ) < cusumPosStoppingTime Z b ω) :
    cusumProcess Z k ω < b := by
  rw [cusumPosStoppingTime_eq_hittingAfter, natCast_eq_some] at hk
  exact not_le.mp (Function.notMem_of_lt_hittingAfter hk1 hk)

/-- Weak random-walk first-passage time `inf {n ≥ 1 | b ≤ partialSumProcess X n ω}`. -/
noncomputable def firstPassageTime (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ partialSumProcess X n ω})

/-- Definitional formula for `firstPassageTime`. -/
theorem firstPassageTime_def (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    firstPassageTime X b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ partialSumProcess X n ω}) := by rfl

/-- `firstPassageTime X b` equals
`fun ω ↦ Function.hittingAfter (partialSumProcess X · ω) (Set.Ici b) 1`. -/
theorem firstPassageTime_eq_hittingAfter (X : ℕ → Ω → ℝ) (b : ℝ) :
    firstPassageTime X b =
      fun ω ↦ Function.hittingAfter (partialSumProcess X · ω) (Set.Ici b) 1 :=
  funext (sInf_image_one_le_eq_hittingAfter (partialSumProcess X) (Set.Ici b))

/-- `firstPassageTime X b ω ≤ n` iff `partialSumProcess X` reaches `b` at some `1 ≤ k ≤ n`. -/
theorem firstPassageTime_le_iff {X : ℕ → Ω → ℝ} {b : ℝ} {n : ℕ} {ω : Ω} :
    firstPassageTime X b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ b ≤ partialSumProcess X k ω := by
  simpa only [firstPassageTime_def, mem_Ici] using
    sInf_image_one_le_le_iff (u := partialSumProcess X) (S := Set.Ici b) (n := n) (ω := ω)

/-- `firstPassageTime X b ω = ⊤` iff `partialSumProcess X n ω < b` for all `1 ≤ n`. -/
@[simp, grind =] theorem firstPassageTime_eq_top_iff {X : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} :
    firstPassageTime X b ω = ⊤ ↔ ∀ n, 1 ≤ n → partialSumProcess X n ω < b := by
  rw [firstPassageTime_eq_hittingAfter, Function.hittingAfter_eq_top_iff]; simp

/-- `firstPassageTime X b ω` is everywhere at least `1`. -/
theorem one_le_firstPassageTime (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ firstPassageTime X b ω := by
  refine le_sInf ?_; rintro _ ⟨k, ⟨hk, _⟩, rfl⟩; exact natCast_le_natCast.mpr hk

/-- `firstPassageTime X b` is an `ℱ`-stopping time when `X n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_firstPassageTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) (b : ℝ) :
    IsStoppingTime ℱ (firstPassageTime X b) :=
  firstPassageTime_eq_hittingAfter X b ▸
    (stronglyAdapted_partialSumProcess hX).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- On `{firstPassageTime X b ≠ ⊤}`, the stopped partial sum is at least `b`. -/
theorem stoppedValue_partialSumProcess_firstPassageTime_ge_of_ne_top
    {X : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} (hne : firstPassageTime X b ω ≠ ⊤) :
    b ≤ stoppedValue (partialSumProcess X) (firstPassageTime X b) ω := by
  rw [firstPassageTime_eq_hittingAfter] at hne ⊢
  exact Function.hittingAfter_mem_of_ne_top hne

/-- For `1 ≤ k` strictly before `firstPassageTime X b ω`, `partialSumProcess X k ω < b`. -/
theorem partialSumProcess_lt_of_lt_firstPassageTime {X : ℕ → Ω → ℝ} {b : ℝ} {k : ℕ} {ω : Ω}
    (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ) < firstPassageTime X b ω) :
    partialSumProcess X k ω < b := by
  rw [firstPassageTime_eq_hittingAfter, natCast_eq_some] at hk
  exact not_le.mp (Function.notMem_of_lt_hittingAfter hk1 hk)

/-- Strict random-walk first-passage time `inf {n ≥ 1 | b < partialSumProcess X n ω}`. -/
noncomputable def strictFirstPassageTime (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b < partialSumProcess X n ω})

/-- Definitional formula for `strictFirstPassageTime`. -/
theorem strictFirstPassageTime_def (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    strictFirstPassageTime X b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b < partialSumProcess X n ω}) := by rfl

/-- `strictFirstPassageTime X b` equals
`fun ω ↦ Function.hittingAfter (partialSumProcess X · ω) (Set.Ioi b) 1`. -/
theorem strictFirstPassageTime_eq_hittingAfter (X : ℕ → Ω → ℝ) (b : ℝ) :
    strictFirstPassageTime X b =
      fun ω ↦ Function.hittingAfter (partialSumProcess X · ω) (Set.Ioi b) 1 :=
  funext (sInf_image_one_le_eq_hittingAfter (partialSumProcess X) (Set.Ioi b))

/-- `strictFirstPassageTime X b ω ≤ n` iff `partialSumProcess X` exceeds `b` by time `n ≥ 1`. -/
theorem strictFirstPassageTime_le_iff {X : ℕ → Ω → ℝ} {b : ℝ} {n : ℕ} {ω : Ω} :
    strictFirstPassageTime X b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ b < partialSumProcess X k ω := by
  simpa only [strictFirstPassageTime_def, mem_Ioi] using
    sInf_image_one_le_le_iff (u := partialSumProcess X) (S := Set.Ioi b) (n := n) (ω := ω)

/-- `strictFirstPassageTime X b ω = ⊤` iff `partialSumProcess X n ω ≤ b` for all `1 ≤ n`. -/
@[simp, grind =] theorem strictFirstPassageTime_eq_top_iff {X : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} :
    strictFirstPassageTime X b ω = ⊤ ↔ ∀ n, 1 ≤ n → partialSumProcess X n ω ≤ b := by
  rw [strictFirstPassageTime_eq_hittingAfter, Function.hittingAfter_eq_top_iff]; simp

/-- `strictFirstPassageTime X b ω` is everywhere at least `1`. -/
theorem one_le_strictFirstPassageTime (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ strictFirstPassageTime X b ω := by
  refine le_sInf ?_; rintro _ ⟨k, ⟨hk, _⟩, rfl⟩; exact natCast_le_natCast.mpr hk

/-- `strictFirstPassageTime X b` is an `ℱ`-stopping time when `X n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_strictFirstPassageTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} (hX : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) (b : ℝ) :
    IsStoppingTime ℱ (strictFirstPassageTime X b) :=
  strictFirstPassageTime_eq_hittingAfter X b ▸
    (stronglyAdapted_partialSumProcess hX).adapted.isStoppingTime_hittingAfter measurableSet_Ioi

/-- On `{strictFirstPassageTime X b ≠ ⊤}`, the stopped partial sum strictly exceeds `b`. -/
theorem stoppedValue_partialSumProcess_strictFirstPassageTime_gt_of_ne_top
    {X : ℕ → Ω → ℝ} {b : ℝ} {ω : Ω} (hne : strictFirstPassageTime X b ω ≠ ⊤) :
    b < stoppedValue (partialSumProcess X) (strictFirstPassageTime X b) ω := by
  rw [strictFirstPassageTime_eq_hittingAfter] at hne ⊢
  exact Function.hittingAfter_mem_of_ne_top hne

/-- For `1 ≤ k` strictly before `strictFirstPassageTime X b ω`, `partialSumProcess X k ω ≤ b`. -/
theorem partialSumProcess_le_of_lt_strictFirstPassageTime {X : ℕ → Ω → ℝ} {b : ℝ} {k : ℕ} {ω : Ω}
    (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ) < strictFirstPassageTime X b ω) :
    partialSumProcess X k ω ≤ b := by
  rw [strictFirstPassageTime_eq_hittingAfter, natCast_eq_some] at hk
  exact not_lt.mp (Function.notMem_of_lt_hittingAfter hk1 hk)

private lemma strictFirstPassageTime_mono_threshold (X : ℕ → Ω → ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (ω : Ω) : strictFirstPassageTime X b₁ ω ≤ strictFirstPassageTime X b₂ ω :=
  sInf_le_sInf (Set.image_mono fun _ hn ↦ ⟨hn.1, hb.trans_lt hn.2⟩)

/-- Pathwise ordering `cusumPosStoppingTime X b ω ≤ firstPassageTime X b ω` for all `b` and `ω`. -/
theorem cusumPosStoppingTime_le_firstPassageTime (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    cusumPosStoppingTime X b ω ≤ firstPassageTime X b ω :=
  sInf_le_sInf (Set.image_mono fun n hn ↦ ⟨hn.1, hn.2.trans (sum_range_le_cusumProcess X n ω)⟩)

/-- Pathwise ordering `firstPassageTime X b ω ≤ strictFirstPassageTime X b ω`. -/
theorem firstPassageTime_le_strictFirstPassageTime (X : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    firstPassageTime X b ω ≤ strictFirstPassageTime X b ω :=
  sInf_le_sInf (Set.image_mono fun _ hn ↦ ⟨hn.1, hn.2.le⟩)

end StoppingTimes

/-! ### Finiteness of expected first-passage times for positive-drift i.i.d. walks -/

private lemma toENNReal_natCast (k : ℕ) : ENat.toENNReal (k : WithTop ℕ) = (k : ℝ≥0∞) :=
  ENat.toENNReal_coe k

private lemma ofReal_untopA_eq_toENNReal_of_ne_top {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  lift t to ℕ using ht with k
  change ENNReal.ofReal (((k : WithTop ℕ).untopA : ℕ) : ℝ) = ENat.toENNReal (k : WithTop ℕ)
  have huntop : (((k : WithTop ℕ).untopA : ℕ) : ℝ) = (k : ℝ) := rfl
  rw [huntop, ENNReal.ofReal_natCast, toENNReal_natCast]

private lemma integrable_and_integral_untopA_of_lintegral_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P ∧
      ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hm : Measurable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ.measurable'
  have hlint : ∫⁻ ω, ENNReal.ofReal (((τ ω).untopA : ℕ) : ℝ) ∂P =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := lintegral_congr_ae
    ((hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hfin).mono fun _ ↦
      ofReal_untopA_eq_toENNReal_of_ne_top)
  refine ⟨⟨hm.stronglyMeasurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr
      (hlint.trans_lt (lt_top_iff_ne_top.mpr hfin))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hm.stronglyMeasurable.aestronglyMeasurable, hlint]

private lemma tendsto_integral_min_natCast
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hX₀_int : Integrable X₀ P) :
    Tendsto (fun K : ℕ ↦ ∫ ω, min (X₀ ω) (K : ℝ) ∂P) atTop (𝓝 (∫ ω, X₀ ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |X₀ ω|)
    (fun K ↦ (hX₀.min measurable_const).aestronglyMeasurable) hX₀_int.abs (fun K ↦ ?_) ?_
  · refine Eventually.of_forall fun ω ↦ ?_; rw [Real.norm_eq_abs]
    rcases le_total (X₀ ω) (K : ℝ) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, abs_of_nonneg (Nat.cast_nonneg K),
        abs_of_nonneg ((Nat.cast_nonneg K).trans hge)]; exact hge
  · refine Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (X₀ ω)
    filter_upwards [eventually_ge_atTop K₀] with K hK
    exact (min_eq_left (hK₀.trans (Nat.cast_le.mpr hK))).symm

section Finiteness
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
  (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_int : Integrable (X 0) P)
  (hμ : 0 < ∫ ω, X 0 ω ∂P)
include hX hindep hident hX0_int

private lemma lintegral_strictFirstPassageTime_le_of_min_pos (K : ℕ)
    (hμK : 0 < ∫ ω, min (X 0 ω) (K : ℝ) ∂P) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X b ω) ∂P ≤
      ENNReal.ofReal ((b + (K : ℝ)) / ∫ ω, min (X 0 ω) (K : ℝ) ∂P) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ min (X k ω) (K : ℝ)
  have hY : ∀ k, Measurable (Y k) := fun k ↦ (hX k).min measurable_const
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ min x (K : ℝ)) (fun _ ↦ measurable_id.min measurable_const)
  have hidentY : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ (hident k).comp (measurable_id.min measurable_const)
  have hY_int : ∀ k, Integrable (Y k) P :=
    fun k ↦ (hidentY k).symm.integrable_snd (hX0_int.inf (integrable_const _))
  let ℱY := prefixFiltration Y hY
  have hY_sm : ∀ k, StronglyMeasurable[ℱY (k + 1)] (Y k) :=
    fun k ↦ (measurable_prefixFiltration_succ Y hY k).stronglyMeasurable
  have hmeanY : ∀ k, P[Y k | ℱY k] =ᵐ[P] fun _ ↦ ∫ ω, Y 0 ω ∂P := fun k ↦ by
    filter_upwards [condExp_comp_of_indep hY_sm (hindepY.indep_prefixFiltration hY)
      id measurable_id k] with ω hω
    simpa [(hidentY k).integral_eq] using hω
  let τ := strictFirstPassageTime Y b
  have hτ : IsStoppingTime ℱY τ := isStoppingTime_strictFirstPassageTime hY_sm b
  have hN_bdd : ∀ N : ℕ, ∫⁻ ω, ENat.toENNReal (min (τ ω) (N : WithTop ℕ)) ∂P ≤
      ENNReal.ofReal ((b + K) / ∫ ω, Y 0 ω ∂P) := by
    intro N; let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
    change ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≤ ENNReal.ofReal ((b + K) / ∫ ω, Y 0 ω ∂P)
    have hpt : ∀ ω, stoppedValue (partialSumProcess Y) τN ω ≤ b + (K : ℝ) := fun ω ↦ by
      lift τN ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top
        (min_le_right (τ ω) (N : WithTop ℕ)) with m hm
      rw [stoppedValue_coe (partialSumProcess Y) hm.symm]
      rcases m with _ | _ | j
      · simp only [partialSumProcess_zero]; positivity
      · rw [partialSumProcess_one]; exact (min_le_right _ _).trans (le_add_of_nonneg_left hb)
      · have hj_lt : ((j + 1 : ℕ) : WithTop ℕ) < τ ω := lt_of_lt_of_le
          (natCast_lt_natCast.mpr (Nat.lt_succ_self (j + 1)))
          (le_of_eq_of_le hm (min_le_left (τ ω) (N : WithTop ℕ)))
        rw [partialSumProcess_succ]
        exact add_le_add (partialSumProcess_le_of_lt_strictFirstPassageTime (Nat.succ_pos j) hj_lt)
          (min_le_right _ _)
    have hwald := integral_stoppedValue_partialSumProcess_of_le hY_sm hY_int hmeanY
      (hτ.min_const N) (fun _ ↦ min_le_right _ (N : WithTop ℕ))
    have hS_int := integrable_stoppedValue ℕ (hτ.min_const N) (integrable_partialSumProcess hY_int)
      (fun _ ↦ min_le_right _ (N : WithTop ℕ))
    have hint_le : ∫ ω, stoppedValue (partialSumProcess Y) τN ω ∂P ≤ b + K := by
      simpa using integral_mono hS_int (integrable_const (b + (K : ℝ))) hpt
    have hτN_le : ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≤ (N : ℝ≥0∞) := by
      calc ∫⁻ ω, ENat.toENNReal (τN ω) ∂P
          ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
            rw [← toENNReal_natCast N]
            exact ENat.toENNReal_mono (min_le_right (τ ω) (N : WithTop ℕ))
        _ = (N : ℝ≥0∞) := by simp
    have hτN_fin : ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hτN_le
    rw [← ENNReal.ofReal_toReal hτN_fin]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hμK).mpr (hwald ▸ hint_le))
  have hτ_le := le_of_tendsto (hτ.tendsto_lintegral_min_toENNReal P) (Eventually.of_forall hN_bdd)
  refine (lintegral_mono fun ω ↦ ENat.toENNReal_mono ?_).trans hτ_le
  exact sInf_le_sInf (Set.image_mono fun n hn ↦
    ⟨hn.1, hn.2.trans_le (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)⟩)

include hμ

private lemma lintegral_strictFirstPassageTime_ne_top_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X b ω) ∂P ≠ ⊤ := by
  obtain ⟨K, hμK⟩ : ∃ K : ℕ, 0 < ∫ ω, min (X 0 ω) (K : ℝ) ∂P :=
    ((tendsto_integral_min_natCast (hX 0) hX0_int).eventually (Ioi_mem_nhds hμ)).exists
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_strictFirstPassageTime_le_of_min_pos hX hindep hident hX0_int K hμK hb)

/-- Under positive drift, `strictFirstPassageTime X b` has finite expectation for all `b : ℝ`. -/
theorem lintegral_strictFirstPassageTime_ne_top (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X b ω) ∂P ≠ ⊤ :=
  ne_top_of_le_ne_top
    (lintegral_strictFirstPassageTime_ne_top_of_nonneg hX hindep hident hX0_int hμ
      (le_max_right b 0))
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (strictFirstPassageTime_mono_threshold X (le_max_left b 0) ω))

/-- Under positive drift, `firstPassageTime X b` has finite expectation for all `b : ℝ`. -/
theorem lintegral_firstPassageTime_ne_top (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (firstPassageTime X b ω) ∂P ≠ ⊤ :=
  ne_top_of_le_ne_top (lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b)
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (firstPassageTime_le_strictFirstPassageTime X b ω))

/-- Under positive drift, `cusumPosStoppingTime X b` has finite expectation for all `b : ℝ`. -/
theorem lintegral_cusumPosStoppingTime_ne_top (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (cusumPosStoppingTime X b ω) ∂P ≠ ⊤ :=
  ne_top_of_le_ne_top (lintegral_firstPassageTime_ne_top hX hindep hident hX0_int hμ b)
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (cusumPosStoppingTime_le_firstPassageTime X b ω))

/-- Under positive drift, `strictFirstPassageTime X b` is `P`-almost everywhere finite. -/
theorem ae_strictFirstPassageTime_ne_top (b : ℝ) :
    ∀ᵐ ω ∂P, strictFirstPassageTime X b ω ≠ ⊤ :=
  (isStoppingTime_strictFirstPassageTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b)

/-- Under positive drift, `firstPassageTime X b` is `P`-almost everywhere finite. -/
theorem ae_firstPassageTime_ne_top (b : ℝ) :
    ∀ᵐ ω ∂P, firstPassageTime X b ω ≠ ⊤ :=
  (isStoppingTime_firstPassageTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_firstPassageTime_ne_top hX hindep hident hX0_int hμ b)

/-- Under positive drift, `cusumPosStoppingTime X b` is `P`-almost everywhere finite. -/
theorem ae_cusumPosStoppingTime_ne_top (b : ℝ) :
    ∀ᵐ ω ∂P, cusumPosStoppingTime X b ω ≠ ⊤ :=
  (isStoppingTime_cusumPosStoppingTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_cusumPosStoppingTime_ne_top hX hindep hident hX0_int hμ b)

/-- Under positive drift, `fun ω ↦ (((strictFirstPassageTime X b ω).untopA : ℕ) : ℝ)` is
`P`-integrable. -/
theorem integrable_untopA_strictFirstPassageTime (b : ℝ) :
    Integrable (fun ω ↦ (((strictFirstPassageTime X b ω).untopA : ℕ) : ℝ)) P :=
  (integrable_and_integral_untopA_of_lintegral_ne_top
    (isStoppingTime_strictFirstPassageTime
      (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b)
    (lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b)).1

/-- Under positive drift, `fun ω ↦ (((firstPassageTime X b ω).untopA : ℕ) : ℝ)` is
`P`-integrable. -/
theorem integrable_untopA_firstPassageTime (b : ℝ) :
    Integrable (fun ω ↦ (((firstPassageTime X b ω).untopA : ℕ) : ℝ)) P :=
  (integrable_and_integral_untopA_of_lintegral_ne_top
    (isStoppingTime_firstPassageTime
      (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b)
    (lintegral_firstPassageTime_ne_top hX hindep hident hX0_int hμ b)).1

/-- Under positive drift, `fun ω ↦ (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ)` is
`P`-integrable. -/
theorem integrable_untopA_cusumPosStoppingTime (b : ℝ) :
    Integrable (fun ω ↦ (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ)) P :=
  (integrable_and_integral_untopA_of_lintegral_ne_top
    (isStoppingTime_cusumPosStoppingTime
      (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b)
    (lintegral_cusumPosStoppingTime_ne_top hX hindep hident hX0_int hμ b)).1

/-- Upper-truncation linear bound on `E[T_CUSUM^+(b)]` for `0 ≤ b` under positive drift. -/
theorem integral_untopA_cusumPosStoppingTime_le_of_min_pos (K : ℕ)
    (hμK : 0 < ∫ ω, min (X 0 ω) (K : ℝ) ∂P) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P ≤
      (b + (K : ℝ)) / ∫ ω, min (X 0 ω) (K : ℝ) ∂P := by
  have hτb := isStoppingTime_cusumPosStoppingTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b
  have hfin := lintegral_cusumPosStoppingTime_ne_top hX hindep hident hX0_int hμ b
  have hlint : ∫⁻ ω, ENat.toENNReal (cusumPosStoppingTime X b ω) ∂P ≤
      ENNReal.ofReal ((b + (K : ℝ)) / ∫ ω, min (X 0 ω) (K : ℝ) ∂P) :=
    (lintegral_mono fun ω ↦ ENat.toENNReal_mono
      ((cusumPosStoppingTime_le_firstPassageTime X b ω).trans
        (firstPassageTime_le_strictFirstPassageTime X b ω))).trans
      (lintegral_strictFirstPassageTime_le_of_min_pos hX hindep hident hX0_int K hμK hb)
  rw [(integrable_and_integral_untopA_of_lintegral_ne_top hτb hfin).2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K]) hμK.le))

/-- Existence of an `L¹`-only linear upper bound `c₁ * b + c₀` (`0 < c₁`) on `E[T_CUSUM^+(b)]`
for all `0 ≤ b` under positive drift. -/
theorem exists_linear_bound_integral_untopA_cusumPosStoppingTime :
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ ∀ {b : ℝ}, 0 ≤ b →
      ∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P ≤ c₁ * b + c₀ := by
  obtain ⟨K, hμK⟩ :=
    ((tendsto_integral_min_natCast (hX 0) hX0_int).eventually (Ioi_mem_nhds hμ)).exists
  refine ⟨(∫ ω, min (X 0 ω) (K : ℝ) ∂P)⁻¹,
    (K : ℝ) / ∫ ω, min (X 0 ω) (K : ℝ) ∂P, inv_pos.mpr hμK, fun {b} hb ↦ ?_⟩
  have hle := integral_untopA_cusumPosStoppingTime_le_of_min_pos
    hX hindep hident hX0_int hμ K hμK hb
  rwa [add_div, div_eq_mul_inv, mul_comm b] at hle

end Finiteness

/-! ### Lorden's excess-over-the-boundary inequality -/

section LordenExcess

private lemma lintegral_Ioo_sub (a c : ℝ) (hac : a ≤ c) :
    ∫⁻ t in Set.Ioo a c, ENNReal.ofReal (c - t) = ENNReal.ofReal ((c - a) ^ 2 / 2) := by
  have hint : IntegrableOn (fun t : ℝ ↦ c - t) (Set.Ioo a c) volume :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ sub_nonneg.mpr ht.2.le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hac,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  congr 1; ring

private lemma lintegral_Ioo_sub_left (g : ℝ → ℝ≥0∞) (b : ℝ) :
    ∫⁻ t in Set.Ioo (0 : ℝ) b, g (b - t) = ∫⁻ t in Set.Ioo (0 : ℝ) b, g t := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have hcongr : (fun t : ℝ ↦ (Set.Ioo (0 : ℝ) b).indicator (fun u ↦ g (b - u)) t) =
      fun t : ℝ ↦ (Set.Ioo (0 : ℝ) b).indicator g (b - t) := by
    ext t
    have hmem : t ∈ Set.Ioo (0 : ℝ) b ↔ b - t ∈ Set.Ioo (0 : ℝ) b := by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) b
    · rw [indicator_of_mem ht, indicator_of_mem (hmem.mp ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mpr ht)]
  rw [hcongr]; exact lintegral_sub_left_eq_self _ b

private lemma lintegral_finset_sum_range {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∀ m : ℕ, ∫⁻ x, ∑ k ∈ Finset.range m, f k x ∂μ = ∑ k ∈ Finset.range m, ∫⁻ x, f k x ∂μ
  | 0 => by simp
  | m + 1 => by
    simp_rw [Finset.sum_range_succ]
    rw [lintegral_add_left (Finset.measurable_sum _ fun k _ ↦ hf k),
      lintegral_finset_sum_range μ f hf m]

private noncomputable def runningMax {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ partialSumProcess X j ω)

private lemma runningMax_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : runningMax X 0 ω = 0 := by
  simp [runningMax]

private lemma runningMax_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    runningMax X (k + 1) ω = max (runningMax X k ω) (partialSumProcess X (k + 1) ω) := by
  have hins := Finset.sup'_insert (Finset.nonempty_range_add_one (n := k))
    (fun j ↦ partialSumProcess X j ω) (b := k + 1)
  simpa only [runningMax, Finset.range_add_one (n := k + 1), max_comm] using hins

private lemma runningMax_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun k ↦ runningMax X k ω) :=
  monotone_nat_of_le_succ fun k ↦ by rw [runningMax_succ]; exact le_max_left _ _

private lemma runningMax_sub_le_posPart {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    runningMax X (k + 1) ω - runningMax X k ω ≤ max (X k ω) 0 := by
  rw [sub_le_iff_le_add', runningMax_succ]
  refine max_le (le_add_of_nonneg_right (le_max_right _ _)) ?_
  rw [partialSumProcess_succ]
  exact add_le_add
    (Finset.le_sup' (fun j ↦ partialSumProcess X j ω) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    (le_max_left _ _)

private lemma measurable_runningMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) : ∀ k, Measurable (runningMax X k)
  | 0 => by simpa only [funext (runningMax_zero X)] using measurable_const
  | k + 1 => by
    simpa only [funext (runningMax_succ X k), partialSumProcess_def] using
      (measurable_runningMax hX k).max
        (Finset.measurable_sum (Finset.range (k + 1)) fun j _ ↦ hX j)

private lemma strictFirstPassageTime_eq_succ_iff_runningMax {Ω : Type*} (X : ℕ → Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (ω : Ω) :
    strictFirstPassageTime X t ω = ((k + 1 : ℕ) : WithTop ℕ) ↔
      runningMax X k ω ≤ t ∧ t < runningMax X (k + 1) ω := by
  constructor
  · intro hτ
    have hMk : runningMax X k ω ≤ t := by
      refine Finset.sup'_le Finset.nonempty_range_add_one _ fun j hj ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simpa only [partialSumProcess_zero] using ht
      · exact partialSumProcess_le_of_lt_strictFirstPassageTime hj1
          (hτ ▸ natCast_lt_natCast.mpr (Finset.mem_range.mp hj))
    have hgt : t < partialSumProcess X (k + 1) ω := by
      rw [← stoppedValue_coe (partialSumProcess X) hτ]
      exact stoppedValue_partialSumProcess_strictFirstPassageTime_gt_of_ne_top
        (by rw [hτ, natCast_eq_some]; exact WithTop.coe_ne_top)
    exact ⟨hMk, hgt.trans_le (by rw [runningMax_succ]; exact le_max_right _ _)⟩
  · rintro ⟨hMk, hlt⟩
    have hgt : t < partialSumProcess X (k + 1) ω := by
      rw [runningMax_succ] at hlt; exact (lt_max_iff.mp hlt).resolve_left (not_lt_of_ge hMk)
    refine le_antisymm (strictFirstPassageTime_le_iff.mpr ⟨k + 1, Nat.succ_pos k, le_rfl, hgt⟩)
      (le_sInf ?_)
    rintro _ ⟨j, ⟨_, hjgt⟩, rfl⟩; rw [natCast_le_natCast]; by_contra! hjk
    exact not_le_of_gt hjgt
      ((Finset.le_sup' (fun i ↦ partialSumProcess X i ω) (Finset.mem_range.mpr hjk)).trans hMk)

private lemma stoppedValue_eq_runningMax_of_eq_succ {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} {ω : Ω}
    (hτ : strictFirstPassageTime X t ω = ((k + 1 : ℕ) : WithTop ℕ)) :
    stoppedValue (partialSumProcess X) (strictFirstPassageTime X t) ω =
      runningMax X (k + 1) ω := by
  obtain ⟨hMk, hlt⟩ := (strictFirstPassageTime_eq_succ_iff_runningMax X ht k ω).mp hτ
  rw [runningMax_succ] at hlt
  have hgt : t < partialSumProcess X (k + 1) ω := (lt_max_iff.mp hlt).resolve_left hMk.not_gt
  rw [stoppedValue_coe (partialSumProcess X) hτ, runningMax_succ, max_eq_right (hMk.trans hgt.le)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
  (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_int : Integrable (X 0) P)
  (hμ : 0 < ∫ ω, X 0 ω ∂P)

include hX hindep hident hX0_int hμ in
private lemma integral_untopA_strictFirstPassageTime_subadd (t s : ℝ) :
    ∫ ω, (((strictFirstPassageTime X (t + s) ω).untopA : ℕ) : ℝ) ∂P ≤
      ∫ ω, (((strictFirstPassageTime X t ω).untopA : ℕ) : ℝ) ∂P +
        ∫ ω, (((strictFirstPassageTime X s ω).untopA : ℕ) : ℝ) ∂P := by
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun m y ↦ y m
  have hcoord : ∀ m, Measurable (coord m) := fun m ↦ measurable_pi_apply m
  let ψ : (ℕ → ℝ) → ℝ≥0∞ := fun y ↦ ENat.toENNReal (strictFirstPassageTime coord s y)
  have hψ_meas : Measurable ψ :=
    (measurable_of_countable (fun u : WithTop ℕ ↦ ENat.toENNReal u)).comp
      (isStoppingTime_strictFirstPassageTime
        (fun m ↦ (measurable_prefixFiltration_succ coord hcoord m).stronglyMeasurable)
        s).measurable'
  let ℱX := prefixFiltration X hX
  have hX_sm : ∀ k, StronglyMeasurable[ℱX (k + 1)] (X k) :=
    fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable
  have hτt := isStoppingTime_strictFirstPassageTime hX_sm t
  let A : ℕ → Set Ω := fun k ↦ {ω | strictFirstPassageTime X t ω = (k : WithTop ℕ)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ ℱX.le k _ (hτt.measurableSet_eq k)
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ENat.toENNReal (strictFirstPassageTime (fun m ω' ↦ X (k + m) ω') s ω)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    hψ_meas.comp (Measurable.of_eval fun m ↦ hX (k + m))
  have hZ_law : ∀ k, ∫⁻ ω, Z k ω ∂P = ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X s ω) ∂P :=
    fun k ↦ ((IdentDistrib.pi (fun m ↦ (hident (k + m)).trans (hident m).symm)
      (hindep.precomp (add_right_injective k)) hindep).comp hψ_meas).lintegral_eq
  have hAZ_indep : ∀ k, ∫⁻ ω, (A k).indicator (Z k) ω ∂P =
      P (A k) * ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X s ω) ∂P := by
    intro k
    let S : Set ℕ := {j | j < k}; let T : Set ℕ := {j | k ≤ j}
    have hST : Disjoint S T :=
      Set.disjoint_left.mpr fun _ (hj1 : _ < k) (hj2 : k ≤ _) ↦ not_le_of_gt hj1 hj2
    have hind_ST : Indep (⨆ j ∈ S, MeasurableSpace.comap (X j) inferInstance)
        (⨆ j ∈ T, MeasurableSpace.comap (X j) inferInstance) P :=
      indep_iSup_of_disjoint
        (fun i ↦ (hX i).comap_le) ((iIndepFun_iff_iIndep _ X P).mp hindep) hST
    have hleft : MeasurableSpace.comap ((A k).indicator (1 : Ω → ℝ≥0∞)) inferInstance ≤
        ⨆ j ∈ S, MeasurableSpace.comap (X j) inferInstance := by
      simp only [S, mem_ofPred_eq, ← prefixFiltration_def X hX k]
      have hm_ind : Measurable[ℱX k] ((A k).indicator (1 : Ω → ℝ≥0∞)) :=
        (@measurable_const ℝ≥0∞ Ω _ (ℱX k) 1).indicator (hτt.measurableSet_eq k)
      exact hm_ind.comap_le
    have hright : MeasurableSpace.comap (Z k) inferInstance ≤
        ⨆ j ∈ T, MeasurableSpace.comap (X j) inferInstance := by
      have htail : Measurable[⨆ j ∈ T, MeasurableSpace.comap (X j) inferInstance]
          (fun ω m ↦ X (k + m) ω) :=
        @Measurable.of_eval Ω ℕ (fun _ ↦ ℝ)
          (⨆ j ∈ T, MeasurableSpace.comap (X j) inferInstance) _ _ fun m ↦
            (comap_measurable (X (k + m))).mono
              (le_iSup₂_of_le (k + m) (Nat.le_add_right k m) le_rfl) le_rfl
      exact (hψ_meas.comp htail).comap_le
    have hind_AZ : IndepFun ((A k).indicator (1 : Ω → ℝ≥0∞)) (Z k) P :=
      (IndepFun_iff_Indep _ _ P).mpr
        (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_ST hright) hleft)
    have hmul : ∀ ω, (A k).indicator (Z k) ω = (A k).indicator (1 : Ω → ℝ≥0∞) ω * Z k ω :=
      fun ω ↦ by by_cases hω : ω ∈ A k <;> simp [hω]
    have h1_meas : Measurable ((A k).indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_const.indicator (hA_meas k)
    simp_rw [hmul]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      h1_meas.aemeasurable (hZ_meas k).aemeasurable hind_AZ,
      lintegral_indicator_one (hA_meas k), hZ_law k]
  have hsome_ennreal : ∀ n : ℕ, ENat.toENNReal (WithTop.some n) = (n : ℝ≥0∞) :=
    fun n ↦ by rw [← natCast_eq_some n]; exact ENat.toENNReal_coe n
  have hae_dom : (fun ω ↦ ENat.toENNReal (strictFirstPassageTime X (t + s) ω)) ≤ᵐ[P]
      fun ω ↦ ∑' k : ℕ, (A k).indicator (fun ω' ↦ (k : ℝ≥0∞) + Z k ω') ω := by
    filter_upwards [ae_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t] with ω hfin
    lift strictFirstPassageTime X t ω to ℕ using hfin with k hk
    have hmem : ω ∈ A k := hk.symm
    refine (?_ : ENat.toENNReal (strictFirstPassageTime X (t + s) ω) ≤ (k : ℝ≥0∞) + Z k ω).trans
      (by simpa only [indicator_of_mem hmem] using
        le_tsum (fun j ↦ (A j).indicator (fun ω' ↦ (j : ℝ≥0∞) + Z j ω') ω) k)
    rcases eq_or_ne (strictFirstPassageTime (fun m ω' ↦ X (k + m) ω') s ω) ⊤ with htop | hfin_s
    · have hZ_top : Z k ω = ⊤ := by
        dsimp only [Z]; rw [htop]; exact ENat.toENNReal_top
      simp only [hZ_top, add_top, le_top]
    · lift strictFirstPassageTime (fun m ω' ↦ X (k + m) ω') s ω to ℕ using hfin_s with m hm
      have hm1 : 1 ≤ m := by
        have h := one_le_strictFirstPassageTime (fun m ω' ↦ X (k + m) ω') s ω
        rw [← hm] at h
        exact WithTop.coe_le_coe.mp (natCast_eq_some 1 ▸ h)
      have hSt : t < partialSumProcess X k ω := by
        rw [← stoppedValue_coe (partialSumProcess X) (natCast_eq_some k ▸ hk.symm)]
        exact stoppedValue_partialSumProcess_strictFirstPassageTime_gt_of_ne_top
          (by rw [← hk]; exact WithTop.coe_ne_top)
      have hSs : s < partialSumProcess (fun m ω' ↦ X (k + m) ω') m ω := by
        rw [← stoppedValue_coe (partialSumProcess _) (natCast_eq_some m ▸ hm.symm)]
        exact stoppedValue_partialSumProcess_strictFirstPassageTime_gt_of_ne_top
          (by rw [← hm]; exact WithTop.coe_ne_top)
      have hsum_km : t + s < partialSumProcess X (k + m) ω := by
        rw [partialSumProcess_def] at hSt hSs ⊢
        dsimp only at hSt hSs ⊢
        rw [Finset.sum_range_add]
        exact add_lt_add hSt hSs
      have hle_ts : strictFirstPassageTime X (t + s) ω ≤ ((k + m : ℕ) : WithTop ℕ) :=
        strictFirstPassageTime_le_iff.mpr ⟨k + m, le_trans hm1 (Nat.le_add_left m k), le_rfl,
          hsum_km⟩
      calc ENat.toENNReal (strictFirstPassageTime X (t + s) ω)
          ≤ ENat.toENNReal ((k + m : ℕ) : WithTop ℕ) := ENat.toENNReal_mono hle_ts
        _ = (k : ℝ≥0∞) + Z k ω := by
            dsimp only [Z]
            rw [← hm, hsome_ennreal m, toENNReal_natCast (k + m), Nat.cast_add]
  have hae_t : (fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ (k : ℝ≥0∞)) ω) =ᵐ[P]
      fun ω ↦ ENat.toENNReal (strictFirstPassageTime X t ω) := by
    filter_upwards [ae_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t] with ω hfin
    lift strictFirstPassageTime X t ω to ℕ using hfin with k hk
    have hmem : ω ∈ A k := hk.symm
    rw [tsum_eq_single k]
    · rw [indicator_of_mem hmem, hsome_ennreal k]
    · intro j hj; refine indicator_of_notMem (fun hj' ↦ hj ?_) _
      exact natCast_le_natCast.mp (le_of_eq (hj'.symm.trans hk.symm)) |> fun h1 ↦
        le_antisymm h1 (natCast_le_natCast.mp (le_of_eq (hk.trans hj')))
  have hsum_P : (∑' k : ℕ, P (A k)) ≤ 1 := by
    have hdisj : Pairwise (Disjoint on A) := fun i j hij ↦ Set.disjoint_left.mpr
      fun ω (hi : strictFirstPassageTime X t ω = _) (hj : strictFirstPassageTime X t ω = _) ↦
        hij (le_antisymm (natCast_le_natCast.mp (hi.symm.trans hj).le)
          (natCast_le_natCast.mp (hj.symm.trans hi).le))
    rw [← measure_iUnion hdisj hA_meas]; exact prob_le_one
  have hlint_le : ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X (t + s) ω) ∂P ≤
      (∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X t ω) ∂P) +
        (∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X s ω) ∂P) := by
    calc ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X (t + s) ω) ∂P
        ≤ ∑' k : ℕ, ∫⁻ ω, (A k).indicator (fun ω' ↦ (k : ℝ≥0∞) + Z k ω') ω ∂P :=
          (lintegral_mono_ae hae_dom).trans_eq (lintegral_tsum fun k ↦
            ((measurable_const.add (hZ_meas k)).indicator (hA_meas k)).aemeasurable)
      _ = ∑' k : ℕ, ((∫⁻ ω, (A k).indicator (fun _ ↦ (k : ℝ≥0∞)) ω ∂P) +
            ∫⁻ ω, (A k).indicator (Z k) ω ∂P) := by
          congr 1; ext k
          have hsp : (A k).indicator (fun ω' ↦ (k : ℝ≥0∞) + Z k ω') =
              fun ω' ↦ (A k).indicator (fun _ ↦ (k : ℝ≥0∞)) ω' + (A k).indicator (Z k) ω' := by
            ext ω'; by_cases hω' : ω' ∈ A k <;> simp [hω']
          rw [hsp, lintegral_add_left (measurable_const.indicator (hA_meas k))]
      _ = (∑' k : ℕ, ∫⁻ ω, (A k).indicator (fun _ ↦ (k : ℝ≥0∞)) ω ∂P) +
            (∑' k : ℕ, P (A k)) * ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X s ω) ∂P := by
          simp_rw [hAZ_indep]; rw [tsum_add, ENNReal.tsum_mul_right]
      _ ≤ (∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X t ω) ∂P) +
            1 * ∫⁻ ω, ENat.toENNReal (strictFirstPassageTime X s ω) ∂P := by
          rw [← lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable,
            lintegral_congr_ae hae_t]
          gcongr
      _ = _ := by simp
  have hfin_t := lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t
  have hfin_s := lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ s
  have hfin_ts := lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ (t + s)
  rw [(integrable_and_integral_untopA_of_lintegral_ne_top hτt hfin_t).2,
    (integrable_and_integral_untopA_of_lintegral_ne_top
      (isStoppingTime_strictFirstPassageTime hX_sm s) hfin_s).2,
    (integrable_and_integral_untopA_of_lintegral_ne_top
      (isStoppingTime_strictFirstPassageTime hX_sm (t + s)) hfin_ts).2,
    ← ENNReal.toReal_add hfin_t hfin_s]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_t, hfin_s⟩) hlint_le

variable (hX0_pos_sq : Integrable (fun ω ↦ (max (X 0 ω) 0) ^ 2) P)
include hX hindep hident hX0_int hμ hX0_pos_sq

/-- **Lorden's Theorem 1 (strict first-passage overshoot bound)** for `0 ≤ b`. -/
theorem integral_overshoot_strictFirstPassageTime_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (stoppedValue (partialSumProcess X) (strictFirstPassageTime X b) ω - b) ∂P ≤
      (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) := by
  let μ := ∫ ω, X 0 ω ∂P
  let ℱX := prefixFiltration X hX
  have hX_sm : ∀ k, StronglyMeasurable[ℱX (k + 1)] (X k) :=
    fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable
  let U : ℝ → ℝ := fun t ↦ ∫ ω, (((strictFirstPassageTime X t ω).untopA : ℕ) : ℝ) ∂P
  let R : ℝ → Ω → ℝ :=
    fun t ω ↦ stoppedValue (partialSumProcess X) (strictFirstPassageTime X t) ω - t
  let f : ℝ → ℝ := fun t ↦ ∫ ω, R t ω ∂P
  have hR_int : ∀ t, Integrable (R t) P := fun t ↦
    (integrable_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
      (isStoppingTime_strictFirstPassageTime hX_sm t)
      (lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t)).sub
      (integrable_const t)
  have hf_eq : ∀ t, f t = μ * U t - t := fun t ↦ by
    have hτt := isStoppingTime_strictFirstPassageTime hX_sm t
    have hfin_t := lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t
    have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
      hτt hfin_t
    have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
      hτt hfin_t
    rw [← (integrable_and_integral_untopA_of_lintegral_ne_top hτt hfin_t).2] at hwald
    simp only [f, R]
    rw [integral_sub hS_int (integrable_const t), hwald, integral_const, probReal_univ, one_smul]
  have hR_pos_ae : ∀ t, ∀ᵐ ω ∂P, 0 < R t ω := fun t ↦ by
    filter_upwards [ae_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t] with ω hfin
    exact sub_pos.mpr (stoppedValue_partialSumProcess_strictFirstPassageTime_gt_of_ne_top hfin)
  have hf_pos : ∀ t, 0 < f t := fun t ↦ by
    rw [(integral_pos_iff_support_of_nonneg_ae ((hR_pos_ae t).mono fun _ h ↦ h.le) (hR_int t))]
    have hfull : P (Function.support (R t)) = P Set.univ :=
      measure_congr (ae_eq_univ.mpr ((hR_pos_ae t).mono fun _ h ↦ ne_of_gt h))
    simp [hfull]
  have hf_subadd : ∀ t s, f (t + s) ≤ f t + f s := fun t s ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (integral_untopA_strictFirstPassageTime_subadd hX hindep hident hX0_int hμ t s) hμ.le
    linarith [hf_eq (t + s), hf_eq t, hf_eq s]
  let H : ℝ × Ω → ℝ≥0∞ := fun p ↦ ∑' k : ℕ,
    {q : ℝ × Ω | runningMax X k q.2 ≤ q.1 ∧ q.1 < runningMax X (k + 1) q.2}.indicator
      (fun q ↦ ENNReal.ofReal (runningMax X (k + 1) q.2 - q.1)) p
  have hM_meas := measurable_runningMax hX
  have hH_meas : Measurable H := Measurable.tsum fun k ↦
    (ENNReal.measurable_ofReal.comp
      (((hM_meas (k + 1)).comp measurable_snd).sub measurable_fst)).indicator
      ((measurableSet_le ((hM_meas k).comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst ((hM_meas (k + 1)).comp measurable_snd)))
  have hH_slice : ∀ {t : ℝ}, 0 ≤ t → ∫⁻ ω, H (t, ω) ∂P = ENNReal.ofReal (f t) := fun {t} ht ↦ by
    have hae : (fun ω ↦ H (t, ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (R t ω) := by
      filter_upwards [ae_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ t] with ω hfin
      lift strictFirstPassageTime X t ω to ℕ using hfin with m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
        (natCast_le_natCast.mp (hm ▸ one_le_strictFirstPassageTime X t ω))
      have hiff_k : (t, ω) ∈
          {q : ℝ × Ω | runningMax X k q.2 ≤ q.1 ∧ q.1 < runningMax X (k + 1) q.2} :=
        (strictFirstPassageTime_eq_succ_iff_runningMax X ht k ω).mp hm.symm
      dsimp only [H]
      rw [tsum_eq_single k]
      · rw [indicator_of_mem hiff_k]
        simp only [R, stoppedValue_eq_runningMax_of_eq_succ X ht hm.symm]
      · intro j hj
        have hnot : (t, ω) ∉
            {q : ℝ × Ω | runningMax X j q.2 ≤ q.1 ∧ q.1 < runningMax X (j + 1) q.2} := by
          intro hiff_j
          have hm_j := (strictFirstPassageTime_eq_succ_iff_runningMax X ht j ω).mpr hiff_j
          exact hj (Nat.add_right_cancel (le_antisymm
            (natCast_le_natCast.mp (hm_j.symm.trans hm.symm).le)
            (natCast_le_natCast.mp (hm.trans hm_j).le)))
        exact indicator_of_notMem hnot _
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (hR_int t) ((hR_pos_ae t).mono fun _ h ↦ h.le)]
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (max (X k ω) 0) ^ 2
  have hY_sm : ∀ k, StronglyMeasurable[ℱX (k + 1)] (Y k) := fun k ↦
    (((measurable_prefixFiltration_succ X hX k).max measurable_const).pow_const
      2).stronglyMeasurable
  have hY_indep : ∀ k, Indep (ℱX k) (MeasurableSpace.comap (Y k) inferInstance) P := fun k ↦
    indep_of_indep_of_le_right (hindep.indep_prefixFiltration hX k)
      (Measurable.comap_le (((comap_measurable (X k)).max measurable_const).pow_const 2))
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ (hident k).comp ((measurable_id.max measurable_const).pow_const 2)
  have hτb := isStoppingTime_strictFirstPassageTime hX_sm b
  have hfin_b := lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b
  have hW_int := integrable_stoppedValue_partialSumProcess_of_indep hY_sm hY_indep hY_ident
    hX0_pos_sq hτb hfin_b
  have hW_eq : ∫ ω, stoppedValue (partialSumProcess Y) (strictFirstPassageTime X b) ω ∂P =
      (∫ ω, Y 0 ω ∂P) * U b := by
    rw [integral_stoppedValue_partialSumProcess_of_indep hY_sm hY_indep hY_ident hX0_pos_sq
      hτb hfin_b, ← (integrable_and_integral_untopA_of_lintegral_ne_top hτb hfin_b).2]
  have hpt_bound : ∀ᵐ ω ∂P,
      (∫⁻ t in Set.Ioo (0 : ℝ) b, H (t, ω)) + ENNReal.ofReal ((R b ω) ^ 2 / 2) ≤
        ENNReal.ofReal
          ((1 / 2 : ℝ) * stoppedValue (partialSumProcess Y) (strictFirstPassageTime X b) ω) := by
    filter_upwards [ae_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b] with ω hfin
    lift strictFirstPassageTime X b ω to ℕ using hfin with m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le'
      (natCast_le_natCast.mp (hm ▸ one_le_strictFirstPassageTime X b ω))
    obtain ⟨hMn, hlt_Mn⟩ := (strictFirstPassageTime_eq_succ_iff_runningMax X hb n ω).mp hm.symm
    have hsv_n := stoppedValue_eq_runningMax_of_eq_succ X hb hm.symm
    have hH_fin : ∀ t < runningMax X (n + 1) ω, H (t, ω) = ∑ k ∈ Finset.range (n + 1),
        (Set.Ico (runningMax X k ω) (runningMax X (k + 1) ω)).indicator
          (fun u ↦ ENNReal.ofReal (runningMax X (k + 1) ω - u)) t := fun t ht ↦ by
      dsimp only [H]
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hmem : runningMax X k ω ≤ t ∧ t < runningMax X (k + 1) ω
        · have hmem1 : (t, ω) ∈
              {q : ℝ × Ω | runningMax X k q.2 ≤ q.1 ∧ q.1 < runningMax X (k + 1) q.2} := hmem
          have hmem2 : t ∈ Set.Ico (runningMax X k ω) (runningMax X (k + 1) ω) := hmem
          rw [indicator_of_mem hmem1, indicator_of_mem hmem2]
        · have hmem1 : (t, ω) ∉
              {q : ℝ × Ω | runningMax X k q.2 ≤ q.1 ∧ q.1 < runningMax X (k + 1) q.2} := hmem
          have hmem2 : t ∉ Set.Ico (runningMax X k ω) (runningMax X (k + 1) ω) := hmem
          rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2]
      · intro k hk
        have hnot : (t, ω) ∉
            {q : ℝ × Ω | runningMax X k q.2 ≤ q.1 ∧ q.1 < runningMax X (k + 1) q.2} :=
          fun h ↦ not_le_of_gt
            (ht.trans_le (runningMax_mono X ω (not_lt.mp (Finset.mem_range.not.mp hk)))) h.1
        exact indicator_of_notMem hnot _
    have htail : ∫⁻ t in Set.Ioo b (runningMax X (n + 1) ω), H (t, ω) =
        ENNReal.ofReal ((R b ω) ^ 2 / 2) := by
      have hcongr : ∀ t ∈ Set.Ioo b (runningMax X (n + 1) ω),
          H (t, ω) = ENNReal.ofReal (runningMax X (n + 1) ω - t) := fun t ht ↦ by
        rw [hH_fin t ht.2, Finset.sum_eq_single n]
        · have hmem_n : t ∈ Set.Ico (runningMax X n ω) (runningMax X (n + 1) ω) :=
            ⟨hMn.trans ht.1.le, ht.2⟩
          exact indicator_of_mem hmem_n _
        · intro k hk hkn
          have hk_lt : k + 1 ≤ n := Nat.succ_le_of_lt
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn)
          have hnot : t ∉ Set.Ico (runningMax X k ω) (runningMax X (k + 1) ω) := fun h ↦
            not_lt_of_ge ((runningMax_mono X ω hk_lt).trans (hMn.trans ht.1.le)) h.2
          exact indicator_of_notMem hnot _
        · intro hn_abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_abs
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_Ioo_sub b (runningMax X (n + 1) ω) hlt_Mn.le]; simp only [R, hsv_n]
    have hsplit_Ioo : (∫⁻ t in Set.Ioo (0 : ℝ) b, H (t, ω)) +
        (∫⁻ t in Set.Ioo b (runningMax X (n + 1) ω), H (t, ω)) ≤
          ∫⁻ t in Set.Ico (0 : ℝ) (runningMax X (n + 1) ω), H (t, ω) := by
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) b) (Set.Ioo b (runningMax X (n + 1) ω)) :=
        Set.disjoint_left.mpr fun t (ht1 : t ∈ Set.Ioo 0 b) (ht2 : t ∈ Set.Ioo b _) ↦
          ht1.2.not_gt ht2.1
      rw [← lintegral_union measurableSet_Ioo hdisj]
      refine lintegral_mono_set fun t ht ↦ ?_
      rcases ht with ht | ht
      · exact ⟨ht.1.le, ht.2.trans hlt_Mn⟩
      · exact ⟨hb.trans ht.1.le, ht.2⟩
    have hrhs_eq : ∫⁻ t in Set.Ico (0 : ℝ) (runningMax X (n + 1) ω), H (t, ω) =
        ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal ((runningMax X (k + 1) ω - runningMax X k ω) ^ 2 / 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hH_fin t ht.2),
        lintegral_finset_sum_range _
          (fun k u ↦ (Set.Ico (runningMax X k ω) (runningMax X (k + 1) ω)).indicator
            (fun v ↦ ENNReal.ofReal (runningMax X (k + 1) ω - v)) u)
          (fun k ↦ (ENNReal.measurable_ofReal.comp
            (measurable_const.sub measurable_id)).indicator measurableSet_Ico)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub_set : Set.Ico (runningMax X k ω) (runningMax X (k + 1) ω) ⊆
          Set.Ico (0 : ℝ) (runningMax X (n + 1) ω) := fun t ht ↦
        ⟨(le_of_eq_of_le (runningMax_zero X ω).symm
            (runningMax_mono X ω (Nat.zero_le k))).trans ht.1,
          ht.2.trans_le (runningMax_mono X ω (Finset.mem_range.mp hk))⟩
      rw [setLIntegral_indicator measurableSet_Ico, Set.inter_eq_left.mpr hsub_set,
        ← setLIntegral_congr Ioo_ae_eq_Ico,
        lintegral_Ioo_sub _ _ (runningMax_mono X ω (Nat.le_succ k))]
    have hsum_sq : ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal ((runningMax X (k + 1) ω - runningMax X k ω) ^ 2 / 2) ≤
          ENNReal.ofReal
            ((1 / 2 : ℝ) * stoppedValue (partialSumProcess Y) (strictFirstPassageTime X b) ω) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) zero_le_two,
        stoppedValue_coe (partialSumProcess Y) hm.symm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [partialSumProcess_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsq : (runningMax X (k + 1) ω - runningMax X k ω) ^ 2 ≤ Y k ω :=
        pow_le_pow_left₀ (sub_nonneg.mpr (runningMax_mono X ω (Nat.le_succ k)))
          (runningMax_sub_le_posPart X k ω) 2
      linarith
    exact (htail ▸ hsplit_Ioo).trans (hrhs_eq.trans_le hsum_sq)
  have htonelli : ∫⁻ ω, (∫⁻ t in Set.Ioo (0 : ℝ) b, H (t, ω)) ∂P =
      ∫⁻ t in Set.Ioo (0 : ℝ) b, (∫⁻ ω, H (t, ω) ∂P) :=
    (lintegral_lintegral_swap (f := fun t ω ↦ H (t, ω)) hH_meas.aemeasurable).symm
  have hIoo_lower : ENNReal.ofReal (b * f b) ≤
      2 * ∫⁻ t in Set.Ioo (0 : ℝ) b, (∫⁻ ω, H (t, ω) ∂P) := by
    let g : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ ω, H (t, ω) ∂P
    have hg_meas : Measurable g := hH_meas.lintegral_prod_right'
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) b, ENNReal.ofReal (f b) ≤ g t + g (b - t) := fun t ht ↦ by
      rw [show g t = ENNReal.ofReal (f t) from hH_slice ht.1.le,
        show g (b - t) = ENNReal.ofReal (f (b - t)) from hH_slice (sub_nonneg.mpr ht.2.le),
        ← ENNReal.ofReal_add (hf_pos t).le (hf_pos (b - t)).le]
      exact ENNReal.ofReal_le_ofReal
        ((congrArg f (add_sub_cancel t b).symm).le.trans (hf_subadd t (b - t)))
    calc ENNReal.ofReal (b * f b)
        = ∫⁻ _ in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (f b) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
            ENNReal.ofReal_mul (hf_pos b).le]
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) b, (g t + g (b - t)) :=
          setLIntegral_mono (hg_meas.add (hg_meas.comp (measurable_const.sub measurable_id))) hpt
      _ = 2 * ∫⁻ t in Set.Ioo (0 : ℝ) b, g t := by
          rw [lintegral_add_left hg_meas _, lintegral_Ioo_sub_left g b, two_mul]
  have hY_sum_nn : ∀ n ω, 0 ≤ partialSumProcess Y n ω := fun n ω ↦ by
    rw [partialSumProcess_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlint_comb : (∫⁻ t in Set.Ioo (0 : ℝ) b, (∫⁻ ω, H (t, ω) ∂P)) +
      (∫⁻ ω, ENNReal.ofReal ((R b ω) ^ 2 / 2) ∂P) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ((∫ ω, Y 0 ω ∂P) * U b)) := by
    rw [← htonelli, ← lintegral_add_left hH_meas.lintegral_prod_left',
      ← hW_eq, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hW_int.const_mul (1 / 2 : ℝ))
        (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
          (hY_sum_nn (strictFirstPassageTime X b ω).untopA ω))]
    exact lintegral_mono_ae hpt_bound
  have hRb2_int : Integrable (fun ω ↦ (R b ω) ^ 2) P := by
    have h2 : Integrable (fun ω ↦ (R b ω) ^ 2 / 2) P :=
      ⟨by simpa only [div_eq_mul_inv, Pi.pow_apply] using
          ((hR_int b).aestronglyMeasurable.pow 2).mul_const (2 : ℝ)⁻¹,
        (hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two)).mpr
          ((le_add_self.trans hlint_comb).trans_lt ENNReal.ofReal_lt_top)⟩
    simpa only [div_mul_cancel₀ _ (two_ne_zero' ℝ)] using h2.mul_const (2 : ℝ)
  have hjensen : (f b) ^ 2 ≤ ∫ ω, (R b ω) ^ 2 ∂P := by
    have hvar_nn : 0 ≤ ∫ ω, (R b ω - f b) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (R b ω - f b) ^ 2) =
        fun ω ↦ (R b ω) ^ 2 - 2 * f b * R b ω + (f b) ^ 2 := by ext ω; ring
    have hsub_int : Integrable (fun ω ↦ (R b ω) ^ 2 - 2 * f b * R b ω) P :=
      hRb2_int.sub ((hR_int b).const_mul (2 * f b))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hRb2_int ((hR_int b).const_mul (2 * f b)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hvar_nn
    dsimp only [f] at hvar_nn ⊢; linarith
  have h2_lint : ENNReal.ofReal (b * f b + (f b) ^ 2) ≤
      ENNReal.ofReal ((∫ ω, Y 0 ω ∂P) * U b) := by
    have hR2_lint : 2 * (∫⁻ ω, ENNReal.ofReal ((R b ω) ^ 2 / 2) ∂P) =
        ENNReal.ofReal (∫ ω, (R b ω) ^ 2 ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hRb2_int.div_const 2)
        (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two),
        integral_div, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    have hmul2 := mul_le_mul_of_nonneg_left hlint_comb (zero_le : (0 : ℝ≥0∞) ≤ 2)
    rw [mul_add, hR2_lint] at hmul2
    have hrhs2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) * ((∫ ω, Y 0 ω ∂P) * U b)) =
        ENNReal.ofReal ((∫ ω, Y 0 ω ∂P) * U b) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; ring_nf
    rw [ENNReal.ofReal_add (mul_nonneg hb (hf_pos b).le) (sq_nonneg _)]
    exact (add_le_add hIoo_lower (ENNReal.ofReal_le_ofReal hjensen)).trans (hmul2.trans_eq hrhs2)
  have hreal_ineq : (b + f b) * f b ≤ (∫ ω, Y 0 ω ∂P) * U b := by
    have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _))).mp h2_lint
    linarith
  have hUb_eq : U b = (b + f b) / μ := (eq_div_iff hμ.ne').mpr (by linarith [hf_eq b])
  rw [hUb_eq, ← mul_div_assoc, mul_comm (∫ ω, Y 0 ω ∂P) (b + f b), mul_div_assoc] at hreal_ineq
  exact le_of_mul_le_mul_left hreal_ineq (by linarith [hf_pos b])

/-- **Lorden's Theorem 1 (strict first-passage expectation bound)** for `0 ≤ b`. -/
theorem integral_untopA_strictFirstPassageTime_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (((strictFirstPassageTime X b ω).untopA : ℕ) : ℝ) ∂P ≤
      b / (∫ ω, X 0 ω ∂P) + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2 := by
  have hτb := isStoppingTime_strictFirstPassageTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b
  have hfin_b := lintegral_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b
  have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
    hτb hfin_b
  have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
    hτb hfin_b
  rw [← (integrable_and_integral_untopA_of_lintegral_ne_top hτb hfin_b).2] at hwald
  have hover := integral_overshoot_strictFirstPassageTime_le hX hindep hident hX0_int hμ
    hX0_pos_sq hb
  rw [integral_sub hS_int (integrable_const b), hwald, integral_const, probReal_univ,
    one_smul] at hover
  calc ∫ ω, (((strictFirstPassageTime X b ω).untopA : ℕ) : ℝ) ∂P
      ≤ (b + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P)) / (∫ ω, X 0 ω ∂P) :=
        (le_div_iff₀' hμ).mpr (by linarith)
    _ = b / (∫ ω, X 0 ω ∂P) + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2 := by
        rw [add_div, div_div, sq]

/-- **Lorden's Theorem 1 (weak first-passage expectation bound)** for `0 ≤ b`. -/
theorem integral_untopA_firstPassageTime_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (((firstPassageTime X b ω).untopA : ℕ) : ℝ) ∂P ≤
      b / (∫ ω, X 0 ω ∂P) + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2 := by
  refine (integral_mono_ae (integrable_untopA_firstPassageTime hX hindep hident hX0_int hμ b)
    (integrable_untopA_strictFirstPassageTime hX hindep hident hX0_int hμ b) ?_).trans
    (integral_untopA_strictFirstPassageTime_le hX hindep hident hX0_int hμ hX0_pos_sq hb)
  filter_upwards [ae_strictFirstPassageTime_ne_top hX hindep hident hX0_int hμ b] with ω hfin
  lift strictFirstPassageTime X b ω to ℕ using hfin with k hk
  exact_mod_cast WithTop.untopA_le
    ((firstPassageTime_le_strictFirstPassageTime X b ω).trans_eq hk.symm)

/-- **Lorden's Theorem 1 (positive-time CUSUM expectation bound)** for `0 ≤ b`. -/
theorem integral_untopA_cusumPosStoppingTime_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P ≤
      b / (∫ ω, X 0 ω ∂P) + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2 := by
  refine (integral_mono_ae (integrable_untopA_cusumPosStoppingTime hX hindep hident hX0_int hμ b)
    (integrable_untopA_firstPassageTime hX hindep hident hX0_int hμ b) ?_).trans
    (integral_untopA_firstPassageTime_le hX hindep hident hX0_int hμ hX0_pos_sq hb)
  filter_upwards [ae_firstPassageTime_ne_top hX hindep hident hX0_int hμ b] with ω hfin
  lift firstPassageTime X b ω to ℕ using hfin with k hk
  exact_mod_cast WithTop.untopA_le
    ((cusumPosStoppingTime_le_firstPassageTime X b ω).trans_eq hk.symm)

/-- **Lorden's Theorem 1 (weak first-passage overshoot bound)** for `0 ≤ b`. -/
theorem integral_overshoot_firstPassageTime_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (stoppedValue (partialSumProcess X) (firstPassageTime X b) ω - b) ∂P ≤
      (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) := by
  have hτb := isStoppingTime_firstPassageTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b
  have hfin_b := lintegral_firstPassageTime_ne_top hX hindep hident hX0_int hμ b
  have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
    hτb hfin_b
  have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
    hτb hfin_b
  rw [← (integrable_and_integral_untopA_of_lintegral_ne_top hτb hfin_b).2] at hwald
  rw [integral_sub hS_int (integrable_const b), hwald, integral_const, probReal_univ, one_smul]
  have hle := mul_le_mul_of_nonneg_left
    (integral_untopA_firstPassageTime_le hX hindep hident hX0_int hμ hX0_pos_sq hb) hμ.le
  have hcancel : (∫ ω, X 0 ω ∂P) *
      (b / (∫ ω, X 0 ω ∂P) + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) =
      b + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) := by
    have hne := hμ.ne'; field_simp [hne]
  linarith

/-- **Lorden's Theorem 1 (positive-time CUSUM partial-sum overshoot bound)** for `0 ≤ b`. -/
theorem integral_overshoot_cusumPosStoppingTime_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (stoppedValue (partialSumProcess X) (cusumPosStoppingTime X b) ω - b) ∂P ≤
      (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) := by
  have hτb := isStoppingTime_cusumPosStoppingTime
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable) b
  have hfin_b := lintegral_cusumPosStoppingTime_ne_top hX hindep hident hX0_int hμ b
  have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
    hτb hfin_b
  have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int
    hτb hfin_b
  rw [← (integrable_and_integral_untopA_of_lintegral_ne_top hτb hfin_b).2] at hwald
  rw [integral_sub hS_int (integrable_const b), hwald, integral_const, probReal_univ, one_smul]
  have hle := mul_le_mul_of_nonneg_left
    (integral_untopA_cusumPosStoppingTime_le hX hindep hident hX0_int hμ hX0_pos_sq hb) hμ.le
  have hcancel : (∫ ω, X 0 ω ∂P) *
      (b / (∫ ω, X 0 ω ∂P) + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) =
      b + (∫ ω, (max (X 0 ω) 0) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) := by
    have hne := hμ.ne'; field_simp [hne]
  linarith

end LordenExcess

/-! ### First-order asymptotic stopping-time ratio as `b → ∞` -/

section Asymptotics

private lemma tendsto_sup'_abs_div_zero {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (hlim : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
      ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ |a r|)) / (m : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have habs : Tendsto (fun n : ℕ ↦ |a n| / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero, abs_div, Nat.abs_cast] using hlim.abs
  rw [Metric.tendsto_atTop] at habs
  obtain ⟨N₁, hN₁⟩ := habs (δ / 2) (half_pos hδ)
  let B : ℝ := (Finset.range (N₁ + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ |a r|)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * B / δ)
  refine ⟨max (max N₁ N₂) 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm)
  have hmN₂ : N₂ ≤ m := le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hm)
  have hsup_nn : 0 ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ |a r|) := by
    simpa only [ha0, abs_zero] using
      Finset.le_sup' (fun r ↦ |a r|) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup_nn hm_pos.le), div_lt_iff₀ hm_pos]
  refine (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun r hr ↦ ?_
  have hdm_pos : 0 < δ * (m : ℝ) := mul_pos hδ hm_pos
  rcases le_or_gt r N₁ with hrN₁ | hrN₁
  · have hrB : |a r| ≤ B :=
      Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN₁))
    have h1 : 2 * B < (N₂ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₂
    have h2 : (N₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN₂
    nlinarith
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrN₁)
    have h := hN₁ r hrN₁.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hr_pos.le),
      div_lt_iff₀ hr_pos] at h
    have hrm : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
  (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_int : Integrable (X 0) P)
  (hμ : 0 < ∫ ω, X 0 ω ∂P)
include hX hindep hident hX0_int hμ

/-- **First-order asymptotic optimality ratio for `cusumPosStoppingTime`** as `b → ∞`. -/
theorem tendsto_integral_cusumPosStoppingTime_div :
    Tendsto
      (fun b : ℝ ↦
        (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / ∫ ω, X 0 ω ∂P))
      atTop (𝓝 1) := by
  let μ := ∫ ω, X 0 ω ∂P
  let g : ℝ → Ω → ℝ :=
    fun b ω ↦ min ((((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) / (b / μ)) 1
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ partialSumProcess X n ω / (n : ℝ)) atTop (𝓝 μ) :=
    strong_law_ae_real X hX0_int (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hg_lim : ∀ᵐ ω ∂P, Tendsto (fun b : ℝ ↦ g b ω) atTop (𝓝 1) := by
    filter_upwards [hslln] with ω hω
    have herr_lim : Tendsto (fun n : ℕ ↦ (partialSumProcess X n ω - (n : ℝ) * μ) / (n : ℝ))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ partialSumProcess X n ω / (n : ℝ) - μ) atTop (𝓝 (μ - μ)) :=
        hω.sub tendsto_const_nhds
      rw [sub_self] at hsub
      refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      field_simp [hn0]
    let Merr : ℕ → ℝ := fun m ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      (fun r ↦ |partialSumProcess X r ω - (r : ℝ) * μ|)
    have hMerr := tendsto_sup'_abs_div_zero (by simp [partialSumProcess_zero]) herr_lim
    have hτ_fin : ∀ b : ℝ, cusumPosStoppingTime X b ω ≠ ⊤ := fun b ↦ by
      obtain ⟨N₁, hN₁⟩ := (hω.eventually (Ioi_mem_nhds (half_lt_self hμ))).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (2 * b / μ) 1)
      let n := max N₁ N₂
      have hn2 : 1 ≤ N₂ := by
        have : (1 : ℝ) < (N₂ : ℝ) := (le_max_right _ _).trans_lt hN₂; exact_mod_cast this.le
      have hn1 : 1 ≤ n := le_trans hn2 (le_max_right N₁ N₂)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have h1 := (lt_div_iff₀ hn_pos).mp (hN₁ n (le_max_left N₁ N₂))
      have h2 := (div_lt_iff₀ hμ).mp
        (((le_max_left _ _).trans_lt hN₂).trans_le (Nat.cast_le.mpr (le_max_right N₁ N₂)))
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (cusumPosStoppingTime_le_iff.mpr
        ⟨n, hn1, le_rfl, (by linarith : b ≤ partialSumProcess X n ω).trans
          (sum_range_le_cusumProcess X n ω)⟩)
    rw [Metric.tendsto_atTop]; intro ε hε
    let ε' := min ε (1 / 2 : ℝ)
    have hε'_pos : 0 < ε' := lt_min hε (by positivity)
    have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    rw [Metric.tendsto_atTop] at hMerr
    obtain ⟨m₀, hm₀⟩ := hMerr ((ε' / 4) * μ) (by positivity)
    refine ⟨max (((m₀ + 1 : ℝ) / (1 - ε' / 2)) * μ) (2 * μ / ε'), fun b hb ↦ ?_⟩
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hb)
    have h1_pos : 0 < 1 - ε' / 2 := by linarith
    let mb : ℕ := Nat.floor ((1 - ε' / 2) * (b / μ))
    have hmb_ge : m₀ + 1 ≤ mb := by
      refine Nat.le_floor ?_
      have h2 : (m₀ + 1 : ℝ) / (1 - ε' / 2) ≤ b / μ :=
        (le_div_iff₀ hμ).mpr ((le_max_left _ _).trans hb)
      have h3 := (div_le_iff₀ h1_pos).mp h2; push_cast; linarith
    have hmb_pos : (0 : ℝ) < (mb : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMerr_mb : Merr mb < (ε' / 4) * μ * (mb : ℝ) := by
      have h := hm₀ mb (by omega)
      have hM_nn : 0 ≤ Merr mb := (abs_nonneg _).trans (Finset.le_sup'
        (fun r ↦ |partialSumProcess X r ω - (r : ℝ) * μ|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ mb)))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hM_nn hmb_pos.le),
        div_lt_iff₀ hmb_pos] at h
    have hmb_le : (mb : ℝ) ≤ (1 - ε' / 2) * (b / μ) := Nat.floor_le (by positivity)
    have hW_lt : ∀ n, 1 ≤ n → n ≤ mb → cusumProcess X n ω < b := fun n _ hn_mb ↦ by
      rw [cusumProcess_eq_sum_sub_inf']
      change partialSumProcess X n ω -
        (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
          (fun k ↦ partialSumProcess X k ω) < b
      obtain ⟨k, hk, hinf⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
        (fun j ↦ partialSumProcess X j ω)
      rw [hinf]
      have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn_err : |partialSumProcess X n ω - (n : ℝ) * μ| ≤ Merr mb :=
        Finset.le_sup' (fun r ↦ |partialSumProcess X r ω - (r : ℝ) * μ|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_mb))
      have hk_err : |partialSumProcess X k ω - (k : ℝ) * μ| ≤ Merr mb :=
        Finset.le_sup' (fun r ↦ |partialSumProcess X r ω - (r : ℝ) * μ|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le_n.trans hn_mb)))
      have hn_le : partialSumProcess X n ω ≤ (n : ℝ) * μ + Merr mb := by
        linarith [(abs_le.mp hn_err).2]
      have hk_ge : (k : ℝ) * μ - Merr mb ≤ partialSumProcess X k ω := by
        linarith [(abs_le.mp hk_err).1]
      have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hn_cast : (n : ℝ) ≤ (mb : ℝ) := Nat.cast_le.mpr hn_mb
      have hmb_b : (mb : ℝ) * μ ≤ (1 - ε' / 2) * b := by
        have hmul := mul_le_mul_of_nonneg_right hmb_le (show 0 ≤ μ from hμ.le)
        have hμ_ne : μ ≠ 0 := hμ.ne'
        rwa [mul_assoc, div_mul_cancel₀ _ hμ_ne] at hmul
      calc partialSumProcess X n ω - partialSumProcess X k ω
          ≤ ((n : ℝ) - (k : ℝ)) * μ + 2 * Merr mb := by linarith
        _ ≤ (mb : ℝ) * μ + (ε' / 2) * ((mb : ℝ) * μ) := by nlinarith [show 0 < μ from hμ]
        _ = (1 + ε' / 2) * ((mb : ℝ) * μ) := by ring
        _ ≤ (1 + ε' / 2) * ((1 - ε' / 2) * b) :=
            mul_le_mul_of_nonneg_left hmb_b (by positivity)
        _ = b - (ε' ^ 2 / 4) * b := by ring
        _ < b := sub_lt_self b (by positivity)
    have hτ_gt : mb + 1 ≤ (cusumPosStoppingTime X b ω).untopA := by
      lift cusumPosStoppingTime X b ω to ℕ using hτ_fin b with k hk
      change mb + 1 ≤ k
      have hk1 : 1 ≤ k := by
        have h := one_le_cusumPosStoppingTime X b ω
        rw [← hk] at h
        exact natCast_le_natCast.mp h
      have hge_b : b ≤ cusumProcess X k ω := by
        simpa only [stoppedValue_coe (cusumProcess X) hk.symm] using
          stoppedValue_cusumProcess_cusumPosStoppingTime_ge_of_ne_top (hτ_fin b)
      by_contra! hlt_k; exact not_lt_of_ge hge_b (hW_lt k hk1 (Nat.lt_succ_iff.mp hlt_k))
    have hratio_ge : 1 - ε' / 2 < (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) / (b / μ) :=
      (lt_div_iff₀ (div_pos hb_pos hμ)).mpr
        ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hτ_gt))
    dsimp only [g]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    linarith [lt_min hratio_ge (by linarith : 1 - ε' / 2 < (1 : ℝ)), min_le_left ε (1 / 2 : ℝ)]
  have hg_meas : ∀ᶠ b : ℝ in atTop, AEStronglyMeasurable (g b) P := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b _
    exact (((integrable_untopA_cusumPosStoppingTime hX hindep hident hX0_int hμ
      b).div_const (b / μ)).aestronglyMeasurable).inf aestronglyMeasurable_const
  have hg_bdd : ∀ᶠ b : ℝ in atTop, ∀ᵐ ω ∂P, ‖g b ω‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_min (div_nonneg (Nat.cast_nonneg _) (div_pos hb hμ).le) zero_le_one)]
    exact min_le_right _ _
  have hint_g : Tendsto (fun b : ℝ ↦ ∫ ω, g b ω ∂P) atTop (𝓝 1) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) hg_meas hg_bdd
        (integrable_const 1) hg_lim
  rw [Metric.tendsto_atTop]; intro ε hε
  have hμ_ratio : Tendsto (fun K : ℕ ↦ μ / ∫ ω, min (X 0 ω) (K : ℝ) ∂P) atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := μ)).div (tendsto_integral_min_natCast (hX 0) hX0_int)
      hμ.ne'
    change Tendsto (fun K : ℕ ↦ μ / ∫ ω, min (X 0 ω) (K : ℝ) ∂P) atTop (𝓝 (μ / μ)) at hdiv
    rwa [div_self hμ.ne'] at hdiv
  obtain ⟨K, hμK_pos, hK_ratio⟩ :=
    ((tendsto_integral_min_natCast (hX 0) hX0_int).eventually (Ioi_mem_nhds hμ) |>.and
      (hμ_ratio.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 2)))).exists
  let μK := ∫ ω, min (X 0 ω) (K : ℝ) ∂P
  have hlow_ev : ∀ᶠ b : ℝ in atTop,
      1 - ε < (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / μ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hint_g.eventually (Ioi_mem_nhds (by linarith : (1 : ℝ) - ε < 1))] with b _ hg_gt
    have hg_le : ∫ ω, g b ω ∂P ≤
        (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / μ) := by
      rw [← integral_div]
      exact integral_mono
        (((integrable_untopA_cusumPosStoppingTime hX hindep hident hX0_int hμ b).div_const
          (b / μ)).inf (integrable_const 1))
        ((integrable_untopA_cusumPosStoppingTime hX hindep hident hX0_int hμ b).div_const (b / μ))
        fun _ ↦ min_le_left _ _
    exact hg_gt.trans_le hg_le
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp hlow_ev
  let B₂ := max 1 ((2 * (K : ℝ) * μ) / (ε * μK) + 1)
  refine ⟨max B₁ B₂, fun b hb ↦ ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity)
    ((le_max_left 1 _).trans ((le_max_right B₁ B₂).trans hb))
  have hb_gt : (2 * (K : ℝ) * μ) / (ε * μK) < b :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right 1 _).trans ((le_max_right B₁ B₂).trans hb))
  have hlow : 1 - ε < (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / μ) :=
    hB₁ b ((le_max_left B₁ B₂).trans hb)
  have hupp_T := integral_untopA_cusumPosStoppingTime_le_of_min_pos
    hX hindep hident hX0_int hμ K hμK_pos hb_pos.le
  have hbm_pos : 0 < b / μ := div_pos hb_pos hμ
  have hratio_le : (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / μ) ≤
      μ / μK + ((K : ℝ) * μ) / (b * μK) := by
    calc (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / μ)
        ≤ ((b + (K : ℝ)) / μK) / (b / μ) := div_le_div_of_nonneg_right hupp_T hbm_pos.le
      _ = μ / μK + ((K : ℝ) * μ) / (b * μK) := by
          field_simp [hμ.ne', hμK_pos.ne', hb_pos.ne']
  have hrem_lt : ((K : ℝ) * μ) / (b * μK) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hb_pos hμK_pos)]
    have hmul := (div_lt_iff₀ (mul_pos hε hμK_pos)).mp hb_gt
    nlinarith
  have hupp : (∫ ω, (((cusumPosStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / μ) < 1 + ε := by
    linarith [hK_ratio]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **First-order asymptotic optimality ratio for `cusumStoppingTime`** as `b → ∞`. -/
theorem tendsto_integral_cusumStoppingTime_div :
    Tendsto
      (fun b : ℝ ↦
        (∫ ω, (((cusumStoppingTime X b ω).untopA : ℕ) : ℝ) ∂P) / (b / ∫ ω, X 0 ω ∂P))
      atTop (𝓝 1) := by
  refine (tendsto_integral_cusumPosStoppingTime_div hX hindep hident hX0_int hμ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [cusumPosStoppingTime_eq_cusumStoppingTime_of_pos hb]

end Asymptotics

end ProbabilityTheory
