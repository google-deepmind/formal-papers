module

public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Statistics.Sequential.Ville
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Head-Started CUSUM Processes, Two-Sided Exit Renewal, and Pollak–Siegmund Survival Bounds

This module formalizes stochastic monotonicity, renewal decompositions, and survival-conditioned
tail bounds for Page's discrete-time cumulative sum (CUSUM) sequential change-point procedure:

1. **Head-started CUSUM process and positive-time stopping time**: `headCusumProcess Z x` starting
   at `W_0^{(x)} = x` with recursion `W_{n + 1}^{(x)} = max (W_n^{(x)} + Z_n) 0`, its closed-form
   representation `max (x + S_n) W_n` for `0 ≤ x`, monotonicity and subadditivity in the head start,
   pathwise Markov time-shift composition, and positive-time alarm stopping time
   `headCusumStoppingTime Z x b = inf {n ≥ 1 : b ≤ W_n^{(x)}}` with shift-renewal identities.
2. **Finiteness and two-sided exit renewal decomposition**: finiteness of expected head-started
   CUSUM stopping times under i.i.d. increments with positive probability of a positive step, the
   two-sided random-walk exit time `twoSidedExitTime Z x b` from `(-x, b - x)`, finiteness under
   either positive step support or negative drift, and the exact renewal identity expressing
   `E[T^{(x)}(b)]` via `E[σ(x, b)]` and `E[T^{(0)}(b)]`.
3. **Pollak–Siegmund survival correlation inequality and Ville exponential tail bound**: Theorem 1
   of Pollak and Siegmund (1986) showing negative association between `{x ≤ W_n}` and survival
   `{n < τ_CUSUM(b)}` for mutually independent increments, time-reversed exponential supermartingale
   tail bounds `P(x ≤ W_n) ≤ exp(-x)` via Ville's inequality when `E[exp(Z_k)] ≤ 1`, and the
   resulting survival-factored tail bound `P(x ≤ W_n, n < τ_CUSUM(b)) ≤ exp(-x) P(n < τ_CUSUM(b))`.

## Main declarations

- `ProbabilityTheory.headCusumProcess`, `ProbabilityTheory.headCusumProcess_eq_max`,
  `ProbabilityTheory.headCusumProcess_mono_headStart`,
  `ProbabilityTheory.headCusumProcess_le_cusumProcess_add`,
  `ProbabilityTheory.headCusumProcess_add_time`.
- `ProbabilityTheory.headCusumStoppingTime`,
  `ProbabilityTheory.headCusumStoppingTime_zero_headStart_eq_cusumStoppingTime`,
  `ProbabilityTheory.headCusumStoppingTime_antitone_headStart`,
  `ProbabilityTheory.headCusumStoppingTime_sub_le`,
  `ProbabilityTheory.headCusumStoppingTime_eq_add_shift`.
- `ProbabilityTheory.twoSidedExitTime`,
  `ProbabilityTheory.twoSidedExitTime_le_headCusumStoppingTime`,
  `ProbabilityTheory.lintegral_headCusumStoppingTime_ne_top`,
  `ProbabilityTheory.lintegral_twoSidedExitTime_ne_top_of_pos`,
  `ProbabilityTheory.lintegral_twoSidedExitTime_ne_top_of_neg_integral`,
  `ProbabilityTheory.lintegral_headCusumStoppingTime_eq_twoSidedExit`,
  `ProbabilityTheory.integral_headCusumStoppingTime_eq_twoSidedExit`.
- `ProbabilityTheory.measureReal_cusumProcess_ge_inter_lt_cusumStoppingTime_le`,
  `ProbabilityTheory.measureReal_cusumProcess_ge_inter_lt_headCusumStoppingTime_le`,
  `ProbabilityTheory.measureReal_cusumProcess_ge_le_exp_neg`,
  `ProbabilityTheory.measureReal_cusumProcess_ge_inter_lt_le_exp_neg_mul`,
  `ProbabilityTheory.exists_nontrivial_headCusum_renewal_and_survival`.

## References

* Wuxia Chen, Sean Moushegian, Vahid Tarokh, Taposh Banerjee, *Score-Based Quickest Change
  Detection and Fault Identification for Multi-Stream Signals*, arXiv:2511.03967 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Head-started CUSUM process and positive-time stopping time -/

section HeadCusum
variable {Ω : Type*}

private lemma sm_const_loc (m : MeasurableSpace Ω) (c : ℝ) :
    StronglyMeasurable[m] (fun _ : Ω ↦ c) := @stronglyMeasurable_const _ _ m _ c

private lemma sm_sup_loc {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ max (f ω) (g ω)) := by
  let _ : MeasurableSpace Ω := m; exact hf.sup hg

private lemma natCast_eq_some_loc : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some_loc m]; rfl

private lemma stoppedValue_eq_of_coe (u : ℕ → Ω → ℝ) {τ : Ω → WithTop ℕ} {k : ℕ} {ω : Ω}
    (h : τ ω = (k : WithTop ℕ)) : stoppedValue u τ ω = u k ω := by
  rw [stoppedValue, h, natCast_eq_some_loc]; rfl

private lemma sInf_image_one_le_eq_hittingAfter (u : ℕ → Ω → ℝ) (S : Set ℝ) (ω : Ω) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ u n ω ∈ S}) =
      Function.hittingAfter (u · ω) S 1 := by
  classical
  rw [Function.hittingAfter_def]
  split_ifs with h
  · refine le_antisymm (natCast_eq_some_loc _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩; exact natCast_eq_some_loc k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | 1 ≤ n ∧ u n ω ∈ S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- Page's head-started additive CUSUM process `W_0^{(x)}(ω) = x`,
`W_{n + 1}^{(x)}(ω) = max (W_n^{(x)}(ω) + Z_n(ω)) 0`. -/
noncomputable def headCusumProcess (Z : ℕ → Ω → ℝ) (x : ℝ) : ℕ → Ω → ℝ
  | 0, _ => x
  | n + 1, ω => max (headCusumProcess Z x n ω + Z n ω) 0

/-- Definitional recursion for `headCusumProcess`. -/
theorem headCusumProcess_def (Z : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω) :
    headCusumProcess Z x n ω =
      match n with | 0 => x | k + 1 => max (headCusumProcess Z x k ω + Z k ω) 0 := by
  cases n <;> rfl

/-- At time `0`, `headCusumProcess Z x 0 ω` equals the head-start value `x`. -/
@[simp, grind =] theorem headCusumProcess_zero (Z : ℕ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    headCusumProcess Z x 0 ω = x := by rfl

/-- One-step recursion `W_{n + 1}^{(x)}(ω) = max (W_n^{(x)}(ω) + Z_n(ω)) 0`. -/
@[simp, grind =] theorem headCusumProcess_succ (Z : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω) :
    headCusumProcess Z x (n + 1) ω = max (headCusumProcess Z x n ω + Z n ω) 0 := by rfl

/-- At zero head start `x = 0`, `headCusumProcess Z 0` coincides with `cusumProcess Z`. -/
@[simp, grind =] theorem headCusumProcess_zero_headStart (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    headCusumProcess Z 0 n ω = cusumProcess Z n ω := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- For `0 ≤ x`, `headCusumProcess Z x n ω` is everywhere nonnegative. -/
theorem headCusumProcess_nonneg {x : ℝ} (hx : 0 ≤ x) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ headCusumProcess Z x n ω := by
  cases n with | zero => exact hx | succ _ => exact le_max_right _ _

/-- If each `Z n` is `ℱ (n + 1)`-strongly measurable, `headCusumProcess Z x` is strongly adapted. -/
theorem stronglyAdapted_headCusumProcess {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (x : ℝ) :
    StronglyAdapted ℱ (headCusumProcess Z x)
  | 0 => sm_const_loc (ℱ 0) x
  | n + 1 => sm_sup_loc
      (((stronglyAdapted_headCusumProcess hZ x n).mono (ℱ.mono (Nat.le_succ n))).add (hZ n))
      (sm_const_loc (ℱ (n + 1)) 0)

/-- **Closed-form decomposition**: for `0 ≤ x`, `W_n^{(x)}(ω) = max (x + S_n(ω)) (W_n(ω))`. -/
theorem headCusumProcess_eq_max {x : ℝ} (hx : 0 ≤ x) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    headCusumProcess Z x n ω = max (x + partialSumProcess Z n ω) (cusumProcess Z n ω) := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [headCusumProcess_succ, ih, partialSumProcess_succ, cusumProcess_succ]
    have hadd : max (x + partialSumProcess Z n ω) (cusumProcess Z n ω) + Z n ω =
        max (x + partialSumProcess Z n ω + Z n ω) (cusumProcess Z n ω + Z n ω) := by
      rcases le_total (x + partialSumProcess Z n ω) (cusumProcess Z n ω) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]
    rw [hadd, max_assoc, add_assoc]

/-- **Pathwise monotonicity in the head start**: `x₁ ≤ x₂` implies `W_n^{(x₁)} ≤ W_n^{(x₂)}`. -/
theorem headCusumProcess_mono_headStart {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : headCusumProcess Z x₁ n ω ≤ headCusumProcess Z x₂ n ω := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact max_le_max_right 0 (add_le_add_left ih _)

/-- **Subadditivity in the head start**: for `0 ≤ x`, `W_n^{(x)}(ω) ≤ W_n(ω) + x`. -/
theorem headCusumProcess_le_cusumProcess_add {x : ℝ} (hx : 0 ≤ x) (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : headCusumProcess Z x n ω ≤ cusumProcess Z n ω + x := by
  rw [headCusumProcess_eq_max hx]
  refine max_le ?_ (le_add_of_nonneg_right hx)
  have hsum : partialSumProcess Z n ω ≤ cusumProcess Z n ω := sum_range_le_cusumProcess Z n ω
  linarith

/-- **Pathwise Markov shift composition**: at horizon `k + m`, `headCusumProcess Z x` equals the
head-started CUSUM process of the `k`-shifted increments initialized at `W_k^{(x)}(ω)`. -/
theorem headCusumProcess_add_time (Z : ℕ → Ω → ℝ) (x : ℝ) (k m : ℕ) (ω : Ω) :
    headCusumProcess Z x (k + m) ω =
      headCusumProcess (fun t ω' ↦ Z (k + t) ω') (headCusumProcess Z x k ω) m ω := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, headCusumProcess_succ, ih, headCusumProcess_succ]

/-- Positive-time head-started CUSUM alarm stopping time:
`T^{(x)}(b)(ω) = inf {n ∈ ℕ | 1 ≤ n ∧ b ≤ W_n^{(x)}(ω)}` in `WithTop ℕ`. -/
noncomputable def headCusumStoppingTime (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ headCusumProcess Z x n ω})

/-- Definitional formula for `headCusumStoppingTime`. -/
theorem headCusumStoppingTime_def (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    headCusumStoppingTime Z x b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ headCusumProcess Z x n ω}) := by rfl

/-- `headCusumStoppingTime Z x b` equals
`fun ω ↦ Function.hittingAfter (headCusumProcess Z x · ω) (Set.Ici b) 1`. -/
theorem headCusumStoppingTime_eq_hittingAfter (Z : ℕ → Ω → ℝ) (x b : ℝ) :
    headCusumStoppingTime Z x b =
      fun ω ↦ Function.hittingAfter (headCusumProcess Z x · ω) (Set.Ici b) 1 :=
  funext (sInf_image_one_le_eq_hittingAfter (headCusumProcess Z x) (Set.Ici b))

/-- `headCusumStoppingTime Z x b ω ≤ n` iff `W_k^{(x)}(ω) ≥ b` for some `1 ≤ k ≤ n`. -/
theorem headCusumStoppingTime_le_iff {Z : ℕ → Ω → ℝ} {x b : ℝ} {n : ℕ} {ω : Ω} :
    headCusumStoppingTime Z x b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ b ≤ headCusumProcess Z x k ω := by
  rw [headCusumStoppingTime_eq_hittingAfter, natCast_eq_some_loc, Function.hittingAfter_le_iff]
  simp [and_assoc]

/-- `headCusumStoppingTime Z x b ω = ⊤` iff `W_n^{(x)}(ω) < b` for all `1 ≤ n`. -/
theorem headCusumStoppingTime_eq_top_iff {Z : ℕ → Ω → ℝ} {x b : ℝ} {ω : Ω} :
    headCusumStoppingTime Z x b ω = ⊤ ↔ ∀ n, 1 ≤ n → headCusumProcess Z x n ω < b := by
  rw [headCusumStoppingTime_eq_hittingAfter, Function.hittingAfter_eq_top_iff]; simp

/-- `headCusumStoppingTime` is everywhere at least `1`. -/
theorem one_le_headCusumStoppingTime (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ headCusumStoppingTime Z x b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, _⟩, rfl⟩; exact WithTop.coe_le_coe.mpr hn1

/-- `headCusumStoppingTime Z x b` is an `ℱ`-stopping time when `Z n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_headCusumStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (x b : ℝ) :
    IsStoppingTime ℱ (headCusumStoppingTime Z x b) :=
  headCusumStoppingTime_eq_hittingAfter Z x b ▸
    (stronglyAdapted_headCusumProcess hZ x).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- On `{headCusumStoppingTime Z x b ≠ ⊤}`, the stopped head-started CUSUM process is at least
`b`. -/
theorem stoppedValue_headCusumProcess_ge_of_ne_top {Z : ℕ → Ω → ℝ} {x b : ℝ} {ω : Ω}
    (hne : headCusumStoppingTime Z x b ω ≠ ⊤) :
    b ≤ stoppedValue (headCusumProcess Z x) (headCusumStoppingTime Z x b) ω := by
  rw [headCusumStoppingTime_eq_hittingAfter] at hne ⊢
  exact Function.hittingAfter_mem_of_ne_top hne

/-- For `1 ≤ k` with `(k : WithTop ℕ) < headCusumStoppingTime Z x b ω`, `W_k^{(x)}(ω) < b`. -/
theorem headCusumProcess_lt_of_lt_headCusumStoppingTime {Z : ℕ → Ω → ℝ} {x b : ℝ} {k : ℕ} {ω : Ω}
    (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ) < headCusumStoppingTime Z x b ω) :
    headCusumProcess Z x k ω < b := by
  rw [headCusumStoppingTime_eq_hittingAfter, natCast_eq_some_loc] at hk
  exact not_le.mp (Function.notMem_of_lt_hittingAfter hk1 hk)

/-- For `0 < b`, `headCusumStoppingTime Z 0 b` coincides with `cusumStoppingTime Z b`. -/
theorem headCusumStoppingTime_zero_headStart_eq_cusumStoppingTime {b : ℝ} (hb : 0 < b)
    (Z : ℕ → Ω → ℝ) : headCusumStoppingTime Z 0 b = cusumStoppingTime Z b := by
  ext ω; rw [headCusumStoppingTime_def, cusumStoppingTime_def]
  congr 1; congr 1; ext n; simp only [mem_ofPred_eq, headCusumProcess_zero_headStart]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd h (by simp [hb.not_ge])
  · exact hn

/-- `headCusumStoppingTime Z x b` is antitone in the head start `x`. -/
theorem headCusumStoppingTime_antitone_headStart {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (Z : ℕ → Ω → ℝ)
    (b : ℝ) (ω : Ω) : headCusumStoppingTime Z x₂ b ω ≤ headCusumStoppingTime Z x₁ b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, hbn⟩, rfl⟩
  exact sInf_le ⟨n, ⟨hn1, hbn.trans (headCusumProcess_mono_headStart hx Z n ω)⟩, rfl⟩

/-- `headCusumStoppingTime Z x b` is monotone in the threshold `b`. -/
theorem headCusumStoppingTime_mono_threshold {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (Z : ℕ → Ω → ℝ) (x : ℝ)
    (ω : Ω) : headCusumStoppingTime Z x b₁ ω ≤ headCusumStoppingTime Z x b₂ ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, hbn⟩, rfl⟩; exact sInf_le ⟨n, ⟨hn1, hb.trans hbn⟩, rfl⟩

/-- **Threshold-shift lower bound**: for `0 ≤ x`,
`headCusumStoppingTime Z 0 (b - x) ω ≤ headCusumStoppingTime Z x b ω`. -/
theorem headCusumStoppingTime_sub_le {x : ℝ} (hx : 0 ≤ x) (Z : ℕ → Ω → ℝ) (b : ℝ) (ω : Ω) :
    headCusumStoppingTime Z 0 (b - x) ω ≤ headCusumStoppingTime Z x b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, hbn⟩, rfl⟩; refine sInf_le ⟨n, ⟨hn1, ?_⟩, rfl⟩
  have hle := headCusumProcess_le_cusumProcess_add hx Z n ω
  rw [headCusumProcess_zero_headStart]; linarith

/-- **Pathwise post-`k` shift identity**: if `W_j^{(x)}(ω) < b` for all `1 ≤ j ≤ k`, then
`T^{(x)}(b)` equals `k` plus the stopping time of the `k`-shifted increments from `W_k^{(x)}(ω)`. -/
theorem headCusumStoppingTime_eq_add_shift {Z : ℕ → Ω → ℝ} {x b : ℝ} {k : ℕ} {ω : Ω}
    (hlt : ∀ j : ℕ, 1 ≤ j → j ≤ k → headCusumProcess Z x j ω < b) :
    headCusumStoppingTime Z x b ω = (k : WithTop ℕ) +
      headCusumStoppingTime (fun t ω' ↦ Z (k + t) ω') (headCusumProcess Z x k ω) b ω := by
  let Z' : ℕ → Ω → ℝ := fun t ω' ↦ Z (k + t) ω'
  let x' : ℝ := headCusumProcess Z x k ω
  change headCusumStoppingTime Z x b ω = (k : WithTop ℕ) + headCusumStoppingTime Z' x' b ω
  by_cases htop : headCusumStoppingTime Z' x' b ω = ⊤
  · rw [htop, WithTop.add_top, headCusumStoppingTime_eq_top_iff]
    rw [headCusumStoppingTime_eq_top_iff] at htop; intro n hn1
    rcases le_or_gt n k with hnk | hkn
    · exact hlt n hn1 hnk
    · rw [← Nat.add_sub_of_le hkn.le, headCusumProcess_add_time]
      exact htop (n - k) (Nat.sub_pos_of_lt hkn)
  · lift headCusumStoppingTime Z' x' b ω to ℕ using htop with m hm
    obtain ⟨j, hj1, hjm, hbj⟩ :=
      headCusumStoppingTime_le_iff.mp (natCast_eq_some_loc m ▸ hm.symm.le)
    rw [← natCast_eq_some_loc m, ← Nat.cast_add]
    refine le_antisymm ?_ (le_sInf ?_)
    · refine headCusumStoppingTime_le_iff.mpr ⟨k + j, by omega, by omega, ?_⟩
      rwa [headCusumProcess_add_time]
    · rintro _ ⟨n, ⟨hn1, hbn⟩, rfl⟩
      have hkn : k < n := by by_contra hle; exact (hlt n hn1 (not_lt.mp hle)).not_ge hbn
      have hsub : (m : WithTop ℕ) ≤ ((n - k : ℕ) : WithTop ℕ) := by
        rw [natCast_eq_some_loc m, hm]
        refine headCusumStoppingTime_le_iff.mpr ⟨n - k, Nat.sub_pos_of_lt hkn, le_rfl, ?_⟩
        rwa [← headCusumProcess_add_time, Nat.add_sub_of_le hkn.le]
      rw [natCast_eq_some_loc m, natCast_eq_some_loc (n - k)] at hsub
      have hm_le : m ≤ n - k := WithTop.coe_le_coe.mp hsub
      rw [natCast_eq_some_loc (k + m), natCast_eq_some_loc n]
      exact WithTop.coe_le_coe.mpr (by omega)

private lemma headCusumProcess_traj (Z : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω) :
    headCusumProcess (fun t (u : ℕ → ℝ) ↦ u t) x n (fun t ↦ Z t ω) =
      headCusumProcess Z x n ω := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

private lemma headCusumStoppingTime_traj (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    headCusumStoppingTime (fun t (u : ℕ → ℝ) ↦ u t) x b (fun t ↦ Z t ω) =
      headCusumStoppingTime Z x b ω := by
  simp only [headCusumStoppingTime_def, headCusumProcess_traj]
end HeadCusum

/-! ### Two-sided exit time, finiteness, and exact renewal decomposition -/

section TwoSidedExitRenewal
variable {Ω : Type*}

/-- Two-sided exit time of `partialSumProcess Z` from `(-x, b - x)`:
`σ(x, b)(ω) = inf {n ∈ ℕ | 1 ≤ n ∧ (S_n(ω) ≤ -x ∨ b - x ≤ S_n(ω))}` in `WithTop ℕ`. -/
noncomputable def twoSidedExitTime (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | 1 ≤ n ∧ (partialSumProcess Z n ω ≤ -x ∨ b - x ≤ partialSumProcess Z n ω)})

/-- Definitional formula for `twoSidedExitTime`. -/
theorem twoSidedExitTime_def (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    twoSidedExitTime Z x b ω = sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 ≤ n ∧ (partialSumProcess Z n ω ≤ -x ∨ b - x ≤ partialSumProcess Z n ω)}) := by
  rfl

/-- `twoSidedExitTime Z x b` equals
`fun ω ↦ Function.hittingAfter (partialSumProcess Z · ω) (Set.Iic (-x) ∪ Set.Ici (b - x)) 1`. -/
theorem twoSidedExitTime_eq_hittingAfter (Z : ℕ → Ω → ℝ) (x b : ℝ) :
    twoSidedExitTime Z x b =
      fun ω ↦ Function.hittingAfter (partialSumProcess Z · ω) (Set.Iic (-x) ∪ Set.Ici (b - x)) 1 :=
  funext (sInf_image_one_le_eq_hittingAfter (partialSumProcess Z) (Set.Iic (-x) ∪ Set.Ici (b - x)))

/-- `twoSidedExitTime Z x b ω ≤ n` iff `partialSumProcess Z` exits `(-x, b - x)` by time `n`. -/
theorem twoSidedExitTime_le_iff {Z : ℕ → Ω → ℝ} {x b : ℝ} {n : ℕ} {ω : Ω} :
    twoSidedExitTime Z x b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ (partialSumProcess Z k ω ≤ -x ∨ b - x ≤ partialSumProcess Z k ω) := by
  rw [twoSidedExitTime_eq_hittingAfter, natCast_eq_some_loc, Function.hittingAfter_le_iff]
  simp [and_assoc]

/-- `twoSidedExitTime Z x b ω = ⊤` iff `-x < S_n(ω) < b - x` for all `1 ≤ n`. -/
theorem twoSidedExitTime_eq_top_iff {Z : ℕ → Ω → ℝ} {x b : ℝ} {ω : Ω} :
    twoSidedExitTime Z x b ω = ⊤ ↔
      ∀ n, 1 ≤ n → -x < partialSumProcess Z n ω ∧ partialSumProcess Z n ω < b - x := by
  rw [twoSidedExitTime_eq_hittingAfter, Function.hittingAfter_eq_top_iff]
  simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le]

/-- `twoSidedExitTime` is everywhere at least `1`. -/
theorem one_le_twoSidedExitTime (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ twoSidedExitTime Z x b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, _⟩, rfl⟩; exact WithTop.coe_le_coe.mpr hn1

/-- `twoSidedExitTime Z x b` is an `ℱ`-stopping time when `Z n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_twoSidedExitTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (x b : ℝ) :
    IsStoppingTime ℱ (twoSidedExitTime Z x b) :=
  twoSidedExitTime_eq_hittingAfter Z x b ▸
    (stronglyAdapted_partialSumProcess hZ).adapted.isStoppingTime_hittingAfter
      (measurableSet_Iic.union measurableSet_Ici)

private lemma headCusumProcess_eq_add_partialSum_of_gt_neg {Z : ℕ → Ω → ℝ} {x : ℝ} {m : ℕ} {ω : Ω}
    (hgt : ∀ j : ℕ, 1 ≤ j → j ≤ m → -x < partialSumProcess Z j ω) :
    headCusumProcess Z x m ω = x + partialSumProcess Z m ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih fun j hj1 hjm ↦ hgt j hj1 (hjm.trans (Nat.le_succ m))
    have hpos : 0 < x + partialSumProcess Z (m + 1) ω := by
      linarith [hgt (m + 1) (Nat.succ_pos m) le_rfl]
    rw [headCusumProcess_succ, hm, add_assoc, ← partialSumProcess_succ, max_eq_left hpos.le]

/-- **Pathwise dominance**: `twoSidedExitTime Z x b ω ≤ headCusumStoppingTime Z x b ω`. -/
theorem twoSidedExitTime_le_headCusumStoppingTime (Z : ℕ → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    twoSidedExitTime Z x b ω ≤ headCusumStoppingTime Z x b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, hbn⟩, rfl⟩
  by_contra hlt; push Not at hlt
  have hall : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      -x < partialSumProcess Z j ω ∧ partialSumProcess Z j ω < b - x := by
    intro j hj1 hjn
    have hj_lt : (j : WithTop ℕ) < twoSidedExitTime Z x b ω :=
      (WithTop.coe_le_coe.mpr hjn).trans_lt hlt
    rw [twoSidedExitTime_eq_hittingAfter, natCast_eq_some_loc] at hj_lt
    have hnot := Function.notMem_of_lt_hittingAfter hj1 hj_lt
    simpa only [mem_union, mem_Iic, mem_Ici, not_or, not_le] using hnot
  have heq := headCusumProcess_eq_add_partialSum_of_gt_neg (fun j hj1 hjn ↦ (hall j hj1 hjn).1)
  linarith [(hall n hn1 le_rfl).2]

/-- **Pathwise renewal trichotomy at `twoSidedExitTime`**: when `0 < b` and
`twoSidedExitTime Z x b ω = (k : WithTop ℕ)`, either `b - x ≤ S_k(ω)` and `T^{(x)}(b) = k`, or
`S_k(ω) < b - x` (hence `S_k(ω) ≤ -x` and `W_k^{(x)}(ω) = 0`) and
`T^{(x)}(b) = k + T_shifted^{(0)}(b)`. -/
theorem headCusumStoppingTime_eq_of_twoSidedExitTime_eq {Z : ℕ → Ω → ℝ} {x b : ℝ} (hb : 0 < b)
    {k : ℕ} {ω : Ω} (hσ : twoSidedExitTime Z x b ω = (k : WithTop ℕ)) :
    (b - x ≤ partialSumProcess Z k ω → headCusumStoppingTime Z x b ω = (k : WithTop ℕ)) ∧
      (partialSumProcess Z k ω < b - x →
        headCusumStoppingTime Z x b ω = (k : WithTop ℕ) +
          headCusumStoppingTime (fun t ω' ↦ Z (k + t) ω') 0 b ω) := by
  have hk1 : 1 ≤ k := by
    have h1 := one_le_twoSidedExitTime Z x b ω; rw [hσ] at h1; exact WithTop.coe_le_coe.mp h1
  have hprev : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
      -x < partialSumProcess Z j ω ∧ partialSumProcess Z j ω < b - x := by
    intro j hj1 hjk
    have hj_lt : (j : WithTop ℕ) < twoSidedExitTime Z x b ω := by
      rw [hσ, natCast_eq_some_loc j, natCast_eq_some_loc k]
      exact WithTop.coe_lt_coe.mpr (by omega)
    rw [twoSidedExitTime_eq_hittingAfter, natCast_eq_some_loc] at hj_lt
    have hnot := Function.notMem_of_lt_hittingAfter hj1 hj_lt
    simpa only [mem_union, mem_Iic, mem_Ici, not_or, not_le] using hnot
  have hWk_sub := headCusumProcess_eq_add_partialSum_of_gt_neg fun j hj1 hjk ↦ (hprev j hj1 hjk).1
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hWk : headCusumProcess Z x k ω = max (x + partialSumProcess Z k ω) 0 := by
    rw [← hk_eq, headCusumProcess_succ, hWk_sub, add_assoc, ← partialSumProcess_succ, hk_eq]
  have hmem : partialSumProcess Z k ω ≤ -x ∨ b - x ≤ partialSumProcess Z k ω := by
    have hne : twoSidedExitTime Z x b ω ≠ ⊤ := by simp [hσ]
    have hm : stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω ∈
        Set.Iic (-x) ∪ Set.Ici (b - x) := by
      rw [twoSidedExitTime_eq_hittingAfter] at hne ⊢
      exact Function.hittingAfter_mem_of_ne_top hne
    rwa [stoppedValue_eq_of_coe (partialSumProcess Z) hσ] at hm
  refine ⟨fun hup ↦ le_antisymm ?_ (hσ ▸ twoSidedExitTime_le_headCusumStoppingTime Z x b ω),
    fun hlt ↦ ?_⟩
  · refine headCusumStoppingTime_le_iff.mpr ⟨k, hk1, le_rfl, ?_⟩
    rw [hWk]; exact le_trans (by linarith) (le_max_left _ 0)
  · have hWk0 : headCusumProcess Z x k ω = 0 := by
      rw [hWk, max_eq_right (by linarith [hmem.resolve_right hlt.not_ge])]
    have hall_lt : ∀ j : ℕ, 1 ≤ j → j ≤ k → headCusumProcess Z x j ω < b := by
      intro j hj1 hjk
      rcases lt_or_eq_of_le hjk with hj_lt | rfl
      · have hj_le : j ≤ k - 1 := by omega
        have hj_eq := headCusumProcess_eq_add_partialSum_of_gt_neg
          fun r hr1 hrj ↦ (hprev r hr1 (hrj.trans hj_le)).1
        linarith [(hprev j hj1 hj_le).2]
      · linarith [hWk0]
    rw [headCusumStoppingTime_eq_add_shift hall_lt, hWk0]

section IID
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}

private abbrev wtToENN (t : WithTop ℕ) : ℝ≥0∞ := ENat.toENNReal t

private lemma measurable_wtToENN : Measurable wtToENN := measurable_of_countable _

omit [IsProbabilityMeasure P] in
private lemma indep_prefixFiltration_shift (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (k : ℕ) :
    Indep (prefixFiltration Z hZ k)
      (MeasurableSpace.comap (fun ω (t : ℕ) ↦ Z (k + t) ω) inferInstance) P := by
  have hi := (iIndepFun_iff_iIndep _ Z P).mp hindep
  have hdisj : Disjoint {i : ℕ | i < k} {i : ℕ | k ≤ i} :=
    Set.disjoint_left.mpr fun _ (hi1 : _ < k) (hi2 : k ≤ _) ↦ (not_le_of_gt hi1) hi2
  let m_tail : MeasurableSpace Ω :=
    ⨆ i ∈ {i : ℕ | k ≤ i}, MeasurableSpace.comap (Z i) inferInstance
  refine indep_of_indep_of_le_right (indep_iSup_of_disjoint (fun i ↦ (hZ i).comap_le) hi hdisj) ?_
  refine @Measurable.comap_le _ _ m_tail _ _ ((@measurable_pi_iff _ _ _ m_tail _).mpr fun t ↦ ?_)
  exact Measurable.mono (comap_measurable (Z (k + t)))
    (le_iSup₂_of_le (k + t) (Nat.le_add_right k t) le_rfl) le_rfl

omit [IsProbabilityMeasure P] in
private lemma iIndepFun_shift (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P) (k : ℕ) :
    iIndepFun (fun t ω ↦ Z (k + t) ω) P := by
  have _ := hZ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let emb : ℕ ↪ ℕ := ⟨fun t ↦ k + t, add_right_injective k⟩
  let sets' : ℕ → Set ℝ := fun j ↦ if j ≥ k then sets (j - k) else Set.univ
  have hsets' : ∀ j ∈ S.map emb, MeasurableSet (sets' j) := by
    intro j hj; obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hj
    simp only [emb, Function.Embedding.coeFn_mk, sets', ge_iff_le, Nat.le_add_right, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact hsets t ht
  have heq := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) (S.map emb) hsets'
  have hinter : (⋂ t ∈ S, (fun ω ↦ Z (k + t) ω) ⁻¹' sets t) =
      ⋂ j ∈ S.map emb, Z j ⁻¹' sets' j := by ext ω; simp [emb, sets']
  have hprod : (∏ t ∈ S, P ((fun ω ↦ Z (k + t) ω) ⁻¹' sets t)) =
      ∏ j ∈ S.map emb, P (Z j ⁻¹' sets' j) := by
    rw [Finset.prod_map]; exact Finset.prod_congr rfl fun t _ ↦ by simp [emb, sets']
  rw [hinter, hprod]; exact heq

omit [IsProbabilityMeasure P] in
private lemma identDistrib_shift_traj (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (k : ℕ) :
    IdentDistrib (fun ω (t : ℕ) ↦ Z (k + t) ω) (fun ω (t : ℕ) ↦ Z t ω) P P where
  aemeasurable_fst := (measurable_pi_iff.mpr fun t ↦ hZ (k + t)).aemeasurable
  aemeasurable_snd := (measurable_pi_iff.mpr fun t ↦ hZ t).aemeasurable
  map_eq := by
    rw [(iIndepFun_shift hZ hindep k).map_fun_eq_infinitePi_map (fun t ↦ hZ (k + t)),
      hindep.map_fun_eq_infinitePi_map hZ]
    congr 1; funext t; exact (hident (k + t)).map_eq.trans (hident t).map_eq.symm

omit [IsProbabilityMeasure P] in
private lemma measure_inter_block_ge (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {ε : ℝ} {m K : ℕ} {A : Set Ω}
    (hA : MeasurableSet[prefixFiltration Z hZ (m * K)] A) :
    ∀ j : ℕ,
      MeasurableSet[prefixFiltration Z hZ (m * K + j)]
        (A ∩ ⋂ i ∈ Finset.range j, {ω | ε ≤ Z (m * K + i) ω}) ∧
      P (A ∩ ⋂ i ∈ Finset.range j, {ω | ε ≤ Z (m * K + i) ω}) =
        P A * (P {ω | ε ≤ Z 0 ω}) ^ j
  | 0 => by simp [hA]
  | j + 1 => by
    obtain ⟨hmj, hpj⟩ := measure_inter_block_ge hZ hindep hident hA j
    let Ej := A ∩ ⋂ i ∈ Finset.range j, {ω | ε ≤ Z (m * K + i) ω}
    let Sj := {ω | ε ≤ Z (m * K + j) ω}
    have hrew : (A ∩ ⋂ i ∈ Finset.range (j + 1), {ω | ε ≤ Z (m * K + i) ω}) = Ej ∩ Sj := by
      ext ω; simp only [Ej, Sj, Finset.range_add_one, Finset.mem_insert, mem_inter_iff,
        mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨ha, h⟩ ↦ ⟨⟨ha, fun i hi ↦ h i (Or.inr hi)⟩, h j (Or.inl rfl)⟩,
        fun ⟨⟨ha, hi⟩, hj⟩ ↦ ⟨ha, fun i h ↦ h.elim (fun e ↦ e ▸ hj) (hi i)⟩⟩
    rw [hrew]
    have hSj_comap : MeasurableSet[MeasurableSpace.comap (Z (m * K + j)) inferInstance] Sj :=
      ⟨Set.Ici ε, measurableSet_Ici, rfl⟩
    have hEj_succ : MeasurableSet[prefixFiltration Z hZ (m * K + (j + 1))] Ej :=
      (prefixFiltration Z hZ).mono (Nat.le_succ _) _ hmj
    have hSj_succ : MeasurableSet[prefixFiltration Z hZ (m * K + (j + 1))] Sj :=
      measurable_prefixFiltration_succ Z hZ (m * K + j) measurableSet_Ici
    refine ⟨hEj_succ.inter hSj_succ, ?_⟩
    have hind := (Indep_iff _ _ P).mp (hindep.indep_prefixFiltration hZ (m * K + j))
      Ej Sj hmj hSj_comap
    have hid : P Sj = P {ω | ε ≤ Z 0 ω} :=
      (hident (m * K + j)).measure_mem_eq (s := Set.Ici ε) measurableSet_Ici
    rw [hind, hpj, hid, pow_succ, mul_assoc]

/-- **Finiteness of expected head-started CUSUM stopping times**: for i.i.d. increments `Z` with
`0 < P {ω | 0 < Z 0 ω}`, `∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z x b ω) ∂P ≠ ⊤` for all
`x, b : ℝ`. -/
theorem lintegral_headCusumStoppingTime_ne_top (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hpos : 0 < P {ω | 0 < Z 0 ω}) (x b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z x b ω) ∂P ≠ ⊤ := by
  have hzero_case : ∀ B : ℝ, 0 < B →
      ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 B ω) ∂P ≠ ⊤ := by
    intro B hB
    have hex_eps : ∃ m : ℕ, 0 < P {ω | 1 / ((m : ℝ) + 1) ≤ Z 0 ω} := by
      by_contra hno; push Not at hno
      have hunion : {ω | 0 < Z 0 ω} = ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) ≤ Z 0 ω} := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (by positivity) hm⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt h; exact ⟨m, hm.le⟩
      exact hpos.ne' (hunion ▸ measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hno m))
    obtain ⟨m₀, hm₀⟩ := hex_eps
    let ε : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let K : ℕ := Nat.ceil (B / ε) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hBK : B ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp
      ((Nat.le_ceil (B / ε)).trans (by exact_mod_cast Nat.le_succ _))
    let G : ℕ → Set Ω := fun r ↦ ⋂ i ∈ Finset.range K, {ω | ε ≤ Z (r * K + i) ω}
    let F : ℕ → Set Ω := fun m ↦ ⋂ r ∈ Finset.range m, (G r)ᶜ
    have hG_meas_fil : ∀ r, MeasurableSet[prefixFiltration Z hZ ((r + 1) * K)] (G r) := fun r ↦ by
      have h := (measure_inter_block_ge hZ hindep hident (ε := ε) (m := r) (K := K)
        (A := Set.univ) MeasurableSet.univ K).1
      rw [Nat.succ_mul]; simpa [G] using h
    have hF_ind : ∀ m, MeasurableSet[prefixFiltration Z hZ (m * K)] (F m) ∧
        P (F m) = (1 - (P {ω | ε ≤ Z 0 ω}) ^ K) ^ m := by
      intro m; induction m with
      | zero => simp [F]
      | succ m ih =>
        obtain ⟨hFm_meas, hFm_prob⟩ := ih
        have hrew : F (m + 1) = F m ∩ (G m)ᶜ := by
          ext ω; simp only [F, Finset.range_add_one, Finset.mem_insert, mem_iInter, mem_inter_iff,
            mem_compl_iff]
          exact ⟨fun h ↦ ⟨fun r hr ↦ h r (Or.inr hr), h m (Or.inl rfl)⟩,
            fun ⟨hr, hm⟩ r h ↦ h.elim (fun e ↦ e ▸ hm) (hr r)⟩
        rw [hrew]
        have hFm_next : MeasurableSet[prefixFiltration Z hZ ((m + 1) * K)] (F m) :=
          (prefixFiltration Z hZ).mono (Nat.mul_le_mul_right K (Nat.le_succ m)) _ hFm_meas
        refine ⟨hFm_next.inter (hG_meas_fil m).compl, ?_⟩
        have hFG := (measure_inter_block_ge hZ hindep hident (ε := ε) (m := m) (K := K)
           hFm_meas K).2
        have hGm_amb : MeasurableSet (G m) :=
          (prefixFiltration Z hZ).le ((m + 1) * K) _ (hG_meas_fil m)
        have hpart : P (F m ∩ (G m)ᶜ) + P (F m ∩ G m) = P (F m) := by
          rw [add_comm, ← Set.sdiff_eq]; exact measure_inter_add_sdiff (F m) hGm_amb
        have hdiff : P (F m ∩ (G m)ᶜ) = P (F m) - P (F m ∩ G m) :=
          ENNReal.eq_sub_of_add_eq' (measure_ne_top P (F m)) hpart
        calc P (F m ∩ (G m)ᶜ)
            = P (F m) - P (F m) * (P {ω | ε ≤ Z 0 ω}) ^ K := by
                rw [hdiff, show G m = ⋂ i ∈ Finset.range K, {ω | ε ≤ Z (m * K + i) ω} from rfl, hFG]
          _ = P (F m) * 1 - P (F m) * (P {ω | ε ≤ Z 0 ω}) ^ K := by rw [mul_one]
          _ = P (F m) * (1 - (P {ω | ε ≤ Z 0 ω}) ^ K) :=
                (ENNReal.mul_sub (fun _ _ ↦ measure_ne_top P _)).symm
          _ = (1 - (P {ω | ε ≤ Z 0 ω}) ^ K) ^ (m + 1) := by rw [hFm_prob, pow_succ _ m]
    have hsub : ∀ m : ℕ, {ω | (((m + 1) * K : ℕ) : WithTop ℕ) ≤ headCusumStoppingTime Z 0 B ω} ⊆
        F m := by
      intro m ω hω; simp only [F, mem_iInter, mem_compl_iff]; intro r hr hGr
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hsum : B ≤ cusumProcess Z ((r + 1) * K) ω := by
        rw [cusumProcess_eq_sup'_sum_Ico]
        have hmem_k : r * K ∈ Finset.range ((r + 1) * K + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right K (Nat.le_succ r)))
        refine le_trans ?_ (Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.Ico k ((r + 1) * K), Z j ω) hmem_k)
        rw [Nat.succ_mul, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine hBK.trans ((by simp : (K : ℝ) * ε = ∑ _i ∈ Finset.range K, ε).trans_le ?_)
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [G, mem_iInter] at hGr; exact hGr i hi
      have hτ_le : headCusumStoppingTime Z 0 B ω ≤ (((r + 1) * K : ℕ) : WithTop ℕ) :=
        headCusumStoppingTime_le_iff.mpr ⟨(r + 1) * K, Nat.mul_pos (Nat.succ_pos r) hK_pos, le_rfl,
          by rwa [headCusumProcess_zero_headStart]⟩
      exact (WithTop.coe_lt_coe.mpr
        (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hr_lt) hK_pos)).not_ge (hω.trans hτ_le)
    have hτ_meas : Measurable (headCusumStoppingTime Z 0 B) :=
      (isStoppingTime_headCusumStoppingTime
        (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) 0 B).measurable'
    have hbound := lintegral_toENNReal_le_mul_tsum_measure_ge_mul P hτ_meas hK_pos
    let r : ℝ≥0∞ := max (1 - (P {ω | ε ≤ Z 0 ω}) ^ K) (1 / 2)
    have hr_lt : r < 1 := max_lt
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.pow_pos hm₀ K).ne')
      (by norm_num)
    have hterm_le : ∀ m : ℕ,
        P {ω | ((m * K : ℕ) : WithTop ℕ) ≤ headCusumStoppingTime Z 0 B ω} ≤ 2 * r ^ m := by
      rintro (_ | m)
      · exact (prob_le_one (μ := P)).trans (by norm_num)
      · calc P {ω | (((m + 1) * K : ℕ) : WithTop ℕ) ≤ headCusumStoppingTime Z 0 B ω}
            ≤ P (F m) := measure_mono (hsub m)
          _ = (1 - (P {ω | ε ≤ Z 0 ω}) ^ K) ^ m := (hF_ind m).2
          _ ≤ r ^ m := pow_le_pow_left (le_max_left _ _) m
          _ = 1 * r ^ m := (one_mul _).symm
          _ ≤ (2 * r) * r ^ m := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              calc (1 : ℝ≥0∞) = 2 * (1 / 2) := by
                    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
                _ ≤ 2 * r := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
          _ = 2 * r ^ (m + 1) := by rw [pow_succ', mul_assoc]
    have htsum_lt : (∑' m : ℕ, P {ω | ((m * K : ℕ) : WithTop ℕ) ≤ headCusumStoppingTime Z 0 B ω}) <
        ⊤ := by
      refine lt_of_le_of_lt (tsum_le_tsum hterm_le) ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt))
    exact (lt_of_le_of_lt hbound (ENNReal.mul_lt_top (ENNReal.natCast_ne_top K).lt_top htsum_lt)).ne
  let B : ℝ := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hle1 : ∀ ω, headCusumStoppingTime Z x b ω ≤
      (1 : WithTop ℕ) + headCusumStoppingTime (fun t ω' ↦ Z (1 + t) ω') 0 B ω := by
    intro ω; refine (headCusumStoppingTime_mono_threshold (le_max_left b 1) Z x ω).trans ?_
    by_cases hw1 : B ≤ headCusumProcess Z x 1 ω
    · exact (headCusumStoppingTime_le_iff.mpr ⟨1, le_rfl, le_rfl, hw1⟩).trans le_self_add
    · push Not at hw1
      have hlt1 : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → headCusumProcess Z x j ω < B := by
        intro j hj1 hj2; obtain rfl : j = 1 := by omega
        exact hw1
      rw [headCusumStoppingTime_eq_add_shift hlt1]
      exact add_le_add_right (headCusumStoppingTime_antitone_headStart (le_max_right _ 0) _ B ω) 1
  let H : (ℕ → ℝ) → ℝ≥0∞ := fun v ↦
    wtToENN (headCusumStoppingTime (fun t (u : ℕ → ℝ) ↦ u t) 0 B v)
  have hH_meas : Measurable H :=
    measurable_wtToENN.comp (isStoppingTime_headCusumStoppingTime
      (ℱ := prefixFiltration (fun t (u : ℕ → ℝ) ↦ u t) (fun t ↦ measurable_pi_apply t))
      (fun t ↦ (measurable_prefixFiltration_succ _ _ t).stronglyMeasurable) 0 B).measurable'
  have hshift_eq : (∫⁻ ω, ENat.toENNReal
      (headCusumStoppingTime (fun t ω' ↦ Z (1 + t) ω') 0 B ω) ∂P) =
      ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 B ω) ∂P := by
    simpa [H, headCusumStoppingTime_traj] using
      ((identDistrib_shift_traj hZ hindep hident 1).comp hH_meas).lintegral_eq
  have hdom : (∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z x b ω) ∂P) ≤
      1 + ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 B ω) ∂P := by
    calc ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z x b ω) ∂P
        ≤ ∫⁻ ω, (1 + ENat.toENNReal
            (headCusumStoppingTime (fun t ω' ↦ Z (1 + t) ω') 0 B ω)) ∂P := by
          refine lintegral_mono fun ω ↦ (ENat.toENNReal_mono (hle1 ω)).trans_eq ?_
          exact (ENat.toENNReal_add (1 : WithTop ℕ) _).trans (congrArg (· + _) ENat.toENNReal_one)
      _ = 1 + ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 B ω) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            hshift_eq]
  exact (lt_of_le_of_lt hdom
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, (hzero_case B hB).lt_top⟩)).ne

private lemma ofReal_untopA_eq_toENNReal_of_ne_top_loc {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  lift t to ℕ using ht
  calc ENNReal.ofReal ((((t : WithTop ℕ).untopA : ℕ) : ℝ))
      = ENNReal.ofReal (t : ℝ) := rfl
    _ = (t : ℝ≥0∞) := ENNReal.ofReal_natCast t
    _ = ENat.toENNReal (t : ℕ∞) := (ENat.toENNReal_coe t).symm

omit [IsProbabilityMeasure P] in
private lemma integrable_and_integral_untopA_of_lintegral_ne_top
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P ∧
      ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hae := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hfin
  have hm : Measurable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ.measurable'
  have hint : Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P := by
    refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
    rw [lintegral_congr_ae (hae.mono fun _ ↦ ofReal_untopA_eq_toENNReal_of_ne_top_loc)]
    exact hfin.lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P) =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      lintegral_congr_ae (hae.mono fun _ ↦ ofReal_untopA_eq_toENNReal_of_ne_top_loc)]
  rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

/-- Under `0 < P {ω | 0 < Z 0 ω}`, `headCusumStoppingTime Z x b` is `P`-almost surely finite. -/
theorem ae_headCusumStoppingTime_ne_top (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hpos : 0 < P {ω | 0 < Z 0 ω}) (x b : ℝ) :
    ∀ᵐ ω ∂P, headCusumStoppingTime Z x b ω ≠ ⊤ :=
  (isStoppingTime_headCusumStoppingTime
    (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable)
    x b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_headCusumStoppingTime_ne_top hZ hindep hident hpos x b)

/-- Under `0 < P {ω | 0 < Z 0 ω}`, `((headCusumStoppingTime Z x b ·).untopA : ℝ)` is
`P`-integrable. -/
theorem integrable_untopA_headCusumStoppingTime (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hpos : 0 < P {ω | 0 < Z 0 ω}) (x b : ℝ) :
    Integrable (fun ω ↦ (((headCusumStoppingTime Z x b ω).untopA : ℕ) : ℝ)) P :=
  (integrable_and_integral_untopA_of_lintegral_ne_top
    (isStoppingTime_headCusumStoppingTime
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) x b)
    (lintegral_headCusumStoppingTime_ne_top hZ hindep hident hpos x b)).1

/-- **Finiteness of `twoSidedExitTime` under positive step support**: if `0 < P {ω | 0 < Z 0 ω}`,
then `∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P ≠ ⊤` for all `x, b : ℝ`. -/
theorem lintegral_twoSidedExitTime_ne_top_of_pos (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hpos : 0 < P {ω | 0 < Z 0 ω}) (x b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P ≠ ⊤ :=
  ne_top_of_le_ne_top (lintegral_headCusumStoppingTime_ne_top hZ hindep hident hpos x b)
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (twoSidedExitTime_le_headCusumStoppingTime Z x b ω))

/-- **Finiteness of `twoSidedExitTime` under negative drift**: for i.i.d. `L¹` increments with
`∫ ω, Z 0 ω ∂P < 0`, `∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P ≠ ⊤` for all `x, b : ℝ`. -/
theorem lintegral_twoSidedExitTime_ne_top_of_neg_integral (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0_int : Integrable (Z 0) P) (hμ : ∫ ω, Z 0 ω ∂P < 0) (x b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P ≠ ⊤ := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ -Z k ω
  have hY0_int : Integrable (Y 0) P := hZ0_int.neg
  have hY_pos : 0 < ∫ ω, Y 0 ω ∂P := by simp [Y, integral_neg, hμ]
  have h_tendsto : Tendsto (fun K : ℕ ↦ ∫ ω, min (Y 0 ω) (K : ℝ) ∂P)
      atTop (𝓝 (∫ ω, Y 0 ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |Y 0 ω|)
      (fun K ↦ ((measurable_neg.comp (hZ 0)).min measurable_const).aestronglyMeasurable)
      hY0_int.abs (fun K ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs]
      rcases le_total (Y 0 ω) (K : ℝ) with hle | hge
      · rw [min_eq_left hle]
      · rw [min_eq_right hge, abs_of_nonneg (Nat.cast_nonneg K)]; exact hge.trans (le_abs_self _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (Y 0 ω))] with K hK
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hK))).symm
  obtain ⟨K, hK_pos⟩ := ((tendsto_order.mp h_tendsto).1 0 hY_pos).exists
  let YK : ℕ → Ω → ℝ := fun k ω ↦ min (Y k ω) (K : ℝ)
  let μK : ℝ := ∫ ω, YK 0 ω ∂P
  have hμK_pos : 0 < μK := hK_pos
  have hYK_meas : ∀ k, Measurable (YK k) :=
    fun k ↦ (measurable_neg.comp (hZ k)).min measurable_const
  have hYK_fil : prefixFiltration YK hYK_meas ≤ prefixFiltration Z hZ :=
    prefixFiltration_comp_le Z hZ (fun _ z ↦ min (-z) (K : ℝ))
      (fun _ ↦ measurable_neg.min measurable_const)
  have hYK_sm : ∀ k, StronglyMeasurable[prefixFiltration Z hZ (k + 1)] (YK k) := fun k ↦
    ((measurable_prefixFiltration_succ YK hYK_meas k).mono
      (hYK_fil (k + 1)) le_rfl).stronglyMeasurable
  have hYK_ident : ∀ k, IdentDistrib (YK k) (YK 0) P P := fun k ↦
    (hident k).comp (measurable_neg.min measurable_const)
  have hYK0_int : Integrable (YK 0) P := by
    refine hY0_int.abs.mono' (hYK_meas 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [YK]
    rcases le_total (Y 0 ω) (K : ℝ) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, abs_of_nonneg (Nat.cast_nonneg K)]; exact hge.trans (le_abs_self _)
  have hYK_int : ∀ k, Integrable (YK k) P := fun k ↦ (hYK_ident k).symm.integrable_snd hYK0_int
  have hind_YK : ∀ j, Indep (prefixFiltration Z hZ j)
      (MeasurableSpace.comap (YK j) inferInstance) P := fun j ↦ by
    refine indep_of_indep_of_le_right (hindep.indep_prefixFiltration hZ j) ?_
    change MeasurableSpace.comap ((fun z ↦ min (-z) (K : ℝ)) ∘ Z j) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_neg.min measurable_const).comap_le
  have hYK_mean : ∀ k, P[YK k | prefixFiltration Z hZ k] =ᵐ[P] fun _ ↦ μK := fun k ↦ by
    filter_upwards [condExp_comp_of_indep hYK_sm hind_YK id measurable_id k] with ω hω
    simpa [μK, (hYK_ident k).integral_eq] using hω
  have hσ_st : IsStoppingTime (prefixFiltration Z hZ) (twoSidedExitTime Z x b) :=
    isStoppingTime_twoSidedExitTime
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) x b
  let C : ℝ := max x 0 + (K : ℝ)
  have hN_bound : ∀ N : ℕ, 1 ≤ N →
      ∫⁻ ω, ENat.toENNReal (min (twoSidedExitTime Z x b ω) (N : WithTop ℕ)) ∂P ≤
        ENNReal.ofReal (C / μK) := by
    intro N hN1
    let τN : Ω → WithTop ℕ := fun ω ↦ min (twoSidedExitTime Z x b ω) (N : WithTop ℕ)
    have hwald : ∫ ω, stoppedValue (partialSumProcess YK) τN ω ∂P =
        μK * (∫⁻ ω, ENat.toENNReal (τN ω) ∂P).toReal :=
      integral_stoppedValue_partialSumProcess_of_le hYK_sm hYK_int hYK_mean
        (hσ_st.min_const N) (fun _ ↦ min_le_right _ _)
    have hpt : ∀ ω, stoppedValue (partialSumProcess YK) τN ω ≤ C := by
      intro ω
      have hne : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      lift τN ω to ℕ using hne with m hm
      have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp
        (hm.symm ▸ le_min (one_le_twoSidedExitTime Z x b ω) (WithTop.coe_le_coe.mpr hN1))
      rw [stoppedValue_eq_of_coe (partialSumProcess YK) hm.symm]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [partialSumProcess_succ]
      have hstep : YK r ω ≤ (K : ℝ) := min_le_right _ _
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp only [partialSumProcess_zero, zero_add]
        exact hstep.trans (le_add_of_nonneg_left (le_max_right x 0))
      · have hr_lt : (r : WithTop ℕ) < twoSidedExitTime Z x b ω :=
          (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)).trans_le (hm.le.trans (min_le_left _ _))
        rw [twoSidedExitTime_eq_hittingAfter, natCast_eq_some_loc] at hr_lt
        have hnot := Function.notMem_of_lt_hittingAfter hr_pos hr_lt
        simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hnot
        have hsum_le : partialSumProcess YK r ω ≤ -partialSumProcess Z r ω := by
          have hneg : -partialSumProcess Z r ω = partialSumProcess Y r ω := by
            rw [partialSumProcess_def, partialSumProcess_def]
            simp [Y, Finset.sum_neg_distrib]
          rw [hneg, partialSumProcess_def, partialSumProcess_def]
          exact Finset.sum_le_sum fun j _ ↦ min_le_left _ _
        linarith [hnot.1, le_max_left x 0]
    have hint_S : Integrable (stoppedValue (partialSumProcess YK) τN) P :=
      integrable_stoppedValue ℕ (hσ_st.min_const N) (integrable_partialSumProcess hYK_int)
        (fun _ ↦ min_le_right _ _)
    have hint_le : ∫ ω, stoppedValue (partialSumProcess YK) τN ω ∂P ≤ C :=
      (integral_mono hint_S (integrable_const C) hpt).trans_eq (by simp)
    rw [hwald] at hint_le
    have hN_coe : ENat.toENNReal (N : WithTop ℕ) = (N : ℝ≥0∞) := ENat.toENNReal_coe N
    have hfin_N : ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun ω ↦
        (ENat.toENNReal_mono (min_le_right _ _)).trans_eq hN_coe) ?_).ne
      simp
    change ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≤ ENNReal.ofReal (C / μK)
    rw [← ENNReal.ofReal_toReal hfin_N]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hμK_pos).mpr (by linarith))
  have hle_lim : ∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P ≤ ENNReal.ofReal (C / μK) := by
    refine le_of_tendsto (hσ_st.tendsto_lintegral_min_toENNReal P) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN using hN_bound N hN
  exact (lt_of_le_of_lt hle_lim ENNReal.ofReal_lt_top).ne

omit [IsProbabilityMeasure P] in
/-- When `0 < b` and `twoSidedExitTime Z x b` is `P`-a.e. finite, `{S_{σ(x, b)} < b - x}` and
`{S_{σ(x, b)} ≤ -x}` have equal probability. -/
theorem measureReal_stoppedValue_twoSidedExitTime_lt_eq_le (hZ : ∀ k, Measurable (Z k))
    {x b : ℝ} (hb : 0 < b) (hfin : ∀ᵐ ω ∂P, twoSidedExitTime Z x b ω ≠ ⊤) :
    P.real {ω | stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω < b - x} =
      P.real {ω | stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω ≤ -x} := by
  have _ := hZ
  rw [measureReal_def, measureReal_def]; congr 1; refine measure_congr ?_
  filter_upwards [hfin] with ω hω
  refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith⟩
  have hm : stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω ∈
      Set.Iic (-x) ∪ Set.Ici (b - x) := by
    rw [twoSidedExitTime_eq_hittingAfter] at hω ⊢
    exact Function.hittingAfter_mem_of_ne_top hω
  rcases hm with hm | hm
  · exact hm
  · exact absurd ( hm : b - x ≤ _ ) hlt.not_ge

/-- Complement formula for the lower-exit probability at `twoSidedExitTime`. -/
theorem measureReal_stoppedValue_twoSidedExitTime_lt_eq_one_sub (hZ : ∀ k, Measurable (Z k))
    (x b : ℝ) :
    P.real {ω | stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω < b - x} =
      1 - P.real {ω | b - x ≤ stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω} := by
  have hσ_meas : Measurable (twoSidedExitTime Z x b) :=
    (isStoppingTime_twoSidedExitTime
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) x b).measurable'
  have hS_meas : Measurable (stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b)) :=
    measurable_stoppedValue_of_countable
      (fun n ↦ ((stronglyAdapted_partialSumProcess (ℱ := prefixFiltration Z hZ)
        (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable) n).mono
        ((prefixFiltration Z hZ).le n)).measurable) hσ_meas
  have hcompl : {ω | stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω < b - x} =
      {ω | b - x ≤ stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  have hS_Ici : MeasurableSet
      {ω | b - x ≤ stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω} :=
    hS_meas measurableSet_Ici
  rw [hcompl, measureReal_compl hS_Ici, probReal_univ]

omit [IsProbabilityMeasure P] in
/-- **`ℝ≥0∞` renewal decomposition of `headCusumStoppingTime`** via `twoSidedExitTime`. -/
theorem lintegral_headCusumStoppingTime_eq_twoSidedExit (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {x b : ℝ} (hb : 0 < b) (hfin : ∀ᵐ ω ∂P, twoSidedExitTime Z x b ω ≠ ⊤) :
    ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z x b ω) ∂P =
      (∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P) +
        P {ω | stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω < b - x} *
          ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 b ω) ∂P := by
  let ℱ := prefixFiltration Z hZ
  let σ := twoSidedExitTime Z x b
  let τx := headCusumStoppingTime Z x b
  let τ0 := headCusumStoppingTime Z 0 b
  have hZ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k) :=
    fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable
  have hσ_st : IsStoppingTime ℱ σ := isStoppingTime_twoSidedExitTime hZ_sm x b
  have hτx_meas : Measurable τx := (isStoppingTime_headCusumStoppingTime hZ_sm x b).measurable'
  have hσ_meas : Measurable σ := hσ_st.measurable'
  let Ek : ℕ → Set Ω := fun k ↦ {ω | σ ω = (k : WithTop ℕ)}
  let Ek_up : ℕ → Set Ω := fun k ↦ {ω | σ ω = (k : WithTop ℕ) ∧ b - x ≤ partialSumProcess Z k ω}
  let Ek_lo : ℕ → Set Ω := fun k ↦ {ω | σ ω = (k : WithTop ℕ) ∧ partialSumProcess Z k ω < b - x}
  have hEk_fil : ∀ k, MeasurableSet[ℱ k] (Ek k) := fun k ↦ hσ_st.measurableSet_eq k
  have hSk_fil : ∀ k, Measurable[ℱ k] (partialSumProcess Z k) :=
    fun k ↦ (stronglyAdapted_partialSumProcess hZ_sm k).measurable
  have hEk_up_meas : ∀ k, MeasurableSet (Ek_up k) := fun k ↦
    ℱ.le k _ ((hEk_fil k).inter (hSk_fil k measurableSet_Ici))
  have hEk_lo_fil : ∀ k, MeasurableSet[ℱ k] (Ek_lo k) := fun k ↦
    (hEk_fil k).inter (hSk_fil k measurableSet_Iio)
  have hEk_lo_meas : ∀ k, MeasurableSet (Ek_lo k) := fun k ↦ ℱ.le k _ (hEk_lo_fil k)
  have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k ↦ ℱ.le k _ (hEk_fil k)
  have hdecomp_lint : ∀ g : Ω → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g ω ∂P = ∑' k : ℕ, ∫⁻ ω in Ek k, g ω ∂P := by
    intro g hg
    have hae_sum : g =ᵐ[P] fun ω ↦ ∑' k : ℕ, (Ek k).indicator g ω := by
      filter_upwards [hfin] with ω hω
      lift σ ω to ℕ using hω with k₀ hk₀
      rw [tsum_eq_single k₀]
      · exact (Set.indicator_of_mem (by simp [Ek, ← hk₀]) g).symm
      · intro k hk
        refine Set.indicator_of_notMem ?_ g
        intro hmem
        exact hk (WithTop.coe_inj.mp (hk₀.trans hmem)).symm
    rw [lintegral_congr_ae hae_sum, lintegral_tsum fun k ↦ (hg.indicator (hEk_meas k)).aemeasurable]
    exact tsum_congr fun k ↦ lintegral_indicator (hEk_meas k) g
  have hstep : ∀ k : ℕ,
      ∫⁻ ω in Ek k, wtToENN (τx ω) ∂P =
        (∫⁻ ω in Ek k, wtToENN (σ ω) ∂P) + P (Ek_lo k) * ∫⁻ ω, wtToENN (τ0 ω) ∂P := by
    intro k
    have hunion : Ek k = Ek_up k ∪ Ek_lo k := by
      ext ω; simp only [Ek, Ek_up, Ek_lo, mem_ofPred_eq, mem_union]
      exact ⟨fun h ↦ (le_or_gt (b - x) (partialSumProcess Z k ω)).imp (fun h1 ↦ ⟨h, h1⟩)
        (fun h2 ↦ ⟨h, h2⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (Ek_up k) (Ek_lo k) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.not_ge h1.2
    have hτx_split : ∫⁻ ω in Ek k, wtToENN (τx ω) ∂P =
        (∫⁻ ω in Ek_up k, wtToENN (τx ω) ∂P) + ∫⁻ ω in Ek_lo k, wtToENN (τx ω) ∂P := by
      rw [hunion, lintegral_union (hEk_lo_meas k) hdisj]
    have hσ_split : ∫⁻ ω in Ek k, wtToENN (σ ω) ∂P =
        (∫⁻ ω in Ek_up k, wtToENN (σ ω) ∂P) + ∫⁻ ω in Ek_lo k, wtToENN (σ ω) ∂P := by
      rw [hunion, lintegral_union (hEk_lo_meas k) hdisj]
    have hup_eq : ∫⁻ ω in Ek_up k, wtToENN (τx ω) ∂P = ∫⁻ ω in Ek_up k, wtToENN (σ ω) ∂P := by
      refine setLIntegral_congr_fun (hEk_up_meas k) fun ω hω ↦ ?_
      have htri := (headCusumStoppingTime_eq_of_twoSidedExitTime_eq hb hω.1).1 hω.2
      exact congrArg wtToENN (htri.trans hω.1.symm)
    let Zk : ℕ → Ω → ℝ := fun t ω' ↦ Z (k + t) ω'
    have hlo_eq : ∫⁻ ω in Ek_lo k, wtToENN (τx ω) ∂P =
        (∫⁻ ω in Ek_lo k, wtToENN (σ ω) ∂P) +
          ∫⁻ ω in Ek_lo k, wtToENN (headCusumStoppingTime Zk 0 b ω) ∂P := by
      have hcongr : ∫⁻ ω in Ek_lo k, wtToENN (τx ω) ∂P =
          ∫⁻ ω in Ek_lo k, (wtToENN (σ ω) + wtToENN (headCusumStoppingTime Zk 0 b ω)) ∂P := by
        refine setLIntegral_congr_fun (hEk_lo_meas k) fun ω hω ↦ ?_
        have htri := (headCusumStoppingTime_eq_of_twoSidedExitTime_eq hb hω.1).2 hω.2
        have heq_wt : τx ω = σ ω + headCusumStoppingTime Zk 0 b ω := by
          change headCusumStoppingTime Z x b ω = σ ω + headCusumStoppingTime Zk 0 b ω
          rw [htri, hω.1]
        exact (congrArg wtToENN heq_wt).trans (ENat.toENNReal_add _ _)
      rw [hcongr,
        lintegral_add_left (f := fun ω ↦ wtToENN (σ ω)) (measurable_wtToENN.comp hσ_meas)]
    let H : (ℕ → ℝ) → ℝ≥0∞ := fun v ↦
      wtToENN (headCusumStoppingTime (fun t (u : ℕ → ℝ) ↦ u t) 0 b v)
    have hH_meas : Measurable H :=
      measurable_wtToENN.comp (isStoppingTime_headCusumStoppingTime
        (ℱ := prefixFiltration (fun t (u : ℕ → ℝ) ↦ u t) (fun t ↦ measurable_pi_apply t))
        (fun t ↦ (measurable_prefixFiltration_succ _ _ t).stronglyMeasurable) 0 b).measurable'
    have hind_lo : IndepFun ((Ek_lo k).indicator (1 : Ω → ℝ≥0∞))
        (fun ω ↦ H (fun t ↦ Z (k + t) ω)) P := by
      refine indep_of_indep_of_le_left
        (indep_of_indep_of_le_right (indep_prefixFiltration_shift hZ hindep k) ?_)
        (measurable_const.indicator (hEk_lo_fil k)).comap_le
      change MeasurableSpace.comap (H ∘ fun ω t ↦ Z (k + t) ω) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hH_meas.comap_le
    have hfact : ∫⁻ ω in Ek_lo k, wtToENN (headCusumStoppingTime Zk 0 b ω) ∂P =
        P (Ek_lo k) * ∫⁻ ω, wtToENN (τ0 ω) ∂P := by
      have hind_eq := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (f := (Ek_lo k).indicator (1 : Ω → ℝ≥0∞)) (g := fun ω ↦ H (fun t ↦ Z (k + t) ω))
        (measurable_const.indicator (hEk_lo_meas k)).aemeasurable
        (hH_meas.comp (measurable_pi_iff.mpr fun t ↦ hZ (k + t))).aemeasurable hind_lo
      have lhs_eq : ∫⁻ ω in Ek_lo k, wtToENN (headCusumStoppingTime Zk 0 b ω) ∂P =
          ∫⁻ ω, (Ek_lo k).indicator (1 : Ω → ℝ≥0∞) ω * H (fun t ↦ Z (k + t) ω) ∂P := by
        rw [← lintegral_indicator (hEk_lo_meas k)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ Ek_lo k <;> simp [hω, H, Zk, headCusumStoppingTime_traj]
      have hid_eq : ∫⁻ ω, H (fun t ↦ Z (k + t) ω) ∂P = ∫⁻ ω, wtToENN (τ0 ω) ∂P := by
        simpa [H, τ0, headCusumStoppingTime_traj] using
          ((identDistrib_shift_traj hZ hindep hident k).comp hH_meas).lintegral_eq
      rw [lhs_eq, hind_eq, lintegral_indicator_one (hEk_lo_meas k), hid_eq]
    rw [hτx_split, hσ_split, hup_eq, hlo_eq, hfact, add_assoc]
  change ∫⁻ ω, wtToENN (τx ω) ∂P = (∫⁻ ω, wtToENN (σ ω) ∂P) +
    P {ω | stoppedValue (partialSumProcess Z) σ ω < b - x} * ∫⁻ ω, wtToENN (τ0 ω) ∂P
  rw [hdecomp_lint (fun ω ↦ wtToENN (τx ω)) (measurable_wtToENN.comp hτx_meas),
    hdecomp_lint (fun ω ↦ wtToENN (σ ω)) (measurable_wtToENN.comp hσ_meas)]
  simp_rw [hstep]
  rw [tsum_add, ENNReal.tsum_mul_right]; congr 2
  have hdisj_lo : Pairwise (Disjoint on Ek_lo) := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ hij (WithTop.coe_inj.mp (hi.1.symm.trans hj.1))
  rw [← measure_iUnion hdisj_lo hEk_lo_meas]
  refine measure_congr ?_
  filter_upwards [hfin] with ω hω
  simp only [Ek_lo, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨k, hk1, hk2⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rwa [stoppedValue_eq_of_coe (partialSumProcess Z) hk1]
  · lift σ ω to ℕ using hω with k hk
    have hσk : σ ω = (k : WithTop ℕ) := hk.symm.trans (natCast_eq_some_loc k).symm
    exact ⟨k, (natCast_eq_some_loc k).symm,
      (stoppedValue_eq_of_coe (partialSumProcess Z) hσk) ▸ hlt⟩

/-- **Exact real-valued renewal decomposition of `headCusumStoppingTime`**: for `0 ≤ x` and
`0 < b`, when `∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 b ω) ∂P ≠ ⊤`,
`E[T^{(x)}(b)] = E[σ(x, b)] + P(S_{σ(x, b)} < b - x) * E[T^{(0)}(b)]`. -/
theorem integral_headCusumStoppingTime_eq_twoSidedExit (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (hfin0 : ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z 0 b ω) ∂P ≠ ⊤) :
    ∫ ω, (((headCusumStoppingTime Z x b ω).untopA : ℕ) : ℝ) ∂P =
      (∫ ω, (((twoSidedExitTime Z x b ω).untopA : ℕ) : ℝ) ∂P) +
        P.real {ω | stoppedValue (partialSumProcess Z) (twoSidedExitTime Z x b) ω < b - x} *
          ∫ ω, (((headCusumStoppingTime Z 0 b ω).untopA : ℕ) : ℝ) ∂P := by
  have hZ_sm : ∀ k, StronglyMeasurable[prefixFiltration Z hZ (k + 1)] (Z k) :=
    fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable
  have hfinx : ∫⁻ ω, ENat.toENNReal (headCusumStoppingTime Z x b ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hfin0 (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (headCusumStoppingTime_antitone_headStart hx Z b ω))
  have hfinσ : ∫⁻ ω, ENat.toENNReal (twoSidedExitTime Z x b ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hfinx (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (twoSidedExitTime_le_headCusumStoppingTime Z x b ω))
  have hσ_st := isStoppingTime_twoSidedExitTime hZ_sm x b
  have hlint := lintegral_headCusumStoppingTime_eq_twoSidedExit hZ hindep hident hb
    (hσ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfinσ)
  rw [(integrable_and_integral_untopA_of_lintegral_ne_top
        (isStoppingTime_headCusumStoppingTime hZ_sm x b) hfinx).2,
    (integrable_and_integral_untopA_of_lintegral_ne_top hσ_st hfinσ).2,
    (integrable_and_integral_untopA_of_lintegral_ne_top
      (isStoppingTime_headCusumStoppingTime hZ_sm 0 b) hfin0).2,
    hlint, ENNReal.toReal_add hfinσ (ENNReal.mul_ne_top (measure_ne_top P _) hfin0),
    ENNReal.toReal_mul, ← measureReal_def]
end IID
end TwoSidedExitRenewal

/-! ### Pollak–Siegmund survival correlation inequality and Ville exponential tail bound -/

section PollakSiegmund
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}

/-- **Pollak–Siegmund (1986, Theorem 1) survival correlation inequality**: for mutually independent
increments `Z` and threshold `0 < b`, at every horizon `n : ℕ` and level `x : ℝ`,
`P(x ≤ W_n, n < τ_CUSUM(b)) ≤ P(x ≤ W_n) * P(n < τ_CUSUM(b))`. -/
theorem measureReal_cusumProcess_ge_inter_lt_cusumStoppingTime_le
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P) {b : ℝ} (hb : 0 < b)
    (n : ℕ) (x : ℝ) :
    P.real {ω | x ≤ cusumProcess Z n ω ∧ (n : WithTop ℕ) < cusumStoppingTime Z b ω} ≤
      P.real {ω | x ≤ cusumProcess Z n ω} *
        P.real {ω | (n : WithTop ℕ) < cusumStoppingTime Z b ω} := by
  let ℱ := prefixFiltration Z hZ
  have hZ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k) :=
    fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable
  have hW_adp := stronglyAdapted_cusumProcess hZ_sm
  have hτ_st := isStoppingTime_cusumStoppingTime hZ_sm b
  let A : ℕ → Set Ω := fun m ↦ {ω | (m : WithTop ℕ) < cusumStoppingTime Z b ω}
  have hA_fil : ∀ m, MeasurableSet[ℱ m] (A m) := fun m ↦ hτ_st.measurableSet_gt m
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ ℱ.le m _ (hA_fil m)
  have hA_iff : ∀ m ω, ω ∈ A m ↔ ∀ k ≤ m, cusumProcess Z k ω < b := by
    intro m ω; simp only [A, mem_ofPred_eq, ← not_le, cusumStoppingTime_le_iff]; push Not; rfl
  suffices hmain : ∀ m : ℕ, ∀ t : ℝ,
      P ({ω | t ≤ cusumProcess Z m ω} ∩ A m) ≤ P {ω | t ≤ cusumProcess Z m ω} * P (A m) by
    have hm := hmain n x
    change P.real ({ω | x ≤ cusumProcess Z n ω} ∩ A n) ≤ _
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) hm
  intro m; induction m with
  | zero =>
    intro t
    have hA0 : A 0 = Set.univ := by
      ext ω; simp only [hA_iff, mem_univ, iff_true]
      intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simpa using hb
    simp [hA0]
  | succ m ih =>
    have hstep1 : ∀ y : ℝ, P ({ω | y ≤ cusumProcess Z (m + 1) ω} ∩ A m) ≤
        P {ω | y ≤ cusumProcess Z (m + 1) ω} * P (A m) := by
      intro y
      let U : Ω → ℝ × ℝ := fun ω ↦ (cusumProcess Z m ω, (A m).indicator (1 : Ω → ℝ) ω)
      have hU_fil : Measurable[ℱ m] U :=
        (hW_adp m).measurable.prodMk (measurable_const.indicator (hA_fil m))
      have hU_meas : Measurable U := hU_fil.mono (ℱ.le m) le_rfl
      have hUV_indep : IndepFun U (Z m) P :=
        indep_of_indep_of_le_left (hindep.indep_prefixFiltration hZ m) hU_fil.comap_le
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
        (hZ m).aemeasurable).mp hUV_indep
      let S₁ : Set ((ℝ × ℝ) × ℝ) := {p | y ≤ max (p.1.1 + p.2) 0 ∧ p.1.2 = 1}
      let S₂ : Set ((ℝ × ℝ) × ℝ) := {p | y ≤ max (p.1.1 + p.2) 0}
      have hS₂_meas : MeasurableSet S₂ := measurableSet_le measurable_const
        (((measurable_fst.comp measurable_fst).add measurable_snd).max measurable_const)
      have hS₁_meas : MeasurableSet S₁ :=
        hS₂_meas.inter (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const)
      have hpre₁ : (fun ω ↦ (U ω, Z m ω)) ⁻¹' S₁ =
          {ω | y ≤ cusumProcess Z (m + 1) ω} ∩ A m := by
        ext ω; by_cases hω : ω ∈ A m <;> simp [S₁, U, hω, cusumProcess_succ]
      have hpre₂ : (fun ω ↦ (U ω, Z m ω)) ⁻¹' S₂ = {ω | y ≤ cusumProcess Z (m + 1) ω} := by
        ext ω; simp [S₂, U, cusumProcess_succ]
      have hmap₁ : P ({ω | y ≤ cusumProcess Z (m + 1) ω} ∩ A m) =
          ((P.map U).prod (P.map (Z m))) S₁ := by
        rw [← hprod, Measure.map_apply (hU_meas.prodMk (hZ m)) hS₁_meas, hpre₁]
      have hmap₂ : P {ω | y ≤ cusumProcess Z (m + 1) ω} =
          ((P.map U).prod (P.map (Z m))) S₂ := by
        rw [← hprod, Measure.map_apply (hU_meas.prodMk (hZ m)) hS₂_meas, hpre₂]
      rw [hmap₁, hmap₂, Measure.prod_apply_symm hS₁_meas, Measure.prod_apply_symm hS₂_meas,
        ← lintegral_mul_const _ (measurable_measure_prodMk_right (μ := P.map U) hS₂_meas)]
      refine lintegral_mono fun z ↦ ?_
      have hslice₁ : (P.map U) ((fun u ↦ (u, z)) ⁻¹' S₁) =
          P ({ω | y ≤ max (cusumProcess Z m ω + z) 0} ∩ A m) := by
        rw [Measure.map_apply hU_meas (measurable_prodMk_right hS₁_meas)]
        congr 1; ext ω; by_cases hω : ω ∈ A m <;> simp [S₁, U, hω]
      have hslice₂ : (P.map U) ((fun u ↦ (u, z)) ⁻¹' S₂) =
          P {ω | y ≤ max (cusumProcess Z m ω + z) 0} := by
        rw [Measure.map_apply hU_meas (measurable_prodMk_right hS₂_meas)]; rfl
      rw [hslice₁, hslice₂]
      rcases le_or_gt y 0 with hy0 | hy_pos
      · have huniv : {ω | y ≤ max (cusumProcess Z m ω + z) 0} = Set.univ := by
          ext ω; simp [le_trans hy0 (le_max_right _ 0)]
        rw [huniv]; simp
      · have hiff : {ω | y ≤ max (cusumProcess Z m ω + z) 0} =
            {ω | y - z ≤ cusumProcess Z m ω} := by
          ext ω; simp only [mem_ofPred_eq, le_max_iff]
          exact ⟨fun h ↦ by linarith [h.resolve_right hy_pos.not_ge], fun h ↦ Or.inl (by linarith)⟩
        rw [hiff]; exact ih (y - z)
    intro t
    have hA_succ : A (m + 1) = A m ∩ {ω | cusumProcess Z (m + 1) ω < b} := by
      ext ω; simp only [hA_iff, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun k hk ↦ h k (hk.trans (Nat.le_succ m)), h (m + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (h1 k) (fun hkm ↦ hkm ▸ h2)⟩
    let E₁ : Set Ω := {ω | t ≤ cusumProcess Z (m + 1) ω}
    let E₂ : Set Ω := {ω | cusumProcess Z (m + 1) ω < b}
    have hW_meas : Measurable (cusumProcess Z (m + 1)) :=
      ((hW_adp (m + 1)).mono (ℱ.le (m + 1))).measurable
    have hE₂_meas : MeasurableSet E₂ := hW_meas measurableSet_Iio
    rcases le_or_gt b t with hbt | htb
    · have hemp : E₁ ∩ A (m + 1) = ∅ := by
        rw [hA_succ]; ext ω
        simp only [E₁, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 _ h2; linarith
      change P (E₁ ∩ A (m + 1)) ≤ P E₁ * P (A (m + 1)); simp [hemp]
    · suffices hreal : P.real (E₁ ∩ A (m + 1)) ≤ P.real E₁ * P.real (A (m + 1)) by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (E₁ ∩ A (m + 1))),
          ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top P E₁)
            (measure_ne_top P (A (m + 1)))), ENNReal.toReal_mul]
        exact ENNReal.ofReal_le_ofReal hreal
      rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ P.real (A m)) with hAm0 | hAm_pos
      · have hle0 : P.real (E₁ ∩ A (m + 1)) ≤ 0 :=
          hAm0 ▸ measureReal_mono (hA_succ ▸ fun _ hω ↦ hω.2.1)
        exact (le_antisymm hle0 measureReal_nonneg).trans_le
          (mul_nonneg measureReal_nonneg measureReal_nonneg)
      · have hunion : (E₁ ∩ A m) ∪ (A m ∩ E₂) = A m := by
          ext ω; simp only [E₁, E₂, mem_union, mem_inter_iff, mem_ofPred_eq]
          refine ⟨fun h ↦ h.elim And.right And.left, fun h ↦ ?_⟩
          rcases le_or_gt t (cusumProcess Z (m + 1) ω) with hge | hlt
          · exact Or.inl ⟨hge, h⟩
          · exact Or.inr ⟨h, hlt.trans htb⟩
        have hinter : (E₁ ∩ A m) ∩ (A m ∩ E₂) = E₁ ∩ A (m + 1) := by
          rw [hA_succ]; ext ω; simp only [mem_inter_iff]; tauto
        have hinc := measureReal_union_add_inter (μ := P) (s := E₁ ∩ A m)
          ((hA_meas m).inter hE₂_meas) (measure_ne_top P _) (measure_ne_top P _)
        rw [hunion, hinter, ← hA_succ] at hinc
        have hu_le : P.real (E₁ ∩ A m) ≤ P.real (A m) := measureReal_mono Set.inter_subset_right
        have hv_le : P.real (A (m + 1)) ≤ P.real (A m) :=
          hA_succ ▸ measureReal_mono Set.inter_subset_left
        have hs1_real : P.real (E₁ ∩ A m) ≤ P.real E₁ * P.real (A m) := by
          have hs1 := hstep1 t
          rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono
            (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) hs1
        have hE₁_le1 : P.real E₁ ≤ 1 := by simp
        nlinarith

/-- Positive-time stopping-time specialization of Pollak–Siegmund's survival inequality. -/
theorem measureReal_cusumProcess_ge_inter_lt_headCusumStoppingTime_le
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P) {b : ℝ} (hb : 0 < b)
    (n : ℕ) (x : ℝ) :
    P.real {ω | x ≤ cusumProcess Z n ω ∧ (n : WithTop ℕ) < headCusumStoppingTime Z 0 b ω} ≤
      P.real {ω | x ≤ cusumProcess Z n ω} *
        P.real {ω | (n : WithTop ℕ) < headCusumStoppingTime Z 0 b ω} := by
  rw [headCusumStoppingTime_zero_headStart_eq_cusumStoppingTime hb]
  exact measureReal_cusumProcess_ge_inter_lt_cusumStoppingTime_le hZ hindep hb n x

/-- **Exponential tail bound for `cusumProcess` via time-reversed Ville's inequality**: if `Z` has
mutually independent increments with `E[exp(Z_k)] ≤ 1`, then `P(x ≤ W_n) ≤ exp(-x)` for all `n : ℕ`
and `x : ℝ`. -/
theorem measureReal_cusumProcess_ge_le_exp_neg (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hint : ∀ k, Integrable (fun ω ↦ Real.exp (Z k ω)) P)
    (hle : ∀ k, ∫ ω, Real.exp (Z k ω) ∂P ≤ 1) (n : ℕ) (x : ℝ) :
    P.real {ω | x ≤ cusumProcess Z n ω} ≤ Real.exp (-x) := by
  rcases le_or_gt x 0 with hx0 | hx_pos
  · have h1 : P.real {ω | x ≤ cusumProcess Z n ω} ≤ 1 := by
      have := measureReal_mono (μ := P) (Set.subset_univ {ω | x ≤ cusumProcess Z n ω})
      rwa [probReal_univ] at this
    exact h1.trans (Real.one_le_exp (neg_nonneg.mpr hx0))
  · let Y : ℕ → Ω → ℝ := fun r ω ↦ if r < n then Z (n - 1 - r) ω else 0
    have hY_meas : ∀ r, Measurable (Y r) := fun r ↦ by
      by_cases hr : r < n <;> simp [Y, hr, hZ, measurable_const]
    let 𝒢 := prefixFiltration Y hY_meas
    have hY_indep : ∀ r, Indep (𝒢 r) (MeasurableSpace.comap (Y r) inferInstance) P := by
      intro r; by_cases hr : r < n
      · have hYr : Y r = Z (n - 1 - r) := by ext ω; simp [Y, hr]
        rw [hYr]
        have hi := (iIndepFun_iff_iIndep _ Z P).mp hindep
        have hdisj : Disjoint {i : ℕ | n - 1 - r < i} ({n - 1 - r} : Set ℕ) :=
          Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl _ (Set.mem_ofPred.mp h)
        have hsup := indep_iSup_of_disjoint (fun i ↦ (hZ i).comap_le) hi hdisj
        refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hsup ?_) ?_
        · exact le_iSup₂_of_le (n - 1 - r) (Set.mem_singleton _) le_rfl
        · refine iSup₂_le fun j hj ↦ ?_
          have hYj : Y j = Z (n - 1 - j) := by ext ω; simp [Y, hj.trans hr]
          rw [hYj]; exact le_iSup₂_of_le (n - 1 - j) (Set.mem_ofPred.mpr (by omega)) le_rfl
      · have hYr : Y r = fun _ ↦ 0 := by ext ω; simp [Y, hr]
        rw [hYr, MeasurableSpace.comap_const]; exact indep_bot_right (𝒢 r)
    let M : ℕ → Ω → ℝ := fun m ω ↦ Real.exp (partialSumProcess Y m ω)
    have hY_sm : ∀ r, StronglyMeasurable[𝒢 (r + 1)] (Y r) :=
      fun r ↦ (measurable_prefixFiltration_succ Y hY_meas r).stronglyMeasurable
    have hM_adp : StronglyAdapted 𝒢 M := fun m ↦
      Real.continuous_exp.comp_stronglyMeasurable (stronglyAdapted_partialSumProcess hY_sm m)
    have hY_exp_int : ∀ r, Integrable (fun ω ↦ Real.exp (Y r ω)) P := fun r ↦ by
      by_cases hr : r < n
      · simpa [Y, hr] using hint (n - 1 - r)
      · simp [Y, hr]
    have hY_exp_le : ∀ r, ∫ ω, Real.exp (Y r ω) ∂P ≤ 1 := fun r ↦ by
      by_cases hr : r < n
      · simpa [Y, hr] using hle (n - 1 - r)
      · simp [Y, hr]
    have hM_int : ∀ m, Integrable (M m) P := by
      intro m; induction m with
      | zero => simp [M]
      | succ m ih =>
        have hmul : M (m + 1) = fun ω ↦ M m ω * Real.exp (Y m ω) := by
          ext ω; simp [M, partialSumProcess_succ, Real.exp_add]
        rw [hmul]
        have hind_m : IndepFun (M m) (fun ω ↦ Real.exp (Y m ω)) P := by
          refine indep_of_indep_of_le_left
            (indep_of_indep_of_le_right (hY_indep m) ?_) (hM_adp m).measurable.comap_le
          change MeasurableSpace.comap (Real.exp ∘ Y m) inferInstance ≤ _
          rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono Real.measurable_exp.comap_le
        exact hind_m.integrable_mul ih (hY_exp_int m)
    have hM_super : Supermartingale M 𝒢 P := by
      refine supermartingale_of_condExp_sub_nonneg_nat hM_adp hM_int fun m ↦ ?_
      have hmul : M (m + 1) = M m * fun ω ↦ Real.exp (Y m ω) := by
        ext ω; simp [M, partialSumProcess_succ, Real.exp_add]
      have hce_mul := condExp_mul_of_stronglyMeasurable_left (hM_adp m)
        (hmul ▸ hM_int (m + 1)) (hY_exp_int m)
      have hce_Y := condExp_comp_of_indep hY_sm hY_indep Real.exp Real.measurable_exp m
      have hce_sub := condExp_sub (hM_int m) (hM_int (m + 1)) (𝒢 m)
      have hce_self := condExp_of_stronglyMeasurable (𝒢.le m) (hM_adp m) (hM_int m)
      filter_upwards [hce_sub, hmul ▸ hce_mul, hce_Y] with ω h1 h3 h4
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.mul_apply] at h1 h3 h4 ⊢
      rw [h1, hce_self, h3, h4]
      nlinarith [(Real.exp_pos (partialSumProcess Y m ω)).le, hY_exp_le m]
    have hsub_ev : {ω | x ≤ cusumProcess Z n ω} ⊆ {ω | ∃ m : ℕ, Real.exp x ≤ M m ω} := by
      intro ω (hxW : x ≤ cusumProcess Z n ω)
      rw [cusumProcess_eq_sup'_sum_Ico] at hxW
      obtain ⟨k, hk_mem, hsum_k⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1))
        Finset.nonempty_range_add_one (fun k ↦ ∑ j ∈ Finset.Ico k n, Z j ω)
      rw [hsum_k] at hxW
      refine ⟨n - k, ?_⟩
      have hsum_eq : ∑ j ∈ Finset.Ico k n, Z j ω = partialSumProcess Y (n - k) ω := by
        rw [partialSumProcess_def]
        refine Finset.sum_nbij' (fun j ↦ n - 1 - j) (fun r ↦ n - 1 - r)
          (fun j hj ↦ ?_) (fun r hr ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hj; omega
        · have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          rw [Finset.mem_range] at hr; omega
        · rw [Finset.mem_Ico] at hj
          have hr : n - 1 - j < n := by omega
          have heq : n - 1 - (n - 1 - j) = j := by omega
          simp [Y, hr, heq]
      dsimp only [M]; rw [← hsum_eq]; exact Real.exp_le_exp.mpr hxW
    have hville := hM_super.measureReal_exists_ge_le_div
      (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos x)
    have hM0 : ∫ ω, M 0 ω ∂P = 1 := by simp [M]
    rw [hM0, one_div, ← Real.exp_neg] at hville
    exact (measureReal_mono hsub_ev).trans hville

/-- **Survival-factored exponential tail bound for `cusumProcess`**: combining Pollak–Siegmund's
correlation inequality with time-reversed Ville's inequality yields
`P(x ≤ W_n, n < τ_CUSUM(b)) ≤ exp(-x) * P(n < τ_CUSUM(b))` for `0 < b`. -/
theorem measureReal_cusumProcess_ge_inter_lt_le_exp_neg_mul
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hint : ∀ k, Integrable (fun ω ↦ Real.exp (Z k ω)) P)
    (hle : ∀ k, ∫ ω, Real.exp (Z k ω) ∂P ≤ 1) {b : ℝ} (hb : 0 < b) (n : ℕ) (x : ℝ) :
    P.real {ω | x ≤ cusumProcess Z n ω ∧ (n : WithTop ℕ) < cusumStoppingTime Z b ω} ≤
      Real.exp (-x) * P.real {ω | (n : WithTop ℕ) < cusumStoppingTime Z b ω} :=
  (measureReal_cusumProcess_ge_inter_lt_cusumStoppingTime_le hZ hindep hb n x).trans
    (mul_le_mul_of_nonneg_right
      (measureReal_cusumProcess_ge_le_exp_neg hZ hindep hint hle n x) measureReal_nonneg)
end PollakSiegmund

/-! ### Joint non-vacuity witness on `ℕ → Bool` -/

section Witness
private noncomputable def bernoulliQuarter : Measure Bool :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliQuarter : IsProbabilityMeasure bernoulliQuarter := by
  refine ⟨?_⟩
  have h1 : ((1 / 4 : ℝ≥0) : ℝ≥0∞) + ((3 / 4 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) + 3 / 4 = 1)
  simpa [bernoulliQuarter] using h1

private lemma integral_bernoulliQuarter (g : Bool → ℝ) :
    ∫ b, g b ∂bernoulliQuarter = (1 / 4 : ℝ) * g true + (3 / 4 : ℝ) * g false := by
  rw [bernoulliQuarter,
    integral_add_measure (Integrable.of_finite.smul_measure ENNReal.coe_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]
  norm_num

/-- **Nontrivial joint witness on `ℕ → Bool`**: under the infinite product of `Bernoulli(1/4)` laws
with log-likelihood increments `Z_n(ω) = ± Real.log 3`, the increments are i.i.d. with
`0 < P {0 < Z 0}`, `∫ Z 0 ∂P < 0`, and `∫ exp(Z_k) ∂P = 1`, simultaneously satisfying all
hypotheses of the two-sided exit renewal identity and the Pollak–Siegmund survival tail bound. -/
theorem exists_nontrivial_headCusum_renewal_and_survival :
    Nontrivial (ℕ → Bool) ∧ ∃ (P : Measure (ℕ → Bool)) (Z : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, Measurable (Z k)) ∧ iIndepFun Z P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ 0 < P {ω | 0 < Z 0 ω} ∧
      Integrable (Z 0) P ∧ ∫ ω, Z 0 ω ∂P < 0 ∧
      (∀ k, Integrable (fun ω ↦ Real.exp (Z k ω)) P) ∧
      (∀ k, ∫ ω, Real.exp (Z k ω) ∂P ≤ 1) ∧
      ∫ ω, (((headCusumStoppingTime Z (Real.log 3 / 2) (Real.log 3) ω).untopA : ℕ) : ℝ) ∂P =
        (∫ ω, (((twoSidedExitTime Z (Real.log 3 / 2) (Real.log 3) ω).untopA : ℕ) : ℝ) ∂P) +
          P.real {ω | stoppedValue (partialSumProcess Z)
              (twoSidedExitTime Z (Real.log 3 / 2) (Real.log 3)) ω < Real.log 3 / 2} *
            ∫ ω, (((headCusumStoppingTime Z 0 (Real.log 3) ω).untopA : ℕ) : ℝ) ∂P ∧
      P.real {ω | Real.log 2 ≤ cusumProcess Z 2 ω ∧
          (2 : WithTop ℕ) < cusumStoppingTime Z (Real.log 3) ω} ≤
        (1 / 2 : ℝ) * P.real {ω | (2 : WithTop ℕ) < cusumStoppingTime Z (Real.log 3) ω} := by
  let _ := isProbabilityMeasure_bernoulliQuarter
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliQuarter)
  let gZ : Bool → ℝ := fun b ↦ if b then Real.log 3 else -Real.log 3
  let Z : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ gZ (ω k)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hgZ_meas : Measurable gZ := measurable_of_countable gZ
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ hgZ_meas.comp (measurable_pi_apply k)
  have coord_indep : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]
    have hid : (fun ω : ℕ → Bool ↦ fun i ↦ ω i) = id := rfl
    rw [hid, Measure.map_id]
    exact congrArg Measure.infinitePi (funext fun k ↦
      (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bernoulliQuarter) k).symm)
  have hindep : iIndepFun Z P := coord_indep.comp (fun _ ↦ gZ) (fun _ ↦ hgZ_meas)
  have hmap_k : ∀ k, P.map (Z k) = bernoulliQuarter.map gZ := fun k ↦ by
    change (P.map (gZ ∘ fun ω : ℕ → Bool ↦ ω k)) = _
    rw [← Measure.map_map hgZ_meas (measurable_pi_apply k),
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bernoulliQuarter) k]
  have hident : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k ↦
    { aemeasurable_fst := (hZ_meas k).aemeasurable
      aemeasurable_snd := (hZ_meas 0).aemeasurable
      map_eq := (hmap_k k).trans (hmap_k 0).symm }
  have hpos : 0 < P {ω | 0 < Z 0 ω} := by
    have hpre : {ω : ℕ → Bool | 0 < Z 0 ω} = (Z 0) ⁻¹' Set.Ioi 0 := rfl
    rw [hpre, ← Measure.map_apply (hZ_meas 0) measurableSet_Ioi, hmap_k 0,
      Measure.map_apply hgZ_meas measurableSet_Ioi]
    have htrue : gZ ⁻¹' Set.Ioi 0 = {true} := by ext b; cases b <;> simp [gZ, hlog3, hlog3.le]
    rw [htrue, bernoulliQuarter]; simp
  have hbdd : ∀ f : Bool → ℝ, ∀ k, Integrable (fun ω : ℕ → Bool ↦ f (ω k)) P := fun f k ↦
    Integrable.of_bound
      (((measurable_of_countable f).comp (measurable_pi_apply k)).aestronglyMeasurable)
      (max ‖f true‖ ‖f false‖) (Eventually.of_forall fun ω ↦ by cases ω k <;> simp)
  have hZ0_int : Integrable (Z 0) P := hbdd gZ 0
  have hZ0_neg : ∫ ω, Z 0 ω ∂P < 0 := by
    have heq : ∫ ω, Z 0 ω ∂P = ∫ b, gZ b ∂bernoulliQuarter := by
      have hm := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bernoulliQuarter) 0
      rw [← hm, integral_map (measurable_pi_apply 0).aemeasurable hgZ_meas.aestronglyMeasurable]
    rw [heq, integral_bernoulliQuarter]
    simp only [gZ, ↓reduceIte, Bool.false_eq_true]; linarith
  have hexp_int : ∀ k, Integrable (fun ω ↦ Real.exp (Z k ω)) P :=
    fun k ↦ hbdd (fun b ↦ Real.exp (gZ b)) k
  have hexp_le : ∀ k, ∫ ω, Real.exp (Z k ω) ∂P ≤ 1 := fun k ↦ by
    have heq : ∫ ω, Real.exp (Z k ω) ∂P = ∫ b, Real.exp (gZ b) ∂bernoulliQuarter := by
      have hm := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bernoulliQuarter) k
      rw [← hm, integral_map (measurable_pi_apply k).aemeasurable
        (Real.continuous_exp.measurable.comp hgZ_meas).aestronglyMeasurable]
    rw [heq, integral_bernoulliQuarter]
    simp only [gZ, ↓reduceIte, Bool.false_eq_true, Real.exp_neg,
      Real.exp_log (by positivity : (0 : ℝ) < 3)]
    norm_num
  have hren := integral_headCusumStoppingTime_eq_twoSidedExit hZ_meas hindep hident
    (x := Real.log 3 / 2) (b := Real.log 3) (by positivity) hlog3
    (lintegral_headCusumStoppingTime_ne_top hZ_meas hindep hident hpos 0 (Real.log 3))
  rw [(by ring : Real.log 3 - Real.log 3 / 2 = Real.log 3 / 2)] at hren
  have hsurv := measureReal_cusumProcess_ge_inter_lt_le_exp_neg_mul hZ_meas hindep hexp_int
    hexp_le hlog3 2 (Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2), ← one_div] at hsurv
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P, Z, inferInstance, hZ_meas, hindep, hident, hpos, hZ0_int, hZ0_neg, hexp_int, hexp_le,
    hren, hsurv⟩
end Witness

end ProbabilityTheory
