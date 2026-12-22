module

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Kruzhkov Transform and Undiscounted Shortest-Path Dynamic Programming

Kruzhkov exponential rescaling between `[0, ∞]` (`ℝ≥0∞`) and `[0, 1]` (`ℝ`), time-dependent
discrete reach-avoid shortest-path value functions over arbitrary state and action types `S, U`,
the clamped Kruzhkov dynamic programming contraction operator on `lp (fun _ : ℕ × S ↦ ℝ) ⊤`,
monotone convergence from target indicator `χ_{ΩT}` to the exact Kruzhkov-transformed reach cost,
exact finite-dimensional periodic and static-tail reductions, and non-vacuity and sharpness
witnesses:

1. **Kruzhkov transform bijection (`Dynamics.kruzhkovTransform`, `Dynamics.invKruzhkov`)**:
   antitone inverse pair between `ℝ≥0∞` and `[0, 1] ⊆ ℝ` mapping `⊤ ↦ 0`, `0 ↦ 1`, addition of
   `ENNReal.ofReal r` to multiplication by `Real.exp (-r)`, and `iInf` to `sSup`.
2. **Time-dependent reach-avoid shortest path (`Dynamics.IsReachInSteps`, `Dynamics.reachCost`)**:
   minimum-step arrival time `m * ENNReal.ofReal h` along `PaperLib.Dynamics.stateRollout`
   remaining in `ΩS (k₀ + j)` for `j < m` and hitting `ΩT` at step `m`, plus the `ℝ≥0∞` Bellman
   equation.
3. **Clamped Kruzhkov DP contraction (`Dynamics.kruzhkovIndexedStep`, `Dynamics.kruzhkovStepFun`,
   `Dynamics.kruzhkovOp`)**: target clamping to `1` on `ΩT`, exterior clamping to `0` off
   `ΩT ∪ ΩS k`, `Real.exp (-h)`-contraction on `lp (fun _ : ℕ × S ↦ ℝ) ⊤` for `0 < h`, monotone
   iteration from `kruzhkovInit`, and uniform geometric error bound `(Real.exp (-h)) ^ m`.
4. **Exact reach-cost equivalence (`Dynamics.kruzhkovIter_eq_kruzhkovTransform_bounded`,
   `Dynamics.kruzhkovVal_eq_kruzhkovTransform_reachCost`)**: finite-horizon correspondence via
   `boundedReachCost` and identification of `kruzhkovVal` with `kruzhkovTransform ∘ reachCost`.
5. **Periodic and static-tail reductions (`Dynamics.kruzhkovPeriodicStepOp`,
   `Dynamics.kruzhkovStaticStepOp`)**: exact `Fin K × S` and `Fin (K + 1) × S` contractions
   recovering `kruzhkovVal` when `ΩS` is `K`-periodic or constant from `K` onward.
6. **Witnesses (`Dynamics.reachAvoid1D_kruzhkov_witness`,
   `Dynamics.periodic_and_static_kruzhkov_witness`)**: concrete 1D reach-avoid shortest-path
   witness on `ℝ` and periodic/static-tail finite-reduction witness on `ℤ`.

## Main declarations

- `Dynamics.kruzhkovTransform`, `Dynamics.kruzhkovTransform_def`,
  `Dynamics.kruzhkovTransform_top`, `Dynamics.kruzhkovTransform_zero`,
  `Dynamics.kruzhkovTransform_of_ne_top`, `Dynamics.kruzhkovTransform_ofReal`,
  `Dynamics.kruzhkovTransform_nonneg`, `Dynamics.kruzhkovTransform_le_one`,
  `Dynamics.kruzhkovTransform_mem_Icc`, `Dynamics.kruzhkovTransform_eq_zero_iff`,
  `Dynamics.kruzhkovTransform_antitone`, `Dynamics.kruzhkovTransform_add_ofReal`,
  `Dynamics.kruzhkovTransform_iInf`.
- `Dynamics.invKruzhkov`, `Dynamics.invKruzhkov_def`, `Dynamics.invKruzhkov_nonpos`,
  `Dynamics.invKruzhkov_one`, `Dynamics.invKruzhkov_of_pos`, `Dynamics.invKruzhkov_antitone`,
  `Dynamics.invKruzhkov_kruzhkovTransform`, `Dynamics.kruzhkovTransform_invKruzhkov`,
  `Dynamics.invKruzhkov_sSup`.
- `Dynamics.IsReachInSteps`, `Dynamics.isReachInSteps_iff`, `Dynamics.isReachInSteps_zero_iff`,
  `Dynamics.isReachInSteps_succ_iff`, `Dynamics.reachCost`, `Dynamics.reachCost_def`,
  `Dynamics.reachCost_le`, `Dynamics.reachCost_of_mem_target`, `Dynamics.reachCost_of_notMem`,
  `Dynamics.reachCost_of_notMem_target_of_mem_domain`, `Dynamics.reachCost_eq_bellman`.
- `Dynamics.kruzhkovIndexedStep`, `Dynamics.kruzhkovIndexedStep_def`,
  `Dynamics.memℓp_kruzhkovIndexedStep`, `Dynamics.kruzhkovIndexedOp`,
  `Dynamics.kruzhkovIndexedOp_apply`, `Dynamics.dist_kruzhkovIndexedOp_le`,
  `Dynamics.contractingWith_kruzhkovIndexedOp`, `Dynamics.kruzhkovIndexedVal_eq_kruzhkovVal`.
- `Dynamics.kruzhkovStepFun`, `Dynamics.kruzhkovStepFun_def`,
  `Dynamics.kruzhkovStepFun_of_mem_target`, `Dynamics.kruzhkovStepFun_of_mem_domain`,
  `Dynamics.kruzhkovStepFun_of_notMem`, `Dynamics.kruzhkovStepFun_mem_Icc`,
  `Dynamics.kruzhkovStepFun_mono`, `Dynamics.kruzhkovInit`, `Dynamics.kruzhkovInit_def`,
  `Dynamics.kruzhkovInit_of_mem`, `Dynamics.kruzhkovInit_of_notMem`,
  `Dynamics.kruzhkovInit_mem_Icc`, `Dynamics.kruzhkovOp`, `Dynamics.kruzhkovOp_def`,
  `Dynamics.kruzhkovOp_apply`, `Dynamics.dist_kruzhkovOp_le`,
  `Dynamics.contractingWith_kruzhkovOp`, `Dynamics.kruzhkovVal`, `Dynamics.kruzhkovVal_isFixedPt`,
  `Dynamics.kruzhkovVal_eq_of_isFixedPt`, `Dynamics.kruzhkovIter`, `Dynamics.kruzhkovIter_def`,
  `Dynamics.kruzhkovIter_zero`, `Dynamics.kruzhkovIter_succ`, `Dynamics.kruzhkovIter_mem_Icc`,
  `Dynamics.kruzhkovIter_mono`, `Dynamics.kruzhkovIterLp`, `Dynamics.kruzhkovIterLp_apply`,
  `Dynamics.kruzhkovVal_mem_Icc`, `Dynamics.dist_kruzhkovIterLp_kruzhkovVal_le`,
  `Dynamics.kruzhkovIter_le_kruzhkovVal`.
- `Dynamics.boundedReachCost`, `Dynamics.boundedReachCost_def`, `Dynamics.boundedReachCost_le`,
  `Dynamics.kruzhkovIter_eq_kruzhkovTransform_bounded`,
  `Dynamics.kruzhkovVal_eq_kruzhkovTransform_reachCost`,
  `Dynamics.invKruzhkov_kruzhkovVal_eq_reachCost`.
- `Dynamics.kruzhkovPeriodicStepOp`, `Dynamics.kruzhkovPeriodicStepOp_apply`,
  `Dynamics.contractingWith_kruzhkovPeriodicStepOp`, `Dynamics.kruzhkovPeriodicVal`,
  `Dynamics.kruzhkovPeriodicVal_isFixedPt`, `Dynamics.kruzhkovPeriodicVal_eq_kruzhkovVal`,
  `Dynamics.kruzhkovStaticStepOp`, `Dynamics.kruzhkovStaticStepOp_apply`,
  `Dynamics.contractingWith_kruzhkovStaticStepOp`, `Dynamics.kruzhkovStaticVal`,
  `Dynamics.kruzhkovStaticVal_isFixedPt`, `Dynamics.kruzhkovStaticVal_eq_kruzhkovVal`.
- `Dynamics.reachAvoid1D_kruzhkov_witness`, `Dynamics.periodic_and_static_kruzhkov_witness`.

## References

* Viktoriya Nikitina, Sergejs Rogovs, Matthias Gerdts, *Piecewise linear value function
  approximations in nonlinear dynamic scheduling problems with VTOLs*, arXiv:2303.03351 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Topology
open scoped NNReal ENNReal
open PaperLib.Dynamics (stateRollout stateRollout_add stateRollout_succ stateRollout_zero)

/-! ### Kruzhkov transform bijection between `[0, ∞]` and `[0, 1]` -/

section KruzhkovBijection

/-- Forward Kruzhkov transform `V ↦ exp (-V)` from `[0, ∞]` (`ℝ≥0∞`) to `[0, 1]`, sending `⊤` to
`0` and finite `V` to `Real.exp (-V.toReal)`. -/
noncomputable def kruzhkovTransform (V : ℝ≥0∞) : ℝ :=
  if V = ⊤ then 0 else Real.exp (-V.toReal)

/-- Definitional identity for `Dynamics.kruzhkovTransform`. -/
theorem kruzhkovTransform_def :
    kruzhkovTransform = fun V : ℝ≥0∞ ↦ if V = ⊤ then 0 else Real.exp (-V.toReal) := rfl

/-- Evaluation of `Dynamics.kruzhkovTransform` at `⊤`. -/
@[simp, grind =]
lemma kruzhkovTransform_top : kruzhkovTransform ⊤ = 0 := by simp [kruzhkovTransform]

/-- Evaluation of `Dynamics.kruzhkovTransform` at `0`. -/
@[simp, grind =]
lemma kruzhkovTransform_zero : kruzhkovTransform 0 = 1 := by simp [kruzhkovTransform]

/-- Formula for `Dynamics.kruzhkovTransform V` at finite `V ≠ ⊤`. -/
lemma kruzhkovTransform_of_ne_top {V : ℝ≥0∞} (hV : V ≠ ⊤) :
    kruzhkovTransform V = Real.exp (-V.toReal) := ite_eq_right hV

/-- Evaluation of `Dynamics.kruzhkovTransform` on `ENNReal.ofReal r` for `0 ≤ r`. -/
@[simp, grind =]
lemma kruzhkovTransform_ofReal {r : ℝ} (hr : 0 ≤ r) :
    kruzhkovTransform (ENNReal.ofReal r) = Real.exp (-r) := by
  rw [kruzhkovTransform_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- Nonnegativity of `Dynamics.kruzhkovTransform`. -/
lemma kruzhkovTransform_nonneg (V : ℝ≥0∞) : 0 ≤ kruzhkovTransform V := by
  by_cases hV : V = ⊤ <;> [simp [hV]; exact (kruzhkovTransform_of_ne_top hV) ▸ (Real.exp_pos _).le]

/-- Unit upper bound `kruzhkovTransform V ≤ 1`. -/
lemma kruzhkovTransform_le_one (V : ℝ≥0∞) : kruzhkovTransform V ≤ 1 := by
  by_cases hV : V = ⊤
  · simp [hV]
  · rw [kruzhkovTransform_of_ne_top hV, Real.exp_le_one_iff]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

/-- Range inclusion `kruzhkovTransform V ∈ [0, 1]`. -/
lemma kruzhkovTransform_mem_Icc (V : ℝ≥0∞) : kruzhkovTransform V ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨kruzhkovTransform_nonneg V, kruzhkovTransform_le_one V⟩

/-- Zero-characterization `kruzhkovTransform V = 0 ↔ V = ⊤`. -/
@[simp, grind =]
lemma kruzhkovTransform_eq_zero_iff {V : ℝ≥0∞} : kruzhkovTransform V = 0 ↔ V = ⊤ := by
  by_cases hV : V = ⊤
  · simp [hV]
  · rw [kruzhkovTransform_of_ne_top hV]
    exact ⟨fun h ↦ absurd h (Real.exp_pos _).ne', fun h ↦ absurd h hV⟩

/-- Order-reversing monotonicity (`Antitone`) of `Dynamics.kruzhkovTransform`. -/
theorem kruzhkovTransform_antitone : Antitone kruzhkovTransform := by
  intro V₁ V₂ hle
  by_cases h₂ : V₂ = ⊤
  · rw [h₂, kruzhkovTransform_top]; exact kruzhkovTransform_nonneg V₁
  · have h₁ : V₁ ≠ ⊤ := ne_top_of_le_ne_top h₂ hle
    rw [kruzhkovTransform_of_ne_top h₁, kruzhkovTransform_of_ne_top h₂, Real.exp_le_exp]
    exact neg_le_neg (ENNReal.toReal_mono h₂ hle)

/-- Multiplicative translation law `kruzhkovTransform (ENNReal.ofReal r + V) =
Real.exp (-r) * kruzhkovTransform V` for `0 ≤ r`. -/
theorem kruzhkovTransform_add_ofReal {r : ℝ} (hr : 0 ≤ r) (V : ℝ≥0∞) :
    kruzhkovTransform (ENNReal.ofReal r + V) = Real.exp (-r) * kruzhkovTransform V := by
  by_cases hV : V = ⊤
  · simp [hV]
  · have hsum : ENNReal.ofReal r + V ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hV⟩
    rw [kruzhkovTransform_of_ne_top hsum, kruzhkovTransform_of_ne_top hV,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hV, ENNReal.toReal_ofReal hr, neg_add, Real.exp_add]

/-- Inverse Kruzhkov transform `v ↦ -log v` from `[0, 1]` to `[0, ∞]`, sending `v ≤ 0` to `⊤`
and `v > 0` to `ENNReal.ofReal (-Real.log v)`. -/
noncomputable def invKruzhkov (v : ℝ) : ℝ≥0∞ :=
  if v ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log v)

/-- Definitional identity for `Dynamics.invKruzhkov`. -/
theorem invKruzhkov_def :
    invKruzhkov = fun v : ℝ ↦ if v ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log v) := rfl

/-- On nonpositive reals `v ≤ 0`, `Dynamics.invKruzhkov` evaluates to `⊤`. -/
@[simp, grind =]
lemma invKruzhkov_nonpos {v : ℝ} (hv : v ≤ 0) : invKruzhkov v = ⊤ := ite_eq_left hv

/-- At `v = 1`, `Dynamics.invKruzhkov 1 = 0`. -/
@[simp, grind =]
lemma invKruzhkov_one : invKruzhkov 1 = 0 := by simp [invKruzhkov]

/-- For `0 < v`, `invKruzhkov v = ENNReal.ofReal (-Real.log v)`. -/
lemma invKruzhkov_of_pos {v : ℝ} (hv : 0 < v) : invKruzhkov v = ENNReal.ofReal (-Real.log v) :=
  ite_eq_right hv.not_ge

/-- Order-reversing monotonicity (`Antitone`) of `Dynamics.invKruzhkov` on `ℝ`. -/
theorem invKruzhkov_antitone : Antitone invKruzhkov := by
  intro v₁ v₂ hle
  by_cases h₁ : v₁ ≤ 0
  · rw [invKruzhkov_nonpos h₁]; exact le_top
  · have hv₁ : 0 < v₁ := lt_of_not_ge h₁
    rw [invKruzhkov_of_pos hv₁, invKruzhkov_of_pos (hv₁.trans_le hle)]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hv₁ hle))

/-- Left inverse identity `invKruzhkov (kruzhkovTransform V) = V` for all `V : ℝ≥0∞`. -/
@[simp, grind =]
theorem invKruzhkov_kruzhkovTransform (V : ℝ≥0∞) : invKruzhkov (kruzhkovTransform V) = V := by
  by_cases hV : V = ⊤
  · simp [hV]
  · rw [kruzhkovTransform_of_ne_top hV, invKruzhkov_of_pos (Real.exp_pos _), Real.log_exp,
      neg_neg, ENNReal.ofReal_toReal hV]

/-- Right inverse identity `kruzhkovTransform (invKruzhkov v) = v` for `0 ≤ v ≤ 1`. -/
theorem kruzhkovTransform_invKruzhkov {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    kruzhkovTransform (invKruzhkov v) = v := by
  rcases hv0.eq_or_lt with rfl | hvpos
  · simp
  · have hlog : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos hvpos.le hv1)
    rw [invKruzhkov_of_pos hvpos, kruzhkovTransform_ofReal hlog, neg_neg, Real.exp_log hvpos]

/-- Infimum-to-supremum bridge `kruzhkovTransform (⨅ i, g i) =
sSup (Set.range fun i ↦ kruzhkovTransform (g i))` for any index sort `ι`. -/
theorem kruzhkovTransform_iInf {ι : Sort*} (g : ι → ℝ≥0∞) :
    kruzhkovTransform (⨅ i, g i) = sSup (Set.range fun i ↦ kruzhkovTransform (g i)) := by
  rcases isEmpty_or_nonempty ι with hE | _
  · have htop : (⨅ i, g i) = ⊤ := iInf_eq_top.mpr fun i ↦ False.elim (hE.false i)
    rw [htop, kruzhkovTransform_top, Set.range_eq_empty, Real.sSup_empty]
  · have hbdd : BddAbove (Set.range fun i ↦ kruzhkovTransform (g i)) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact kruzhkovTransform_le_one _⟩
    let L : ℝ := sSup (Set.range fun i ↦ kruzhkovTransform (g i))
    have hL0 : 0 ≤ L := le_csSup_of_le hbdd ⟨Classical.arbitrary ι, rfl⟩
      (kruzhkovTransform_nonneg _)
    have hL1 : L ≤ 1 := csSup_le (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦
      hi ▸ kruzhkovTransform_le_one _
    refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦
      hi ▸ kruzhkovTransform_antitone (iInf_le g i))
    have hle : invKruzhkov L ≤ ⨅ i, g i := le_iInf fun i ↦
      (invKruzhkov_antitone (le_csSup hbdd ⟨i, rfl⟩)).trans_eq (invKruzhkov_kruzhkovTransform _)
    exact (kruzhkovTransform_antitone hle).trans_eq (kruzhkovTransform_invKruzhkov hL0 hL1)

/-- Dual supremum-to-infimum bridge `invKruzhkov (sSup (Set.range g)) = ⨅ i, invKruzhkov (g i)`
whenever `g i ∈ [0, 1]` for all `i`. -/
theorem invKruzhkov_sSup {ι : Sort*} {g : ι → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    invKruzhkov (sSup (Set.range g)) = ⨅ i, invKruzhkov (g i) := by
  have heq : sSup (Set.range g) = kruzhkovTransform (⨅ i, invKruzhkov (g i)) := by
    rw [kruzhkovTransform_iInf]
    congr 1; ext r; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [kruzhkovTransform_invKruzhkov (hg i).1 (hg i).2, hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, kruzhkovTransform_invKruzhkov (hg i).1 (hg i).2]⟩⟩
  rw [heq, invKruzhkov_kruzhkovTransform]

end KruzhkovBijection

/-! ### Time-dependent discrete reach-avoid shortest-path problem -/

section ReachAvoid

variable {S U : Type*}

/-- Predicate stating that starting from `(k₀, x₀)` under control `u : ℕ → U`, the rollout
`PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ u` stays inside `ΩS (k₀ + j)` for every `j < m`
and lies in target `ΩT` at step `m`. -/
def IsReachInSteps (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (k₀ : ℕ) (x₀ : S)
    (u : ℕ → U) (m : ℕ) : Prop :=
  (∀ j < m, stateRollout (fun _ ↦ f) x₀ u j ∈ ΩS (k₀ + j)) ∧
    stateRollout (fun _ ↦ f) x₀ u m ∈ ΩT

/-- Equivalence unfolding `Dynamics.IsReachInSteps`. -/
@[simp, grind =]
lemma isReachInSteps_iff (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (k₀ : ℕ) (x₀ : S)
    (u : ℕ → U) (m : ℕ) :
    IsReachInSteps f ΩT ΩS k₀ x₀ u m ↔
      (∀ j < m, stateRollout (fun _ ↦ f) x₀ u j ∈ ΩS (k₀ + j)) ∧
        stateRollout (fun _ ↦ f) x₀ u m ∈ ΩT := Iff.rfl

/-- Zero-step reach characterization `IsReachInSteps f ΩT ΩS k₀ x₀ u 0 ↔ x₀ ∈ ΩT`. -/
@[grind =]
lemma isReachInSteps_zero_iff (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (k₀ : ℕ) (x₀ : S)
    (u : ℕ → U) :
    IsReachInSteps f ΩT ΩS k₀ x₀ u 0 ↔ x₀ ∈ ΩT := by
  simp [isReachInSteps_iff, stateRollout_zero]

/-- One-step Markov shift characterization of `Dynamics.IsReachInSteps` at `m + 1`. -/
theorem isReachInSteps_succ_iff (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (k₀ : ℕ)
    (x₀ : S) (u : ℕ → U) (m : ℕ) :
    IsReachInSteps f ΩT ΩS k₀ x₀ u (m + 1) ↔
      x₀ ∈ ΩS k₀ ∧ IsReachInSteps f ΩT ΩS (k₀ + 1) (f x₀ (u 0)) (fun n ↦ u (n + 1)) m := by
  have h1 : stateRollout (fun _ ↦ f) x₀ u 1 = f x₀ (u 0) := by
    simp only [stateRollout_succ, stateRollout_zero]
  have hshift : ∀ n, stateRollout (fun _ ↦ f) x₀ u (n + 1) =
      stateRollout (fun _ ↦ f) (f x₀ (u 0)) (fun j ↦ u (j + 1)) n := fun n ↦ by
    have hs := stateRollout_add (fun _ ↦ f) x₀ u 1 n
    simp only [Nat.add_comm 1, h1] at hs; exact hs
  rw [isReachInSteps_iff, isReachInSteps_iff]
  refine ⟨fun ⟨hdom, htar⟩ ↦ ⟨?_, fun j hj ↦ ?_, ?_⟩, fun ⟨hx₀, hdom, htar⟩ ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
  · simpa [stateRollout_zero] using hdom 0 (Nat.zero_lt_succ m)
  · rw [← hshift j, Nat.add_assoc, Nat.add_comm 1 j]; exact hdom (j + 1) (Nat.succ_lt_succ hj)
  · rw [← hshift m]; exact htar
  · cases j with
    | zero => simpa [stateRollout_zero] using hx₀
    | succ j' =>
      simpa only [hshift j', Nat.add_assoc, Nat.add_comm 1 j'] using
        hdom j' (Nat.lt_of_succ_lt_succ hj)
  · rw [hshift m]; exact htar

/-- Minimum-time reach-avoid shortest-path cost in `ℝ≥0∞` starting from `(k₀, x₀)` with step
size `h`: infimum of `m * ENNReal.ofReal h` over all admissible reaching pairs `(u, m)`. -/
noncomputable def reachCost (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) (k₀ : ℕ)
    (x₀ : S) : ℝ≥0∞ :=
  ⨅ (u : ℕ → U) (m : ℕ) (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u m),
    (m : ℝ≥0∞) * ENNReal.ofReal h

/-- Definitional identity for `Dynamics.reachCost`. -/
theorem reachCost_def (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) (k₀ : ℕ)
    (x₀ : S) :
    reachCost f ΩT ΩS h k₀ x₀ =
      ⨅ (u : ℕ → U) (m : ℕ) (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u m),
        (m : ℝ≥0∞) * ENNReal.ofReal h := rfl

/-- Upper bound `reachCost f ΩT ΩS h k₀ x₀ ≤ m * ENNReal.ofReal h` from an admissible reaching
control `u` in `m` steps. -/
theorem reachCost_le {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S} {h : ℝ} {k₀ : ℕ} {x₀ : S}
    {u : ℕ → U} {m : ℕ} (hm : IsReachInSteps f ΩT ΩS k₀ x₀ u m) :
    reachCost f ΩT ΩS h k₀ x₀ ≤ (m : ℝ≥0∞) * ENNReal.ofReal h :=
  (iInf_le (fun v ↦ ⨅ n, ⨅ (_ : IsReachInSteps f ΩT ΩS k₀ x₀ v n),
    (n : ℝ≥0∞) * ENNReal.ofReal h) u).trans
    ((iInf_le (fun n ↦ ⨅ (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u n),
      (n : ℝ≥0∞) * ENNReal.ofReal h) m).trans (iInf_le _ hm))

/-- On the target set `ΩT`, `Dynamics.reachCost` equals `0` whenever `U` is nonempty. -/
theorem reachCost_of_mem_target [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    (h : ℝ) (k₀ : ℕ) {x₀ : S} (hx : x₀ ∈ ΩT) :
    reachCost f ΩT ΩS h k₀ x₀ = 0 := by
  rw [← nonpos_iff_eq_zero]
  have h0 : IsReachInSteps f ΩT ΩS k₀ x₀ (fun _ ↦ Classical.arbitrary U) 0 :=
    (isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ _).mpr hx
  simpa using reachCost_le (h := h) h0

/-- Outside both `ΩT` and `ΩS k₀`, no trajectory reaches `ΩT`, so `Dynamics.reachCost` is `⊤`. -/
theorem reachCost_of_notMem (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) (k₀ : ℕ)
    {x₀ : S} (hxT : x₀ ∉ ΩT) (hxS : x₀ ∉ ΩS k₀) :
    reachCost f ΩT ΩS h k₀ x₀ = ⊤ := by
  rw [reachCost_def]
  refine iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun m ↦ iInf_eq_top.mpr fun hm ↦ ?_
  cases m with
  | zero => exact absurd ((isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ u).mp hm) hxT
  | succ m' => exact absurd ((isReachInSteps_succ_iff f ΩT ΩS k₀ x₀ u m').mp hm).1 hxS

/-- On the active domain `x₀ ∈ ΩS k₀ \ ΩT`, `Dynamics.reachCost` satisfies the one-step Bellman
equation `ENNReal.ofReal h + ⨅ u : U, reachCost f ΩT ΩS h (k₀ + 1) (f x₀ u)`. -/
theorem reachCost_of_notMem_target_of_mem_domain (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    (h : ℝ) (k₀ : ℕ) {x₀ : S} (hxT : x₀ ∉ ΩT) (hxS : x₀ ∈ ΩS k₀) :
    reachCost f ΩT ΩS h k₀ x₀ =
      ENNReal.ofReal h + ⨅ u : U, reachCost f ΩT ΩS h (k₀ + 1) (f x₀ u) := by
  refine le_antisymm ?_ ?_
  · simp_rw [reachCost_def, ENNReal.add_iInf]
    refine le_iInf fun a ↦ le_iInf fun w ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    let u : ℕ → U := fun n ↦ match n with | 0 => a | n + 1 => w n
    have hle := reachCost_le (h := h) ((isReachInSteps_succ_iff f ΩT ΩS k₀ x₀ u m).mpr ⟨hxS, hm⟩)
    rw [reachCost_def] at hle
    exact hle.trans_eq (by rw [Nat.cast_succ, add_mul, one_mul, add_comm])
  · rw [reachCost_def]
    refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    cases m with
    | zero => exact absurd ((isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ u).mp hm) hxT
    | succ m' =>
      have hsub := reachCost_le (h := h) ((isReachInSteps_succ_iff f ΩT ΩS k₀ x₀ u m').mp hm).2
      have hi : (⨅ a : U, reachCost f ΩT ΩS h (k₀ + 1) (f x₀ a)) ≤
          reachCost f ΩT ΩS h (k₀ + 1) (f x₀ (u 0)) :=
        iInf_le (fun a ↦ reachCost f ΩT ΩS h (k₀ + 1) (f x₀ a)) (u 0)
      calc
        ENNReal.ofReal h + ⨅ a : U, reachCost f ΩT ΩS h (k₀ + 1) (f x₀ a) ≤
            ENNReal.ofReal h + reachCost f ΩT ΩS h (k₀ + 1) (f x₀ (u 0)) :=
          add_le_add le_rfl hi
        _ ≤ ENNReal.ofReal h + (m' : ℝ≥0∞) * ENNReal.ofReal h := add_le_add le_rfl hsub
        _ = ((m' + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal h := by
          rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Unified `ℝ≥0∞` Bellman equation for `Dynamics.reachCost`. -/
theorem reachCost_eq_bellman [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    (h : ℝ) (k₀ : ℕ) (x₀ : S) :
    reachCost f ΩT ΩS h k₀ x₀ = by
      classical
      exact if x₀ ∈ ΩT then 0
        else if x₀ ∈ ΩS k₀ then
          ENNReal.ofReal h + ⨅ u : U, reachCost f ΩT ΩS h (k₀ + 1) (f x₀ u)
        else ⊤ := by
  classical
  by_cases hxT : x₀ ∈ ΩT
  · rw [ite_eq_left hxT, reachCost_of_mem_target f ΩT ΩS h k₀ hxT]
  · by_cases hxS : x₀ ∈ ΩS k₀
    · rw [ite_eq_right hxT, ite_eq_left hxS,
        reachCost_of_notMem_target_of_mem_domain f ΩT ΩS h k₀ hxT hxS]
    · rw [ite_eq_right hxT, ite_eq_right hxS, reachCost_of_notMem f ΩT ΩS h k₀ hxT hxS]

end ReachAvoid

/-! ### Clamped Kruzhkov DP operator and Banach contraction -/

section KruzhkovOperator

variable {S U : Type*}

private lemma mul_sSup_eq_sSup_mul {α : Type*} [Nonempty α] {c : ℝ} (hc : 0 < c)
    {w : α → ℝ} (hw : BddAbove (Set.range w)) :
    c * sSup (Set.range w) = sSup { r | ∃ a : α, r = c * w a } := by
  have hne : { r | ∃ a : α, r = c * w a }.Nonempty := ⟨_, Classical.arbitrary α, rfl⟩
  have hbdd : BddAbove { r | ∃ a : α, r = c * w a } := by
    obtain ⟨B, hB⟩ := hw
    exact ⟨c * B, fun _ ⟨a, ha⟩ ↦ ha ▸ mul_le_mul_of_nonneg_left (hB ⟨a, rfl⟩) hc.le⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨a, ha⟩ ↦
    ha ▸ mul_le_mul_of_nonneg_left (le_csSup hw ⟨a, rfl⟩) hc.le)
  rw [← le_inv_mul_iff₀ hc]
  refine csSup_le (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_
  rw [← ha, le_inv_mul_iff₀ hc]
  exact le_csSup hbdd ⟨a, rfl⟩

/-- Time-indexed clamped Kruzhkov DP step on `I × S → ℝ` with transition index map `next : I → I`:
returns `1` on `ΩT`, `sSup_u (Real.exp (-h) * v (next k, f x u))` on `ΩS k \ ΩT`, and `0` off
`ΩT ∪ ΩS k`. -/
noncomputable def kruzhkovIndexedStep {I : Type*} (next : I → I) (f : S → U → S) (ΩT : Set S)
    (ΩS : I → Set S) (h : ℝ) (v : I × S → ℝ) (p : I × S) : ℝ := by
  classical
  exact if p.2 ∈ ΩT then 1
    else if p.2 ∈ ΩS p.1 then
      sSup { r | ∃ u : U, r = Real.exp (-h) * v (next p.1, f p.2 u) }
    else 0

/-- Definitional identity for `Dynamics.kruzhkovIndexedStep`. -/
theorem kruzhkovIndexedStep_def {I : Type*} (next : I → I) (f : S → U → S) (ΩT : Set S)
    (ΩS : I → Set S) (h : ℝ) (v : I × S → ℝ) (p : I × S) :
    kruzhkovIndexedStep next f ΩT ΩS h v p = by
      classical
      exact if p.2 ∈ ΩT then 1
        else if p.2 ∈ ΩS p.1 then
          sSup { r | ∃ u : U, r = Real.exp (-h) * v (next p.1, f p.2 u) }
        else 0 := rfl

/-- Uniform boundedness (`Memℓp ... ⊤`) of `Dynamics.kruzhkovIndexedStep` on `lp`. -/
theorem memℓp_kruzhkovIndexedStep [Nonempty U] {I : Type*} (next : I → I) (f : S → U → S)
    (ΩT : Set S) (ΩS : I → Set S) (h : ℝ) (V : lp (fun _ : I × S ↦ ℝ) ⊤) :
    Memℓp (kruzhkovIndexedStep next f ΩT ΩS h ⇑V) ⊤ := by
  classical
  refine memℓp_infty ⟨max 1 (Real.exp (-h) * ‖V‖), ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [kruzhkovIndexedStep_def, Real.norm_eq_abs]
  have hV : ∀ q : I × S, |V q| ≤ ‖V‖ := fun q ↦ by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero V q
  split_ifs with hpT hpS
  · simpa only [abs_one] using le_max_left (1 : ℝ) (Real.exp (-h) * ‖V‖)
  · have hbd : ∀ u : U, |Real.exp (-h) * V (next p.1, f p.2 u)| ≤ Real.exp (-h) * ‖V‖ :=
      fun u ↦ by
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hV _) (Real.exp_pos _).le
    have hne : { r | ∃ u : U, r = Real.exp (-h) * V (next p.1, f p.2 u) }.Nonempty :=
      ⟨_, Classical.arbitrary U, rfl⟩
    have hbdd : BddAbove { r | ∃ u : U, r = Real.exp (-h) * V (next p.1, f p.2 u) } :=
      ⟨Real.exp (-h) * ‖V‖, fun _ ⟨u, hu⟩ ↦ hu ▸ (abs_le.mp (hbd u)).2⟩
    let u₀ : U := Classical.arbitrary U
    exact (abs_le.mpr ⟨(abs_le.mp (hbd u₀)).1.trans (le_csSup hbdd ⟨u₀, rfl⟩),
      csSup_le hne fun _ ⟨u, hu⟩ ↦ hu ▸ (abs_le.mp (hbd u)).2⟩).trans (le_max_right _ _)
  · simpa only [abs_zero] using le_trans zero_le_one (le_max_left _ _)

private lemma indexedStep_sub_le_aux [Nonempty U] {I : Type*} (next : I → I) (f : S → U → S)
    (ΩT : Set S) (ΩS : I → Set S) (h : ℝ) {v₁ v₂ : I × S → ℝ} {C : ℝ}
    (hV : ∀ q, |v₁ q - v₂ q| ≤ C) (p : I × S) :
    kruzhkovIndexedStep next f ΩT ΩS h v₁ p - kruzhkovIndexedStep next f ΩT ΩS h v₂ p ≤
      Real.exp (-h) * C := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hV (next p.1, f p.2 (Classical.arbitrary U)))
  have hexp0 : 0 ≤ Real.exp (-h) := (Real.exp_pos _).le
  rw [kruzhkovIndexedStep_def, kruzhkovIndexedStep_def]
  split_ifs with hpT hpS
  · simp only [sub_self]; exact mul_nonneg hexp0 hC0
  · by_cases hbd₂ : BddAbove { r | ∃ u : U, r = Real.exp (-h) * v₂ (next p.1, f p.2 u) }
    · obtain ⟨B₂, hB₂⟩ := hbd₂
      have hle : ∀ u : U, Real.exp (-h) * v₁ (next p.1, f p.2 u) ≤
          sSup { r | ∃ u' : U, r = Real.exp (-h) * v₂ (next p.1, f p.2 u') } +
            Real.exp (-h) * C := fun u ↦ by
        have hsup := le_csSup ⟨B₂, hB₂⟩ ⟨u, rfl⟩
        have hdiff := (abs_sub_le_iff.mp (hV (next p.1, f p.2 u))).1
        nlinarith
      linarith [csSup_le (⟨_, Classical.arbitrary U, rfl⟩ :
        { r | ∃ u : U, r = Real.exp (-h) * v₁ (next p.1, f p.2 u) }.Nonempty)
        fun _ ⟨u, hu⟩ ↦ hu ▸ hle u]
    · have hbd₁ : ¬ BddAbove { r | ∃ u : U, r = Real.exp (-h) * v₁ (next p.1, f p.2 u) } := by
        rintro ⟨B₁, hB₁⟩
        refine hbd₂ ⟨B₁ + Real.exp (-h) * C, ?_⟩
        rintro _ ⟨u, rfl⟩
        have hB₁' := hB₁ ⟨u, rfl⟩
        have hdiff := (abs_sub_le_iff.mp (hV (next p.1, f p.2 u))).2
        nlinarith
      rw [Real.sSup_of_not_bddAbove hbd₁, Real.sSup_of_not_bddAbove hbd₂, sub_zero]
      exact mul_nonneg hexp0 hC0
  · simp only [sub_self]; exact mul_nonneg hexp0 hC0

/-- Time-indexed clamped Kruzhkov DP operator on `lp (fun _ : I × S ↦ ℝ) ⊤`. -/
noncomputable def kruzhkovIndexedOp [Nonempty U] {I : Type*} (next : I → I) (f : S → U → S)
    (ΩT : Set S) (ΩS : I → Set S) (h : ℝ) (V : lp (fun _ : I × S ↦ ℝ) ⊤) :
    lp (fun _ : I × S ↦ ℝ) ⊤ :=
  ⟨kruzhkovIndexedStep next f ΩT ΩS h ⇑V, memℓp_kruzhkovIndexedStep next f ΩT ΩS h V⟩

/-- Pointwise evaluation of `Dynamics.kruzhkovIndexedOp`. -/
@[simp, grind =]
lemma kruzhkovIndexedOp_apply [Nonempty U] {I : Type*} (next : I → I) (f : S → U → S)
    (ΩT : Set S) (ΩS : I → Set S) (h : ℝ) (V : lp (fun _ : I × S ↦ ℝ) ⊤) (p : I × S) :
    kruzhkovIndexedOp next f ΩT ΩS h V p = kruzhkovIndexedStep next f ΩT ΩS h ⇑V p := rfl

/-- Supremum-norm Lipschitz bound `dist (kruzhkovIndexedOp ... V₁) (kruzhkovIndexedOp ... V₂) ≤
Real.exp (-h) * dist V₁ V₂`. -/
theorem dist_kruzhkovIndexedOp_le [Nonempty U] {I : Type*} (next : I → I) (f : S → U → S)
    (ΩT : Set S) (ΩS : I → Set S) (h : ℝ) (V₁ V₂ : lp (fun _ : I × S ↦ ℝ) ⊤) :
    dist (kruzhkovIndexedOp next f ΩT ΩS h V₁) (kruzhkovIndexedOp next f ΩT ΩS h V₂) ≤
      Real.exp (-h) * dist V₁ V₂ := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le (mul_nonneg (Real.exp_pos _).le dist_nonneg) fun p ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, kruzhkovIndexedOp_apply, kruzhkovIndexedOp_apply,
    Real.norm_eq_abs]
  refine abs_sub_le_iff.mpr ⟨indexedStep_sub_le_aux next f ΩT ΩS h (fun q ↦ ?_) p,
    indexedStep_sub_le_aux next f ΩT ΩS h (fun q ↦ ?_) p⟩
  · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (V₁ - V₂) q
    rwa [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle
  · rw [abs_sub_comm]
    have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (V₁ - V₂) q
    rwa [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle

/-- Banach contraction property `ContractingWith (Real.toNNReal (Real.exp (-h)))` for
`Dynamics.kruzhkovIndexedOp` when `0 < h`. -/
theorem contractingWith_kruzhkovIndexedOp [Nonempty U] {I : Type*} (next : I → I) (f : S → U → S)
    (ΩT : Set S) (ΩS : I → Set S) {h : ℝ} (hh : 0 < h) :
    ContractingWith (Real.toNNReal (Real.exp (-h))) (kruzhkovIndexedOp next f ΩT ΩS h) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  · rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact dist_kruzhkovIndexedOp_le next f ΩT ΩS h V₁ V₂

/-- Clamped one-step Kruzhkov DP operator on `ℕ × S → ℝ`: returns `1` on `ΩT`,
`sSup_u (Real.exp (-h) * v (k + 1, f x u))` on `ΩS k \ ΩT`, and `0` off `ΩT ∪ ΩS k`. -/
noncomputable def kruzhkovStepFun (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) :
    (ℕ × S → ℝ) → ℕ × S → ℝ :=
  kruzhkovIndexedStep Nat.succ f ΩT ΩS h

/-- Definitional identity for `Dynamics.kruzhkovStepFun`. -/
theorem kruzhkovStepFun_def (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (v : ℕ × S → ℝ) (p : ℕ × S) :
    kruzhkovStepFun f ΩT ΩS h v p = by
      classical
      exact if p.2 ∈ ΩT then 1
        else if p.2 ∈ ΩS p.1 then
          sSup { r | ∃ u : U, r = Real.exp (-h) * v (p.1 + 1, f p.2 u) }
        else 0 := rfl

/-- On `ΩT`, `Dynamics.kruzhkovStepFun` clamps to `1`. -/
@[simp, grind =]
lemma kruzhkovStepFun_of_mem_target {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S} {h : ℝ}
    {v : ℕ × S → ℝ} {p : ℕ × S} (hpT : p.2 ∈ ΩT) :
    kruzhkovStepFun f ΩT ΩS h v p = 1 := by
  classical rw [kruzhkovStepFun_def, ite_eq_left hpT]

/-- On the active domain `p.2 ∈ ΩS p.1 \ ΩT`, `Dynamics.kruzhkovStepFun` evaluates the action
supremum `sSup { r | ∃ u : U, r = Real.exp (-h) * v (p.1 + 1, f p.2 u) }`. -/
lemma kruzhkovStepFun_of_mem_domain {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S} {h : ℝ}
    {v : ℕ × S → ℝ} {p : ℕ × S} (hpT : p.2 ∉ ΩT) (hpS : p.2 ∈ ΩS p.1) :
    kruzhkovStepFun f ΩT ΩS h v p =
      sSup { r | ∃ u : U, r = Real.exp (-h) * v (p.1 + 1, f p.2 u) } := by
  classical rw [kruzhkovStepFun_def, ite_eq_right hpT, ite_eq_left hpS]

/-- Off `ΩT ∪ ΩS p.1`, `Dynamics.kruzhkovStepFun` clamps to `0`. -/
@[simp, grind =]
lemma kruzhkovStepFun_of_notMem {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S} {h : ℝ}
    {v : ℕ × S → ℝ} {p : ℕ × S} (hpT : p.2 ∉ ΩT) (hpS : p.2 ∉ ΩS p.1) :
    kruzhkovStepFun f ΩT ΩS h v p = 0 := by
  classical rw [kruzhkovStepFun_def, ite_eq_right hpT, ite_eq_right hpS]

/-- Invariance of `[0, 1]`-valued functions under `Dynamics.kruzhkovStepFun` when `U` is nonempty
and `0 ≤ h`. -/
theorem kruzhkovStepFun_mem_Icc [Nonempty U] {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S}
    {h : ℝ} (hh : 0 ≤ h) {v : ℕ × S → ℝ} (hv : ∀ q, v q ∈ Set.Icc (0 : ℝ) 1) (p : ℕ × S) :
    kruzhkovStepFun f ΩT ΩS h v p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hpT : p.2 ∈ ΩT
  · rw [kruzhkovStepFun_of_mem_target hpT]; exact ⟨zero_le_one, le_rfl⟩
  · by_cases hpS : p.2 ∈ ΩS p.1
    · rw [kruzhkovStepFun_of_mem_domain hpT hpS]
      have hexp1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
      have hterm : ∀ u : U, Real.exp (-h) * v (p.1 + 1, f p.2 u) ≤ 1 := fun u ↦
        (mul_le_mul hexp1 (hv _).2 (hv _).1 zero_le_one).trans_eq (one_mul 1)
      have hbdd : BddAbove { r | ∃ u : U, r = Real.exp (-h) * v (p.1 + 1, f p.2 u) } :=
        ⟨1, fun _ ⟨u, hu⟩ ↦ hu ▸ hterm u⟩
      let u₀ : U := Classical.arbitrary U
      exact ⟨(mul_nonneg (Real.exp_pos _).le (hv (p.1 + 1, f p.2 u₀)).1).trans
        (le_csSup hbdd ⟨u₀, rfl⟩),
        csSup_le ⟨_, u₀, rfl⟩ fun _ ⟨u, hu⟩ ↦ hu ▸ hterm u⟩
    · rw [kruzhkovStepFun_of_notMem hpT hpS]; exact ⟨le_rfl, zero_le_one⟩

/-- Pointwise monotonicity of `Dynamics.kruzhkovStepFun` when `U` is nonempty and the upper
continuation values are bounded above. -/
theorem kruzhkovStepFun_mono [Nonempty U] {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S}
    {h : ℝ} {v₁ v₂ : ℕ × S → ℝ} (hle : ∀ q, v₁ q ≤ v₂ q) {p : ℕ × S}
    (hb : BddAbove { r | ∃ u : U, r = Real.exp (-h) * v₂ (p.1 + 1, f p.2 u) }) :
    kruzhkovStepFun f ΩT ΩS h v₁ p ≤ kruzhkovStepFun f ΩT ΩS h v₂ p := by
  by_cases hpT : p.2 ∈ ΩT
  · rw [kruzhkovStepFun_of_mem_target hpT, kruzhkovStepFun_of_mem_target hpT]
  · by_cases hpS : p.2 ∈ ΩS p.1
    · rw [kruzhkovStepFun_of_mem_domain hpT hpS, kruzhkovStepFun_of_mem_domain hpT hpS]
      refine csSup_le ⟨_, Classical.arbitrary U, rfl⟩ fun _ ⟨u, hu⟩ ↦ ?_
      exact hu ▸ (mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le).trans
        (le_csSup hb ⟨u, rfl⟩)
    · rw [kruzhkovStepFun_of_notMem hpT hpS, kruzhkovStepFun_of_notMem hpT hpS]

/-- Target indicator initialization `v⁰(k, x) = χ_{ΩT}(x)` for monotone Kruzhkov iteration. -/
noncomputable def kruzhkovInit (ΩT : Set S) : ℕ × S → ℝ := by
  classical exact fun p ↦ if p.2 ∈ ΩT then 1 else 0

/-- Definitional identity for `Dynamics.kruzhkovInit`. -/
theorem kruzhkovInit_def (ΩT : Set S) :
    kruzhkovInit ΩT = by classical exact fun p : ℕ × S ↦ if p.2 ∈ ΩT then 1 else 0 := rfl

/-- On `ΩT`, `Dynamics.kruzhkovInit` equals `1`. -/
@[simp, grind =]
lemma kruzhkovInit_of_mem {ΩT : Set S} {p : ℕ × S} (hp : p.2 ∈ ΩT) :
    kruzhkovInit ΩT p = 1 := by
  classical exact ite_eq_left hp

/-- Outside `ΩT`, `Dynamics.kruzhkovInit` equals `0`. -/
@[simp, grind =]
lemma kruzhkovInit_of_notMem {ΩT : Set S} {p : ℕ × S} (hp : p.2 ∉ ΩT) :
    kruzhkovInit ΩT p = 0 := by
  classical exact ite_eq_right hp

/-- Range inclusion `kruzhkovInit ΩT p ∈ [0, 1]`. -/
lemma kruzhkovInit_mem_Icc (ΩT : Set S) (p : ℕ × S) :
    kruzhkovInit ΩT p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p.2 ∈ ΩT <;> simp [hp]

/-- Clamped Kruzhkov dynamic programming operator on `lp (fun _ : ℕ × S ↦ ℝ) ⊤`. -/
noncomputable def kruzhkovOp [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    (h : ℝ) : lp (fun _ : ℕ × S ↦ ℝ) ⊤ → lp (fun _ : ℕ × S ↦ ℝ) ⊤ :=
  kruzhkovIndexedOp Nat.succ f ΩT ΩS h

/-- Underlying-function definitional identity for `Dynamics.kruzhkovOp`. -/
theorem kruzhkovOp_def [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (V : lp (fun _ : ℕ × S ↦ ℝ) ⊤) :
    (kruzhkovOp f ΩT ΩS h V : ℕ × S → ℝ) = kruzhkovStepFun f ΩT ΩS h ⇑V := rfl

/-- Pointwise evaluation of `Dynamics.kruzhkovOp`. -/
@[simp, grind =]
lemma kruzhkovOp_apply [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (V : lp (fun _ : ℕ × S ↦ ℝ) ⊤) (p : ℕ × S) :
    kruzhkovOp f ΩT ΩS h V p = kruzhkovStepFun f ΩT ΩS h ⇑V p := rfl

/-- Supremum-norm Lipschitz bound `dist (kruzhkovOp ... V₁) (kruzhkovOp ... V₂) ≤
Real.exp (-h) * dist V₁ V₂`. -/
theorem dist_kruzhkovOp_le [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (V₁ V₂ : lp (fun _ : ℕ × S ↦ ℝ) ⊤) :
    dist (kruzhkovOp f ΩT ΩS h V₁) (kruzhkovOp f ΩT ΩS h V₂) ≤ Real.exp (-h) * dist V₁ V₂ :=
  dist_kruzhkovIndexedOp_le Nat.succ f ΩT ΩS h V₁ V₂

/-- Banach contraction property `ContractingWith (Real.toNNReal (Real.exp (-h)))` for
`Dynamics.kruzhkovOp` when `0 < h`. -/
theorem contractingWith_kruzhkovOp [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) :
    ContractingWith (Real.toNNReal (Real.exp (-h))) (kruzhkovOp f ΩT ΩS h) :=
  contractingWith_kruzhkovIndexedOp Nat.succ f ΩT ΩS hh

/-- Unique fixed point of `Dynamics.kruzhkovOp` in `lp (fun _ : ℕ × S ↦ ℝ) ⊤` for `0 < h`. -/
noncomputable def kruzhkovVal [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) : lp (fun _ : ℕ × S ↦ ℝ) ⊤ :=
  (contractingWith_kruzhkovOp f ΩT ΩS hh).fixedPoint (kruzhkovOp f ΩT ΩS h)

/-- Fixed-point equation `kruzhkovOp f ΩT ΩS h (kruzhkovVal ...) = kruzhkovVal ...`. -/
theorem kruzhkovVal_isFixedPt [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) :
    kruzhkovOp f ΩT ΩS h (kruzhkovVal f ΩT ΩS hh) = kruzhkovVal f ΩT ΩS hh :=
  (contractingWith_kruzhkovOp f ΩT ΩS hh).fixedPoint_isFixedPt

/-- Uniqueness characterization of `Dynamics.kruzhkovVal`. -/
theorem kruzhkovVal_eq_of_isFixedPt [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) {V : lp (fun _ : ℕ × S ↦ ℝ) ⊤}
    (hV : kruzhkovOp f ΩT ΩS h V = V) :
    V = kruzhkovVal f ΩT ΩS hh :=
  (contractingWith_kruzhkovOp f ΩT ΩS hh).fixedPoint_unique hV

/-- `m`-fold iteration of `Dynamics.kruzhkovStepFun` starting from `kruzhkovInit ΩT`. -/
noncomputable def kruzhkovIter (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (m : ℕ) : ℕ × S → ℝ :=
  (kruzhkovStepFun f ΩT ΩS h)^[m] (kruzhkovInit ΩT)

/-- Definitional identity for `Dynamics.kruzhkovIter`. -/
theorem kruzhkovIter_def (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) (m : ℕ) :
    kruzhkovIter f ΩT ΩS h m = (kruzhkovStepFun f ΩT ΩS h)^[m] (kruzhkovInit ΩT) := rfl

/-- Zero-step evaluation `kruzhkovIter f ΩT ΩS h 0 = kruzhkovInit ΩT`. -/
@[simp, grind =]
lemma kruzhkovIter_zero (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) :
    kruzhkovIter f ΩT ΩS h 0 = kruzhkovInit ΩT := rfl

/-- One-step update `kruzhkovIter ... (m + 1) = kruzhkovStepFun ... (kruzhkovIter ... m)`. -/
@[simp, grind =]
lemma kruzhkovIter_succ (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) (m : ℕ) :
    kruzhkovIter f ΩT ΩS h (m + 1) =
      kruzhkovStepFun f ΩT ΩS h (kruzhkovIter f ΩT ΩS h m) :=
  Function.iterate_succ_apply' _ _ _

/-- Range invariance `kruzhkovIter f ΩT ΩS h m p ∈ [0, 1]` for `[Nonempty U]` and `0 ≤ h`. -/
theorem kruzhkovIter_mem_Icc [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (p : ℕ × S) :
    kruzhkovIter f ΩT ΩS h m p ∈ Set.Icc (0 : ℝ) 1 := by
  induction m generalizing p with
  | zero => exact kruzhkovInit_mem_Icc ΩT p
  | succ m ih => rw [kruzhkovIter_succ]; exact kruzhkovStepFun_mem_Icc hh ih p

/-- Pointwise monotone nondecreasing property of `Dynamics.kruzhkovIter` from `χ_{ΩT}` when `U`
is nonempty and `0 ≤ h`. -/
theorem kruzhkovIter_mono [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (p : ℕ × S) :
    kruzhkovIter f ΩT ΩS h m p ≤ kruzhkovIter f ΩT ΩS h (m + 1) p := by
  induction m generalizing p with
  | zero =>
    rw [kruzhkovIter_zero, kruzhkovIter_succ, kruzhkovIter_zero]
    by_cases hpT : p.2 ∈ ΩT
    · rw [kruzhkovInit_of_mem hpT, kruzhkovStepFun_of_mem_target hpT]
    · rw [kruzhkovInit_of_notMem hpT]
      exact (kruzhkovStepFun_mem_Icc hh (kruzhkovInit_mem_Icc ΩT) p).1
  | succ m ih =>
    rw [kruzhkovIter_succ, kruzhkovIter_succ]
    refine kruzhkovStepFun_mono ih ⟨1, fun _ ⟨u, hu⟩ ↦ ?_⟩
    rw [hu]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))
      (kruzhkovIter_mem_Icc f ΩT ΩS hh (m + 1) _).2
      (kruzhkovIter_mem_Icc f ΩT ΩS hh (m + 1) _).1 zero_le_one).trans_eq (one_mul 1)

/-- `lp`-bundled `m`-step Kruzhkov iterate `kruzhkovIterLp`. -/
noncomputable def kruzhkovIterLp [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) : lp (fun _ : ℕ × S ↦ ℝ) ⊤ :=
  ⟨kruzhkovIter f ΩT ΩS h m,
    memℓp_infty ⟨1, by
      rintro _ ⟨p, rfl⟩
      dsimp only
      have hmem := kruzhkovIter_mem_Icc f ΩT ΩS hh m p
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
      exact hmem.2⟩⟩

/-- Pointwise evaluation of `Dynamics.kruzhkovIterLp`. -/
@[simp, grind =]
lemma kruzhkovIterLp_apply [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (p : ℕ × S) :
    kruzhkovIterLp f ΩT ΩS hh m p = kruzhkovIter f ΩT ΩS h m p := rfl

private lemma kruzhkovIterLp_succ [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    kruzhkovIterLp f ΩT ΩS hh (m + 1) = kruzhkovOp f ΩT ΩS h (kruzhkovIterLp f ΩT ΩS hh m) := by
  ext p; rw [kruzhkovIterLp_apply, kruzhkovIter_succ, kruzhkovOp_apply]; rfl

/-- Range invariance `kruzhkovVal ... p ∈ [0, 1]` for the fixed point. -/
lemma kruzhkovVal_mem_Icc [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) (p : ℕ × S) :
    kruzhkovVal f ΩT ΩS hh p ∈ Set.Icc (0 : ℝ) 1 := by
  have htend : Tendsto (fun m : ℕ ↦ (kruzhkovOp f ΩT ΩS h)^[m] (kruzhkovIterLp f ΩT ΩS hh.le 0))
      atTop (𝓝 (kruzhkovVal f ΩT ΩS hh)) :=
    (contractingWith_kruzhkovOp f ΩT ΩS hh).tendsto_iterate_fixedPoint _
  have hcont := (lp.lipschitzWith_one_eval ⊤ p).continuous.continuousAt.tendsto.comp htend
  have hev : Tendsto (fun m : ℕ ↦ kruzhkovIter f ΩT ΩS h m p) atTop
      (𝓝 (kruzhkovVal f ΩT ΩS hh p)) := hcont.congr fun m ↦ by
    have heq : (kruzhkovOp f ΩT ΩS h)^[m] (kruzhkovIterLp f ΩT ΩS hh.le 0) =
        kruzhkovIterLp f ΩT ΩS hh.le m := by
      induction m with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk, ← kruzhkovIterLp_succ]
    simp only [Function.comp_def, heq]; rfl
  exact isClosed_Icc.mem_of_tendsto hev (Eventually.of_forall fun m ↦
    kruzhkovIter_mem_Icc f ΩT ΩS hh.le m p)

/-- Explicit uniform geometric convergence rate `dist (kruzhkovIterLp ... m) (kruzhkovVal ...) ≤
(Real.exp (-h)) ^ m` for `0 < h`. -/
theorem dist_kruzhkovIterLp_kruzhkovVal_le [Nonempty U] (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    dist (kruzhkovIterLp f ΩT ΩS hh.le m) (kruzhkovVal f ΩT ΩS hh) ≤ (Real.exp (-h)) ^ m := by
  have h0 : dist (kruzhkovIterLp f ΩT ΩS hh.le 0) (kruzhkovVal f ΩT ΩS hh) ≤ 1 := by
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le zero_le_one fun p ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, kruzhkovIterLp_apply, kruzhkovIter_zero, Real.norm_eq_abs]
    have ha := kruzhkovInit_mem_Icc ΩT p
    have hb := kruzhkovVal_mem_Icc f ΩT ΩS hh p
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hrate : ∀ k : ℕ,
      dist (kruzhkovIterLp f ΩT ΩS hh.le k) (kruzhkovVal f ΩT ΩS hh) ≤
        (Real.exp (-h)) ^ k *
          dist (kruzhkovIterLp f ΩT ΩS hh.le 0) (kruzhkovVal f ΩT ΩS hh) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [kruzhkovIterLp_succ, ← kruzhkovVal_isFixedPt f ΩT ΩS hh]
      refine (dist_kruzhkovOp_le f ΩT ΩS h _ _).trans ?_
      rw [kruzhkovVal_isFixedPt, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
  exact (hrate m).trans (mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le m) h0)

private lemma tendsto_kruzhkovIter [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) (m : ℕ) (p : ℕ × S) :
    Tendsto (fun k ↦ kruzhkovIter f ΩT ΩS h (m + k) p) atTop
      (𝓝 (kruzhkovVal f ΩT ΩS hh p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun k : ℕ ↦ (Real.exp (-h)) ^ (k + m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))).comp (tendsto_add_atTop_nat m)
  refine ((tendsto_order.mp hlim).2 ε hε).mono fun k hk ↦ ?_
  have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (kruzhkovIterLp f ΩT ΩS hh.le (m + k) - kruzhkovVal f ΩT ΩS hh) p
  rw [FunLike.coe_sub, Pi.sub_apply, kruzhkovIterLp_apply, Real.norm_eq_abs, ← dist_eq_norm,
    ← Real.dist_eq] at hpt
  rw [Nat.add_comm k m] at hk
  exact hpt.trans_lt ((dist_kruzhkovIterLp_kruzhkovVal_le f ΩT ΩS hh (m + k)).trans_lt hk)

/-- Lower-bound monotonicity to the limit: `kruzhkovIter f ΩT ΩS h m p ≤ kruzhkovVal ... p`
for every step `m` and state `p`. -/
theorem kruzhkovIter_le_kruzhkovVal [Nonempty U] (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    {h : ℝ} (hh : 0 < h) (m : ℕ) (p : ℕ × S) :
    kruzhkovIter f ΩT ΩS h m p ≤ kruzhkovVal f ΩT ΩS hh p := by
  have hmono : ∀ k, kruzhkovIter f ΩT ΩS h m p ≤ kruzhkovIter f ΩT ΩS h (m + k) p := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (kruzhkovIter_mono f ΩT ΩS hh.le (m + k) p)
  exact ge_of_tendsto (tendsto_kruzhkovIter f ΩT ΩS hh m p) (Eventually.of_forall hmono)

end KruzhkovOperator

/-! ### Exact equivalence with reach-avoid shortest-path cost -/

section Equivalence

variable {S U : Type*}

/-- Bounded-horizon reach-avoid cost `⨅ u, ⨅ j ≤ m, ...` over trajectories reaching `ΩT` within at
most `m` steps. -/
noncomputable def boundedReachCost (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (m k₀ : ℕ) (x₀ : S) : ℝ≥0∞ :=
  ⨅ (u : ℕ → U) (j : ℕ) (_ : j ≤ m) (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u j),
    (j : ℝ≥0∞) * ENNReal.ofReal h

/-- Definitional identity for `Dynamics.boundedReachCost`. -/
theorem boundedReachCost_def (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ)
    (m k₀ : ℕ) (x₀ : S) :
    boundedReachCost f ΩT ΩS h m k₀ x₀ =
      ⨅ (u : ℕ → U) (j : ℕ) (_ : j ≤ m) (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u j),
        (j : ℝ≥0∞) * ENNReal.ofReal h := rfl

/-- Upper bound `boundedReachCost f ΩT ΩS h m k₀ x₀ ≤ j * ENNReal.ofReal h` for `j ≤ m` and an
admissible reaching control `u`. -/
theorem boundedReachCost_le {f : S → U → S} {ΩT : Set S} {ΩS : ℕ → Set S} {h : ℝ} {m k₀ : ℕ}
    {x₀ : S} {u : ℕ → U} {j : ℕ} (hj : j ≤ m) (hreach : IsReachInSteps f ΩT ΩS k₀ x₀ u j) :
    boundedReachCost f ΩT ΩS h m k₀ x₀ ≤ (j : ℝ≥0∞) * ENNReal.ofReal h :=
  (iInf_le (fun v ↦ ⨅ i, ⨅ (_ : i ≤ m), ⨅ (_ : IsReachInSteps f ΩT ΩS k₀ x₀ v i),
    (i : ℝ≥0∞) * ENNReal.ofReal h) u).trans
    ((iInf_le (fun i ↦ ⨅ (_ : i ≤ m), ⨅ (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u i),
      (i : ℝ≥0∞) * ENNReal.ofReal h) j).trans
      ((iInf_le (fun _ ↦ ⨅ (_ : IsReachInSteps f ΩT ΩS k₀ x₀ u j),
        (j : ℝ≥0∞) * ENNReal.ofReal h) hj).trans (iInf_le _ hreach)))

private lemma boundedReachCost_zero_eq (f : S → U → S) [Nonempty U] (ΩT : Set S) (ΩS : ℕ → Set S)
    (h : ℝ) (k₀ : ℕ) (x₀ : S) :
    kruzhkovTransform (boundedReachCost f ΩT ΩS h 0 k₀ x₀) = kruzhkovInit ΩT (k₀, x₀) := by
  by_cases hxT : x₀ ∈ ΩT
  · rw [kruzhkovInit_of_mem hxT]
    have h0 : boundedReachCost f ΩT ΩS h 0 k₀ x₀ = 0 := by
      rw [← nonpos_iff_eq_zero]
      have hu₀ : IsReachInSteps f ΩT ΩS k₀ x₀ (fun _ ↦ Classical.arbitrary U) 0 :=
        (isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ _).mpr hxT
      simpa using boundedReachCost_le (h := h) le_rfl hu₀
    rw [h0, kruzhkovTransform_zero]
  · rw [kruzhkovInit_of_notMem hxT]
    have htop : boundedReachCost f ΩT ΩS h 0 k₀ x₀ = ⊤ := by
      rw [boundedReachCost_def]
      refine iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun j ↦
        iInf_eq_top.mpr fun hj ↦ iInf_eq_top.mpr fun hreach ↦ ?_
      obtain rfl := Nat.le_zero.mp hj
      exact absurd ((isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ u).mp hreach) hxT
    rw [htop, kruzhkovTransform_top]

private lemma boundedReachCost_succ_domain (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S)
    (h : ℝ) (m k₀ : ℕ) {x₀ : S} (hxT : x₀ ∉ ΩT) (hxS : x₀ ∈ ΩS k₀) :
    boundedReachCost f ΩT ΩS h (m + 1) k₀ x₀ =
      ENNReal.ofReal h + ⨅ u : U, boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ u) := by
  refine le_antisymm ?_ ?_
  · simp_rw [boundedReachCost_def, ENNReal.add_iInf]
    refine le_iInf fun a ↦ le_iInf fun w ↦ le_iInf fun j ↦ le_iInf fun hj ↦ le_iInf fun hr ↦ ?_
    let u : ℕ → U := fun n ↦ match n with | 0 => a | n + 1 => w n
    have hle := boundedReachCost_le (h := h) (Nat.succ_le_succ hj)
      ((isReachInSteps_succ_iff f ΩT ΩS k₀ x₀ u j).mpr ⟨hxS, hr⟩)
    rw [boundedReachCost_def] at hle
    exact hle.trans_eq (by rw [Nat.cast_succ, add_mul, one_mul, add_comm])
  · rw [boundedReachCost_def]
    refine le_iInf fun u ↦ le_iInf fun j ↦ le_iInf fun hj ↦ le_iInf fun hreach ↦ ?_
    cases j with
    | zero => exact absurd ((isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ u).mp hreach) hxT
    | succ j' =>
      have hsub := boundedReachCost_le (h := h) (Nat.le_of_succ_le_succ hj)
        ((isReachInSteps_succ_iff f ΩT ΩS k₀ x₀ u j').mp hreach).2
      have hi : (⨅ a : U, boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ a)) ≤
          boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ (u 0)) :=
        iInf_le (fun a ↦ boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ a)) (u 0)
      calc
        ENNReal.ofReal h + ⨅ a : U, boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ a) ≤
            ENNReal.ofReal h + boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ (u 0)) :=
          add_le_add le_rfl hi
        _ ≤ ENNReal.ofReal h + (j' : ℝ≥0∞) * ENNReal.ofReal h := add_le_add le_rfl hsub
        _ = ((j' + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal h := by
          rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Exact finite-horizon correspondence: `m` steps of `kruzhkovIter` from `χ_{ΩT}` equal the
Kruzhkov transform of the `m`-step bounded reach-avoid cost `boundedReachCost`. -/
theorem kruzhkovIter_eq_kruzhkovTransform_bounded [Nonempty U] (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 ≤ h) (m k₀ : ℕ) (x₀ : S) :
    kruzhkovIter f ΩT ΩS h m (k₀, x₀) =
      kruzhkovTransform (boundedReachCost f ΩT ΩS h m k₀ x₀) := by
  induction m generalizing k₀ x₀ with
  | zero => exact (boundedReachCost_zero_eq f ΩT ΩS h k₀ x₀).symm
  | succ m ih =>
    rw [kruzhkovIter_succ]
    by_cases hxT : x₀ ∈ ΩT
    · rw [kruzhkovStepFun_of_mem_target hxT]
      have h0 : boundedReachCost f ΩT ΩS h (m + 1) k₀ x₀ = 0 := by
        rw [← nonpos_iff_eq_zero]
        have hu₀ : IsReachInSteps f ΩT ΩS k₀ x₀ (fun _ ↦ Classical.arbitrary U) 0 :=
          (isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ _).mpr hxT
        simpa using boundedReachCost_le (h := h) (Nat.zero_le _) hu₀
      rw [h0, kruzhkovTransform_zero]
    · by_cases hxS : x₀ ∈ ΩS k₀
      · rw [kruzhkovStepFun_of_mem_domain hxT hxS,
          boundedReachCost_succ_domain f ΩT ΩS h m k₀ hxT hxS,
          kruzhkovTransform_add_ofReal hh, kruzhkovTransform_iInf]
        have hrange : (Set.range fun u : U ↦
            kruzhkovTransform (boundedReachCost f ΩT ΩS h m (k₀ + 1) (f x₀ u))) =
            Set.range fun u : U ↦ kruzhkovIter f ΩT ΩS h m (k₀ + 1, f x₀ u) := by
          ext r; simp only [Set.mem_range]
          exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [ih (k₀ + 1) (f x₀ u), hu]⟩,
            fun ⟨u, hu⟩ ↦ ⟨u, by rw [← ih (k₀ + 1) (f x₀ u), hu]⟩⟩
        rw [hrange, ← mul_sSup_eq_sSup_mul (Real.exp_pos _)
          ⟨1, by rintro _ ⟨u, rfl⟩; exact (kruzhkovIter_mem_Icc f ΩT ΩS hh m _).2⟩]
      · rw [kruzhkovStepFun_of_notMem hxT hxS]
        have htop : boundedReachCost f ΩT ΩS h (m + 1) k₀ x₀ = ⊤ := by
          rw [boundedReachCost_def]
          refine iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun j ↦
            iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun hreach ↦ ?_
          cases j with
          | zero => exact absurd ((isReachInSteps_zero_iff f ΩT ΩS k₀ x₀ u).mp hreach) hxT
          | succ j' => exact absurd ((isReachInSteps_succ_iff f ΩT ΩS k₀ x₀ u j').mp hreach).1 hxS
        rw [htop, kruzhkovTransform_top]

/-- **Exact Kruzhkov-to-shortest-path equivalence**: for `0 < h` and `[Nonempty U]`, the unique
fixed point `kruzhkovVal` of `kruzhkovOp` equals `kruzhkovTransform (reachCost ...)`. -/
theorem kruzhkovVal_eq_kruzhkovTransform_reachCost [Nonempty U] (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) (k₀ : ℕ) (x₀ : S) :
    kruzhkovVal f ΩT ΩS hh (k₀, x₀) = kruzhkovTransform (reachCost f ΩT ΩS h k₀ x₀) := by
  refine le_antisymm ?_ ?_
  · have hbound : ∀ m : ℕ, kruzhkovIter f ΩT ΩS h m (k₀, x₀) ≤
        kruzhkovTransform (reachCost f ΩT ΩS h k₀ x₀) := fun m ↦ by
      rw [kruzhkovIter_eq_kruzhkovTransform_bounded f ΩT ΩS hh.le m k₀ x₀]
      refine kruzhkovTransform_antitone ?_
      rw [boundedReachCost_def]
      exact le_iInf fun u ↦ le_iInf fun j ↦ le_iInf fun _ ↦ le_iInf fun hj ↦ reachCost_le hj
    have htend := tendsto_kruzhkovIter f ΩT ΩS hh 0 (k₀, x₀)
    simp only [Nat.zero_add] at htend
    exact le_of_tendsto htend (Eventually.of_forall hbound)
  · rw [reachCost_def, kruzhkovTransform_iInf]
    refine csSup_le (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
    rw [← hu]
    dsimp only
    rw [kruzhkovTransform_iInf]
    refine csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦ ?_
    rw [← hj]
    dsimp only
    by_cases hreach : IsReachInSteps f ΩT ΩS k₀ x₀ u j
    · rw [kruzhkovTransform_iInf]
      have hval : kruzhkovTransform ((j : ℝ≥0∞) * ENNReal.ofReal h) ≤
          kruzhkovVal f ΩT ΩS hh (k₀, x₀) := calc
        kruzhkovTransform ((j : ℝ≥0∞) * ENNReal.ofReal h) ≤
            kruzhkovTransform (boundedReachCost f ΩT ΩS h j k₀ x₀) :=
          kruzhkovTransform_antitone (boundedReachCost_le le_rfl hreach)
        _ = kruzhkovIter f ΩT ΩS h j (k₀, x₀) :=
          (kruzhkovIter_eq_kruzhkovTransform_bounded f ΩT ΩS hh.le j k₀ x₀).symm
        _ ≤ kruzhkovVal f ΩT ΩS hh (k₀, x₀) :=
          kruzhkovIter_le_kruzhkovVal f ΩT ΩS hh j (k₀, x₀)
      exact csSup_le ⟨_, hreach, rfl⟩ fun _ ⟨_, hr⟩ ↦ hr ▸ hval
    · rw [iInf_eq_top.mpr fun h1 ↦ absurd h1 hreach, kruzhkovTransform_top]
      exact (kruzhkovVal_mem_Icc f ΩT ΩS hh (k₀, x₀)).1

/-- Inverse equivalence `invKruzhkov (kruzhkovVal ... (k₀, x₀)) = reachCost ... k₀ x₀`. -/
theorem invKruzhkov_kruzhkovVal_eq_reachCost [Nonempty U] (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) (k₀ : ℕ) (x₀ : S) :
    invKruzhkov (kruzhkovVal f ΩT ΩS hh (k₀, x₀)) = reachCost f ΩT ΩS h k₀ x₀ := by
  rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, invKruzhkov_kruzhkovTransform]

end Equivalence

/-! ### Finite-horizon periodic and static-tail reductions -/

section FiniteReductions

variable {S U : Type*}

/-- **General finite-horizon pullback theorem**: if `proj : ℕ → I` intertwines `Nat.succ` with
`next : I → I` and factors `ΩS = ΩS' ∘ proj`, then any fixed point of `kruzhkovIndexedOp next`
pulls back via `proj` to `kruzhkovVal`. -/
theorem kruzhkovIndexedVal_eq_kruzhkovVal [Nonempty U] {I : Type*} (next : I → I) (proj : ℕ → I)
    (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) (ΩS' : I → Set S) {h : ℝ} (hh : 0 < h)
    (v_fin : lp (fun _ : I × S ↦ ℝ) ⊤)
    (hfp : kruzhkovIndexedOp next f ΩT ΩS' h v_fin = v_fin)
    (hnext : ∀ n, proj (n + 1) = next (proj n)) (hdom : ∀ n, ΩS n = ΩS' (proj n))
    (n : ℕ) (x : S) :
    v_fin (proj n, x) = kruzhkovVal f ΩT ΩS hh (n, x) := by
  let w_fun : ℕ × S → ℝ := fun p ↦ v_fin (proj p.1, p.2)
  have hw_mem : Memℓp w_fun ⊤ := memℓp_infty ⟨‖v_fin‖, by
    rintro _ ⟨p, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero v_fin _⟩
  let w : lp (fun _ : ℕ × S ↦ ℝ) ⊤ := ⟨w_fun, hw_mem⟩
  have hfix : kruzhkovOp f ΩT ΩS h w = w := by
    ext ⟨m, y⟩
    have hpt := (congrArg (fun V : lp (fun _ : I × S ↦ ℝ) ⊤ ↦ V (proj m, y)) hfp).symm
    rw [kruzhkovOp_apply]
    change kruzhkovIndexedStep Nat.succ f ΩT ΩS h ⇑w (m, y) = v_fin (proj m, y)
    rw [hpt, kruzhkovIndexedOp_apply, kruzhkovIndexedStep_def, kruzhkovIndexedStep_def]
    classical
    by_cases hyT : y ∈ ΩT
    · simp [hyT]
    · have hdom' : (y ∈ ΩS m) ↔ (y ∈ ΩS' (proj m)) := by rw [hdom m]
      by_cases hyS : y ∈ ΩS m
      · rw [ite_eq_right hyT, ite_eq_left hyS, ite_eq_right hyT, ite_eq_left (hdom'.mp hyS)]
        congr 2; ext r; dsimp only
        refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩ <;>
        · dsimp only [w, w_fun, lp.coe_mk] at hu ⊢; simpa only [hnext m] using hu
      · rw [ite_eq_right hyT, ite_eq_right hyS, ite_eq_right hyT,
          ite_eq_right fun hm ↦ hyS (hdom'.mpr hm)]
  exact congrArg (fun V : lp (fun _ : ℕ × S ↦ ℝ) ⊤ ↦ V (n, x))
    (kruzhkovVal_eq_of_isFixedPt f ΩT ΩS hh hfix)

/-- Periodic Kruzhkov DP operator on `lp (fun _ : Fin K × S ↦ ℝ) ⊤` (for `0 < K`) wrapping
time `k ↦ (k + 1) % K`. -/
noncomputable def kruzhkovPeriodicStepOp [Nonempty U] {K : ℕ} (hK : 0 < K) (f : S → U → S)
    (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) :
    lp (fun _ : Fin K × S ↦ ℝ) ⊤ → lp (fun _ : Fin K × S ↦ ℝ) ⊤ :=
  kruzhkovIndexedOp (fun k : Fin K ↦ ⟨(k.val + 1) % K, Nat.mod_lt _ hK⟩) f ΩT
    (fun k : Fin K ↦ ΩS k.val) h

/-- Pointwise evaluation of `Dynamics.kruzhkovPeriodicStepOp`. -/
@[simp, grind =]
lemma kruzhkovPeriodicStepOp_apply [Nonempty U] {K : ℕ} (hK : 0 < K) (f : S → U → S)
    (ΩT : Set S) (ΩS : ℕ → Set S) (h : ℝ) (V : lp (fun _ : Fin K × S ↦ ℝ) ⊤)
    (p : Fin K × S) :
    kruzhkovPeriodicStepOp hK f ΩT ΩS h V p =
      kruzhkovIndexedStep (fun k : Fin K ↦ ⟨(k.val + 1) % K, Nat.mod_lt _ hK⟩) f ΩT
        (fun k : Fin K ↦ ΩS k.val) h ⇑V p := rfl

/-- Banach contraction property `ContractingWith (Real.toNNReal (Real.exp (-h)))` for
`Dynamics.kruzhkovPeriodicStepOp` when `0 < h`. -/
theorem contractingWith_kruzhkovPeriodicStepOp [Nonempty U] {K : ℕ} (hK : 0 < K)
    (f : S → U → S) (ΩT : Set S) (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) :
    ContractingWith (Real.toNNReal (Real.exp (-h))) (kruzhkovPeriodicStepOp hK f ΩT ΩS h) :=
  contractingWith_kruzhkovIndexedOp (fun k : Fin K ↦ ⟨(k.val + 1) % K, Nat.mod_lt _ hK⟩) f ΩT
    (fun k : Fin K ↦ ΩS k.val) hh

/-- Unique fixed point of `Dynamics.kruzhkovPeriodicStepOp` on `lp (fun _ : Fin K × S ↦ ℝ) ⊤`. -/
noncomputable def kruzhkovPeriodicVal [Nonempty U] {K : ℕ} (hK : 0 < K) (f : S → U → S)
    (ΩT : Set S) (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) : lp (fun _ : Fin K × S ↦ ℝ) ⊤ :=
  (contractingWith_kruzhkovPeriodicStepOp hK f ΩT ΩS hh).fixedPoint
    (kruzhkovPeriodicStepOp hK f ΩT ΩS h)

/-- Fixed-point equation for `Dynamics.kruzhkovPeriodicVal`. -/
theorem kruzhkovPeriodicVal_isFixedPt [Nonempty U] {K : ℕ} (hK : 0 < K) (f : S → U → S)
    (ΩT : Set S) (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) :
    kruzhkovPeriodicStepOp hK f ΩT ΩS h (kruzhkovPeriodicVal hK f ΩT ΩS hh) =
      kruzhkovPeriodicVal hK f ΩT ΩS hh :=
  (contractingWith_kruzhkovPeriodicStepOp hK f ΩT ΩS hh).fixedPoint_isFixedPt

private lemma periodic_domain_eq {K : ℕ} {ΩS : ℕ → Set S}
    (hper : ∀ k, ΩS (k + K) = ΩS k) (n : ℕ) : ΩS n = ΩS (n % K) := by
  have hmul : ∀ q r : ℕ, ΩS (r + q * K) = ΩS r := fun q r ↦ by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n K, Nat.mul_comm]
  exact hmul (n / K) (n % K)

/-- **Periodic reduction theorem**: if `ΩS (k + K) = ΩS k` for all `k : ℕ`, then the finite-horizon
periodic fixed point `kruzhkovPeriodicVal` equals `kruzhkovVal` at `(k.val, x)`. -/
theorem kruzhkovPeriodicVal_eq_kruzhkovVal [Nonempty U] {K : ℕ} (hK : 0 < K) (f : S → U → S)
    (ΩT : Set S) (ΩS : ℕ → Set S) (hper : ∀ k, ΩS (k + K) = ΩS k) {h : ℝ} (hh : 0 < h)
    (k : Fin K) (x : S) :
    kruzhkovPeriodicVal hK f ΩT ΩS hh (k, x) = kruzhkovVal f ΩT ΩS hh (k.val, x) := by
  have heq := kruzhkovIndexedVal_eq_kruzhkovVal
    (fun i : Fin K ↦ ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩) (fun n ↦ ⟨n % K, Nat.mod_lt n hK⟩)
    f ΩT ΩS (fun i : Fin K ↦ ΩS i.val) hh (kruzhkovPeriodicVal hK f ΩT ΩS hh)
    (kruzhkovPeriodicVal_isFixedPt hK f ΩT ΩS hh) (fun n ↦ by ext; simp [Nat.mod_add_mod])
    (fun n ↦ periodic_domain_eq hper n) k.val x
  simpa only [Fin.eta, Nat.mod_eq_of_lt k.isLt] using heq

/-- Static-after-`K` Kruzhkov DP operator on `lp (fun _ : Fin (K + 1) × S ↦ ℝ) ⊤` mapping
`k < K ↦ k + 1` and clamping `K ↦ K`. -/
noncomputable def kruzhkovStaticStepOp [Nonempty U] (K : ℕ) (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) (h : ℝ) :
    lp (fun _ : Fin (K + 1) × S ↦ ℝ) ⊤ → lp (fun _ : Fin (K + 1) × S ↦ ℝ) ⊤ :=
  kruzhkovIndexedOp
    (fun k : Fin (K + 1) ↦ ⟨min (k.val + 1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    f ΩT (fun k : Fin (K + 1) ↦ ΩS k.val) h

/-- Pointwise evaluation of `Dynamics.kruzhkovStaticStepOp`. -/
@[simp, grind =]
lemma kruzhkovStaticStepOp_apply [Nonempty U] (K : ℕ) (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) (h : ℝ) (V : lp (fun _ : Fin (K + 1) × S ↦ ℝ) ⊤)
    (p : Fin (K + 1) × S) :
    kruzhkovStaticStepOp K f ΩT ΩS h V p =
      kruzhkovIndexedStep
        (fun k : Fin (K + 1) ↦ ⟨min (k.val + 1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩)
        f ΩT (fun k : Fin (K + 1) ↦ ΩS k.val) h ⇑V p := rfl

/-- Banach contraction property `ContractingWith (Real.toNNReal (Real.exp (-h)))` for
`Dynamics.kruzhkovStaticStepOp` when `0 < h`. -/
theorem contractingWith_kruzhkovStaticStepOp [Nonempty U] (K : ℕ) (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) :
    ContractingWith (Real.toNNReal (Real.exp (-h))) (kruzhkovStaticStepOp K f ΩT ΩS h) :=
  contractingWith_kruzhkovIndexedOp
    (fun k : Fin (K + 1) ↦ ⟨min (k.val + 1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    f ΩT (fun k : Fin (K + 1) ↦ ΩS k.val) hh

/-- Unique fixed point of `Dynamics.kruzhkovStaticStepOp` on `lp (fun _ : Fin (K + 1) × S ↦ ℝ) ⊤`.
-/
noncomputable def kruzhkovStaticVal [Nonempty U] (K : ℕ) (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) : lp (fun _ : Fin (K + 1) × S ↦ ℝ) ⊤ :=
  (contractingWith_kruzhkovStaticStepOp K f ΩT ΩS hh).fixedPoint
    (kruzhkovStaticStepOp K f ΩT ΩS h)

/-- Fixed-point equation for `Dynamics.kruzhkovStaticVal`. -/
theorem kruzhkovStaticVal_isFixedPt [Nonempty U] (K : ℕ) (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) {h : ℝ} (hh : 0 < h) :
    kruzhkovStaticStepOp K f ΩT ΩS h (kruzhkovStaticVal K f ΩT ΩS hh) =
      kruzhkovStaticVal K f ΩT ΩS hh :=
  (contractingWith_kruzhkovStaticStepOp K f ΩT ΩS hh).fixedPoint_isFixedPt

/-- **Static-tail reduction theorem**: if `ΩS k = ΩS K` for all `k ≥ K`, then the finite-horizon
static-tail fixed point `kruzhkovStaticVal` equals `kruzhkovVal` at `(k.val, x)`. -/
theorem kruzhkovStaticVal_eq_kruzhkovVal [Nonempty U] (K : ℕ) (f : S → U → S) (ΩT : Set S)
    (ΩS : ℕ → Set S) (hstat : ∀ k ≥ K, ΩS k = ΩS K) {h : ℝ} (hh : 0 < h)
    (k : Fin (K + 1)) (x : S) :
    kruzhkovStaticVal K f ΩT ΩS hh (k, x) = kruzhkovVal f ΩT ΩS hh (k.val, x) := by
  have heq := kruzhkovIndexedVal_eq_kruzhkovVal
    (fun i : Fin (K + 1) ↦ ⟨min (i.val + 1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    (fun n ↦ ⟨min n K, Nat.lt_succ_of_le (min_le_right n K)⟩) f ΩT ΩS
    (fun i : Fin (K + 1) ↦ ΩS i.val) hh (kruzhkovStaticVal K f ΩT ΩS hh)
    (kruzhkovStaticVal_isFixedPt K f ΩT ΩS hh) (fun n ↦ by ext; dsimp; omega)
    (fun n ↦ by
      dsimp only
      rcases le_total n K with hnK | hKn
      · rw [min_eq_left hnK]
      · rw [min_eq_right hKn, hstat n hKn]) k.val x
  have hkmin : min k.val K = k.val := min_eq_left (Nat.lt_succ_iff.mp k.isLt)
  simpa only [hkmin, Fin.eta] using heq

end FiniteReductions

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma oneD_reach_not_one {u : ℕ → Set.Icc (-1 : ℝ) 1} :
    5 / 2 + (u 0).val ∉ { x : ℝ | ‖x‖ ≤ 1 } := by
  have hu := (u 0).property.1
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, not_le]
  linarith [le_abs_self (5 / 2 + (u 0).val)]

/-- Concrete 1D positive reach-avoid witness on `S = ℝ`, `U = [-1, 1]`, `h = 1`, target
`ΩT = { x | ‖x‖ ≤ 1 }`, and free domain `ΩS _ = (1, 3)`: exhibits target (`0` steps, value `1`),
1-step reach (`3 / 2`, cost `1`, value `e⁻¹`), 2-step reach (`5 / 2`, cost `2`, value `e⁻²`), and
obstacle (`4`, cost `⊤`, value `0`). -/
theorem reachAvoid1D_kruzhkov_witness :
    let U := Set.Icc (-1 : ℝ) 1
    let f : ℝ → U → ℝ := fun x u ↦ x + u.val
    let ΩT : Set ℝ := { x : ℝ | ‖x‖ ≤ 1 }
    let ΩS : ℕ → Set ℝ := fun _ ↦ Set.Ioo 1 3
    have : Nonempty U := ⟨⟨0, by norm_num, by norm_num⟩⟩
    reachCost f ΩT ΩS 1 0 0 = 0 ∧
      kruzhkovVal f ΩT ΩS zero_lt_one (0, 0) = 1 ∧
      reachCost f ΩT ΩS 1 0 (3 / 2) = 1 ∧
      kruzhkovVal f ΩT ΩS zero_lt_one (0, 3 / 2) = Real.exp (-1) ∧
      reachCost f ΩT ΩS 1 0 (5 / 2) = 2 ∧
      kruzhkovVal f ΩT ΩS zero_lt_one (0, 5 / 2) = Real.exp (-2) ∧
      reachCost f ΩT ΩS 1 0 4 = ⊤ ∧
      kruzhkovVal f ΩT ΩS zero_lt_one (0, 4) = 0 := by
  intro U f ΩT ΩS
  have : Nonempty U := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let uNeg1 : U := ⟨-1, by norm_num, by norm_num⟩
  have hr0 : reachCost f ΩT ΩS 1 0 0 = 0 := reachCost_of_mem_target f ΩT ΩS 1 0 (by simp [ΩT])
  have hv0 : kruzhkovVal f ΩT ΩS zero_lt_one (0, 0) = 1 := by
    rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, hr0, kruzhkovTransform_zero]
  have hr32 : reachCost f ΩT ΩS 1 0 (3 / 2) = 1 := by
    refine le_antisymm ?_ ?_
    · have hreach : IsReachInSteps f ΩT ΩS 0 (3 / 2) (fun _ ↦ uNeg1) 1 := by
        rw [isReachInSteps_succ_iff, isReachInSteps_zero_iff]
        refine ⟨by norm_num [ΩS], ?_⟩
        simp [f, uNeg1, ΩT]; norm_num
      exact (reachCost_le hreach).trans_eq (by simp)
    · rw [reachCost_def]
      refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
      cases m with
      | zero =>
        have h32 : (3 / 2 : ℝ) ∉ ΩT := by
          simp [ΩT, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num
        exact absurd ((isReachInSteps_zero_iff f ΩT ΩS 0 (3 / 2) u).mp hm) h32
      | succ m' => simp
  have hv32 : kruzhkovVal f ΩT ΩS zero_lt_one (0, 3 / 2) = Real.exp (-1) := by
    rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, hr32]
    simpa only [ENNReal.ofReal_one] using kruzhkovTransform_ofReal zero_le_one
  have hr52 : reachCost f ΩT ΩS 1 0 (5 / 2) = 2 := by
    refine le_antisymm ?_ ?_
    · have hreach : IsReachInSteps f ΩT ΩS 0 (5 / 2) (fun _ ↦ uNeg1) 2 := by
        rw [isReachInSteps_succ_iff, isReachInSteps_succ_iff, isReachInSteps_zero_iff]
        refine ⟨by norm_num [ΩS], ⟨by norm_num [f, uNeg1, ΩS], ?_⟩⟩
        simp [f, uNeg1, ΩT]; norm_num
      exact (reachCost_le hreach).trans_eq (by simp)
    · rw [reachCost_def]
      refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
      cases m with
      | zero =>
        have h52 : (5 / 2 : ℝ) ∉ ΩT := by
          simp [ΩT, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num
        exact absurd ((isReachInSteps_zero_iff f ΩT ΩS 0 (5 / 2) u).mp hm) h52
      | succ m' =>
        cases m' with
        | zero =>
          have h1 := ((isReachInSteps_succ_iff f ΩT ΩS 0 (5 / 2) u 0).mp hm).2
          rw [isReachInSteps_zero_iff] at h1
          exact absurd h1 (oneD_reach_not_one (u := u))
        | succ m'' =>
          have h2 : (2 : ℝ≥0∞) ≤ ((m'' + 1 + 1 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega : 2 ≤ m'' + 1 + 1)
          simpa only [ENNReal.ofReal_one, mul_one] using h2
  have hv52 : kruzhkovVal f ΩT ΩS zero_lt_one (0, 5 / 2) = Real.exp (-2) := by
    rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, hr52,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, kruzhkovTransform_ofReal (by norm_num)]
  have hr4 : reachCost f ΩT ΩS 1 0 4 = ⊤ :=
    reachCost_of_notMem f ΩT ΩS 1 0 (by simp [ΩT]) (by norm_num [ΩS])
  have hv4 : kruzhkovVal f ΩT ΩS zero_lt_one (0, 4) = 0 := by
    rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, hr4, kruzhkovTransform_top]
  exact ⟨hr0, hv0, hr32, hv32, hr52, hv52, hr4, hv4⟩

/-- **Periodic and static-tail finite-reduction witness**: on `S = ℤ` with `f x _ = x + 1`,
`ΩT = {4}`, and `h = 1`:
1. for the `2`-periodic domain `ΩS_per k = if k % 2 = 0 then {0, 2} else {1, 3}`,
   `kruzhkovPeriodicVal` agrees with `kruzhkovVal`, taking value `e⁻⁴` at `(0, 0)` and `0` at
   `(1, 0)`;
2. for the static-after-`2` domain `ΩS_stat k = if k < 2 then ∅ else {0, 1, 2, 3}`,
   `kruzhkovStaticVal` agrees with `kruzhkovVal`, taking value `0` at `(0, 0)` and `e⁻⁴` at
   `(2, 0)`. -/
theorem periodic_and_static_kruzhkov_witness :
    let f : ℤ → Unit → ℤ := fun x _ ↦ x + 1
    let ΩT : Set ℤ := {4}
    let ΩS_per : ℕ → Set ℤ := fun k ↦ if k % 2 = 0 then {0, 2} else {1, 3}
    let ΩS_stat : ℕ → Set ℤ := fun k ↦ if k < 2 then ∅ else {0, 1, 2, 3}
    have h2 : 0 < (2 : ℕ) := by norm_num
    ΩS_per 0 ≠ ΩS_per 1 ∧
      kruzhkovPeriodicVal h2 f ΩT ΩS_per zero_lt_one (0, 0) = Real.exp (-4) ∧
      kruzhkovVal f ΩT ΩS_per zero_lt_one (0, 0) = Real.exp (-4) ∧
      kruzhkovPeriodicVal h2 f ΩT ΩS_per zero_lt_one (1, 0) = 0 ∧
      ΩS_stat 0 ≠ ΩS_stat 2 ∧
      kruzhkovStaticVal 2 f ΩT ΩS_stat zero_lt_one (0, 0) = 0 ∧
      kruzhkovStaticVal 2 f ΩT ΩS_stat zero_lt_one (2, 0) = Real.exp (-4) ∧
      kruzhkovVal f ΩT ΩS_stat zero_lt_one (2, 0) = Real.exp (-4) := by
  intro f ΩT ΩS_per ΩS_stat
  have h2 : 0 < (2 : ℕ) := by norm_num
  have hper : ∀ k, ΩS_per (k + 2) = ΩS_per k := fun k ↦ by simp [ΩS_per]
  have hstat : ∀ k ≥ 2, ΩS_stat k = ΩS_stat 2 := fun k hk ↦ by
    dsimp only [ΩS_stat]; rw [ite_eq_right (not_lt.mpr hk), ite_eq_right (by norm_num)]
  have hroll : ∀ j, stateRollout (fun _ ↦ f) (0 : ℤ) (fun _ ↦ ()) j = (j : ℤ) := fun j ↦ by
    induction j with
    | zero => simp [stateRollout_zero]
    | succ j ih => rw [stateRollout_succ, ih]; simp [f]
  have hne_per : ΩS_per 0 ≠ ΩS_per 1 := by
    intro heq
    have hmem : (0 : ℤ) ∈ ΩS_per 0 := by simp [ΩS_per]
    rw [heq] at hmem; simp [ΩS_per] at hmem
  have hval_per00 : kruzhkovVal f ΩT ΩS_per zero_lt_one (0, 0) = Real.exp (-4) := by
    have hr : reachCost f ΩT ΩS_per 1 0 0 = 4 := by
      refine le_antisymm ?_ ?_
      · have hreach : IsReachInSteps f ΩT ΩS_per 0 0 (fun _ ↦ ()) 4 := by
          rw [isReachInSteps_succ_iff, isReachInSteps_succ_iff, isReachInSteps_succ_iff,
            isReachInSteps_succ_iff, isReachInSteps_zero_iff]
          exact ⟨by simp [ΩS_per], ⟨by simp [f, ΩS_per], ⟨by simp [f, ΩS_per],
            ⟨by simp [f, ΩS_per], by norm_num [f, ΩT]⟩⟩⟩⟩
        simpa using reachCost_le (h := 1) hreach
      · rw [reachCost_def]
        refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
        have hroll_u : ∀ j, stateRollout (fun _ ↦ f) (0 : ℤ) u j = (j : ℤ) := fun j ↦ by
          induction j with
          | zero => simp [stateRollout_zero]
          | succ j ih => rw [stateRollout_succ, ih]; simp [f]
        have htar : (m : ℤ) = 4 := by
          have := ((isReachInSteps_iff f ΩT ΩS_per 0 0 u m).mp hm).2
          rwa [hroll_u m, Set.mem_singleton_iff] at this
        have hm4 : m = 4 := by omega
        subst hm4; simp
    rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, hr,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, kruzhkovTransform_ofReal (by norm_num)]
  have hper_00 : kruzhkovPeriodicVal h2 f ΩT ΩS_per zero_lt_one (0, 0) = Real.exp (-4) := by
    rw [kruzhkovPeriodicVal_eq_kruzhkovVal h2 f ΩT ΩS_per hper zero_lt_one 0 0]; exact hval_per00
  have hper_10 : kruzhkovPeriodicVal h2 f ΩT ΩS_per zero_lt_one (1, 0) = 0 := by
    rw [kruzhkovPeriodicVal_eq_kruzhkovVal h2 f ΩT ΩS_per hper zero_lt_one 1 0,
      Fin.val_one, kruzhkovVal_eq_kruzhkovTransform_reachCost,
      reachCost_of_notMem f ΩT ΩS_per 1 1 (by norm_num [ΩT]) (by simp [ΩS_per]),
      kruzhkovTransform_top]
  have hne_stat : ΩS_stat 0 ≠ ΩS_stat 2 := by
    intro heq
    have hmem : (0 : ℤ) ∈ ΩS_stat 2 := by simp [ΩS_stat]
    rw [← heq] at hmem; simp [ΩS_stat] at hmem
  have hstat_00 : kruzhkovStaticVal 2 f ΩT ΩS_stat zero_lt_one (0, 0) = 0 := by
    rw [kruzhkovStaticVal_eq_kruzhkovVal 2 f ΩT ΩS_stat hstat zero_lt_one 0 0,
      Fin.val_zero, kruzhkovVal_eq_kruzhkovTransform_reachCost,
      reachCost_of_notMem f ΩT ΩS_stat 1 0 (by norm_num [ΩT]) (by simp [ΩS_stat]),
      kruzhkovTransform_top]
  have hval_stat20 : kruzhkovVal f ΩT ΩS_stat zero_lt_one (2, 0) = Real.exp (-4) := by
    have hr : reachCost f ΩT ΩS_stat 1 2 0 = 4 := by
      refine le_antisymm ?_ ?_
      · have hreach : IsReachInSteps f ΩT ΩS_stat 2 0 (fun _ ↦ ()) 4 := by
          rw [isReachInSteps_iff, hroll 4]
          refine ⟨fun j hj ↦ ?_, by norm_num [ΩT]⟩
          rw [hroll j]
          have hge : ¬ 2 + j < 2 := by omega
          simp only [ΩS_stat, hge, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        simpa using reachCost_le (h := 1) hreach
      · rw [reachCost_def]
        refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
        have hroll_u : ∀ j, stateRollout (fun _ ↦ f) (0 : ℤ) u j = (j : ℤ) := fun j ↦ by
          induction j with
          | zero => simp [stateRollout_zero]
          | succ j ih => rw [stateRollout_succ, ih]; simp [f]
        have htar : (m : ℤ) = 4 := by
          have := ((isReachInSteps_iff f ΩT ΩS_stat 2 0 u m).mp hm).2
          rwa [hroll_u m, Set.mem_singleton_iff] at this
        have hm4 : m = 4 := by omega
        subst hm4; simp
    rw [kruzhkovVal_eq_kruzhkovTransform_reachCost, hr,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, kruzhkovTransform_ofReal (by norm_num)]
  have hstat_20 : kruzhkovStaticVal 2 f ΩT ΩS_stat zero_lt_one (2, 0) = Real.exp (-4) := by
    rw [kruzhkovStaticVal_eq_kruzhkovVal 2 f ΩT ΩS_stat hstat zero_lt_one 2 0]; exact hval_stat20
  exact ⟨hne_per, hper_00, hval_per00, hper_10, hne_stat, hstat_00, hstat_20, hval_stat20⟩

end Witnesses

end Dynamics
