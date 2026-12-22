module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Conservative Rate Matrices, Gillespie Path Space, and Non-Explosive Jump Kernels

Canonical rate-matrix and Gillespie path-space foundations for continuous-time Markov jump
processes on countable state spaces:

1. **Conservative rate matrices and embedded jump kernel**:
   `ProbabilityTheory.IsConservativeRateMatrix`, `ProbabilityTheory.jumpHoldingRate`,
   `ProbabilityTheory.rawEmbeddedJumpMatrix`, `ProbabilityTheory.embeddedJumpMatrix`,
   `ProbabilityTheory.isStochasticMatrix_embeddedJumpMatrix`, and
   `ProbabilityTheory.embeddedJumpKernel`.
2. **Gillespie sample space, non-explosiveness, and jump transition kernel**:
   `ProbabilityTheory.JumpSampleSpace`, `ProbabilityTheory.jumpHoldingTime`,
   `ProbabilityTheory.jumpSampleEpoch`, `ProbabilityTheory.jumpExplosionTime`,
   `ProbabilityTheory.jumpProcessState`, `ProbabilityTheory.jumpSampleLaw`,
   `ProbabilityTheory.IsNonExplosive`, `ProbabilityTheory.isNonExplosive_of_bdd`, joint and
   marginal measurability of `jumpProcessState`, and `ProbabilityTheory.jumpTransitionKernel`.

## Main declarations

* `ProbabilityTheory.IsConservativeRateMatrix`, `ProbabilityTheory.isConservativeRateMatrix_iff`,
  `ProbabilityTheory.jumpHoldingRate`, `ProbabilityTheory.jumpHoldingRate_def`,
  `ProbabilityTheory.tsum_offDiag_eq_jumpHoldingRate`, `ProbabilityTheory.jumpHoldingRate_nonneg`,
  `ProbabilityTheory.le_jumpHoldingRate_of_ne`, `ProbabilityTheory.rawEmbeddedJumpMatrix`,
  `ProbabilityTheory.rawEmbeddedJumpMatrix_def`, `ProbabilityTheory.embeddedJumpMatrix`,
  `ProbabilityTheory.embeddedJumpMatrix_def`, `ProbabilityTheory.embeddedJumpMatrix_eq_raw_of_pos`,
  `ProbabilityTheory.mul_embeddedJumpMatrix_eq`,
  `ProbabilityTheory.isStochasticMatrix_embeddedJumpMatrix`,
  `ProbabilityTheory.embeddedJumpKernel`, `ProbabilityTheory.embeddedJumpKernel_def`,
  `ProbabilityTheory.embeddedJumpKernel_apply_singleton`.
* `ProbabilityTheory.JumpSampleSpace`, `ProbabilityTheory.jumpHoldingTime`,
  `ProbabilityTheory.jumpHoldingTime_def`, `ProbabilityTheory.jumpSampleEpoch`,
  `ProbabilityTheory.jumpSampleEpoch_def`, `ProbabilityTheory.jumpSampleEpoch_zero`,
  `ProbabilityTheory.jumpSampleEpoch_succ`, `ProbabilityTheory.jumpSampleEpoch_mono`,
  `ProbabilityTheory.jumpExplosionTime`, `ProbabilityTheory.jumpExplosionTime_def`,
  `ProbabilityTheory.jumpExplosionTime_eq_iSup_jumpSampleEpoch`,
  `ProbabilityTheory.jumpProcessState`,
  `ProbabilityTheory.jumpProcessState_of_neg`, `ProbabilityTheory.jumpProcessState_eq_of_mem_Ico`,
  `ProbabilityTheory.jumpProcessState_of_jumpExplosionTime_le`,
  `ProbabilityTheory.measurable_jumpCoord`, `ProbabilityTheory.measurable_jumpClock`,
  `ProbabilityTheory.measurable_jumpHoldingTime`, `ProbabilityTheory.measurable_jumpSampleEpoch`,
  `ProbabilityTheory.measurable_jumpExplosionTime`, `ProbabilityTheory.jumpSampleLaw`,
  `ProbabilityTheory.jumpSampleLaw_def`, `ProbabilityTheory.isProbabilityMeasure_infinitePi_expOne`,
  `ProbabilityTheory.IsNonExplosive`, `ProbabilityTheory.isNonExplosive_def`,
  `ProbabilityTheory.isNonExplosive_iff`, `ProbabilityTheory.isNonExplosive_of_bdd`,
  `ProbabilityTheory.ae_jumpSampleLaw_clock_pos`, `ProbabilityTheory.ae_jumpSampleLaw_coord_zero`,
  `ProbabilityTheory.measurable_jumpProcessState`,
  `ProbabilityTheory.measurable_jumpProcessState_left`,
  `ProbabilityTheory.measurable_jumpProcessState_right`, `ProbabilityTheory.jumpTransitionKernel`,
  `ProbabilityTheory.jumpTransitionKernel_def`,
  `ProbabilityTheory.jumpTransitionKernel_apply_of_nonpos`,
  `ProbabilityTheory.jumpTransitionKernel_apply_of_pos`,
  `ProbabilityTheory.jumpTransitionKernel_zero`.

## References

* Peter W. Glynn, Zeyu Zheng, *Approximation of Markov chain expectations and the key role of
  stationary distribution convergence*, arXiv:2505.03168 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Conservative Rate Matrices and Embedded Jump Kernel -/

section ConservativeRateMatrix

variable {S : Type*}

/-- A real matrix `Q : S → S → ℝ` is a **conservative rate matrix** (or conservative `Q`-matrix)
if all off-diagonal entries are nonnegative and every row is summable with row sum equal to `0`. -/
class IsConservativeRateMatrix (Q : S → S → ℝ) : Prop where
  /-- Every off-diagonal rate `Q x y` (`x ≠ y`) is nonnegative. -/
  offDiag_nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  /-- Every row `y ↦ Q x y` is summable. -/
  summable_row : ∀ x, Summable (Q x)
  /-- Every row sums to zero (`∑' y, Q x y = 0`). -/
  tsum_row : ∀ x, ∑' y, Q x y = 0

private lemma summable_iff_summable_ne (f : S → ℝ) (x : S) :
    Summable f ↔ Summable (fun y : {y // y ≠ x} ↦ f y) := by
  refine ⟨fun hf ↦ hf.comp_injective Subtype.val_injective, fun hf ↦ ?_⟩
  have hind : Summable ({y : S | y ≠ x}.indicator f) :=
    (summable_subtype_iff_indicator (s := {y : S | y ≠ x})).mp hf
  have hfin : Summable (({x} : Set S).indicator f) :=
    summable_of_ne_finset_zero (s := {x}) fun y hy ↦ by
      simp only [Finset.mem_singleton] at hy
      exact Set.indicator_of_notMem hy f
  have heq : f = {y : S | y ≠ x}.indicator f + ({x} : Set S).indicator f := by
    ext y; by_cases hy : y = x <;> simp [hy]
  rw [heq]
  exact hind.add hfin

/-- Characterization of `IsConservativeRateMatrix` in terms of off-diagonal nonnegativity,
off-diagonal row summability, and zero total row sum. -/
theorem isConservativeRateMatrix_iff {Q : S → S → ℝ} :
    IsConservativeRateMatrix Q ↔
      (∀ x y, x ≠ y → 0 ≤ Q x y) ∧
        (∀ x, Summable (fun y : {y // y ≠ x} ↦ Q x y)) ∧
        (∀ x, ∑' y, Q x y = 0) :=
  ⟨fun h ↦ ⟨h.offDiag_nonneg, fun x ↦ (summable_iff_summable_ne _ x).mp (h.summable_row x),
      h.tsum_row⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x ↦ (summable_iff_summable_ne _ x).mpr (h2 x), h3⟩⟩

/-- Total holding (departure) rate `q(x) = -Q(x, x)` out of state `x : S`. -/
def jumpHoldingRate (Q : S → S → ℝ) (x : S) : ℝ := -Q x x

/-- Definitional unfolding of `ProbabilityTheory.jumpHoldingRate`. -/
theorem jumpHoldingRate_def (Q : S → S → ℝ) (x : S) : jumpHoldingRate Q x = -Q x x := rfl

/-- For a conservative rate matrix `Q`, the off-diagonal sum `∑' y : {y // y ≠ x}, Q x y` equals
`jumpHoldingRate Q x`. -/
theorem tsum_offDiag_eq_jumpHoldingRate (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (x : S) :
    (∑' y : {y // y ≠ x}, Q x y) = jumpHoldingRate Q x := by
  classical
  have hsum := IsConservativeRateMatrix.summable_row (Q := Q) x
  have hrow := IsConservativeRateMatrix.tsum_row (Q := Q) x
  rw [Summable.tsum_eq_add_tsum_ite hsum x] at hrow
  have hsub : (∑' y : {y // y ≠ x}, Q x y) = ∑' y, if y = x then 0 else Q x y := by
    change (∑' y : ({y : S | y ≠ x} : Set S), Q x y) = _
    rw [tsum_subtype {y : S | y ≠ x} (Q x)]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y = x <;> simp [hy]
  rw [hsub, jumpHoldingRate_def]
  linarith

/-- Every holding rate `jumpHoldingRate Q x` of a conservative rate matrix is nonnegative. -/
theorem jumpHoldingRate_nonneg (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (x : S) :
    0 ≤ jumpHoldingRate Q x := by
  rw [← tsum_offDiag_eq_jumpHoldingRate Q x]
  exact tsum_nonneg fun y ↦ IsConservativeRateMatrix.offDiag_nonneg x y.val y.property.symm

/-- Each off-diagonal transition rate `Q x y` (`x ≠ y`) is bounded by `jumpHoldingRate Q x`. -/
theorem le_jumpHoldingRate_of_ne (Q : S → S → ℝ) [IsConservativeRateMatrix Q] {x y : S}
    (hxy : x ≠ y) : Q x y ≤ jumpHoldingRate Q x := by
  rw [← tsum_offDiag_eq_jumpHoldingRate Q x]
  have hsum : Summable (fun z : {z // z ≠ x} ↦ Q x z) :=
    (IsConservativeRateMatrix.summable_row x).comp_injective Subtype.val_injective
  exact Summable.le_tsum hsum ⟨y, hxy.symm⟩ fun z _ ↦
    IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm

/-- Raw off-diagonal jump ratio matrix `Q(x, y) / q(x)` (`0` on the diagonal). -/
def rawEmbeddedJumpMatrix (Q : S → S → ℝ) (x y : S) : ℝ := by
  classical
  exact if y = x then 0 else Q x y / jumpHoldingRate Q x

/-- Definitional unfolding of `ProbabilityTheory.rawEmbeddedJumpMatrix`. -/
theorem rawEmbeddedJumpMatrix_def (Q : S → S → ℝ) (x y : S) [Decidable (y = x)] :
    rawEmbeddedJumpMatrix Q x y = if y = x then 0 else Q x y / jumpHoldingRate Q x := by
  rw [rawEmbeddedJumpMatrix]; convert rfl

/-- Canonical embedded jump transition matrix of `Q`, equal to `rawEmbeddedJumpMatrix Q x y` at
non-absorbing states (`jumpHoldingRate Q x ≠ 0`) and the self-loop `𝟙_{y = x}` at absorbing states
(`jumpHoldingRate Q x = 0`). -/
def embeddedJumpMatrix (Q : S → S → ℝ) (x y : S) : ℝ := by
  classical
  exact if jumpHoldingRate Q x = 0 then (if y = x then 1 else 0) else rawEmbeddedJumpMatrix Q x y

/-- Definitional unfolding of `ProbabilityTheory.embeddedJumpMatrix`. -/
theorem embeddedJumpMatrix_def (Q : S → S → ℝ) (x y : S) [Decidable (y = x)] :
    embeddedJumpMatrix Q x y =
      if jumpHoldingRate Q x = 0 then (if y = x then 1 else 0)
      else rawEmbeddedJumpMatrix Q x y := by
  rw [embeddedJumpMatrix]; split_ifs <;> rfl

/-- When `0 < jumpHoldingRate Q x`, `embeddedJumpMatrix Q x y` agrees with
`rawEmbeddedJumpMatrix Q x y`. -/
theorem embeddedJumpMatrix_eq_raw_of_pos (Q : S → S → ℝ) {x : S} (hx : 0 < jumpHoldingRate Q x)
    (y : S) : embeddedJumpMatrix Q x y = rawEmbeddedJumpMatrix Q x y := by
  classical
  rw [embeddedJumpMatrix_def, ite_eq_right hx.ne']

/-- Scaling `embeddedJumpMatrix Q x y` by `jumpHoldingRate Q x` recovers `0` on the diagonal and
`Q x y` off the diagonal. -/
theorem mul_embeddedJumpMatrix_eq (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (x y : S)
    [Decidable (y = x)] :
    jumpHoldingRate Q x * embeddedJumpMatrix Q x y = if y = x then 0 else Q x y := by
  by_cases hq : jumpHoldingRate Q x = 0
  · rw [hq, zero_mul]
    split_ifs with hyx
    · rfl
    · symm
      exact le_antisymm
        ((le_jumpHoldingRate_of_ne Q (Ne.symm hyx)).trans_eq hq)
        (IsConservativeRateMatrix.offDiag_nonneg x y (Ne.symm hyx))
  · have hpos : 0 < jumpHoldingRate Q x :=
      lt_of_le_of_ne (jumpHoldingRate_nonneg Q x) (Ne.symm hq)
    rw [embeddedJumpMatrix_eq_raw_of_pos Q hpos, rawEmbeddedJumpMatrix_def]
    split_ifs with hyx
    · exact mul_zero _
    · exact mul_div_cancel₀ _ hq

/-- For a conservative rate matrix `Q`, `embeddedJumpMatrix Q` is a row-stochastic matrix. -/
theorem isStochasticMatrix_embeddedJumpMatrix (Q : S → S → ℝ) [IsConservativeRateMatrix Q] :
    Kernel.IsStochasticMatrix (embeddedJumpMatrix Q) := by
  classical
  rw [Kernel.isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [embeddedJumpMatrix_def, rawEmbeddedJumpMatrix_def]
    split_ifs with hq hyx hyx
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (IsConservativeRateMatrix.offDiag_nonneg x y (Ne.symm hyx))
        (jumpHoldingRate_nonneg Q x)
  · by_cases hq : jumpHoldingRate Q x = 0
    · have hrow : embeddedJumpMatrix Q x = fun y ↦ if y = x then 1 else 0 := by
        ext y; simp [embeddedJumpMatrix_def, hq]
      rw [hrow]
      exact ⟨summable_of_ne_finset_zero (s := {x}) (by simp), tsum_ite_eq x 1⟩
    · have hpos : 0 < jumpHoldingRate Q x :=
        lt_of_le_of_ne (jumpHoldingRate_nonneg Q x) (Ne.symm hq)
      have hrow : embeddedJumpMatrix Q x =
          fun y ↦ ({z : S | z ≠ x}.indicator (Q x) y) / jumpHoldingRate Q x := by
        ext y
        rw [embeddedJumpMatrix_eq_raw_of_pos Q hpos, rawEmbeddedJumpMatrix_def]
        by_cases hyx : y = x <;> simp [hyx]
      rw [hrow]
      have hsub_sum : Summable (fun z : ({z : S | z ≠ x} : Set S) ↦ Q x z) :=
        (IsConservativeRateMatrix.summable_row x).comp_injective Subtype.val_injective
      have hsum_ind : Summable ({z : S | z ≠ x}.indicator (Q x)) :=
        (summable_subtype_iff_indicator (s := {z : S | z ≠ x})).mp hsub_sum
      refine ⟨hsum_ind.div_const _, ?_⟩
      rw [tsum_div_const, ← tsum_subtype {z : S | z ≠ x} (Q x)]
      change (∑' z : {z // z ≠ x}, Q x z) / jumpHoldingRate Q x = 1
      rw [tsum_offDiag_eq_jumpHoldingRate Q x, div_self hq]

end ConservativeRateMatrix

section EmbeddedJumpKernel

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Embedded discrete-time Markov transition kernel associated to a rate matrix `Q : S → S → ℝ` on
a countable measurable state space. -/
def embeddedJumpKernel (Q : S → S → ℝ) : Kernel S S :=
  Kernel.transitionKernelOfMatrix (embeddedJumpMatrix Q)

/-- Definitional unfolding of `ProbabilityTheory.embeddedJumpKernel`. -/
theorem embeddedJumpKernel_def (Q : S → S → ℝ) :
    embeddedJumpKernel Q = Kernel.transitionKernelOfMatrix (embeddedJumpMatrix Q) := rfl

@[simp, grind =]
theorem embeddedJumpKernel_apply_singleton (Q : S → S → ℝ) (x y : S) :
    embeddedJumpKernel Q x {y} = ENNReal.ofReal (embeddedJumpMatrix Q x y) :=
  Kernel.transitionKernelOfMatrix_apply_singleton (embeddedJumpMatrix Q) x y

/-- For a conservative rate matrix `Q`, `embeddedJumpKernel Q` is a Markov transition kernel. -/
instance instIsMarkovKernelEmbeddedJumpKernel (Q : S → S → ℝ) [IsConservativeRateMatrix Q] :
    IsMarkovKernel (embeddedJumpKernel Q) :=
  Kernel.isMarkovKernel_transitionKernelOfMatrix (isStochasticMatrix_embeddedJumpMatrix Q)

end EmbeddedJumpKernel

/-! ### 2. Canonical Gillespie Path Space, Non-Explosiveness, and Transition Kernel -/

/-- Canonical Gillespie sample space `(ℕ → S) × (ℕ → ℝ)` pairing embedded state trajectories with
unit-rate exponential clock sequences. -/
@[reducible] def JumpSampleSpace (S : Type*) : Type _ := (ℕ → S) × (ℕ → ℝ)

section PathFunctions

variable {S : Type*}

/-- Extended holding duration at step `i : ℕ` on the Gillespie path space: `⊤` when
`jumpHoldingRate Q (ω.1 i) ≤ 0`, and `ENNReal.ofReal (ω.2 i / jumpHoldingRate Q (ω.1 i))`
otherwise. -/
def jumpHoldingTime (Q : S → S → ℝ) (ω : JumpSampleSpace S) (i : ℕ) : ℝ≥0∞ :=
  if jumpHoldingRate Q (ω.1 i) ≤ 0 then ⊤ else ENNReal.ofReal (ω.2 i / jumpHoldingRate Q (ω.1 i))

/-- Definitional unfolding of `ProbabilityTheory.jumpHoldingTime`. -/
theorem jumpHoldingTime_def (Q : S → S → ℝ) (ω : JumpSampleSpace S) (i : ℕ) :
    jumpHoldingTime Q ω i =
      if jumpHoldingRate Q (ω.1 i) ≤ 0 then ⊤
      else ENNReal.ofReal (ω.2 i / jumpHoldingRate Q (ω.1 i)) := rfl

/-- The `m`-th jump epoch `J_m(ω) = ∑ i ∈ Finset.range m, jumpHoldingTime Q ω i` in `ℝ≥0∞`. -/
def jumpSampleEpoch (Q : S → S → ℝ) (ω : JumpSampleSpace S) (m : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range m, jumpHoldingTime Q ω i

/-- Definitional unfolding of `ProbabilityTheory.jumpSampleEpoch`. -/
theorem jumpSampleEpoch_def (Q : S → S → ℝ) (ω : JumpSampleSpace S) (m : ℕ) :
    jumpSampleEpoch Q ω m = ∑ i ∈ Finset.range m, jumpHoldingTime Q ω i := rfl

@[simp, grind =]
theorem jumpSampleEpoch_zero (Q : S → S →
    ℝ) (ω : JumpSampleSpace S) : jumpSampleEpoch Q ω 0 = 0 := by
  simp [jumpSampleEpoch_def]

@[simp, grind =]
theorem jumpSampleEpoch_succ (Q : S → S → ℝ) (ω : JumpSampleSpace S) (m : ℕ) :
    jumpSampleEpoch Q ω (m + 1) = jumpSampleEpoch Q ω m + jumpHoldingTime Q ω m :=
  Finset.sum_range_succ _ m

/-- Monotonicity of jump epochs `m ↦ jumpSampleEpoch Q ω m`. -/
theorem jumpSampleEpoch_mono (Q : S → S →
    ℝ) (ω : JumpSampleSpace S) : Monotone (jumpSampleEpoch Q ω) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- Explosion time `ζ(ω) = ∑' i : ℕ, jumpHoldingTime Q ω i` in `ℝ≥0∞`. -/
def jumpExplosionTime (Q : S → S → ℝ) (ω : JumpSampleSpace S) : ℝ≥0∞ :=
  ∑' i : ℕ, jumpHoldingTime Q ω i

/-- Definitional unfolding of `ProbabilityTheory.jumpExplosionTime`. -/
theorem jumpExplosionTime_def (Q : S → S → ℝ) (ω : JumpSampleSpace S) :
    jumpExplosionTime Q ω = ∑' i : ℕ, jumpHoldingTime Q ω i := rfl

/-- The explosion time equals the supremum of all jump epochs `⨆ m : ℕ, jumpSampleEpoch Q ω m`. -/
theorem jumpExplosionTime_eq_iSup_jumpSampleEpoch (Q : S → S → ℝ) (ω : JumpSampleSpace S) :
    jumpExplosionTime Q ω = ⨆ m : ℕ, jumpSampleEpoch Q ω m :=
  ENNReal.tsum_eq_iSup_nat

/-- Right-continuous sample path `t ↦ X_t(ω)` on `JumpSampleSpace S` with post-explosion cemetery
fallback `x : S`: equals `ω.1 0` for `t < 0`, `ω.1 m` on `[J_m(ω), J_{m+1}(ω))` for `t ≥ 0`, and
`x` if `t ≥ jumpExplosionTime Q ω`. -/
def jumpProcessState (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S) (t : ℝ) : S := by
  classical
  exact if t < 0 then ω.1 0
    else if h : ∃ m : ℕ, ENNReal.ofReal t < jumpSampleEpoch Q ω (m + 1) then ω.1 (Nat.find h) else x

/-- For `t < 0`, `jumpProcessState Q x ω t = ω.1 0`. -/
theorem jumpProcessState_of_neg (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S) {t : ℝ}
    (ht : t < 0) : jumpProcessState Q x ω t = ω.1 0 := by
  classical
  rw [jumpProcessState, ite_eq_left ht]

/-- Deterministic interval characterization of `jumpProcessState`: for `0 ≤ t`, whenever
`jumpSampleEpoch Q ω m ≤ ENNReal.ofReal t` and `ENNReal.ofReal t < jumpSampleEpoch Q ω (m + 1)`,
one has `jumpProcessState Q x ω t = ω.1 m`. -/
theorem jumpProcessState_eq_of_mem_Ico (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S) {m : ℕ}
    {t : ℝ} (ht : 0 ≤ t) (hle : jumpSampleEpoch Q ω m ≤ ENNReal.ofReal t)
    (hlt : ENNReal.ofReal t < jumpSampleEpoch Q ω (m + 1)) :
    jumpProcessState Q x ω t = ω.1 m := by
  classical
  have hex : ∃ k : ℕ, ENNReal.ofReal t < jumpSampleEpoch Q ω (k + 1) := ⟨m, hlt⟩
  rw [jumpProcessState, ite_eq_right (not_lt.mpr ht), dite_eq_left hex]
  refine congrArg ω.1 (le_antisymm (Nat.find_min' hex hlt) ?_)
  by_contra hlt_find
  have hjm : Nat.find hex + 1 ≤ m := Nat.succ_le_of_lt (not_le.mp hlt_find)
  exact not_le_of_gt (Nat.find_spec hex) ((jumpSampleEpoch_mono Q ω hjm).trans hle)

/-- Post-explosion cemetery fallback: for `0 ≤ t`, if
`jumpExplosionTime Q ω ≤ ENNReal.ofReal t`, then `jumpProcessState Q x ω t = x`. -/
theorem jumpProcessState_of_jumpExplosionTime_le (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S)
    {t : ℝ} (ht : 0 ≤ t) (hζ : jumpExplosionTime Q ω ≤ ENNReal.ofReal t) :
    jumpProcessState Q x ω t = x := by
  classical
  have hnot : ¬ ∃ m : ℕ, ENNReal.ofReal t < jumpSampleEpoch Q ω (m + 1) := by
    rintro ⟨m, hm⟩
    have hle : jumpSampleEpoch Q ω (m + 1) ≤ jumpExplosionTime Q ω := by
      rw [jumpExplosionTime_eq_iSup_jumpSampleEpoch]
      exact le_iSup (jumpSampleEpoch Q ω) (m + 1)
    exact not_le_of_gt hm (hle.trans hζ)
  rw [jumpProcessState, ite_eq_right (not_lt.mpr ht), dite_eq_right hnot]

end PathFunctions

section PathSpaceMeasurability

variable {S : Type*} [MeasurableSpace S]

/-- Measurability of the `i`-th embedded state coordinate `ω ↦ ω.1 i` on `JumpSampleSpace S`. -/
theorem measurable_jumpCoord (i : ℕ) : Measurable (fun ω : JumpSampleSpace S ↦ ω.1 i) :=
  (measurable_pi_apply i).comp measurable_fst

/-- Measurability of the `i`-th unit-exponential clock coordinate `ω ↦ ω.2 i`. -/
theorem measurable_jumpClock (i : ℕ) : Measurable (fun ω : JumpSampleSpace S ↦ ω.2 i) :=
  (measurable_pi_apply i).comp measurable_snd

end PathSpaceMeasurability

section GillespieMeasure

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Measurability of the `i`-th holding time `ω ↦ jumpHoldingTime Q ω i`. -/
theorem measurable_jumpHoldingTime (Q : S → S → ℝ) (i : ℕ) :
    Measurable (fun ω : JumpSampleSpace S ↦ jumpHoldingTime Q ω i) := by
  have hq : Measurable (fun ω : JumpSampleSpace S ↦ jumpHoldingRate Q (ω.1 i)) :=
    (measurable_of_countable (jumpHoldingRate Q)).comp (measurable_jumpCoord i)
  refine Measurable.ite (measurableSet_le hq measurable_const) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp ((measurable_jumpClock i).div hq)

/-- Measurability of the `m`-th jump epoch `ω ↦ jumpSampleEpoch Q ω m`. -/
theorem measurable_jumpSampleEpoch (Q : S → S → ℝ) (m : ℕ) :
    Measurable (fun ω : JumpSampleSpace S ↦ jumpSampleEpoch Q ω m) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_jumpHoldingTime Q i

/-- Measurability of the explosion time `ω ↦ jumpExplosionTime Q ω`. -/
theorem measurable_jumpExplosionTime (Q : S → S → ℝ) :
    Measurable (fun ω : JumpSampleSpace S ↦ jumpExplosionTime Q ω) :=
  Measurable.tsum fun i ↦ measurable_jumpHoldingTime Q i

/-- Canonical Gillespie product probability measure on `JumpSampleSpace S` starting from `x : S`:
the product of the embedded discrete-time Markov chain law
`markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)` and the i.i.d. unit-rate exponential
clock law `Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`. -/
def jumpSampleLaw (Q : S → S → ℝ) (x : S) : Measure (JumpSampleSpace S) := by
  classical
  exact if h : IsMarkovKernel (embeddedJumpKernel Q) then
    (markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.jumpSampleLaw` for a conservative rate matrix
`Q`. -/
theorem jumpSampleLaw_def (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (x : S) :
    jumpSampleLaw Q x =
      (markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  classical
  rw [jumpSampleLaw, dite_eq_left (instIsMarkovKernelEmbeddedJumpKernel Q)]

/-- The countable product of unit-rate exponential measures `expMeasure 1` is a probability
measure. -/
theorem isProbabilityMeasure_infinitePi_expOne :
    IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) :=
    fun _ ↦ isProbabilityMeasure_expMeasure zero_lt_one
  infer_instance

instance instIsProbabilityMeasureJumpSampleLaw (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (x : S) : IsProbabilityMeasure (jumpSampleLaw Q x) := by
  rw [jumpSampleLaw_def]
  have := isProbabilityMeasure_infinitePi_expOne
  infer_instance

/-- A rate matrix `Q` on `S` is **non-explosive** if from every initial state `x : S`, the
Gillespie explosion time `jumpExplosionTime Q ω` equals `⊤` almost surely under
`jumpSampleLaw Q x`. -/
def IsNonExplosive (Q : S → S → ℝ) : Prop :=
  ∀ x : S, ∀ᵐ ω ∂jumpSampleLaw Q x, jumpExplosionTime Q ω = ⊤

/-- Definitional unfolding of `ProbabilityTheory.IsNonExplosive`. -/
theorem isNonExplosive_def (Q : S → S → ℝ) :
    IsNonExplosive Q = (∀ x : S, ∀ᵐ ω ∂jumpSampleLaw Q x, jumpExplosionTime Q ω = ⊤) := rfl

@[simp, grind =]
theorem isNonExplosive_iff {Q : S → S → ℝ} :
    IsNonExplosive Q ↔ ∀ x : S, ∀ᵐ ω ∂jumpSampleLaw Q x, jumpExplosionTime Q ω = ⊤ := Iff.rfl

private lemma ae_infinitePi_tsum_expOne_eq_top :
    ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1),
      (∑' i : ℕ, ENNReal.ofReal (η i)) = ⊤ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set μ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hp_lt : expMeasure 1 (Set.Iio (1 : ℝ)) < 1 := by
    have hcdf : expMeasure 1 (Set.Iic (1 : ℝ)) = ENNReal.ofReal (1 - Real.exp (-1)) := by
      have h1 := cdf_expMeasure_eq zero_lt_one 1
      rw [cdf_eq_real, ite_eq_left zero_le_one, mul_one] at h1
      rw [← ofReal_measureReal, h1]
    calc expMeasure 1 (Set.Iio 1) ≤ expMeasure 1 (Set.Iic 1) := measure_mono Set.Iio_subset_Iic_self
      _ = ENNReal.ofReal (1 - Real.exp (-1)) := hcdf
      _ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [Real.exp_pos (-1)])
  have htail_null : ∀ N : ℕ, μ (⋂ k : ℕ, {η : ℕ → ℝ | η (N + k) < 1}) = 0 := fun N ↦ by
    refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt) ?_)
      zero_le
    refine Eventually.of_forall fun m ↦ ?_
    let s : Finset ℕ := (Finset.range m).map ⟨fun k ↦ N + k, fun _ _ h ↦ Nat.add_left_cancel h⟩
    have hsub : (⋂ k : ℕ, {η : ℕ → ℝ | η (N + k) < 1}) ⊆
        Set.pi (s : Set ℕ) (fun _ ↦ Set.Iio (1 : ℝ)) := by
      intro η hη i hi
      simp only [s, Finset.mem_coe, Finset.mem_map, Finset.mem_range] at hi
      obtain ⟨k, _, rfl⟩ := hi
      exact Set.mem_iInter.mp hη k
    calc μ (⋂ k : ℕ, {η : ℕ → ℝ | η (N + k) < 1})
        ≤ μ (Set.pi (s : Set ℕ) (fun _ ↦ Set.Iio (1 : ℝ))) := measure_mono hsub
      _ = ∏ _i ∈ s, expMeasure 1 (Set.Iio (1 : ℝ)) :=
          Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Iio)
      _ = (expMeasure 1 (Set.Iio (1 : ℝ))) ^ m := by
          rw [Finset.prod_const, Finset.card_map, Finset.card_range]
  have hunion_null : μ (⋃ N : ℕ, ⋂ k : ℕ, {η : ℕ → ℝ | η (N + k) < 1}) = 0 :=
    measure_iUnion_null htail_null
  have hae_ge : ∀ᵐ η ∂μ, ∀ N : ℕ, ∃ k : ℕ, 1 ≤ η (N + k) := by
    rw [ae_iff]
    refine measure_mono_null (fun η hη ↦ ?_) hunion_null
    simpa [not_forall, not_exists, not_le] using hη
  filter_upwards [hae_ge] with η hη
  refine top_unique ?_
  have hinf : ∀ N : ℕ, ∃ i ≥ N, 1 ≤ ENNReal.ofReal (η i) := fun N ↦ by
    obtain ⟨k, hk⟩ := hη N
    exact ⟨N + k, Nat.le_add_right N k, ENNReal.one_le_ofReal.mpr hk⟩
  by_contra hlt
  have hne_top : (∑' i : ℕ, ENNReal.ofReal (η i)) ≠ ⊤ := fun h ↦ hlt (le_of_eq h.symm)
  have hsum_real : Summable (fun i : ℕ ↦ (ENNReal.ofReal (η i)).toReal) :=
    ENNReal.summable_toReal hne_top
  have hlim := hsum_real.tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    hsum_real.tendsto_atTop_zero (1 / 2) (by norm_num))
  obtain ⟨i, hiN, hi1⟩ := hinf N
  have hlt1 : (ENNReal.ofReal (η i)).toReal < 1 / 2 := by
    have h := hN i hiN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    exact h
  have hge1 : (1 : ℝ) ≤ (ENNReal.ofReal (η i)).toReal := by
    have h1 := ENNReal.toReal_mono (ne_top_of_tsum_ne_top hne_top i) hi1
    simpa using h1
  linarith

/-- **Uniformly bounded rate matrices are non-explosive.** If `Q` is conservative and
`∀ x, jumpHoldingRate Q x ≤ Λ` for some `Λ ≥ 0`, then `IsNonExplosive Q`. -/
theorem isNonExplosive_of_bdd {Q : S → S → ℝ} [IsConservativeRateMatrix Q]
    (hbdd : ∃ Λ ≥ 0, ∀ x, jumpHoldingRate Q x ≤ Λ) : IsNonExplosive Q := by
  obtain ⟨Λ, _, hΛ⟩ := hbdd
  set M : ℝ := max Λ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right Λ 1)
  have hqM : ∀ z : S, jumpHoldingRate Q z ≤ M := fun z ↦ (hΛ z).trans (le_max_left Λ 1)
  intro x
  have hae_snd : ∀ᵐ ω ∂jumpSampleLaw Q x, (∑' i : ℕ, ENNReal.ofReal (ω.2 i)) = ⊤ := by
    have := isProbabilityMeasure_infinitePi_expOne
    have hsnd : (jumpSampleLaw Q x).map Prod.snd =
        Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
      rw [jumpSampleLaw_def, ← Measure.snd, Measure.snd_prod]
    refine ae_of_ae_map (p := fun η : ℕ → ℝ ↦ (∑' i : ℕ, ENNReal.ofReal (η i)) = ⊤)
      measurable_snd.aemeasurable ?_
    rw [hsnd]
    exact ae_infinitePi_tsum_expOne_eq_top
  filter_upwards [hae_snd] with ω hω
  refine top_unique ?_
  have hle_term : ∀ i : ℕ, (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal (ω.2 i) ≤
      jumpHoldingTime Q ω i := fun i ↦ by
    rw [jumpHoldingTime_def]
    split_ifs with hq
    · exact le_top
    · have hq_pos : 0 < jumpHoldingRate Q (ω.1 i) := not_le.mp hq
      rcases le_or_gt (ω.2 i) 0 with hη | hη
      · rw [ENNReal.ofReal_of_nonpos hη, mul_zero]; exact zero_le
      · rw [← ENNReal.ofReal_inv_of_pos hM_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le),
          inv_mul_eq_div]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hη.le hq_pos (hqM (ω.1 i)))
  calc (⊤ : ℝ≥0∞) = (ENNReal.ofReal M)⁻¹ * (∑' i : ℕ, ENNReal.ofReal (ω.2 i)) := by
        rw [hω, ENNReal.mul_top]
        simp [ENNReal.ofReal_lt_top.ne]
    _ = ∑' i : ℕ, (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal (ω.2 i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i : ℕ, jumpHoldingTime Q ω i := tsum_le_tsum hle_term
    _ = jumpExplosionTime Q ω := rfl

/-- Almost surely under `jumpSampleLaw Q x`, every unit-rate exponential clock `ω.2 i` is
strictly positive. -/
theorem ae_jumpSampleLaw_clock_pos (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (x : S) :
    ∀ᵐ ω ∂jumpSampleLaw Q x, ∀ i : ℕ, 0 < ω.2 i := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have := isProbabilityMeasure_infinitePi_expOne
  have hae : ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1), ∀ i : ℕ, 0 < η i := by
    rw [ae_all_iff]
    intro i
    have hmap : (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun η : ℕ → ℝ ↦ η i) =
        expMeasure 1 := by
      simpa using (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) i).map_eq
    have hexp : ∀ᵐ t ∂expMeasure 1, 0 < t := by
      rw [ae_iff]
      have h0 : expMeasure 1 (Set.Iic 0) = 0 := by
        have h := cdf_expMeasure_eq zero_lt_one 0
        rw [cdf_eq_real, ite_eq_left le_rfl] at h
        rw [← ofReal_measureReal, h]
        norm_num
      exact measure_mono_null (fun t ht ↦ not_lt.mp ht) h0
    have hae_i : ∀ᵐ t ∂(Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun η : ℕ → ℝ ↦ η i),
        0 < t := by
      rw [hmap]
      exact hexp
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae_i
  have hsnd : (jumpSampleLaw Q x).map Prod.snd =
      Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
    rw [jumpSampleLaw_def, ← Measure.snd, Measure.snd_prod]
  exact ae_of_ae_map (p := fun η : ℕ → ℝ ↦ ∀ i : ℕ, 0 < η i) measurable_snd.aemeasurable
    (hsnd ▸ hae)

/-- Almost surely under `jumpSampleLaw Q x`, the initial embedded coordinate `ω.1 0` equals `x`. -/
theorem ae_jumpSampleLaw_coord_zero (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (x : S) :
    ∀ᵐ ω ∂jumpSampleLaw Q x, ω.1 0 = x := by
  have := isProbabilityMeasure_infinitePi_expOne
  have hfst : (jumpSampleLaw Q x).map Prod.fst =
      markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by
    rw [jumpSampleLaw_def, ← Measure.fst, Measure.fst_prod]
  have hae : ∀ᵐ ξ ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q), ξ 0 = x := by
    have h1 : markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) {ξ | ξ 0 = x} = 1 := by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp,
        Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    exact (prob_compl_eq_zero_iff
      ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr h1
  exact ae_of_ae_map (p := fun ξ : ℕ → S ↦ ξ 0 = x) measurable_fst.aemeasurable (hfst ▸ hae)

/-- Joint measurability of `(ω, t) ↦ jumpProcessState Q x ω t` on `JumpSampleSpace S × ℝ`. -/
theorem measurable_jumpProcessState (Q : S → S → ℝ) (x : S) :
    Measurable (fun p : JumpSampleSpace S × ℝ ↦ jumpProcessState Q x p.1 p.2) := by
  classical
  have hneg : MeasurableSet {p : JumpSampleSpace S × ℝ | p.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  refine Measurable.ite hneg ((measurable_jumpCoord 0).comp measurable_fst) ?_
  set A : ℕ → Set (JumpSampleSpace S × ℝ) :=
    fun m ↦ {p | ENNReal.ofReal p.2 < jumpSampleEpoch Q p.1 (m + 1)}
  have hA : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((measurable_jumpSampleEpoch Q (m + 1)).comp measurable_fst)
  let g : JumpSampleSpace S × ℝ → S := fun p ↦
    if h : ∃ m : ℕ, p ∈ A m then p.1.1 (Nat.find h) else x
  intro B hB
  have hpre : g ⁻¹' B =
      (⋃ m : ℕ, (A m \ ⋃ k < m, A k) ∩ (fun p : JumpSampleSpace S × ℝ ↦ p.1.1 m) ⁻¹' B) ∪
        ((⋃ m : ℕ, A m)ᶜ ∩ (fun _ : JumpSampleSpace S × ℝ ↦ x) ⁻¹' B) := by
    ext p
    simp only [g, Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_compl_iff, not_exists]
    by_cases hex : ∃ m : ℕ, p ∈ A m
    · rw [dite_eq_left hex]
      refine ⟨fun hp ↦ Or.inl ⟨Nat.find hex,
        ⟨⟨Nat.find_spec hex, fun k hk hmem ↦ Nat.find_min hex hk hmem⟩, hp⟩⟩, ?_⟩
      rintro (⟨m, ⟨hm, hmin⟩, hp⟩ | ⟨hnot, _⟩)
      · have heq : Nat.find hex = m := le_antisymm (Nat.find_min' hex hm) (by
          by_contra hlt
          exact hmin (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex))
        rwa [heq]
      · exact absurd (Nat.find_spec hex) (hnot (Nat.find hex))
    · rw [dite_eq_right hex]
      refine ⟨fun hp ↦ Or.inr ⟨fun m hm ↦ hex ⟨m, hm⟩, hp⟩, ?_⟩
      rintro (⟨m, ⟨hm, _⟩, _⟩ | ⟨_, hp⟩)
      · exact absurd ⟨m, hm⟩ hex
      · exact hp
  rw [show (fun p : JumpSampleSpace S × ℝ ↦
      if h : ∃ m : ℕ, ENNReal.ofReal p.2 < jumpSampleEpoch Q p.1 (m +
        1) then p.1.1 (Nat.find h) else x)
      = g from rfl, hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun m ↦ ?_) ?_
  · exact ((hA m).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hA k)).inter
      (((measurable_jumpCoord m).comp measurable_fst) hB)
  · exact (MeasurableSet.iUnion hA).compl.inter (measurable_const hB)

/-- Measurability of `ω ↦ jumpProcessState Q x ω t` for each fixed time `t : ℝ`. -/
theorem measurable_jumpProcessState_left (Q : S → S → ℝ) (x : S) (t : ℝ) :
    Measurable (fun ω : JumpSampleSpace S ↦ jumpProcessState Q x ω t) :=
  (measurable_jumpProcessState Q x).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `t ↦ jumpProcessState Q x ω t` for each sample `ω : JumpSampleSpace S`. -/
theorem measurable_jumpProcessState_right (Q : S → S → ℝ) (x : S) (ω : JumpSampleSpace S) :
    Measurable (fun t : ℝ ↦ jumpProcessState Q x ω t) :=
  (measurable_jumpProcessState Q x).comp (measurable_const.prodMk measurable_id)

/-- Continuous-time transition kernel `P_t` of a rate matrix `Q`, defined via
`Kernel.ofFunOfCountable` as `Measure.dirac x` for `t ≤ 0` and the pushforward of
`jumpSampleLaw Q x` under `ω ↦ jumpProcessState Q x ω t` for `t > 0`. -/
def jumpTransitionKernel (Q : S → S → ℝ) (t : ℝ) : Kernel S S :=
  Kernel.ofFunOfCountable fun x ↦
    if t ≤ 0 then Measure.dirac x else (jumpSampleLaw Q x).map (fun ω ↦ jumpProcessState Q x ω t)

/-- Definitional unfolding of `ProbabilityTheory.jumpTransitionKernel`. -/
theorem jumpTransitionKernel_def (Q : S → S → ℝ) (t : ℝ) :
    jumpTransitionKernel Q t =
      Kernel.ofFunOfCountable fun x ↦
        if t ≤ 0 then Measure.dirac x
        else (jumpSampleLaw Q x).map (fun ω ↦ jumpProcessState Q x ω t) := rfl

@[simp, grind =]
theorem jumpTransitionKernel_apply_of_nonpos (Q : S → S → ℝ) {t : ℝ} (ht : t ≤ 0) (x : S) :
    jumpTransitionKernel Q t x = Measure.dirac x := by
  change (if t ≤ 0 then Measure.dirac x else _) = Measure.dirac x
  rw [ite_eq_left ht]

/-- For `0 < t`, `jumpTransitionKernel Q t x` is the pushforward of `jumpSampleLaw Q x` under
`ω ↦ jumpProcessState Q x ω t`. -/
theorem jumpTransitionKernel_apply_of_pos (Q : S → S → ℝ) {t : ℝ} (ht : 0 < t) (x : S) :
    jumpTransitionKernel Q t x = (jumpSampleLaw Q x).map (fun ω ↦ jumpProcessState Q x ω t) := by
  change (if t ≤ 0 then Measure.dirac x else _) = _
  rw [ite_eq_right (not_le.mpr ht)]

@[simp, grind =]
theorem jumpTransitionKernel_zero (Q : S → S → ℝ) : jumpTransitionKernel Q 0 = Kernel.id := by
  ext x s hs
  rw [jumpTransitionKernel_apply_of_nonpos Q le_rfl x, Kernel.id_apply]

/-- For a conservative rate matrix `Q`, `jumpTransitionKernel Q t` is a Markov kernel for every
`t : ℝ`. -/
instance instIsMarkovKernelJumpTransitionKernel (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (t : ℝ) : IsMarkovKernel (jumpTransitionKernel Q t) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases ht : t ≤ 0
  · rw [jumpTransitionKernel_apply_of_nonpos Q ht x]; infer_instance
  · rw [jumpTransitionKernel_apply_of_pos Q (not_le.mp ht) x]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_jumpProcessState_left Q x t).aemeasurable).mpr inferInstance

end GillespieMeasure

end ProbabilityTheory
