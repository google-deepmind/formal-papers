module

public import PaperLib.Probability.MarkovProcess.CountableJump
public import TauCeti.Probability.Process.MarkovChain

/-!
# Sample Paths, Hitting Times, and Skeleton Laws of Mark-Driven Jump Processes

This module constructs discrete-time trajectories, cumulative jump times, explosion times,
càdlàg continuous-time paths, discrete and continuous hitting times, prefix measurability,
continuity of hitting-time survival functions, and the Markov chain law of the embedded skeleton
for `ProbabilityTheory.MarkJumpProcess`, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.MarkJumpProcess.stateAtStep`, `ProbabilityTheory.MarkJumpProcess.markAtStep`,
  `ProbabilityTheory.MarkJumpProcess.holdAtStep`, `ProbabilityTheory.MarkJumpProcess.jumpTime`,
  `ProbabilityTheory.MarkJumpProcess.explosionTime`, `ProbabilityTheory.MarkJumpProcess.processAt`:
  pathwise trajectory, holding/jump times, explosion time, and continuous-time jump process.
* `ProbabilityTheory.MarkJumpProcess.hittingStep`, `ProbabilityTheory.MarkJumpProcess.firstHitStep`,
  `ProbabilityTheory.MarkJumpProcess.hittingTime`: discrete and continuous-time hitting times,
  shift cocycles, measurability, and zero-atom / continuity results.
* `ProbabilityTheory.MarkJumpProcess.hasLaw_stateAtStep`: exact law of the embedded skeleton
  chain under `markJumpClockMeasure`.

## References

* Felipe Penafiel, Kádmo Laxa, *Metastability and phase transition in a social network model
  with multiple opinions*, arXiv:2607.19651 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

universe u v

namespace MarkJumpProcess

section Trajectory

private theorem sInf_nat_eq_coe_iff {P : ℕ → Prop} {k : ℕ} :
    sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m} = (k : ℕ∞) ↔ P k ∧ ∀ j < k, ¬ P j := by
  let A : Set ℕ∞ := {n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m}
  change sInf A = (k : ℕ∞) ↔ P k ∧ ∀ j < k, ¬ P j
  refine ⟨fun heq ↦ ?_, fun ⟨hk, hprev⟩ ↦ le_antisymm (sInf_le (s := A) ⟨k, rfl, hk⟩) ?_⟩
  · have hne : A.Nonempty := Set.ne_empty_iff_nonempty.mp fun hE ↦
      ENat.natCast_ne_top k (by rw [← heq, hE, sInf_empty])
    have hmem : (k : ℕ∞) ∈ A := heq ▸ csInf_mem hne
    rcases hmem with ⟨m, hm_eq, hmP⟩; cases Nat.cast_injective hm_eq
    exact ⟨hmP, fun j hjk hjP ↦
      not_lt_of_ge (Nat.cast_le.mp (heq ▸ sInf_le (s := A) ⟨j, rfl, hjP⟩)) hjk⟩
  · refine le_sInf fun _ ⟨m, hm_eq, hmP⟩ ↦ ?_
    subst hm_eq; exact not_lt.mp fun hlt ↦ hprev m (Nat.cast_lt.mp hlt) hmP

private theorem preimage_singleton_top_enat {α : Type*} (f : α → ℕ∞) :
    f ⁻¹' {⊤} = (⋃ m : ℕ, {x | f x = (m : ℕ∞)})ᶜ := by
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_exists]
  refine ⟨fun h m hm ↦ ENat.natCast_ne_top m (hm.symm.trans h), fun h ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne; exact h m hm.symm

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

/-- Embedded discrete-time state trajectory starting from `u` driven by `ω : JumpClockSpace ι`. -/
noncomputable def stateAtStep (u : S) (ω : JumpClockSpace ι) : ℕ → S
  | 0 => u
  | n + 1 => M.step (M.stepMark (stateAtStep u ω n) (ω n)) (stateAtStep u ω n)

@[simp, grind =] theorem stateAtStep_zero (u : S) (ω : JumpClockSpace ι) :
    M.stateAtStep u ω 0 = u := by rfl

@[simp, grind =] theorem stateAtStep_succ (u : S) (ω : JumpClockSpace ι) (n : ℕ) :
    M.stateAtStep u ω (n + 1) =
      M.step (M.stepMark (M.stateAtStep u ω n) (ω n)) (M.stateAtStep u ω n) := by rfl

/-- Winning mark at jump step `n`. -/
noncomputable def markAtStep (u : S) (ω : JumpClockSpace ι) (n : ℕ) : ι :=
  M.stepMark (M.stateAtStep u ω n) (ω n)

theorem markAtStep_def (u : S) (ω : JumpClockSpace ι) :
    M.markAtStep u ω = fun n ↦ M.stepMark (M.stateAtStep u ω n) (ω n) := by rfl

@[simp, grind =] theorem markAtStep_apply (u : S) (ω : JumpClockSpace ι) (n : ℕ) :
    M.markAtStep u ω n = M.stepMark (M.stateAtStep u ω n) (ω n) := by rfl

/-- Holding time spent in `M.stateAtStep u ω n` during step `n`. -/
noncomputable def holdAtStep (u : S) (ω : JumpClockSpace ι) (n : ℕ) : ℝ :=
  M.stepHold (M.stateAtStep u ω n) (ω n)

theorem holdAtStep_def (u : S) (ω : JumpClockSpace ι) :
    M.holdAtStep u ω = fun n ↦ M.stepHold (M.stateAtStep u ω n) (ω n) := by rfl

@[simp, grind =] theorem holdAtStep_apply (u : S) (ω : JumpClockSpace ι) (n : ℕ) :
    M.holdAtStep u ω n = M.stepHold (M.stateAtStep u ω n) (ω n) := by rfl

theorem holdAtStep_nonneg (u : S) (ω : JumpClockSpace ι) (n : ℕ) : 0 ≤ M.holdAtStep u ω n :=
  M.stepHold_nonneg _ _

/-- Cumulative `m`-th jump time `∑ k ∈ Finset.range m, M.holdAtStep u ω k`. -/
noncomputable def jumpTime (u : S) (ω : JumpClockSpace ι) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, M.holdAtStep u ω k

theorem jumpTime_def (u : S) (ω : JumpClockSpace ι) :
    M.jumpTime u ω = fun m ↦ ∑ k ∈ Finset.range m, M.holdAtStep u ω k := by rfl

@[simp, grind =] theorem jumpTime_zero (u : S) (ω : JumpClockSpace ι) :
    M.jumpTime u ω 0 = 0 := by simp [jumpTime]

@[simp, grind =] theorem jumpTime_succ (u : S) (ω : JumpClockSpace ι) (m : ℕ) :
    M.jumpTime u ω (m + 1) = M.jumpTime u ω m + M.holdAtStep u ω m := Finset.sum_range_succ _ m

theorem jumpTime_nonneg (u : S) (ω : JumpClockSpace ι) (m : ℕ) : 0 ≤ M.jumpTime u ω m :=
  Finset.sum_nonneg fun k _ ↦ M.holdAtStep_nonneg u ω k

theorem jumpTime_mono (u : S) (ω : JumpClockSpace ι) : Monotone (M.jumpTime u ω) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun k _ _ ↦ M.holdAtStep_nonneg u ω k

/-- Explosion time `⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m) ∈ [0, ∞]`. -/
noncomputable def explosionTime (u : S) (ω : JumpClockSpace ι) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m)

theorem explosionTime_def (u : S) :
    M.explosionTime u = fun ω ↦ ⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m) := by rfl

@[simp, grind =] theorem explosionTime_apply (u : S) (ω : JumpClockSpace ι) :
    M.explosionTime u ω = ⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m) := by rfl

/-- Continuous-time càdlàg trajectory at time `t : ℝ`, returning `u` for `t < 0` or past explosion
and `M.stateAtStep u ω m` on `[jumpTime m, jumpTime (m + 1))`. -/
noncomputable def processAt (u : S) (t : ℝ) (ω : JumpClockSpace ι) : S :=
  @dite _ (0 ≤ t ∧ ∃ m : ℕ, t < M.jumpTime u ω (m + 1)) (Classical.propDecidable _)
    (fun h ↦ M.stateAtStep u ω (@Nat.find _ (Classical.decPred _) h.2)) (fun _ ↦ u)

theorem processAt_of_neg (u : S) {t : ℝ} (ht : t < 0) (ω : JumpClockSpace ι) :
    M.processAt u t ω = u := by
  unfold processAt; exact dite_eq_right_of_eq_false (eq_false fun h ↦ not_le_of_gt ht h.1)

/-- On each half-open jump interval `[jumpTime m, jumpTime (m + 1))`, `processAt` equals
`stateAtStep u ω m`. -/
theorem processAt_eq_of_jumpTime_le_lt (u : S) (ω : JumpClockSpace ι) {m : ℕ} {t : ℝ}
    (hle : M.jumpTime u ω m ≤ t) (hlt : t < M.jumpTime u ω (m + 1)) :
    M.processAt u t ω = M.stateAtStep u ω m := by
  have hcond : 0 ≤ t ∧ ∃ k : ℕ, t < M.jumpTime u ω (k + 1) :=
    ⟨(M.jumpTime_nonneg u ω m).trans hle, ⟨m, hlt⟩⟩
  unfold processAt; rw [dite_eq_left_of_eq_true (eq_true hcond)]; congr 1
  refine le_antisymm (Nat.find_min' _ hlt) (not_lt.mp fun hlt' ↦ ?_)
  linarith [@Nat.find_spec _ (Classical.decPred _) hcond.2,
    M.jumpTime_mono u ω (Nat.succ_le_of_lt hlt')]

theorem processAt_zero_of_holdAtStep_pos (u : S) (ω : JumpClockSpace ι)
    (h0 : 0 < M.holdAtStep u ω 0) : M.processAt u 0 ω = u :=
  M.processAt_eq_of_jumpTime_le_lt u ω (m := 0) (by simp) (by simpa [jumpTime_succ] using h0)

/-- Positive-step discrete hitting time `inf {m ≥ 1 | stateAtStep u ω m ∈ θ}`. -/
noncomputable def hittingStep (u : S) (θ : Set S) (ω : JumpClockSpace ι) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ 1 ≤ m ∧ M.stateAtStep u ω m ∈ θ}

theorem hittingStep_def (u : S) (θ : Set S) : M.hittingStep u θ =
    fun ω ↦ sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ 1 ≤ m ∧ M.stateAtStep u ω m ∈ θ} := by rfl

@[simp, grind =] theorem hittingStep_apply (u : S) (θ : Set S) (ω : JumpClockSpace ι) :
    M.hittingStep u θ ω =
      sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ 1 ≤ m ∧ M.stateAtStep u ω m ∈ θ} := by rfl

/-- Discrete debut step `inf {m ≥ 0 | stateAtStep u ω m ∈ θ}`. -/
noncomputable def firstHitStep (u : S) (θ : Set S) (ω : JumpClockSpace ι) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ M.stateAtStep u ω m ∈ θ}

theorem firstHitStep_def (u : S) (θ : Set S) :
    M.firstHitStep u θ = fun ω ↦ sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ M.stateAtStep u ω m ∈ θ} := by rfl

@[simp, grind =] theorem firstHitStep_apply (u : S) (θ : Set S) (ω : JumpClockSpace ι) :
    M.firstHitStep u θ ω = sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ M.stateAtStep u ω m ∈ θ} := by rfl

/-- Continuous-time debut `inf {t ≥ 0 | processAt u t ω ∈ θ}` in `ℝ≥0∞`. -/
noncomputable def hittingTime (u : S) (θ : Set S) (ω : JumpClockSpace ι) : ℝ≥0∞ :=
  sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ M.processAt u t ω ∈ θ})

theorem hittingTime_def (u : S) (θ : Set S) : M.hittingTime u θ =
    fun ω ↦ sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ M.processAt u t ω ∈ θ}) := by
  rfl

@[simp, grind =] theorem hittingTime_apply (u : S) (θ : Set S) (ω : JumpClockSpace ι) :
    M.hittingTime u θ ω =
      sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ M.processAt u t ω ∈ θ}) := by rfl

/-- Shift cocycle for `stateAtStep`: advancing the clock sequence by `k` steps from state
`M.stateAtStep u ω k` reproduces `M.stateAtStep u ω (n + k)`. -/
theorem stateAtStep_shiftJumpClock (u : S) (k : ℕ) (ω : JumpClockSpace ι) (n : ℕ) :
    M.stateAtStep (M.stateAtStep u ω k) (shiftJumpClock k ω) n = M.stateAtStep u ω (n + k) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.succ_add, ih]

theorem markAtStep_shiftJumpClock (u : S) (k : ℕ) (ω : JumpClockSpace ι) (n : ℕ) :
    M.markAtStep (M.stateAtStep u ω k) (shiftJumpClock k ω) n = M.markAtStep u ω (n + k) := by
  simp [markAtStep_apply, M.stateAtStep_shiftJumpClock u k ω n]

theorem holdAtStep_shiftJumpClock (u : S) (k : ℕ) (ω : JumpClockSpace ι) (n : ℕ) :
    M.holdAtStep (M.stateAtStep u ω k) (shiftJumpClock k ω) n = M.holdAtStep u ω (n + k) := by
  simp [holdAtStep_apply, M.stateAtStep_shiftJumpClock u k ω n]

theorem jumpTime_shiftJumpClock (u : S) (k : ℕ) (ω : JumpClockSpace ι) (n : ℕ) :
    M.jumpTime (M.stateAtStep u ω k) (shiftJumpClock k ω) n =
      M.jumpTime u ω (n + k) - M.jumpTime u ω k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jumpTime_succ, ih, M.holdAtStep_shiftJumpClock u k ω n, Nat.succ_add, jumpTime_succ]; ring

private noncomputable def statePrefix (u : S) : ∀ m : ℕ, (Fin m → ι → ℝ) → S
  | 0, _ => u
  | m + 1, p =>
      let s := statePrefix u m (p ∘ Fin.castSucc)
      M.step (M.stepMark s (p (Fin.last m))) s

private theorem stateAtStep_eq_statePrefix (u : S) (ω : JumpClockSpace ι) (m : ℕ) :
    M.stateAtStep u ω m = M.statePrefix u m (fun j ↦ ω j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stateAtStep_succ, statePrefix]
    rw [ih, show (fun j : Fin (m + 1) ↦ ω j) ∘ Fin.castSucc = fun j : Fin m ↦ ω j from rfl]; rfl

/-- `stateAtStep u · m` depends only on the first `m` clock vectors. -/
theorem dependsOnPrefix_stateAtStep (u : S) (m : ℕ) :
    DependsOnPrefix m (fun ω ↦ M.stateAtStep u ω m) :=
  dependsOnPrefix_iff.mpr ⟨M.statePrefix u m, fun ω ↦ M.stateAtStep_eq_statePrefix u ω m⟩

private noncomputable def jumpTimePrefix (u : S) (m : ℕ) (p : Fin m → ι → ℝ) : ℝ :=
  ∑ k : Fin m, M.stepHold
    (M.statePrefix u k.val (fun j : Fin k.val ↦ p ⟨j.val, j.isLt.trans k.isLt⟩)) (p k)

private theorem jumpTime_eq_jumpTimePrefix (u : S) (ω : JumpClockSpace ι) (m : ℕ) :
    M.jumpTime u ω m = M.jumpTimePrefix u m (fun j ↦ ω j) := by
  unfold jumpTime jumpTimePrefix; rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [holdAtStep_apply, M.stateAtStep_eq_statePrefix u ω k.val]

/-- `jumpTime u · m` depends only on the first `m` clock vectors. -/
theorem dependsOnPrefix_jumpTime (u : S) (m : ℕ) : DependsOnPrefix m (fun ω ↦ M.jumpTime u ω m) :=
  dependsOnPrefix_iff.mpr ⟨M.jumpTimePrefix u m, fun ω ↦ M.jumpTime_eq_jumpTimePrefix u ω m⟩

private theorem measurable_comp_statePrefix {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (u : S) : ∀ (m : ℕ) (φ : β → Fin m → ι → ℝ), Measurable φ →
      ∀ (g : S → β → α), (∀ s : S, Measurable (g s)) →
        Measurable (fun b : β ↦ g (M.statePrefix u m (φ b)) b)
  | 0, _, _, _, hg => hg u
  | m + 1, φ, hφ, g, hg => by
    have hg' : ∀ s : S,
        Measurable (fun b : β ↦ g (M.step (M.stepMark s (φ b (Fin.last m))) s) b) := fun s B hB ↦ by
      rw [show (fun b : β ↦ g (M.step (M.stepMark s (φ b (Fin.last m))) s) b) ⁻¹' B =
          ⋃ i : ι, ((fun b ↦ φ b (Fin.last m)) ⁻¹' {w | M.stepMark s w = i}) ∩
            g (M.step i s) ⁻¹' B by
        ext b; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ by simpa [hi] using h⟩]
      exact MeasurableSet.iUnion fun i ↦
        ((M.measurableSet_stepMark_eq s i).preimage
          ((measurable_pi_apply (Fin.last m)).comp hφ)).inter (hB.preimage (hg (M.step i s)))
    exact measurable_comp_statePrefix u m (fun b ↦ φ b ∘ Fin.castSucc)
      (Measurable.of_eval fun j : Fin m ↦ (measurable_pi_apply j.castSucc).comp hφ) _ hg'

/-- Any predicate on `M.stateAtStep u ω m` is `m`-prefix measurable. -/
theorem isPrefixMeasurableSet_stateAtStep_pred (u : S) (m : ℕ) (P : S → Prop) :
    IsPrefixMeasurableSet m {ω : JumpClockSpace ι | P (M.stateAtStep u ω m)} := by
  let d := Classical.decPred P
  have hm : Measurable fun p : Fin m → ι → ℝ ↦ @decide (P (M.statePrefix u m p)) (d _) :=
    M.measurable_comp_statePrefix (α := Bool) (β := Fin m → ι → ℝ) u m id measurable_id
      (fun s _ ↦ @decide (P s) (d s)) fun _ ↦ measurable_const
  exact isPrefixMeasurableSet_iff.mpr
    ⟨(fun p : Fin m → ι → ℝ ↦ @decide (P (M.statePrefix u m p)) (d _)) ⁻¹' {true},
      (measurableSet_singleton true).preimage hm,
      by ext ω; simp [M.stateAtStep_eq_statePrefix u ω m]⟩

/-- Any predicate on `(M.stateAtStep u ω m, M.markAtStep u ω m)` is `(m + 1)`-prefix
measurable. -/
theorem isPrefixMeasurableSet_step_mark_pred (u : S) (m : ℕ) (P : S → ι → Prop) :
    IsPrefixMeasurableSet (m + 1)
      {ω : JumpClockSpace ι | P (M.stateAtStep u ω m) (M.markAtStep u ω m)} := by
  let d := fun s i ↦ (Classical.propDecidable (P s i))
  have hg : ∀ s : S, Measurable fun p : Fin (m + 1) → ι → ℝ ↦
      @decide (P s (M.stepMark s (p (Fin.last m)))) (d s _) := fun s B _ ↦ by
    classical
    rw [show (fun p : Fin (m + 1) → ι → ℝ ↦
          @decide (P s (M.stepMark s (p (Fin.last m)))) (d s _)) ⁻¹' B =
        ⋃ i ∈ Finset.univ.filter (fun i : ι ↦ @decide (P s i) (d s i) ∈ B),
          (fun p : Fin (m + 1) → ι → ℝ ↦ p (Fin.last m)) ⁻¹' {w | M.stepMark s w = i} by
      ext p; simp]
    exact Finset.measurableSet_biUnion _ fun i _ ↦
      (M.measurableSet_stepMark_eq s i).preimage (measurable_pi_apply (Fin.last m))
  have hm : Measurable fun p : Fin (m + 1) → ι → ℝ ↦
      @decide (P (M.statePrefix u m (p ∘ Fin.castSucc))
        (M.stepMark (M.statePrefix u m (p ∘ Fin.castSucc)) (p (Fin.last m)))) (d _ _) :=
    M.measurable_comp_statePrefix (α := Bool) (β := Fin (m + 1) → ι → ℝ) u m
      (fun p ↦ p ∘ Fin.castSucc)
      (Measurable.of_eval fun j : Fin m ↦ measurable_pi_apply j.castSucc)
      (fun s p ↦ @decide (P s (M.stepMark s (p (Fin.last m)))) (d s _)) hg
  refine isPrefixMeasurableSet_iff.mpr
    ⟨_ ⁻¹' {true}, (measurableSet_singleton true).preimage hm, ?_⟩
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  change P (M.stateAtStep u ω m) (M.stepMark (M.stateAtStep u ω m) (ω m)) ↔
    P (M.statePrefix u m (fun j ↦ ω j)) (M.stepMark (M.statePrefix u m (fun j ↦ ω j)) (ω m))
  rw [M.stateAtStep_eq_statePrefix u ω m]

/-- `stateAtStep u · m` is measurable for any measurable space on `S`. -/
theorem measurable_stateAtStep [MeasurableSpace S] (u : S) (m : ℕ) :
    Measurable (fun ω ↦ M.stateAtStep u ω m) :=
  fun B _ ↦ (M.isPrefixMeasurableSet_stateAtStep_pred u m (· ∈ B)).measurableSet

/-- `markAtStep u · m` is measurable for any measurable space on `ι`. -/
theorem measurable_markAtStep [MeasurableSpace ι] (u : S) (m : ℕ) :
    Measurable (fun ω ↦ M.markAtStep u ω m) := by
  rw [show (fun ω ↦ M.markAtStep u ω m) =
      fun ω ↦ M.stepMark (M.statePrefix u m (fun j ↦ ω j)) (ω m) by
    ext ω; rw [markAtStep_apply, M.stateAtStep_eq_statePrefix u ω m]]
  exact M.measurable_comp_statePrefix (α := ι) (β := JumpClockSpace ι) u m (fun ω j ↦ ω j)
    (Measurable.of_eval fun j : Fin m ↦ measurable_pi_apply j.val)
    (fun s ω ↦ M.stepMark s (ω m)) fun s ↦ (M.measurable_stepMark s).comp (measurable_pi_apply m)

private theorem measurable_jumpTimePrefix_aux (u : S) (m : ℕ) :
    Measurable (M.jumpTimePrefix u m) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    M.measurable_comp_statePrefix (α := ℝ) (β := Fin m → ι → ℝ) u k.val
      (fun p j ↦ p ⟨j.val, j.isLt.trans k.isLt⟩)
      (Measurable.of_eval fun j : Fin k.val ↦ measurable_pi_apply
          (⟨j.val, j.isLt.trans k.isLt⟩ : Fin m))
      (fun s p ↦ M.stepHold s (p k)) fun s ↦ (M.measurable_stepHold s).comp (measurable_pi_apply k)

/-- Every preimage of a measurable set under `M.jumpTime u · m` is `m`-prefix measurable. -/
theorem isPrefixMeasurableSet_jumpTime_preimage (u : S) (m : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    IsPrefixMeasurableSet m ((fun ω ↦ M.jumpTime u ω m) ⁻¹' B) :=
  isPrefixMeasurableSet_iff.mpr
    ⟨M.jumpTimePrefix u m ⁻¹' B, hB.preimage (M.measurable_jumpTimePrefix_aux u m),
      by ext ω; simp [M.jumpTime_eq_jumpTimePrefix u ω m]⟩

/-- `jumpTime u · m` is measurable. -/
theorem measurable_jumpTime (u : S) (m : ℕ) : Measurable (fun ω ↦ M.jumpTime u ω m) :=
  fun _ hB ↦ (M.isPrefixMeasurableSet_jumpTime_preimage u m hB).measurableSet

/-- `holdAtStep u · m` is measurable. -/
theorem measurable_holdAtStep (u : S) (m : ℕ) : Measurable (fun ω ↦ M.holdAtStep u ω m) := by
  rw [show (fun ω ↦ M.holdAtStep u ω m) = fun ω ↦ M.jumpTime u ω (m + 1) - M.jumpTime u ω m
    by ext ω; simp [jumpTime_succ]]
  exact (M.measurable_jumpTime u (m + 1)).sub (M.measurable_jumpTime u m)

/-- `explosionTime u` is measurable. -/
theorem measurable_explosionTime (u : S) : Measurable (M.explosionTime u) :=
  Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp (M.measurable_jumpTime u m)

/-- `processAt u t` is measurable for any measurable space on `S`. -/
theorem measurable_processAt [MeasurableSpace S] (u : S) (t : ℝ) :
    Measurable (M.processAt u t) := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [funext (M.processAt_of_neg u ht)]; exact measurable_const
  · intro B hB
    rw [show M.processAt u t ⁻¹' B =
        (⋃ m : ℕ, ({ω | t < M.jumpTime u ω (m + 1)} ∩
          (⋂ k < m, {ω | M.jumpTime u ω (k + 1) ≤ t}) ∩ {ω | M.stateAtStep u ω m ∈ B})) ∪
          ((⋂ m : ℕ, {ω | M.jumpTime u ω (m + 1) ≤ t}) ∩ {ω | u ∈ B}) by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq, processAt]
      split_ifs with hcond
      · let m₀ := @Nat.find _ (Classical.decPred _) hcond.2
        have hm₀_lt : t < M.jumpTime u ω (m₀ + 1) := Nat.find_spec hcond.2
        have hm₀_min : ∀ k < m₀, M.jumpTime u ω (k + 1) ≤ t :=
          fun k hk ↦ not_lt.mp (Nat.find_min hcond.2 hk)
        exact ⟨fun hBm ↦ Or.inl ⟨m₀, ⟨hm₀_lt, hm₀_min⟩, hBm⟩, fun h ↦ h.elim
          (fun ⟨m, ⟨hm_lt, hm_min⟩, hBm⟩ ↦ by
            have hmeq : m = m₀ := le_antisymm
              (not_lt.mp fun hlt ↦ not_lt_of_ge (hm_min m₀ hlt) hm₀_lt)
              (Nat.find_min' hcond.2 hm_lt)
            dsimp only [m₀] at hmeq; rwa [← hmeq])
          (fun ⟨hall, _⟩ ↦ absurd hm₀_lt (not_lt_of_ge (hall m₀)))⟩
      · have hall : ∀ m : ℕ, M.jumpTime u ω (m + 1) ≤ t :=
          fun m ↦ not_lt.mp fun hlt ↦ hcond ⟨ht, m, hlt⟩
        exact ⟨fun hu ↦ Or.inr ⟨hall, hu⟩,
          fun h ↦ h.elim (fun ⟨m, ⟨hlt, _⟩, _⟩ ↦ absurd hlt (not_lt_of_ge (hall m))) And.right⟩]
    exact (MeasurableSet.iUnion fun m ↦
      ((measurableSet_lt measurable_const (M.measurable_jumpTime u (m + 1))).inter
        (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
          measurableSet_le (M.measurable_jumpTime u (k + 1)) measurable_const)).inter
        (hB.preimage (M.measurable_stateAtStep u m))).union
      ((MeasurableSet.iInter fun m ↦
        measurableSet_le (M.measurable_jumpTime u (m + 1)) measurable_const).inter
        (MeasurableSet.const (u ∈ B)))

/-- Every event `{ω | hittingStep u θ ω = k}` is `k`-prefix measurable. -/
theorem isPrefixMeasurableSet_hittingStep_eq (u : S) (θ : Set S) (k : ℕ) :
    IsPrefixMeasurableSet k {ω | M.hittingStep u θ ω = (k : ℕ∞)} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isPrefixMeasurableSet_iff.mpr ⟨∅, MeasurableSet.empty, ?_⟩
    ext ω; simp only [Set.mem_ofPred_eq, Set.preimage_empty, Set.mem_empty_iff_false, iff_false,
      hittingStep_apply, sInf_nat_eq_coe_iff]
    rintro ⟨⟨h1, _⟩, _⟩; omega
  · rw [show {ω | M.hittingStep u θ ω = (k : ℕ∞)} =
        {ω | M.stateAtStep u ω k ∈ θ} ∩ ⋂ j ∈ Finset.Ico 1 k, {ω | M.stateAtStep u ω j ∉ θ} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
        hittingStep_apply, sInf_nat_eq_coe_iff]
      exact ⟨fun ⟨⟨_, hkθ⟩, hp⟩ ↦ ⟨hkθ, fun j ⟨hj1, hjk⟩ hjθ ↦ hp j hjk ⟨hj1, hjθ⟩⟩,
        fun ⟨hkθ, hp⟩ ↦ ⟨⟨hk, hkθ⟩, fun j hjk ⟨hj1, hjθ⟩ ↦ hp j ⟨hj1, hjk⟩ hjθ⟩⟩]
    exact (M.isPrefixMeasurableSet_stateAtStep_pred u k (· ∈ θ)).inter
      (isPrefixMeasurableSet_biInter (Finset.Ico 1 k) fun j hj ↦
        (M.isPrefixMeasurableSet_stateAtStep_pred u j (· ∉ θ)).mono_le (Finset.mem_Ico.mp hj).2.le)

/-- Every event `{ω | firstHitStep u θ ω = k}` is `k`-prefix measurable. -/
theorem isPrefixMeasurableSet_firstHitStep_eq (u : S) (θ : Set S) (k : ℕ) :
    IsPrefixMeasurableSet k {ω | M.firstHitStep u θ ω = (k : ℕ∞)} := by
  rw [show {ω | M.firstHitStep u θ ω = (k : ℕ∞)} =
      {ω | M.stateAtStep u ω k ∈ θ} ∩ ⋂ j ∈ Finset.range k, {ω | M.stateAtStep u ω j ∉ θ} by
    ext ω; simp [firstHitStep_apply, sInf_nat_eq_coe_iff]]
  exact (M.isPrefixMeasurableSet_stateAtStep_pred u k (· ∈ θ)).inter
    (isPrefixMeasurableSet_biInter (Finset.range k) fun j hj ↦
      (M.isPrefixMeasurableSet_stateAtStep_pred u j (· ∉ θ)).mono_le (Finset.mem_range.mp hj).le)

/-- `hittingStep u θ` is measurable. -/
theorem measurable_hittingStep (u : S) (θ : Set S) : Measurable (M.hittingStep u θ) := by
  refine measurable_to_countable' fun x ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [preimage_singleton_top_enat]
    exact (MeasurableSet.iUnion fun m ↦
      (M.isPrefixMeasurableSet_hittingStep_eq u θ m).measurableSet).compl
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
    exact (M.isPrefixMeasurableSet_hittingStep_eq u θ m).measurableSet

/-- `firstHitStep u θ` is measurable. -/
theorem measurable_firstHitStep (u : S) (θ : Set S) : Measurable (M.firstHitStep u θ) := by
  refine measurable_to_countable' fun x ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [preimage_singleton_top_enat]
    exact (MeasurableSet.iUnion fun m ↦
      (M.isPrefixMeasurableSet_firstHitStep_eq u θ m).measurableSet).compl
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
    exact (M.isPrefixMeasurableSet_firstHitStep_eq u θ m).measurableSet

private theorem hittingTime_eq_iInf_inf (u : S) (θ : Set S) (ω : JumpClockSpace ι) :
    M.hittingTime u θ ω =
      (⨅ m : ℕ, @ite _ (M.jumpTime u ω m < M.jumpTime u ω (m + 1) ∧ M.stateAtStep u ω m ∈ θ)
        (Classical.propDecidable _) (ENNReal.ofReal (M.jumpTime u ω m)) ⊤) ⊓
        (@ite _ (M.explosionTime u ω < ⊤ ∧ u ∈ θ) (Classical.propDecidable _)
          (M.explosionTime u ω) ⊤) := by
  rw [hittingTime_apply]; apply le_antisymm
  · refine le_inf (le_iInf fun m ↦ ?_) ?_
    · split_ifs with hm
      · refine sInf_le ⟨M.jumpTime u ω m, ⟨M.jumpTime_nonneg u ω m, ?_⟩, rfl⟩
        rw [M.processAt_eq_of_jumpTime_le_lt u ω le_rfl hm.1]; exact hm.2
      · exact le_top
    · split_ifs with hexp
      · let t := (M.explosionTime u ω).toReal
        have hnot : ¬ ∃ m : ℕ, t < M.jumpTime u ω (m + 1) := fun ⟨m, hm⟩ ↦ by
          have hle := ENNReal.toReal_mono hexp.1.ne
            (le_iSup (fun k ↦ ENNReal.ofReal (M.jumpTime u ω k)) (m + 1))
          rw [ENNReal.toReal_ofReal (M.jumpTime_nonneg u ω (m + 1))] at hle; linarith
        have hproc : M.processAt u t ω = u := by
          unfold processAt; exact dite_eq_right_of_eq_false (eq_false fun hc ↦ hnot hc.2)
        have hmem : ENNReal.ofReal t ∈
            (fun s : ℝ ↦ ENNReal.ofReal s) '' {s : ℝ | 0 ≤ s ∧ M.processAt u s ω ∈ θ} :=
          ⟨t, ⟨ENNReal.toReal_nonneg, hproc.symm ▸ hexp.2⟩, rfl⟩
        rw [← show ENNReal.ofReal t = M.explosionTime u ω from ENNReal.ofReal_toReal hexp.1.ne]
        exact sInf_le hmem
      · exact le_top
  · refine le_sInf ?_; rintro _ ⟨t, ⟨ht0, htθ⟩, rfl⟩
    unfold processAt at htθ; split_ifs at htθ with hcond
    · let m₀ := @Nat.find _ (Classical.decPred _) hcond.2
      have hm₀_lt : t < M.jumpTime u ω (m₀ + 1) := Nat.find_spec hcond.2
      have hm₀_le : M.jumpTime u ω m₀ ≤ t := by
        rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
        · simpa [hm0] using ht0
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
          rw [hk]; exact not_lt.mp (Nat.find_min hcond.2 (by omega))
      refine inf_le_of_left_le (iInf_le_of_le m₀ ?_)
      split_ifs with h <;>
        [exact ENNReal.ofReal_le_ofReal hm₀_le; exact absurd ⟨hm₀_le.trans_lt hm₀_lt, htθ⟩ h]
    · have hexp_le : M.explosionTime u ω ≤ ENNReal.ofReal t := iSup_le fun m ↦
        ENNReal.ofReal_le_ofReal <|
          (M.jumpTime_mono u ω (Nat.le_succ m)).trans (not_lt.mp fun hlt ↦ hcond ⟨ht0, m, hlt⟩)
      refine inf_le_of_right_le ?_
      split_ifs with h
      · exact hexp_le
      · exact absurd ⟨hexp_le.trans_lt ENNReal.ofReal_lt_top, htθ⟩ h

/-- `hittingTime u θ` is measurable for any state space `S` and target set `θ : Set S`. -/
theorem measurable_hittingTime (u : S) (θ : Set S) : Measurable (M.hittingTime u θ) := by
  rw [funext (M.hittingTime_eq_iInf_inf u θ)]
  exact (Measurable.iInf fun m ↦ Measurable.ite
      ((measurableSet_lt (M.measurable_jumpTime u m) (M.measurable_jumpTime u (m + 1))).inter
        (M.isPrefixMeasurableSet_stateAtStep_pred u m (· ∈ θ)).measurableSet)
      (ENNReal.measurable_ofReal.comp (M.measurable_jumpTime u m)) measurable_const).inf
    (Measurable.ite
      ((measurableSet_lt (M.measurable_explosionTime u) measurable_const).inter
        (MeasurableSet.const (u ∈ θ))) (M.measurable_explosionTime u) measurable_const)

/-- Under `markJumpClockMeasure ι`, every holding time `M.holdAtStep u ω m` is almost surely
strictly positive. -/
theorem ae_holdAtStep_pos (u : S) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, ∀ m : ℕ, 0 < M.holdAtStep u ω m := by
  filter_upwards [ae_traj_clock_pos (ι := ι)] with ω hω m
  rw [holdAtStep_apply]; refine (M.lt_stepHold_iff _ _).mpr fun i ↦ ?_
  rw [scaledClock_apply, max_eq_left (hω m i).le]; exact div_pos (hω m i) (M.rate_pos _ i)

/-- Under `markJumpClockMeasure ι`, the jump times `m ↦ M.jumpTime u ω m` are almost surely
strictly increasing. -/
theorem ae_jumpTime_strictMono (u : S) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, StrictMono (M.jumpTime u ω) := by
  filter_upwards [M.ae_holdAtStep_pos u] with ω hpos
  exact strictMono_nat_of_lt_succ fun m ↦ by rw [jumpTime_succ]; linarith [hpos m]

/-- At each `m`-th jump time, `processAt` almost surely equals `stateAtStep u ω m`. -/
theorem ae_processAt_jumpTime (u : S) (m : ℕ) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, M.processAt u (M.jumpTime u ω m) ω = M.stateAtStep u ω m := by
  filter_upwards [M.ae_holdAtStep_pos u] with ω hpos
  exact M.processAt_eq_of_jumpTime_le_lt u ω le_rfl (by rw [jumpTime_succ]; linarith [hpos m])

theorem ae_processAt_zero (u : S) : ∀ᵐ ω ∂markJumpClockMeasure ι, M.processAt u 0 ω = u := by
  simpa using M.ae_processAt_jumpTime u 0

/-- If `u ∈ θ` and the initial holding time is positive, `hittingTime u θ ω = 0`. -/
theorem hittingTime_eq_zero_of_mem {u : S} {θ : Set S} (hu : u ∈ θ) {ω : JumpClockSpace ι}
    (h0 : 0 < M.holdAtStep u ω 0) : M.hittingTime u θ ω = 0 := by
  rw [M.hittingTime_eq_iInf_inf u θ ω, ← bot_eq_zero]
  refine eq_bot_iff.mpr (inf_le_of_left_le (iInf_le_of_le 0 ?_))
  split_ifs with hc <;> [simp; exact absurd ⟨by simpa [jumpTime_succ] using h0, hu⟩ hc]

theorem ae_hittingTime_eq_zero_of_mem {u : S} {θ : Set S} (hu : u ∈ θ) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, M.hittingTime u θ ω = 0 := by
  filter_upwards [M.ae_holdAtStep_pos u] with ω hpos using M.hittingTime_eq_zero_of_mem hu (hpos 0)

/-- If `u ∉ θ` and all holding times are strictly positive, `hittingTime u θ ω` coincides with the
infimum of `ENNReal.ofReal (jumpTime u ω m)` over positive steps `m ≥ 1` visiting `θ`. -/
theorem hittingTime_eq_iInf_of_notMem {u : S} {θ : Set S} (hu : u ∉ θ) {ω : JumpClockSpace ι}
    (hpos : ∀ m : ℕ, 0 < M.holdAtStep u ω m) : M.hittingTime u θ ω =
      ⨅ m ∈ {m : ℕ | 1 ≤ m ∧ M.stateAtStep u ω m ∈ θ}, ENNReal.ofReal (M.jumpTime u ω m) := by
  rw [M.hittingTime_eq_iInf_inf u θ ω]
  have hr : (@ite _ (M.explosionTime u ω < ⊤ ∧ u ∈ θ) (Classical.propDecidable _)
      (M.explosionTime u ω) ⊤) = ⊤ := by split_ifs with h <;> [exact absurd h.2 hu; rfl]
  rw [hr, inf_top_eq]
  refine le_antisymm (le_iInf₂ fun m hm ↦ iInf_le_of_le m ?_) (le_iInf fun m ↦ ?_)
  · have hlt : M.jumpTime u ω m < M.jumpTime u ω (m + 1) := by rw [jumpTime_succ]; linarith [hpos m]
    split_ifs with h <;> [exact le_rfl; exact absurd ⟨hlt, hm.2⟩ h]
  · split_ifs with hm
    · rcases Nat.eq_zero_or_pos m with rfl | hm1
      · exact absurd hm.2 hu
      · exact iInf₂_le m ⟨hm1, hm.2⟩
    · exact le_top

/-- On non-explosive paths with positive holding times, `ENNReal.ofReal t < hittingTime u θ ω`
(`t ≥ 0`) holds iff some jump interval `[jumpTime m, jumpTime (m + 1))` straddles or exceeds `t`
with all states up to step `m` avoiding `θ`. -/
theorem ofReal_lt_hittingTime_iff_of_pos (u : S) (θ : Set S) {t : ℝ} (ht : 0 ≤ t)
    {ω : JumpClockSpace ι} (hpos : ∀ m : ℕ, 0 < M.holdAtStep u ω m)
    (hexp : M.explosionTime u ω = ⊤) : ENNReal.ofReal t < M.hittingTime u θ ω ↔
      ∃ m : ℕ, t < M.jumpTime u ω (m + 1) ∧ ∀ k ≤ m, M.stateAtStep u ω k ∉ θ := by
  have hex_m : ∃ m : ℕ, t < M.jumpTime u ω (m + 1) := by
    by_contra hnot
    have hle : M.explosionTime u ω ≤ ENNReal.ofReal t := iSup_le fun m ↦ ENNReal.ofReal_le_ofReal <|
      (M.jumpTime_mono u ω (Nat.le_succ m)).trans (not_lt.mp fun hlt ↦ hnot ⟨m, hlt⟩)
    exact not_lt_of_ge (hexp ▸ hle) ENNReal.ofReal_lt_top
  constructor
  · intro hlt
    let m₀ := @Nat.find _ (Classical.decPred _) hex_m
    have hm₀_lt : t < M.jumpTime u ω (m₀ + 1) := Nat.find_spec hex_m
    have hm₀_le : M.jumpTime u ω m₀ ≤ t := by
      rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
      · simpa [hm0] using ht
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
        rw [hk]; exact not_lt.mp (Nat.find_min hex_m (by omega))
    refine ⟨m₀, hm₀_lt, fun k hk hkθ ↦ ?_⟩
    have hproc := M.processAt_eq_of_jumpTime_le_lt u ω (m := k) le_rfl
      (by rw [jumpTime_succ]; linarith [hpos k])
    have hhit_le : M.hittingTime u θ ω ≤ ENNReal.ofReal (M.jumpTime u ω k) :=
      sInf_le ⟨M.jumpTime u ω k, ⟨M.jumpTime_nonneg u ω k, hproc.symm ▸ hkθ⟩, rfl⟩
    exact not_lt_of_ge (hhit_le.trans (ENNReal.ofReal_le_ofReal
      ((M.jumpTime_mono u ω hk).trans hm₀_le))) hlt
  · rintro ⟨m, hm_lt, havoid⟩
    rw [M.hittingTime_eq_iInf_of_notMem (by simpa using havoid 0 (Nat.zero_le m)) hpos]
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hm_lt)
      (le_iInf₂ fun k hk ↦ ENNReal.ofReal_le_ofReal (M.jumpTime_mono u ω ?_))
    by_contra hnotle; exact havoid k (Nat.le_of_lt_succ (lt_of_not_ge hnotle)) hk.2

theorem ae_ofReal_lt_hittingTime_iff (u : S) (θ : Set S) {t : ℝ} (ht : 0 ≤ t)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, (ENNReal.ofReal t < M.hittingTime u θ ω ↔
      ∃ m : ℕ, t < M.jumpTime u ω (m + 1) ∧ ∀ k ≤ m, M.stateAtStep u ω k ∉ θ) := by
  filter_upwards [M.ae_holdAtStep_pos u, hexp] with ω hpos htop
  exact M.ofReal_lt_hittingTime_iff_of_pos u θ ht hpos htop

/-- Every positive jump time `M.jumpTime u · m` (`1 ≤ m`) is atomless under
`markJumpClockMeasure ι`. -/
theorem markJumpClockMeasure_jumpTime_eq_zero (u : S) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    markJumpClockMeasure ι {ω | M.jumpTime u ω m = t} = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  let H : Set ((Fin k → ι → ℝ) × JumpClockSpace ι) :=
    {q | M.jumpTimePrefix u k q.1 + M.stepHold (M.statePrefix u k q.1) (q.2 0) = t}
  have hH_meas : MeasurableSet H := measurableSet_eq_fun
    (((M.measurable_jumpTimePrefix_aux u k).comp measurable_fst).add
      (M.measurable_comp_statePrefix (α := ℝ) (β := (Fin k → ι → ℝ) × JumpClockSpace ι)
        u k Prod.fst measurable_fst (fun s q ↦ M.stepHold s (q.2 0)) fun s ↦
          (M.measurable_stepHold s).comp ((measurable_pi_apply 0).comp measurable_snd)))
    measurable_const
  rw [show {ω : JumpClockSpace ι | M.jumpTime u ω (k + 1) = t} =
      (fun ω ↦ (fun j : Fin k ↦ ω j, shiftJumpClock k ω)) ⁻¹' H by
        ext ω; simp [H, jumpTime_succ, holdAtStep_apply, M.jumpTime_eq_jumpTimePrefix u ω k,
          M.stateAtStep_eq_statePrefix u ω k],
    ← Measure.map_apply ((Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.val).prodMk
      (measurable_shiftJumpClock k)) hH_meas,
    map_prefix_prod_shiftJumpClock (ι := ι) k, Measure.prod_apply hH_meas]
  have hsec : ∀ p : Fin k → ι → ℝ, markJumpClockMeasure ι (Prod.mk p ⁻¹' H) = 0 := fun p ↦ by
    let s := M.statePrefix u k p
    have hm0 : Measurable fun ω' : JumpClockSpace ι ↦ M.stepHold s (ω' 0) :=
      (M.measurable_stepHold s).comp (measurable_pi_apply 0)
    have hlaw : (markJumpClockMeasure ι).map (fun ω' : JumpClockSpace ι ↦ M.stepHold s (ω' 0)) =
        expMeasure (M.totalRate s) := by
      rw [show (fun ω' : JumpClockSpace ι ↦ M.stepHold s (ω' 0)) =
          M.stepHold s ∘ (fun ω' ↦ ω' 0) from rfl,
        ← Measure.map_map (M.measurable_stepHold s) (measurable_pi_apply 0),
        (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq]
      exact (M.hasLaw_stepHold s).map_eq
    rw [show Prod.mk p ⁻¹' H =
          (fun ω' : JumpClockSpace ι ↦ M.stepHold s (ω' 0)) ⁻¹' {t - M.jumpTimePrefix u k p} by
        ext ω'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, H, s]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ← Measure.map_apply hm0 (measurableSet_singleton _), hlaw]
    exact measure_singleton _
  simp_rw [hsec]; simp

/-- When `u ∉ θ` and explosion occurs with probability zero, `hittingTime u θ` has no point masses
at any real value `ENNReal.ofReal t`. -/
theorem markJumpClockMeasure_hittingTime_eq_ofReal_zero_of_notMem {u : S} {θ : Set S} (hu : u ∉ θ)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) (t : ℝ) :
    markJumpClockMeasure ι {ω | M.hittingTime u θ ω = ENNReal.ofReal t} = 0 := by
  classical
  have hsub : ∀ᵐ ω ∂markJumpClockMeasure ι,
      M.hittingTime u θ ω = ENNReal.ofReal t → ∃ m : ℕ, 1 ≤ m ∧ M.jumpTime u ω m = max t 0 := by
    filter_upwards [M.ae_holdAtStep_pos u, hexp] with ω hpos htop hhit
    let b : ℕ → ℝ≥0∞ := fun m ↦
      if 1 ≤ m ∧ M.stateAtStep u ω m ∈ θ then ENNReal.ofReal (M.jumpTime u ω m) else ⊤
    have hb_inf : (⨅ m : ℕ, b m) = ENNReal.ofReal t := by
      rw [← hhit, M.hittingTime_eq_iInf_of_notMem hu hpos]
      exact le_antisymm (le_iInf₂ fun m hm ↦ iInf_le_of_le m (by simp [b, hm.1, hm.2]))
        (le_iInf fun m ↦ by dsimp [b]; split_ifs with h <;> [exact iInf₂_le m h; exact le_top])
    have hex_big : ∃ N : ℕ, max t 0 + 1 < M.jumpTime u ω N := by
      by_contra hnot
      have hle : M.explosionTime u ω ≤ ENNReal.ofReal (max t 0 + 1) :=
        iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hnot ⟨N, hlt⟩)
      exact not_lt_of_ge (htop ▸ hle) ENNReal.ofReal_lt_top
    rcases hex_big with ⟨N, hN⟩; by_contra hnone; push Not at hnone
    have hlt_all : ∀ m ∈ Finset.range N, ENNReal.ofReal t < b m := fun m _ ↦ by
      refine lt_of_le_of_ne (hb_inf ▸ iInf_le b m) fun heq ↦ ?_
      dsimp [b] at heq; split_ifs at heq with hm
      · refine hnone m hm.1 ?_
        rcases le_or_gt 0 t with ht0 | htneg
        · rw [max_eq_left ht0]
          exact ((ENNReal.ofReal_eq_ofReal_iff ht0 (M.jumpTime_nonneg u ω m)).mp heq).symm
        · rw [max_eq_right htneg.le]; rw [ENNReal.ofReal_of_nonpos htneg.le] at heq
          exact le_antisymm (ENNReal.ofReal_eq_zero.mp heq.symm) (M.jumpTime_nonneg u ω m)
      · exact ENNReal.ofReal_ne_top heq
    let c := min (ENNReal.ofReal (max t 0 + 1)) ((Finset.range N).inf b)
    have hlt_c : ENNReal.ofReal t < c := lt_min
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_left t 0]))
      ((Finset.lt_inf_iff ENNReal.ofReal_lt_top).mpr hlt_all)
    have hc_le : c ≤ ⨅ m : ℕ, b m := le_iInf fun m ↦ by
      by_cases hmN : m < N
      · exact (min_le_right _ _).trans (Finset.inf_le (Finset.mem_range.mpr hmN))
      · refine (min_le_left _ _).trans ?_; dsimp [b]; split_ifs
        · exact ENNReal.ofReal_le_ofReal (hN.le.trans (M.jumpTime_mono u ω (not_lt.mp hmN)))
        · exact le_top
    exact not_lt_of_ge (hb_inf ▸ hc_le) hlt_c
  have hae_zero : ∀ᵐ ω ∂markJumpClockMeasure ι, ¬ ∃ m : ℕ, 1 ≤ m ∧ M.jumpTime u ω m = max t 0 := by
    rw [eventually_iff_exists_mem]
    refine ⟨(⋃ m : {m : ℕ // 1 ≤ m}, {ω | M.jumpTime u ω m.val = max t 0})ᶜ,
      compl_mem_ae_iff.mpr (measure_iUnion_null_iff.mpr fun m ↦
        M.markJumpClockMeasure_jumpTime_eq_zero u m.property (max t 0)),
      fun ω hω ⟨m, hm1, hjm⟩ ↦ hω (Set.mem_iUnion.mpr ⟨⟨m, hm1⟩, hjm⟩)⟩
  refine compl_mem_ae_iff.mp ?_
  filter_upwards [hsub, hae_zero] with ω h1 h2 hhit using h2 (h1 hhit)

/-- For every `t > 0`, `hittingTime u θ` has probability zero of equaling `ENNReal.ofReal t` on
non-explosive processes regardless of whether `u ∈ θ`. -/
theorem markJumpClockMeasure_hittingTime_eq_ofReal_zero_of_pos (u : S) (θ : Set S) {t : ℝ}
    (ht : 0 < t) (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    markJumpClockMeasure ι {ω | M.hittingTime u θ ω = ENNReal.ofReal t} = 0 := by
  by_cases hu : u ∈ θ
  · refine compl_mem_ae_iff.mp ?_
    filter_upwards [M.ae_hittingTime_eq_zero_of_mem hu] with ω h0 hhit
    exact (ENNReal.ofReal_pos.mpr ht).ne (h0.symm.trans hhit)
  · exact M.markJumpClockMeasure_hittingTime_eq_ofReal_zero_of_notMem hu hexp t

/-- On non-explosive processes, the hitting-time survival function
`t ↦ (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime u θ ω}` is continuous on
`[0, ∞)`. -/
theorem continuousOn_measureReal_lt_hittingTime (u : S) (θ : Set S)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    ContinuousOn
      (fun t : ℝ ↦ (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime u θ ω})
      (Set.Ici 0) := by
  let f : ℝ → ℝ := fun t ↦
    (markJumpClockMeasure ι).real {ω | ENNReal.ofReal t < M.hittingTime u θ ω}
  have hanti : Antitone f := fun t₁ t₂ hle ↦
    measureReal_mono (fun _ h ↦ (ENNReal.ofReal_le_ofReal hle).trans_lt h) (measure_ne_top _ _)
  intro t₀ ht₀; rw [Set.mem_Ici] at ht₀; rw [ContinuousWithinAt, tendsto_order]
  have hright : Tendsto (fun n : ℕ ↦ f (t₀ + 1 / (n + 1 : ℝ))) atTop (𝓝 (f t₀)) := by
    let A : ℕ → Set (JumpClockSpace ι) := fun n ↦
      {ω | ENNReal.ofReal (t₀ + 1 / (n + 1 : ℝ)) < M.hittingTime u θ ω}
    have hmono : Monotone A := fun n₁ n₂ hn _ h ↦ (ENNReal.ofReal_le_ofReal (by gcongr)).trans_lt h
    have hiU : (⋃ n : ℕ, A n) = {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · have hpos_n : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hn
      · rcases eq_or_ne (M.hittingTime u θ ω) ⊤ with htop | hne
        · exact ⟨0, htop ▸ ENNReal.ofReal_lt_top⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
            (sub_pos.mpr ((ENNReal.ofReal_lt_iff_lt_toReal ht₀ hne).mp hlt))
          have hpos_n : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
          exact ⟨n, (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hne).mpr (by linarith)⟩
    have htend := tendsto_measure_iUnion_atTop (μ := markJumpClockMeasure ι) hmono
    rw [hiU] at htend; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := ((tendsto_order.mp hright).1 a ha).exists
    exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      (Iio_mem_nhds (lt_add_of_pos_right t₀ (by positivity)))
      fun t (ht : t < t₀ + 1 / (N + 1 : ℝ)) ↦ hN.trans_le (hanti ht.le))
  · rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ (hanti ht).trans_lt hb
    · have hleft : Tendsto (fun n : ℕ ↦ f (max 0 (t₀ - 1 / (n + 1 : ℝ)))) atTop (𝓝 (f t₀)) := by
        let B : ℕ → Set (JumpClockSpace ι) := fun n ↦
          {ω | ENNReal.ofReal (max 0 (t₀ - 1 / (n + 1 : ℝ))) < M.hittingTime u θ ω}
        have hB_anti : Antitone B := fun n₁ n₂ hn _ h ↦
          (ENNReal.ofReal_le_ofReal (max_le_max_left 0 (by gcongr))).trans_lt h
        have hiI : (⋂ n : ℕ, B n) = {ω | ENNReal.ofReal t₀ ≤ M.hittingTime u θ ω} := by
          ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, B]
          refine ⟨fun hall ↦ not_lt.mp fun hlt ↦ ?_, fun hle n ↦ lt_of_lt_of_le
            ((ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr
              (max_lt ht₀_pos (sub_lt_self t₀ (by positivity)))) hle⟩
          have hlt_r : (M.hittingTime u θ ω).toReal < t₀ := by
            have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
            rwa [ENNReal.toReal_ofReal ht₀_pos.le] at this
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_r)
          have hge : (M.hittingTime u θ ω).toReal < max 0 (t₀ - 1 / (n + 1 : ℝ)) :=
            lt_of_lt_of_le (by linarith) (le_max_right _ _)
          exact not_lt_of_ge (ENNReal.ofReal_toReal hlt.ne_top ▸ ENNReal.ofReal_le_ofReal hge.le)
            (hall n)
        have htend := tendsto_measure_iInter_atTop (μ := markJumpClockMeasure ι)
          (fun _ ↦
            (measurableSet_lt measurable_const (M.measurable_hittingTime u θ)).nullMeasurableSet)
          hB_anti ⟨0, measure_ne_top _ _⟩
        have hnull := M.markJumpClockMeasure_hittingTime_eq_ofReal_zero_of_pos u θ ht₀_pos hexp
        have hmeq : markJumpClockMeasure ι {ω | ENNReal.ofReal t₀ ≤ M.hittingTime u θ ω} =
            markJumpClockMeasure ι {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω} := by
          rw [show {ω | ENNReal.ofReal t₀ ≤ M.hittingTime u θ ω} =
              {ω | M.hittingTime u θ ω = ENNReal.ofReal t₀} ∪
                {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω} by
              ext ω; simp [le_iff_eq_or_lt, eq_comm]]
          exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, zero_add]))
            (measure_mono Set.subset_union_right)
        rw [hiI, hmeq] at htend; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
      obtain ⟨N, hN⟩ := ((tendsto_order.mp hleft).2 b hb).exists
      exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
        (Ioi_mem_nhds (max_lt ht₀_pos (sub_lt_self t₀ (by positivity))))
        fun t (ht : max 0 (t₀ - 1 / (N + 1 : ℝ)) < t) ↦ (hanti ht.le).trans_lt hN)

/-- The discrete-time state trajectory `ω ↦ (n ↦ M.stateAtStep u ω n)` has law
`markovChainLaw (Measure.dirac u) M.embeddedKernel` under `markJumpClockMeasure ι`. -/
theorem hasLaw_stateAtStep [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S] (u : S) :
    HasLaw (fun ω n ↦ M.stateAtStep u ω n)
      (TauCeti.Probability.markovChainLaw (Measure.dirac u) M.embeddedKernel)
      (markJumpClockMeasure ι) := by
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ M.stateAtStep u ω n) (markJumpClockMeasure ι) :=
    fun n ↦ (M.measurable_stateAtStep u n).aemeasurable
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hmeas]
  intro n; induction n with
  | zero =>
    intro w; rw [TauCeti.Probability.prefixLaw_singleton_eq_measure (fun i ↦ hmeas i.val) w,
      Fin.prod_univ_zero,
      mul_one, show {ω : JumpClockSpace ι | ∀ i : Fin 1, M.stateAtStep u ω i.val = w i} =
        {ω | u = w 0} by ext ω; simp [Fin.forall_fin_one]]
    by_cases hw : u = w 0 <;> [subst hw; skip] <;> simp [*]
  | succ n ih =>
    intro w; rw [TauCeti.Probability.prefixLaw_singleton_eq_measure (fun i ↦ hmeas i.val) w]
    let F : Set (JumpClockSpace ι) :=
      {ω | ∀ i : Fin (n + 1), M.stateAtStep u ω i.val = w i.castSucc}
    have hF_pre : IsPrefixMeasurableSet n F := by
      rw [show F = ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          {ω | M.stateAtStep u ω i.val = w i.castSucc} by ext ω; simp [F]]
      exact isPrefixMeasurableSet_biInter _ fun a _ ↦
        (M.isPrefixMeasurableSet_stateAtStep_pred u a.val (· = w a.castSucc)).mono_le
          (Nat.lt_succ_iff.mp a.isLt)
    let s_last := w (Fin.last n).castSucc
    let B : Set (JumpClockSpace ι) :=
      {ω' | M.step (M.stepMark s_last (ω' 0)) s_last = w (Fin.last (n + 1))}
    let _ : MeasurableSpace ι := ⊤
    have hm : Measurable fun v : ι → ℝ ↦ M.step (M.stepMark s_last v) s_last :=
      (Measurable.of_discrete (f := fun i : ι ↦ M.step i s_last)).comp
        (M.measurable_stepMark s_last)
    have hB_meas : MeasurableSet B :=
      (measurableSet_singleton _).preimage (hm.comp (measurable_pi_apply 0))
    have hsplit : {ω : JumpClockSpace ι | ∀ i : Fin (n + 2), M.stateAtStep u ω i.val = w i} =
        F ∩ shiftJumpClock n ⁻¹' B := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, F, B,
        shiftJumpClock_apply, zero_add]
      rw [Fin.forall_fin_succ']; refine and_congr_right fun hprev ↦ ?_
      have hlast : M.stateAtStep u ω n = s_last := by simpa [s_last] using hprev (Fin.last n)
      simp [Fin.val_last, stateAtStep_succ, hlast]
    rw [hsplit, markJumpClockMeasure_inter_preimage_shiftJumpClock hF_pre hB_meas]
    have hF_eq : markJumpClockMeasure ι F = Measure.dirac u {w 0} *
        ∏ i : Fin n, M.embeddedKernel (w i.castSucc.castSucc) {w i.succ.castSucc} := by
      have hih := ih (w ∘ Fin.castSucc)
      rw [TauCeti.Probability.prefixLaw_singleton_eq_measure (fun i ↦ hmeas i.val)] at hih
      simpa [F, Function.comp_def] using hih
    have hB_eq : markJumpClockMeasure ι B = M.embeddedKernel s_last {w (Fin.last (n + 1))} := by
      rw [show B = (fun ω' : JumpClockSpace ι ↦ ω' 0) ⁻¹'
          ((fun v : ι → ℝ ↦ M.step (M.stepMark s_last v) s_last) ⁻¹' {w (Fin.last (n + 1))})
          from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) ((measurableSet_singleton _).preimage hm),
        (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq,
        ← Measure.map_apply hm (measurableSet_singleton _), (M.hasLaw_step_stepMark s_last).map_eq]
    rw [hF_eq, hB_eq, Fin.prod_univ_castSucc, mul_assoc]; rfl

end Trajectory
end MarkJumpProcess
end ProbabilityTheory
