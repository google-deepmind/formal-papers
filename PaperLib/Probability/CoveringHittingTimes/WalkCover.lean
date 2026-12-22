module

public import PaperLib.Probability.CoveringHittingTimes.CoverTime
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting

/-!
# Mean Cover Times and Sequential Walk Cover Bounds

For a homogeneous discrete-time Markov kernel `κ : Kernel S S` on a measurable state space `S`,
`ProbabilityTheory.Kernel.meanCoverAfter κ A x` and `ProbabilityTheory.Kernel.meanCoverTime κ x`
measure the `ℝ≥0∞`-valued expected pathwise subset and global covering times started from `x : S`.

On general measurable state spaces, we establish empty-set and singleton boundary values, target-set
monotonicity, and `⊤` divergence for infinite target sets. Assuming measurable singletons, we prove
starting-state insertion/removal invariance (`meanCoverAfter_insert_self`,
`meanCoverAfter_diff_singleton_self`), measurability in the initial state, mixture disintegration
under `markovChainLaw ν κ` and arbitrary `HasLaw` realizations, and sequential waypoint bounds
along finite walks `w 0, …, w L` via recursive strong-Markov stopping times, together with
`[Nontrivial S]` witnesses attaining sharp finite walk equality and asymmetric infinite cover time.

## Main declarations

- `ProbabilityTheory.Kernel.meanCoverAfter`, `ProbabilityTheory.Kernel.meanCoverTime`: expected
  subset and global covering times, monotonicity, infinite-set behavior, starting-state reduction,
  measurability, and `markovChainLaw` / `HasLaw` disintegrations.
- `ProbabilityTheory.Kernel.meanHittingTime_le_sum_chain`,
  `ProbabilityTheory.Kernel.meanCoverAfter_le_sum_meanHittingTime`,
  `ProbabilityTheory.Kernel.meanCoverAfter_le_sum_commuteTime`: directed hitting chain inequality
  and sequential walk hitting and commute upper bounds on subset cover times.
- `ProbabilityTheory.Kernel.exists_walk_meanCoverAfter_eq_one`,
  `ProbabilityTheory.Kernel.exists_meanCoverAfter_pair_eq_top`: `[Nontrivial S]` sharpness and
  finite-vs-infinite cover-time witnesses.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

private lemma measurable_toENNReal_coverAfter_coord {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (A : Set S) :
    Measurable fun ω : ℕ → S ↦ ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω) := by
  by_cases hA : A.Finite
  · exact (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (Filtration.adapted_piLE.isStoppingTime_coverAfter_of_finite (n := 0) hA).measurable'
  · have heq : (fun ω : ℕ → S ↦ ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω)) =
        fun _ ↦ (⊤ : ℝ≥0∞) := by
      ext ω
      rw [coverAfter_eq_top_iff.mpr (Or.inl hA)]
      exact ENat.toENNReal_top
    rw [heq]
    exact measurable_const

namespace ProbabilityTheory.Kernel

/-! ### Mean subset and global cover times -/

section Definitions

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The **mean subset cover time** of a Markov kernel `κ` over a target subset `A : Set S` started
from `x : S`, defined as the `ℝ≥0∞`-valued Lebesgue expectation of `coverAfter` from time `0` under
`markovChainLaw (Measure.dirac x) κ`. -/
noncomputable def meanCoverAfter (A : Set S) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω)
    ∂markovChainLaw (Measure.dirac x) κ

/-- The **mean global cover time** of a Markov kernel `κ` started from `x : S`, defined as the
`ℝ≥0∞`-valued Lebesgue expectation of `coverTime` under `markovChainLaw (Measure.dirac x) κ`. -/
noncomputable def meanCoverTime (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (coverTime (fun n ω ↦ ω n) ω)
    ∂markovChainLaw (Measure.dirac x) κ

/-- Definitional expansion of `meanCoverAfter`. -/
theorem meanCoverAfter_def (A : Set S) (x : S) :
    κ.meanCoverAfter A x = ∫⁻ ω, ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω)
      ∂markovChainLaw (Measure.dirac x) κ := (rfl)

/-- Definitional expansion of `meanCoverTime`. -/
theorem meanCoverTime_def (x : S) :
    κ.meanCoverTime x = ∫⁻ ω, ENat.toENNReal (coverTime (fun n ω ↦ ω n) ω)
      ∂markovChainLaw (Measure.dirac x) κ := (rfl)

/-- The mean global cover time coincides with the mean subset cover time of `Set.univ`. -/
theorem meanCoverTime_eq_meanCoverAfter_univ (x : S) :
    κ.meanCoverTime x = κ.meanCoverAfter Set.univ x := by
  rw [meanCoverTime_def, meanCoverAfter_def]
  exact lintegral_congr fun ω ↦ by rw [coverTime_def]; rfl

/-- Covering the empty target set takes zero expected time. -/
@[simp, grind =]
theorem meanCoverAfter_empty (x : S) : κ.meanCoverAfter ∅ x = 0 := by
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  simp [meanCoverAfter_def, hzero]

/-- Covering a singleton `{y}` from `x` has mean equal to `κ.meanHittingTime x y`. -/
@[simp, grind =]
theorem meanCoverAfter_singleton (x y : S) :
    κ.meanCoverAfter {y} x = κ.meanHittingTime x y := by
  rw [meanCoverAfter_def, meanHittingTime_def, meanSetHittingTime_def]
  simp only [coverAfter_singleton_apply]

/-- Mean subset cover time is monotone in the target subset `A`. -/
theorem meanCoverAfter_mono (x : S) : Monotone (fun A ↦ κ.meanCoverAfter A x) := by
  intro A B hAB
  dsimp only
  rw [meanCoverAfter_def, meanCoverAfter_def]
  exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (coverAfter_apply_mono _ 0 ω hAB)

/-- Every infinite target subset `A` has infinite mean cover time `⊤` from every starting state. -/
theorem meanCoverAfter_eq_top_of_infinite {A : Set S} (hA : A.Infinite) (x : S) :
    κ.meanCoverAfter A x = ⊤ := by
  rw [meanCoverAfter_def]
  have htop : ∀ ω : ℕ → S, ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω) = ⊤ := fun ω ↦ by
    rw [coverAfter_eq_top_iff.mpr (Or.inl hA)]; exact ENat.toENNReal_top
  simp_rw [htop]
  rw [MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- On an infinite state space, the mean global cover time is `⊤` from every starting state. -/
theorem meanCoverTime_eq_top_of_infinite [Infinite S] (x : S) :
    κ.meanCoverTime x = ⊤ := by
  rw [meanCoverTime_eq_meanCoverAfter_univ]
  exact κ.meanCoverAfter_eq_top_of_infinite Set.infinite_univ x

end Definitions

section MeasurableSingletonsBasic

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ]

/-- Adjoining the starting state `x` to `A` does not change `κ.meanCoverAfter` from `x`. -/
theorem meanCoverAfter_insert_self (A : Set S) (x : S) :
    κ.meanCoverAfter (insert x A) x = κ.meanCoverAfter A x := by
  rw [meanCoverAfter_def, meanCoverAfter_def]
  refine lintegral_congr_ae ?_
  filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω
  refine congrArg ENat.toENNReal ?_
  rw [coverAfter_insert]
  have hhit0 : Function.hittingAfter (fun n ↦ ω n) {x} 0 = ((0 : ℕ) : WithTop ℕ) :=
    le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω))
  rw [hhit0, sup_eq_right.mpr (le_coverAfter _ A 0 ω)]

/-- Removing the starting state `x` from `A` does not change `κ.meanCoverAfter` from `x`. -/
theorem meanCoverAfter_diff_singleton_self (A : Set S) (x : S) :
    κ.meanCoverAfter (A \ {x}) x = κ.meanCoverAfter A x := by
  by_cases hx : x ∈ A
  · rw [← κ.meanCoverAfter_insert_self (A \ {x}) x, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem hx]
  · rw [Set.sdiff_singleton_eq_self hx]

/-- Covering the starting singleton `{x}` from `x` takes zero expected time. -/
theorem meanCoverAfter_singleton_self (x : S) : κ.meanCoverAfter {x} x = 0 := by
  rw [κ.meanCoverAfter_singleton, κ.meanHittingTime_self]

/-- On a state space with measurable singletons, `x ↦ κ.meanCoverAfter A x` is measurable for every
subset `A : Set S` (finite or infinite). -/
@[fun_prop]
theorem measurable_meanCoverAfter (A : Set S) :
    Measurable (κ.meanCoverAfter A) := by
  have heq : κ.meanCoverAfter A = fun x ↦
      ∫⁻ ω, ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω) ∂κ.markovChainKernel x := by
    ext x; rw [meanCoverAfter_def, markovChainKernel_apply]
  rw [heq]
  exact Measurable.lintegral_kernel (measurable_toENNReal_coverAfter_coord A)

/-- On a state space with measurable singletons, `κ.meanCoverTime` is measurable. -/
@[fun_prop]
theorem measurable_meanCoverTime : Measurable κ.meanCoverTime := by
  rw [funext κ.meanCoverTime_eq_meanCoverAfter_univ]
  exact κ.measurable_meanCoverAfter Set.univ

/-- **Mixture disintegration of expected cover times.** Under `markovChainLaw ν κ` for an arbitrary
initial measure `ν`, the expected covering time of any subset `A : Set S` equals
`∫⁻ x, κ.meanCoverAfter A x ∂ν`. -/
theorem lintegral_coverAfter_markovChainLaw_eq (ν : Measure S) (A : Set S) :
    ∫⁻ ω, ENat.toENNReal (coverAfter (fun n ω ↦ ω n) A 0 ω) ∂markovChainLaw ν κ =
      ∫⁻ x, κ.meanCoverAfter A x ∂ν := by
  rw [Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable
      (measurable_toENNReal_coverAfter_coord A).aemeasurable]
  exact lintegral_congr fun x ↦ by rw [markovChainKernel_apply, meanCoverAfter_def]

/-- **Mixture disintegration of expected global cover time.** Under `markovChainLaw ν κ`, the
expected global covering time equals `∫⁻ x, κ.meanCoverTime x ∂ν`. -/
theorem lintegral_coverTime_markovChainLaw_eq (ν : Measure S) :
    ∫⁻ ω, ENat.toENNReal (coverTime (fun n ω ↦ ω n) ω) ∂markovChainLaw ν κ =
      ∫⁻ x, κ.meanCoverTime x ∂ν := by
  have h1 : ∀ ω : ℕ → S,
      coverTime (fun n ω ↦ ω n) ω = coverAfter (fun n ω ↦ ω n) Set.univ 0 ω := fun _ ↦ by
    rw [coverTime_def]; rfl
  simp_rw [h1, κ.lintegral_coverAfter_markovChainLaw_eq ν Set.univ,
    κ.meanCoverTime_eq_meanCoverAfter_univ]

end MeasurableSingletonsBasic

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.HasLaw

/-- **Process-level expected subset cover time.** For any stochastic process `X : ℕ → Ω → S` whose
trajectory has law `markovChainLaw ν κ` on a state space with measurable singletons, the expected
subset cover time of `A` equals `∫⁻ x, κ.meanCoverAfter A x ∂ν`. -/
theorem lintegral_coverAfter_eq {S Ω : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S} {P : Measure Ω}
    {X : ℕ → Ω → S} (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) P) (A : Set S) :
    ∫⁻ ω, ENat.toENNReal (coverAfter X A 0 ω) ∂P =
      ∫⁻ x, κ.meanCoverAfter A x ∂ν := by
  have hmap := MeasureTheory.lintegral_map' (μ := P)
    (f := fun w : ℕ → S ↦ ENat.toENNReal (coverAfter (fun n w ↦ w n) A 0 w))
    (g := fun ω n ↦ X n ω) (measurable_toENNReal_coverAfter_coord A).aemeasurable hX.aemeasurable
  rw [hX.map_eq] at hmap
  have hcomp : ∀ ω : Ω,
      coverAfter X A 0 ω = coverAfter (fun n w ↦ w n) A 0 (fun n ↦ X n ω) := fun ω ↦
    coverAfter_comp (fun n (w : ℕ → S) ↦ w n) (fun ω n ↦ X n ω) A 0 ω
  simp_rw [hcomp]
  exact hmap.symm.trans (κ.lintegral_coverAfter_markovChainLaw_eq ν A)

/-- **Process-level expected global cover time.** For any stochastic process `X : ℕ → Ω → S` whose
trajectory has law `markovChainLaw ν κ` on a state space with measurable singletons, the expected
global cover time equals `∫⁻ x, κ.meanCoverTime x ∂ν`. -/
theorem lintegral_coverTime_eq {S Ω : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S} {P : Measure Ω}
    {X : ℕ → Ω → S} (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) P) :
    ∫⁻ ω, ENat.toENNReal (coverTime X ω) ∂P =
      ∫⁻ x, κ.meanCoverTime x ∂ν := by
  have h1 : ∀ ω : Ω, coverTime X ω = coverAfter X Set.univ 0 ω := fun _ ↦ by
    rw [coverTime_def]; rfl
  simp_rw [h1, hX.lintegral_coverAfter_eq Set.univ, κ.meanCoverTime_eq_meanCoverAfter_univ]

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory.Kernel

/-! ### Sequential waypoint hitting and walk/commute cover bounds -/

section WaypointPath

private noncomputable def waypointTime {S : Type*} (w : ℕ → S) : ℕ → (ℕ → S) → WithTop ℕ
  | 0, ω => Function.hittingAfter ω {w 0} 0
  | i + 1, ω =>
    if waypointTime w i ω = ⊤ then ⊤
    else waypointTime w i ω +
      Function.hittingAfter
        (stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω) {w (i + 1)} 0

private lemma waypointTime_succ_of_eq_top {S : Type*} (w : ℕ → S) (i : ℕ) {ω : ℕ → S}
    (h : waypointTime w i ω = ⊤) : waypointTime w (i + 1) ω = ⊤ :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

private lemma waypointTime_succ_of_ne_top {S : Type*} (w : ℕ → S) (i : ℕ) {ω : ℕ → S}
    (h : waypointTime w i ω ≠ ⊤) :
    waypointTime w (i + 1) ω = waypointTime w i ω +
      Function.hittingAfter
        (stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω) {w (i + 1)} 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma waypointTime_succ_toENNReal {S : Type*} (w : ℕ → S) (i : ℕ) (ω : ℕ → S) :
    ENat.toENNReal (waypointTime w (i + 1) ω) =
      ENat.toENNReal (waypointTime w i ω) +
        {ω' : ℕ → S | waypointTime w i ω' ≠ ⊤}.indicator
          (fun ω' ↦ ENat.toENNReal (Function.hittingAfter
            (stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω') {w (i + 1)} 0)) ω := by
  by_cases htop : waypointTime w i ω = ⊤
  · have hnot : ω ∉ {ω' : ℕ → S | waypointTime w i ω' ≠ ⊤} := by simp [htop]
    rw [Set.indicator_of_notMem hnot, add_zero, waypointTime_succ_of_eq_top w i htop, htop]
  · rw [Set.indicator_of_mem htop, waypointTime_succ_of_ne_top w i htop]
    exact ENat.toENNReal_add _ _

private lemma waypointTime_visits_and_end {S : Type*} (w : ℕ → S) (i : ℕ) {ω : ℕ → S}
    (hfin : waypointTime w i ω ≠ ⊤) :
    stoppedValue (fun n x ↦ x n) (waypointTime w i) ω = w i ∧
      ∀ r ≤ i, ∃ j ≤ (waypointTime w i ω).untopA, ω j = w r := by
  induction i with
  | zero =>
    have hmem := Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top hfin)
    refine ⟨hmem, fun r hr ↦ ?_⟩
    rw [Nat.le_zero.mp hr]
    exact ⟨(waypointTime w 0 ω).untopA, le_rfl, hmem⟩
  | succ i ih =>
    have hfin_i : waypointTime w i ω ≠ ⊤ :=
      fun htop ↦ hfin (waypointTime_succ_of_eq_top w i htop)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin_i
    have hstop : stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω = (shift S)^[m] ω := by
      simp only [stoppedValue, ← hm]; rfl
    have hfin_hit : Function.hittingAfter ((shift S)^[m] ω) {w (i + 1)} 0 ≠ ⊤ :=
      fun htop_hit ↦ hfin (by
        rw [waypointTime_succ_of_ne_top w i hfin_i, hstop, htop_hit, WithTop.add_top])
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfin_hit
    have hval_succ : waypointTime w (i + 1) ω = ((m + s : ℕ) : WithTop ℕ) := by
      rw [waypointTime_succ_of_ne_top w i hfin_i, ← hm, hstop, ← hs]; rfl
    have huntop_i : (waypointTime w i ω).untopA = m := by rw [← hm]; rfl
    have huntop_succ : (waypointTime w (i + 1) ω).untopA = m + s := by rw [hval_succ]; rfl
    have hmem_s : ω (m + s) = w (i + 1) := by
      have hm_hit := Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top hfin_hit)
      have hs_untop : (Function.hittingAfter ((shift S)^[m] ω) {w (i + 1)} 0).untopA = s := by
        rw [← hs]; rfl
      rw [hs_untop, shift_iterate_apply, Nat.add_comm s m] at hm_hit
      exact hm_hit
    obtain ⟨_, ih_all⟩ := ih hfin_i
    refine ⟨by simp only [stoppedValue, huntop_succ]; exact hmem_s, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hrlt
    · exact ⟨m + s, by rw [huntop_succ], hmem_s⟩
    · obtain ⟨j, hjm, hjw⟩ := ih_all r (Nat.lt_succ_iff.mp hrlt)
      rw [huntop_i] at hjm
      exact ⟨j, by rw [huntop_succ]; omega, hjw⟩

private lemma coverAfter_le_waypointTime {S : Type*} (L : ℕ) (w : ℕ → S) {A : Set S}
    (hA : A ⊆ (fun i ↦ w i) '' Set.Iic L) (ω : ℕ → S) :
    coverAfter (fun n x ↦ x n) A 0 ω ≤ waypointTime w L ω := by
  by_cases hfin : waypointTime w L ω = ⊤
  · rw [hfin]; exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← ht]
    have huntop : (waypointTime w L ω).untopA = t := by rw [← ht]; rfl
    refine (coverAfter_bot_le_coe_iff (u := fun n (x : ℕ → S) ↦ x n) (s := A) (t := t)
      (ω := ω)).mpr fun y hy ↦ ?_
    obtain ⟨r, hrL, rfl⟩ := hA hy
    obtain ⟨j, hjt, hjw⟩ := (waypointTime_visits_and_end w L hfin).2 r hrL
    exact ⟨j, huntop ▸ hjt, hjw⟩

end WaypointPath

section WalkBounds

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ]

private lemma isStoppingTime_waypointTime (w : ℕ → S) :
    ∀ i : ℕ, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (waypointTime w i)
  | 0 => Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (measurableSet_singleton (w 0))
  | i + 1 => by
    have hTi := isStoppingTime_waypointTime w i
    intro n
    have hset : {ω : ℕ → S | waypointTime w (i + 1) ω ≤ (n : WithTop ℕ)} =
        ⋃ m ∈ Finset.range (n + 1),
          ({ω | waypointTime w i ω = (m : WithTop ℕ)} ∩
            (shift S)^[m] ⁻¹' {ω | Function.hittingAfter ω {w (i + 1)} 0 ≤
              ((n - m : ℕ) : WithTop ℕ)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
        Set.mem_preimage]
      constructor
      · intro hle
        by_cases htop : waypointTime w i ω = ⊤
        · rw [waypointTime_succ_of_eq_top w i htop] at hle; simp at hle
        · rw [waypointTime_succ_of_ne_top w i htop] at hle
          obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
          have hstop : stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω =
              (shift S)^[m] ω := by simp only [stoppedValue, ← hm]; rfl
          rw [← hm, hstop] at hle
          cases hh : Function.hittingAfter ((shift S)^[m] ω) {w (i + 1)} 0 with
          | top => simp [hh] at hle
          | coe r =>
            rw [hh] at hle
            have hmr : m + r ≤ n := WithTop.coe_le_coe.mp hle
            exact ⟨m, by omega, hm.symm, by rw [hh, Nat.cast_withTop, WithTop.coe_le_coe]; omega⟩
      · rintro ⟨m, hmn, hm, hhit⟩
        have hstop : stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω =
            (shift S)^[m] ω := by simp only [stoppedValue, hm]; rfl
        rw [waypointTime_succ_of_ne_top w i (by simp [hm]), hm, hstop]
        cases hh : Function.hittingAfter ((shift S)^[m] ω) {w (i + 1)} 0 with
        | top => simp [hh] at hhit
        | coe r =>
          rw [hh, Nat.cast_withTop, WithTop.coe_le_coe] at hhit
          exact WithTop.coe_le_coe.mpr (show m + r ≤ n by omega)
    change MeasurableSet[Filtration.piLE n]
      {ω : ℕ → S | waypointTime w (i + 1) ω ≤ (n : WithTop ℕ)}
    rw [hset]
    refine MeasurableSet.biUnion (Finset.range (n + 1)).countable_toSet fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hhit_st : MeasurableSet[Filtration.piLE (n - m)]
        {ω : ℕ → S | Function.hittingAfter ω {w (i + 1)} 0 ≤ ((n - m : ℕ) : WithTop ℕ)} :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton (w (i + 1)))) (n - m)
    rw [Filtration.piLE_eq_comap_prefix] at hhit_st
    obtain ⟨B, hB, hBeq⟩ := hhit_st
    refine (Filtration.mono _ hmn _ (hTi.measurableSet_eq m)).inter ?_
    rw [Filtration.piLE_eq_comap_prefix, ← hBeq]
    refine ⟨(fun (u : Fin (n + 1) → S) (j : Fin (n - m + 1)) ↦ u ⟨j.val + m, by omega⟩) ⁻¹' B,
      hB.preimage (by fun_prop), ?_⟩
    ext ω; simp [shift_iterate_apply]

private lemma lintegral_waypointTime_le (w : ℕ → S) :
    ∀ i : ℕ,
      ∫⁻ ω, ENat.toENNReal (waypointTime w i ω) ∂markovChainLaw (Measure.dirac (w 0)) κ ≤
        ∑ r ∈ Finset.range i, κ.meanHittingTime (w r) (w (r + 1))
  | 0 => by
    have h0 : ∫⁻ ω, ENat.toENNReal (waypointTime w 0 ω)
        ∂markovChainLaw (Measure.dirac (w 0)) κ = κ.meanHittingTime (w 0) (w 0) := by
      rw [meanHittingTime_def, meanSetHittingTime_def]; rfl
    rw [h0, κ.meanHittingTime_self, Finset.range_zero, Finset.sum_empty]
  | i + 1 => by
    set P := markovChainLaw (Measure.dirac (w 0)) κ
    have hTi := isStoppingTime_waypointTime (S := S) w i
    have hTi_meas : Measurable fun ω : ℕ → S ↦ ENat.toENNReal (waypointTime w i ω) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hTi.measurable'
    have hθ : Measurable (stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i)) :=
      measurable_stoppedValue_of_countable (fun t ↦ measurable_shift_iterate t) hTi.measurable'
    have hhit_meas : Measurable fun ω : ℕ → S ↦
        ENat.toENNReal (Function.hittingAfter ω {w (i + 1)} 0) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
          (measurableSet_singleton (w (i + 1)))).measurable'
    have hlaw := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac (w 0)) κ hTi (@MeasurableSet.univ _ hTi.measurableSpace) (y := w i)
      fun ω hω ↦ (waypointTime_visits_and_end w i hω.2).1
    rw [Set.univ_inter] at hlaw
    have hEm : MeasurableSet {ω' : ℕ → S | waypointTime w i ω' ≠ ⊤} :=
      hTi.measurableSet_eq_top.compl
    have hstep : ∫⁻ ω, {ω' : ℕ → S | waypointTime w i ω' ≠ ⊤}.indicator
        (fun ω' ↦ ENat.toENNReal (Function.hittingAfter
          (stoppedValue (fun t ↦ (shift S)^[t]) (waypointTime w i) ω') {w (i + 1)} 0)) ω ∂P ≤
        κ.meanHittingTime (w i) (w (i + 1)) := by
      rw [lintegral_indicator hEm, ← MeasureTheory.lintegral_map hhit_meas hθ, hlaw,
        lintegral_smul_measure, smul_eq_mul, ← meanSetHittingTime_def, ← meanHittingTime_def]
      exact (mul_le_mul_left prob_le_one _).trans_eq (one_mul _)
    simp_rw [waypointTime_succ_toENNReal w i, Finset.sum_range_succ]
    rw [lintegral_add_left hTi_meas]
    exact add_le_add (lintegral_waypointTime_le w i) hstep

/-- **Directed hitting-time chain inequality.** Along any waypoint sequence `w : ℕ → S` of length
`L`, `κ.meanHittingTime (w 0) (w L)` is bounded by the sum of consecutive hitting expectations. -/
theorem meanHittingTime_le_sum_chain (L : ℕ) (w : ℕ → S) :
    κ.meanHittingTime (w 0) (w L) ≤ ∑ i ∈ Finset.range L, κ.meanHittingTime (w i) (w (i + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    exact (κ.meanHittingTime_triangle (w 0) (w L) (w (L + 1))).trans (add_le_add ih le_rfl)

/-- **Walk hitting-time upper bound on subset cover time.** For any waypoint walk `w : ℕ → S` of
length `L` and any subset `A` contained in `{w 0, …, w L}`, the mean cover time of `A` from `w 0`
is bounded above by `∑ i ∈ Finset.range L, κ.meanHittingTime (w i) (w (i + 1))`. -/
theorem meanCoverAfter_le_sum_meanHittingTime (L : ℕ) (w : ℕ → S) {A : Set S}
    (hA : A ⊆ (fun i ↦ w i) '' Set.Iic L) :
    κ.meanCoverAfter A (w 0) ≤ ∑ i ∈ Finset.range L, κ.meanHittingTime (w i) (w (i + 1)) := by
  rw [meanCoverAfter_def]
  exact (lintegral_mono fun ω ↦ ENat.toENNReal_mono (coverAfter_le_waypointTime L w hA ω)).trans
    (κ.lintegral_waypointTime_le w L)

/-- **Walk commute-time upper bound on subset cover time.** For any waypoint walk `w : ℕ → S` of
length `L` and any subset `A ⊆ (fun i ↦ w i) '' Set.Iic L`, `κ.meanCoverAfter A (w 0)` is bounded
above by `∑ i ∈ Finset.range L, κ.commuteTime (w i) (w (i + 1))`. -/
theorem meanCoverAfter_le_sum_commuteTime (L : ℕ) (w : ℕ → S) {A : Set S}
    (hA : A ⊆ (fun i ↦ w i) '' Set.Iic L) :
    κ.meanCoverAfter A (w 0) ≤ ∑ i ∈ Finset.range L, κ.commuteTime (w i) (w (i + 1)) := by
  refine (κ.meanCoverAfter_le_sum_meanHittingTime L w hA).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [commuteTime_def]
  exact le_self_add

end WalkBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Sharp sequential walk cover-time witness.** On any nontrivial measurable state space with
measurable singletons, there exist a Markov kernel `κ`, distinct states `a ≠ b`, and a 1-step walk
`w : ℕ → S` with `w 0 = a` and `w 1 = b` covering `{a, b}` with equality in the walk hitting bound:
`κ.meanCoverAfter {a, b} (w 0) = ∑ i ∈ Finset.range 1, κ.meanHittingTime (w i) (w (i + 1))` and
`κ.meanCoverAfter {a, b} (w 0) = 1`. -/
theorem exists_walk_meanCoverAfter_eq_one (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S) (w : ℕ → S),
      a ≠ b ∧ w 0 = a ∧ w 1 = b ∧
        ({a, b} : Set S) ⊆ (fun i ↦ w i) '' Set.Iic 1 ∧
        κ.meanCoverAfter {a, b} (w 0) =
          ∑ i ∈ Finset.range 1, κ.meanHittingTime (w i) (w (i + 1)) ∧
        κ.meanCoverAfter {a, b} (w 0) = 1 := by
  obtain ⟨κ, hκ, a, b, hab, hab1, -, -⟩ := exists_commuteTime_eq_two S
  let w : ℕ → S := fun i ↦ if i = 0 then a else b
  have hcov : κ.meanCoverAfter {a, b} a = 1 := by
    rw [κ.meanCoverAfter_insert_self, κ.meanCoverAfter_singleton, hab1]
  refine ⟨κ, hκ, a, b, w, hab, rfl, rfl, ?_, ?_, hcov⟩
  · rintro z (rfl | rfl)
    · exact ⟨0, Set.mem_Iic.mpr (Nat.zero_le 1), rfl⟩
    · exact ⟨1, Set.mem_Iic.mpr le_rfl, rfl⟩
  · rw [Finset.sum_range_one]
    exact hcov.trans hab1.symm

/-- **Asymmetric finite-vs-infinite cover-time witness.** On any nontrivial measurable state space
with measurable singletons, there exist a Markov kernel `κ` and distinct states `a ≠ b` such that
`κ.meanCoverAfter {a, b} a = 1` whereas `κ.meanCoverAfter {a, b} b = ⊤`. -/
theorem exists_meanCoverAfter_pair_eq_top (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S),
      a ≠ b ∧ κ.meanCoverAfter {a, b} a = 1 ∧ κ.meanCoverAfter {a, b} b = ⊤ := by
  obtain ⟨κ, hκ, a, b, hab, hab1, hba_top, -⟩ :=
    exists_meanHittingTime_one_and_commuteTime_top S
  refine ⟨κ, hκ, a, b, hab, ?_, ?_⟩
  · rw [κ.meanCoverAfter_insert_self, κ.meanCoverAfter_singleton, hab1]
  · have hpair : ({a, b} : Set S) = insert b {a} := by ext z; simp [or_comm]
    rw [hpair, κ.meanCoverAfter_insert_self, κ.meanCoverAfter_singleton, hba_top]

end Witnesses

end ProbabilityTheory.Kernel

end
