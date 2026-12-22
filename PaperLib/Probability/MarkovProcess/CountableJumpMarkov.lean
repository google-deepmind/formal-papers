module

public import PaperLib.Probability.MarkovProcess.CountableJumpPath

/-!
# Markov Properties and Non-Explosivity for Mark-Driven Jump Processes

This module develops prefix-step probability bounds, block-rate non-explosivity, hitting-time
shift decompositions, and the deterministic-time Markov property via residual competing clocks for
`ProbabilityTheory.MarkJumpProcess`, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_stepPred_geom`: geometric lower bound for
  iterated step-and-mark invariants on `JumpClockSpace`.
* `ProbabilityTheory.MarkJumpProcess.ae_explosionTime_eq_top_of_block_rate_le`: almost-sure
  non-explosivity whenever every fixed-length step block visits a bounded winning-mark rate.
* `ProbabilityTheory.MarkJumpProcess.hittingTime_eq_jumpTime_add_of_avoid`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_add_le_stepOne`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_hittingTime_gt_of_prefix_hit`: additive
  hitting-time shift identities and step-prefix lower/upper bounds.
* `ProbabilityTheory.MarkJumpProcess.ae_scaledClock_stateAtStep_injective`: almost-sure
  injectivity of active rescaled clocks along trajectories from any starting state.
* `ProbabilityTheory.MarkJumpProcess.stepAtTime`, `ProbabilityTheory.MarkJumpProcess.postTimeClock`,
  `ProbabilityTheory.MarkJumpProcess.measurable_stepAtTime`,
  `ProbabilityTheory.MarkJumpProcess.measurable_postTimeClock`,
  `ProbabilityTheory.MarkJumpProcess.processAt_postTimeClock`,
  `ProbabilityTheory.MarkJumpProcess.hittingTime_postTimeClock_of_lt`,
  `ProbabilityTheory.MarkJumpProcess.ae_processAt_postTimeClock`,
  `ProbabilityTheory.MarkJumpProcess.ae_hittingTime_postTimeClock_of_lt`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_postTime_markov`,
  `ProbabilityTheory.MarkJumpProcess.markJumpClockMeasure_postTime_eval_eq`: deterministic-time
  continuous-time Markov factorization via residual competing clocks.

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

section PureClock

private theorem jumpClockStepMeasure_finOne_map {ι : Type v} :
    (markJumpClockMeasure ι).map (fun ω : JumpClockSpace ι ↦ ω 0) = jumpClockStepMeasure ι :=
  (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq

private def consClock {ι : Type v} (w : ι → ℝ) (ω' : JumpClockSpace ι) : JumpClockSpace ι
  | 0 => w
  | n + 1 => ω' n

private theorem measurable_consClock {ι : Type v} :
    Measurable (Function.uncurry (consClock (ι := ι))) := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private theorem map_step_prod_shiftJumpClock {ι : Type v} :
    (markJumpClockMeasure ι).map (fun ω : JumpClockSpace ι ↦ (ω 0, shiftJumpClock 1 ω)) =
      (jumpClockStepMeasure ι).prod (markJumpClockMeasure ι) := by
  let ψ : (Fin 1 → ι → ℝ) × JumpClockSpace ι → (ι → ℝ) × JumpClockSpace ι :=
    Prod.map (fun p ↦ p 0) id
  have hψ : Measurable ψ := (measurable_pi_apply 0).prodMap measurable_id
  have hpre : Measurable fun ω : JumpClockSpace ι ↦ fun j : Fin 1 ↦ ω j :=
    Measurable.of_eval fun j : Fin 1 ↦ measurable_pi_apply j.val
  rw [show (fun ω : JumpClockSpace ι ↦ (ω 0, shiftJumpClock 1 ω)) =
      ψ ∘ (fun ω ↦ (fun j : Fin 1 ↦ ω j, shiftJumpClock 1 ω)) from rfl,
    ← Measure.map_map hψ (hpre.prodMk (measurable_shiftJumpClock 1)),
    map_prefix_prod_shiftJumpClock (ι := ι) 1,
    ← Measure.map_prod_map _ _ (measurable_pi_apply 0) measurable_id]
  congr 1
  · rw [Measure.map_map (measurable_pi_apply 0) hpre]
    exact jumpClockStepMeasure_finOne_map
  · simp

private theorem map_consClock_step_prod {ι : Type v} :
    ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι)).map
      (Function.uncurry (consClock (ι := ι))) = markJumpClockMeasure ι := by
  rw [← map_step_prod_shiftJumpClock, Measure.map_map measurable_consClock
    ((measurable_pi_apply 0).prodMk (measurable_shiftJumpClock 1))]
  have hid : Function.uncurry (consClock (ι := ι)) ∘
      (fun ω : JumpClockSpace ι ↦ (ω 0, shiftJumpClock 1 ω)) = id := by
    ext ω n i
    cases n with
    | zero => rfl
    | succ n => simp [consClock, shiftJumpClock_apply]
  rw [hid, Measure.map_id]

private theorem map_prefix_step_tail {ι : Type v} (m : ℕ) :
    (markJumpClockMeasure ι).map (fun ω : JumpClockSpace ι ↦
        (fun j : Fin m ↦ ω j, (ω m, shiftJumpClock (m + 1) ω))) =
      ((markJumpClockMeasure ι).map fun ω (j : Fin m) ↦ ω j).prod
        ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι)) := by
  let ψ : (Fin m → ι → ℝ) × JumpClockSpace ι →
      (Fin m → ι → ℝ) × ((ι → ℝ) × JumpClockSpace ι) :=
    Prod.map id (fun ω' ↦ (ω' 0, shiftJumpClock 1 ω'))
  have hψ : Measurable ψ := measurable_id.prodMap
    ((measurable_pi_apply 0).prodMk (measurable_shiftJumpClock 1))
  have hpre : Measurable fun ω : JumpClockSpace ι ↦ fun j : Fin m ↦ ω j :=
    Measurable.of_eval fun j : Fin m ↦ measurable_pi_apply j.val
  have hcomp : (fun ω : JumpClockSpace ι ↦
      (fun j : Fin m ↦ ω j, (ω m, shiftJumpClock (m + 1) ω))) =
      ψ ∘ fun ω ↦ (fun j : Fin m ↦ ω j, shiftJumpClock m ω) := by
    ext ω
    · simp [ψ]
    · simp [ψ, shiftJumpClock_apply]
    · simp only [Function.comp_apply, Prod.map_snd, ψ, shiftJumpClock_apply]
      congr 1; omega
  rw [hcomp, ← Measure.map_map hψ (hpre.prodMk (measurable_shiftJumpClock m)),
    map_prefix_prod_shiftJumpClock (ι := ι) m,
    ← Measure.map_prod_map _ _ measurable_id
      ((measurable_pi_apply 0).prodMk (measurable_shiftJumpClock 1)),
    Measure.map_id, map_step_prod_shiftJumpClock]

end PureClock

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

/-! ### Prefix-step probability bounds and block-rate non-explosivity -/

section PrefixAndNonExplosive

private theorem measurableSet_step0_eq (s : S) (i : ι) :
    MeasurableSet {ω : JumpClockSpace ι | M.stepMark s (ω 0) = i} :=
  (M.measurableSet_stepMark_eq s i).preimage (measurable_pi_apply 0)

/-- Iterated step-and-mark invariant lower bound: if `Inv : Set S` is closed under transitions
satisfying `P s i` and each state `s ∈ Inv` selects a `P`-mark with probability at least `ζ ≥ 0`,
then from any `u ∈ Inv` all first `m` steps satisfy `P` with probability at least `ζ ^ m`. -/
theorem markJumpClockMeasure_stepPred_geom (Inv : Set S) (P : S → ι → Prop) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hclosed : ∀ s ∈ Inv, ∀ i : ι, P s i → M.step i s ∈ Inv)
    (hstep : ∀ s ∈ Inv, ENNReal.ofReal ζ ≤ jumpClockStepMeasure ι {w | P s (M.stepMark s w)})
    {u : S} (hu : u ∈ Inv) (m : ℕ) :
    ENNReal.ofReal (ζ ^ m) ≤
      markJumpClockMeasure ι {ω | ∀ j < m, P (M.stateAtStep u ω j) (M.markAtStep u ω j)} := by
  classical
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    let F : ι → Set (JumpClockSpace ι) := fun i ↦
      {ω | M.stepMark u (ω 0) = i} ∩
        shiftJumpClock 1 ⁻¹' {ω' | ∀ j < m, P (M.stateAtStep (M.step i u) ω' j)
          (M.markAtStep (M.step i u) ω' j)}
    have hsub : (⋃ i ∈ Finset.univ.filter (P u), F i) ⊆
        {ω | ∀ j < m + 1, P (M.stateAtStep u ω j) (M.markAtStep u ω j)} := by
      intro ω hω j hj
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_ofPred_eq, F] at hω
      rcases hω with ⟨i, hPi, hi0, htail⟩
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa [markAtStep_apply, hi0] using hPi
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        have hk : k < m := Nat.succ_lt_succ_iff.mp hj
        have hst1 : M.stateAtStep u ω 1 = M.step i u := by simp [stateAtStep_succ, hi0]
        have h1 := htail k hk
        rwa [← hst1, M.stateAtStep_shiftJumpClock, M.markAtStep_shiftJumpClock] at h1
    have hdisj : (Finset.univ.filter (P u) : Set ι).PairwiseDisjoint F :=
      fun i _ j _ hij ↦
        Set.disjoint_left.mpr fun ω hωi hωj ↦ hij (hωi.1.symm.trans hωj.1)
    have htail_meas : ∀ i : ι, MeasurableSet {ω' : JumpClockSpace ι | ∀ j < m,
        P (M.stateAtStep (M.step i u) ω' j) (M.markAtStep (M.step i u) ω' j)} := fun i ↦ by
      rw [show {ω' : JumpClockSpace ι | ∀ j < m,
          P (M.stateAtStep (M.step i u) ω' j) (M.markAtStep (M.step i u) ω' j)} =
          ⋂ j ∈ Finset.range m,
            {ω' | P (M.stateAtStep (M.step i u) ω' j) (M.markAtStep (M.step i u) ω' j)} by
        ext ω'; simp]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        (M.isPrefixMeasurableSet_step_mark_pred (M.step i u) j P).measurableSet
    have hpre1 : ∀ i : ι,
        IsPrefixMeasurableSet 1 {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i} :=
      fun i ↦ isPrefixMeasurableSet_iff.mpr
        ⟨(fun p : Fin 1 → ι → ℝ ↦ p 0) ⁻¹' {w | M.stepMark u w = i},
          (M.measurableSet_stepMark_eq u i).preimage (measurable_pi_apply 0), rfl⟩
    have hsum_F :
        markJumpClockMeasure ι (⋃ i ∈ Finset.univ.filter (P u), F i) =
          ∑ i ∈ Finset.univ.filter (P u),
            jumpClockStepMeasure ι {w | M.stepMark u w = i} *
              markJumpClockMeasure ι {ω' | ∀ j < m, P (M.stateAtStep (M.step i u) ω' j)
                (M.markAtStep (M.step i u) ω' j)} := by
      rw [measure_biUnion_finset hdisj fun i _ ↦
        (M.measurableSet_step0_eq u i).inter
          ((htail_meas i).preimage (measurable_shiftJumpClock 1))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change markJumpClockMeasure ι ({ω | M.stepMark u (ω 0) = i} ∩ shiftJumpClock 1 ⁻¹'
        {ω' | ∀ j < m, P (M.stateAtStep (M.step i u) ω' j)
          (M.markAtStep (M.step i u) ω' j)}) = _
      rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hpre1 i) (htail_meas i)]
      congr 1
      rw [show {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i} =
          (fun ω ↦ ω 0) ⁻¹' {w | M.stepMark u w = i} from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq u i),
        jumpClockStepMeasure_finOne_map]
    have hsum_ge :
        (∑ i ∈ Finset.univ.filter (P u),
            jumpClockStepMeasure ι {w | M.stepMark u w = i}) * ENNReal.ofReal (ζ ^ m) ≤
          markJumpClockMeasure ι (⋃ i ∈ Finset.univ.filter (P u), F i) := by
      rw [hsum_F, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      gcongr
      exact ih (hclosed u hu i (Finset.mem_filter.mp hi).2)
    have hP_eq :
        jumpClockStepMeasure ι {w | P u (M.stepMark u w)} =
          ∑ i ∈ Finset.univ.filter (P u), jumpClockStepMeasure ι {w | M.stepMark u w = i} := by
      rw [show {w : ι → ℝ | P u (M.stepMark u w)} =
          ⋃ i ∈ Finset.univ.filter (P u), {w | M.stepMark u w = i} by ext w; simp]
      exact measure_biUnion_finset
        (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w hi hj ↦ hij (hi.symm.trans hj))
        fun i _ ↦ M.measurableSet_stepMark_eq u i
    rw [pow_succ', ENNReal.ofReal_mul hζ]
    refine le_trans ?_ (hsum_ge.trans (measure_mono hsub))
    gcongr
    exact hP_eq ▸ hstep u hu

private noncomputable def blockMinClock (K : ℕ) [NeZero K] (k : ℕ)
    (ω : JumpClockSpace ι) : ℝ :=
  (Finset.univ : Finset (Fin K × ι)).inf' Finset.univ_nonempty fun p ↦ ω (k * K + p.1.val) p.2

private theorem measurable_blockMinClock (K : ℕ) [NeZero K] (k : ℕ) :
    Measurable (blockMinClock (ι := ι) K k) := by
  classical
  have hmeas : ∀ s : Finset (Fin K × ι), ∀ hs : s.Nonempty,
      Measurable fun ω : JumpClockSpace ι ↦ s.inf' hs fun p ↦ ω (k * K + p.1.val) p.2 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | cons a s ha ih =>
      intro _; rcases s.eq_empty_or_nonempty with rfl | hsne
      · rw [show (fun ω : JumpClockSpace ι ↦ (Finset.cons a ∅ ha).inf' _
            fun p ↦ ω (k * K + p.1.val) p.2) = fun ω ↦ ω (k * K + a.1.val) a.2 by
          ext ω; simp]
        exact (measurable_pi_apply a.2).comp (measurable_pi_apply (k * K + a.1.val))
      · rw [show (fun ω : JumpClockSpace ι ↦ (Finset.cons a s ha).inf' _
            fun p ↦ ω (k * K + p.1.val) p.2) =
            fun ω ↦ min (ω (k * K + a.1.val) a.2) (s.inf' hsne fun p ↦ ω (k * K + p.1.val) p.2) by
          ext ω; exact Finset.inf'_cons (f := fun p : Fin K × ι ↦ ω (k * K + p.1.val) p.2) hsne]
        exact ((measurable_pi_apply a.2).comp
          (measurable_pi_apply (k * K + a.1.val))).min (ih hsne)
  exact hmeas Finset.univ Finset.univ_nonempty

private theorem isPrefixMeasurableSet_blockMinClock_lt (K : ℕ) [NeZero K] :
    IsPrefixMeasurableSet K {ω : JumpClockSpace ι | blockMinClock (ι := ι) K 0 ω < 1} := by
  let g : (Fin K → ι → ℝ) → ℝ :=
    fun p ↦ (Finset.univ : Finset (Fin K × ι)).inf' Finset.univ_nonempty fun q ↦ p q.1 q.2
  have hg : Measurable g := by
    classical
    have hmeas : ∀ s : Finset (Fin K × ι), ∀ hs : s.Nonempty,
        Measurable fun p : Fin K → ι → ℝ ↦ s.inf' hs fun q ↦ p q.1 q.2 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | cons a s ha ih =>
        intro _; rcases s.eq_empty_or_nonempty with rfl | hsne
        · rw [show (fun p : Fin K → ι → ℝ ↦ (Finset.cons a ∅ ha).inf' _
              fun q ↦ p q.1 q.2) = fun p ↦ p a.1 a.2 by ext p; simp]
          exact (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
        · rw [show (fun p : Fin K → ι → ℝ ↦ (Finset.cons a s ha).inf' _
              fun q ↦ p q.1 q.2) =
              fun p ↦ min (p a.1 a.2) (s.inf' hsne fun q ↦ p q.1 q.2) by
            ext p; exact Finset.inf'_cons (f := fun q : Fin K × ι ↦ p q.1 q.2) hsne]
          exact ((measurable_pi_apply a.2).comp (measurable_pi_apply a.1)).min (ih hsne)
    exact hmeas Finset.univ Finset.univ_nonempty
  refine isPrefixMeasurableSet_iff.mpr ⟨g ⁻¹' Iio 1, measurableSet_Iio.preimage hg, ?_⟩
  ext ω; simp [blockMinClock, g]

private theorem markJumpClockMeasure_one_le_blockMinClock (K : ℕ) [NeZero K] :
    markJumpClockMeasure ι {ω : JumpClockSpace ι | 1 ≤ blockMinClock (ι := ι) K 0 ω} =
      ENNReal.ofReal (Real.exp (-((K * Fintype.card ι : ℕ) : ℝ))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let B : Set (ι → ℝ) := Set.pi (Finset.univ : Finset ι) fun _ ↦ Ici (1 : ℝ)
  have hB_meas : MeasurableSet B := MeasurableSet.pi (Finset.countable_toSet _)
    fun _ _ ↦ measurableSet_Ici
  have hpi_eq : {ω : JumpClockSpace ι | 1 ≤ blockMinClock (ι := ι) K 0 ω} =
      Set.pi (Finset.range K : Set ℕ) fun _ ↦ B := by
    ext ω
    simp only [Set.mem_ofPred_eq, blockMinClock, Finset.le_inf'_iff, Finset.mem_univ,
      forall_true_left, Prod.forall, zero_mul, zero_add, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, Set.mem_Ici, B]
    exact ⟨fun h n hn i ↦ h ⟨n, hn⟩ i, fun h j i ↦ h j.val j.isLt i⟩
  rw [hpi_eq, markJumpClockMeasure_def,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ jumpClockStepMeasure ι) (s := Finset.range K)
      (t := fun _ ↦ B) fun _ _ ↦ hB_meas]
  have hstep : jumpClockStepMeasure ι B = ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ))) := by
    rw [jumpClockStepMeasure_def,
      Measure.infinitePi_pi (μ := fun _ : ι ↦ expMeasure 1) (s := Finset.univ)
        (t := fun _ : ι ↦ Ici (1 : ℝ)) fun _ _ ↦ measurableSet_Ici]
    have hexp1 : expMeasure 1 (Ici (1 : ℝ)) = ENNReal.ofReal (Real.exp (-1)) := by
      have hsub : expMeasure 1 (Ioi (1 : ℝ)) = ENNReal.ofReal (Real.exp (-1)) := by
        simp [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
      have hc : expMeasure 1 (Ici (1 : ℝ)) = expMeasure 1 (Ioi (1 : ℝ)) := by
        rw [← Set.Ioi_union_left, measure_union (Set.disjoint_singleton_right.mpr fun h ↦
          lt_irrefl _ h) (measurableSet_singleton 1)]
        simp
      exact hc.trans hsub
    simp_rw [hexp1, Finset.prod_const, Finset.card_univ,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    simp
  rw [Finset.prod_const, Finset.card_range, hstep,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
  congr 2; push_cast; ring

/-- Almost-sure non-explosivity from blockwise bounded winning rates: if `1 ≤ K` and `0 < Λ`
such that on every positive-clock trajectory, every `K`-step block `[kK, (k+1)K)` contains a step
`m` with `M.rate (M.stateAtStep u ω m) (M.markAtStep u ω m) ≤ Λ`, then `M.explosionTime u = ⊤`
almost surely under `markJumpClockMeasure ι`. -/
theorem ae_explosionTime_eq_top_of_block_rate_le {K : ℕ} (hK : 1 ≤ K) {Λ : ℝ} (hΛ : 0 < Λ)
    (u : S)
    (hblock : ∀ ω : JumpClockSpace ι, (∀ m i, 0 < ω m i) →
      ∀ k : ℕ, ∃ m ∈ Finset.Ico (k * K) ((k + 1) * K),
        M.rate (M.stateAtStep u ω m) (M.markAtStep u ω m) ≤ Λ) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤ := by
  have : NeZero K := ⟨by omega⟩
  let p : ℝ := Real.exp (-((K * Fintype.card ι : ℕ) : ℝ))
  have hp_pos : 0 < p := Real.exp_pos _
  have hlt1 : 1 - ENNReal.ofReal p < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmeas0 : markJumpClockMeasure ι {ω : JumpClockSpace ι | blockMinClock (ι := ι) K 0 ω < 1} =
      1 - ENNReal.ofReal p := by
    rw [show {ω : JumpClockSpace ι | blockMinClock (ι := ι) K 0 ω < 1} =
        {ω : JumpClockSpace ι | 1 ≤ blockMinClock (ι := ι) K 0 ω}ᶜ by ext ω; simp,
      measure_compl (measurableSet_le measurable_const (measurable_blockMinClock K 0))
        (measure_ne_top _ _), measure_univ, markJumpClockMeasure_one_le_blockMinClock]
  have hblock_shift : ∀ j : ℕ, ∀ ω : JumpClockSpace ι,
      blockMinClock (ι := ι) K (j + 1) ω =
        blockMinClock (ι := ι) K j (shiftJumpClock K ω) := fun j ω ↦ by
    dsimp [blockMinClock]; simp_rw [shiftJumpClock_apply]; congr 1; ext q
    rw [show (j + 1) * K + q.1.val = j * K + q.1.val + K by ring]
  have hblock_shift_mul : ∀ k₀ j : ℕ, ∀ ω : JumpClockSpace ι,
      blockMinClock (ι := ι) K (k₀ + j) ω =
        blockMinClock (ι := ι) K j (shiftJumpClock (k₀ * K) ω) := fun k₀ j ω ↦ by
    dsimp [blockMinClock]; simp_rw [shiftJumpClock_apply]; congr 1; ext q
    rw [show (k₀ + j) * K + q.1.val = j * K + q.1.val + k₀ * K by ring]
  have hfail_tail : ∀ k₀ n : ℕ,
      markJumpClockMeasure ι (⋂ j ∈ Finset.range n,
        {ω : JumpClockSpace ι | blockMinClock (ι := ι) K (k₀ + j) ω < 1}) =
        (1 - ENNReal.ofReal p) ^ n := by
    intro k₀ n
    have hshift0 : ∀ m : ℕ, markJumpClockMeasure ι (⋂ j ∈ Finset.range m,
        {ω : JumpClockSpace ι | blockMinClock (ι := ι) K j ω < 1}) =
        (1 - ENNReal.ofReal p) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : (⋂ j ∈ Finset.range (m + 1),
            {ω : JumpClockSpace ι | blockMinClock (ι := ι) K j ω < 1}) =
            {ω | blockMinClock (ι := ι) K 0 ω < 1} ∩ shiftJumpClock K ⁻¹'
              (⋂ j ∈ Finset.range m, {ω | blockMinClock (ι := ι) K j ω < 1}) := by
          ext ω; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff,
            Set.mem_preimage, Set.mem_ofPred_eq]
          refine ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ m), fun j hj ↦ ?_⟩, fun ⟨h0, htail⟩ j hj ↦ ?_⟩
          · rw [← hblock_shift]; exact h (j + 1) (Nat.succ_lt_succ hj)
          · rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · exact h0
            · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
              rw [hblock_shift]; exact htail j' (Nat.succ_lt_succ_iff.mp hj)
        have htail_meas : MeasurableSet (⋂ j ∈ Finset.range m,
            {ω : JumpClockSpace ι | blockMinClock (ι := ι) K j ω < 1}) :=
          Finset.measurableSet_biInter _ fun j _ ↦
            measurableSet_lt (measurable_blockMinClock K j) measurable_const
        rw [hsplit, markJumpClockMeasure_inter_preimage_shiftJumpClock
          (isPrefixMeasurableSet_blockMinClock_lt K) htail_meas, hmeas0, ih, pow_succ']
    have hpre : (⋂ j ∈ Finset.range n,
        {ω : JumpClockSpace ι | blockMinClock (ι := ι) K (k₀ + j) ω < 1}) =
        shiftJumpClock (k₀ * K) ⁻¹' (⋂ j ∈ Finset.range n,
          {ω : JumpClockSpace ι | blockMinClock (ι := ι) K j ω < 1}) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_ofPred_eq,
        hblock_shift_mul]
    have hmeas_n : MeasurableSet (⋂ j ∈ Finset.range n,
        {ω : JumpClockSpace ι | blockMinClock (ι := ι) K j ω < 1}) :=
      Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_lt (measurable_blockMinClock K j) measurable_const
    rw [hpre, (measurePreserving_shiftJumpClock (ι := ι) (k₀ * K)).measure_preimage
      hmeas_n.nullMeasurableSet, hshift0 n]
  have hio : ∀ᵐ ω ∂markJumpClockMeasure ι,
      ∀ k₀ : ℕ, ∃ k ≥ k₀, 1 ≤ blockMinClock (ι := ι) K k ω := by
    rw [eventually_countable_forall]; intro k₀
    have hnull : markJumpClockMeasure ι (⋂ j : ℕ,
        {ω : JumpClockSpace ι | blockMinClock (ι := ι) K (k₀ + j) ω < 1}) = 0 := by
      refine le_antisymm ?_ bot_le
      have htend : Tendsto (fun n : ℕ ↦ (1 - ENNReal.ofReal p) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_
      rw [← hfail_tail k₀ n]
      exact measure_mono (Set.subset_iInter₂ fun j _ ↦
        Set.iInter_subset (fun j ↦ {ω | blockMinClock (ι := ι) K (k₀ + j) ω < 1}) j)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    by_contra hnone; push Not at hnone
    exact hω (Set.mem_iInter.mpr fun j ↦ hnone (k₀ + j) (Nat.le_add_right k₀ j))
  filter_upwards [ae_traj_clock_pos (ι := ι), hio] with ω hpos hfreq
  have hblock_hold : ∀ k : ℕ, blockMinClock (ι := ι) K k ω / Λ ≤
      ∑ m ∈ Finset.Ico (k * K) ((k + 1) * K), M.holdAtStep u ω m := fun k ↦ by
    obtain ⟨m, hm_mem, hm_rate⟩ := hblock ω hpos k
    have hm_le : blockMinClock (ι := ι) K k ω / Λ ≤ M.holdAtStep u ω m := by
      rw [holdAtStep_apply, ← M.scaledClock_stepMark, scaledClock_apply,
        max_eq_left (hpos m _).le, ← markAtStep_apply]
      have hsub := Finset.mem_Ico.mp hm_mem
      have hm_eq : m = k * K + (m - k * K) := (Nat.add_sub_cancel' hsub.1).symm
      have hk_lt : m < k * K + K := by linarith [hsub.2, show (k + 1) * K = k * K + K by ring]
      have hm_lt : m - k * K < K := by omega
      have hmin_le : blockMinClock K k ω ≤ ω m (M.markAtStep u ω m) := by
        rw [blockMinClock]
        convert Finset.inf'_le (fun q : Fin K × ι ↦ ω (k * K + q.1.val) q.2)
          (Finset.mem_univ (⟨m - k * K, hm_lt⟩, M.markAtStep u ω m))
      have hωm_nn : 0 ≤ ω m (M.markAtStep u ω m) := (hpos _ _).le
      exact (div_le_div_of_nonneg_right hmin_le hΛ.le).trans
        (div_le_div_of_nonneg_left hωm_nn (M.rate_pos _ _) hm_rate)
    exact hm_le.trans (Finset.single_le_sum (fun j _ ↦ M.holdAtStep_nonneg u ω j) hm_mem)
  have hunbounded : ∀ N : ℕ, ∃ n : ℕ, (N : ℝ) / Λ ≤ M.jumpTime u ω (n * K) := fun N ↦ by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hkn, hk_ge⟩ := hfreq n
      refine ⟨k + 1, ?_⟩
      have hnk : n * K ≤ (k + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ_of_le hkn)
      have hsplit : Finset.range ((k + 1) * K) =
          Finset.range (n * K) ∪ Finset.Ico (n * K) ((k + 1) * K) := by
        ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n * K)) (Finset.Ico (n * K) ((k + 1) * K)) := by
        rw [Finset.disjoint_left]; intro a ha ha2
        rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at ha2; omega
      have hsub : Finset.Ico (k * K) ((k + 1) * K) ⊆ Finset.Ico (n * K) ((k + 1) * K) :=
        Finset.Ico_subset_Ico (Nat.mul_le_mul_right K hkn) le_rfl
      have hge_step : 1 / Λ ≤ ∑ m ∈ Finset.Ico (k * K) ((k + 1) * K), M.holdAtStep u ω m :=
        (div_le_div_of_nonneg_right hk_ge hΛ.le).trans (hblock_hold k)
      have hsum_add : (N + 1 : ℝ) / Λ ≤ M.jumpTime u ω ((k + 1) * K) := by
        rw [add_div, M.jumpTime_def]; dsimp only
        rw [hsplit, Finset.sum_union hdisj]
        have htail_ge : 1 / Λ ≤ ∑ m ∈ Finset.Ico (n * K) ((k + 1) * K), M.holdAtStep u ω m :=
          hge_step.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ M.holdAtStep_nonneg u ω _)
        rw [M.jumpTime_def] at hn; dsimp only at hn
        exact add_le_add hn htail_ge
      simpa using hsum_add
  rw [explosionTime_apply]; by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt ((⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m)).toReal * Λ)
  obtain ⟨n, hn⟩ := hunbounded N
  have hle_exp : ENNReal.ofReal (M.jumpTime u ω (n * K)) ≤
      ⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m) :=
    le_iSup (fun m : ℕ ↦ ENNReal.ofReal (M.jumpTime u ω m)) (n * K)
  have hle_real := ENNReal.toReal_mono hne hle_exp
  rw [ENNReal.toReal_ofReal (M.jumpTime_nonneg u ω (n * K))] at hle_real
  have hN_le : (N : ℝ) ≤ (⨆ m : ℕ, ENNReal.ofReal (M.jumpTime u ω m)).toReal * Λ := by
    have := (div_le_iff₀ hΛ).mp (hn.trans hle_real); linarith
  linarith

end PrefixAndNonExplosive

/-! ### Hitting-time shift decompositions and step-prefix Markov bounds -/

section ShiftingAndStrongMarkov

/-- Additive step-shift identity for `hittingTime`: whenever the trajectory avoids `θ` before step
`k` and all holding times are strictly positive, `hittingTime u θ ω` decomposes into
`jumpTime u ω k` plus the shifted hitting time starting from `M.stateAtStep u ω k`. -/
theorem hittingTime_eq_jumpTime_add_of_avoid {u : S} {θ : Set S} {k : ℕ} {ω : JumpClockSpace ι}
    (havoid : ∀ j < k, M.stateAtStep u ω j ∉ θ) (hpos : ∀ m : ℕ, 0 < M.holdAtStep u ω m) :
    M.hittingTime u θ ω = ENNReal.ofReal (M.jumpTime u ω k) +
      M.hittingTime (M.stateAtStep u ω k) θ (shiftJumpClock k ω) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hu : u ∉ θ := by simpa using havoid 0 hk
    rw [M.hittingTime_eq_iInf_of_notMem hu hpos]
    by_cases hsk : M.stateAtStep u ω k ∈ θ
    · have h0 : M.hittingTime (M.stateAtStep u ω k) θ (shiftJumpClock k ω) = 0 :=
        M.hittingTime_eq_zero_of_mem hsk (by rw [M.holdAtStep_shiftJumpClock]; exact hpos (0 + k))
      rw [h0, add_zero]
      refine le_antisymm (iInf₂_le k ⟨hk, hsk⟩) (le_iInf₂ fun m hm ↦ ?_)
      have hkm : k ≤ m := not_lt.mp fun hlt ↦ havoid m hlt hm.2
      exact ENNReal.ofReal_le_ofReal (M.jumpTime_mono u ω hkm)
    · have hpos' : ∀ n : ℕ, 0 < M.holdAtStep (M.stateAtStep u ω k) (shiftJumpClock k ω) n :=
        fun n ↦ by rw [M.holdAtStep_shiftJumpClock]; exact hpos (n + k)
      rw [M.hittingTime_eq_iInf_of_notMem hsk hpos', ENNReal.add_iInf₂]
      refine le_antisymm (le_iInf₂ fun n hn ↦ ?_) (le_iInf₂ fun m hm ↦ ?_)
      · have hmem : M.stateAtStep u ω (n + k) ∈ θ := by
          rw [← M.stateAtStep_shiftJumpClock u k ω n]; exact hn.2
        refine le_trans (iInf₂_le (n + k) ⟨Nat.le_trans hk (Nat.le_add_left k n), hmem⟩) ?_
        rw [← ENNReal.ofReal_add (M.jumpTime_nonneg u ω k)
          (M.jumpTime_nonneg _ (shiftJumpClock k ω) n)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [M.jumpTime_shiftJumpClock]; ring
      · have hkm : k < m := lt_of_le_of_ne (not_lt.mp fun hlt ↦ havoid m hlt hm.2) fun heq ↦
          hsk (heq ▸ hm.2)
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hkm
        have hm_eq : m = (n + 1) + k := by omega
        have hmem : M.stateAtStep (M.stateAtStep u ω k) (shiftJumpClock k ω) (n + 1) ∈ θ := by
          rw [M.stateAtStep_shiftJumpClock, ← hm_eq]; exact hm.2
        refine le_trans (iInf₂_le (n + 1) ⟨Nat.succ_le_succ (Nat.zero_le n), hmem⟩) ?_
        rw [← ENNReal.ofReal_add (M.jumpTime_nonneg u ω k)
          (M.jumpTime_nonneg _ (shiftJumpClock k ω) (n + 1))]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [M.jumpTime_shiftJumpClock, ← hm_eq]; ring

/-- First-step upper tail bound for `hittingTime`: if `u ∉ θ`, then for all `s, t ≥ 0`,
`P_u(R(u, θ) > s + t) ≤ exp(-totalRate u * s) + sup_i P_{step i u}(R(step i u, θ) > t)`. -/
theorem markJumpClockMeasure_hittingTime_gt_add_le_stepOne {u : S} {θ : Set S} (hu : u ∉ θ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hc : ∀ i : ι,
      markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω} ≤ c) :
    markJumpClockMeasure ι {ω | ENNReal.ofReal (s + t) < M.hittingTime u θ ω} ≤
      ENNReal.ofReal (Real.exp (-M.totalRate u * s)) + c := by
  classical
  have hsub :
      {ω : JumpClockSpace ι | ENNReal.ofReal (s + t) < M.hittingTime u θ ω} ∩
          {ω | ∀ m : ℕ, 0 < M.holdAtStep u ω m} ⊆
        {ω | s < M.stepHold u (ω 0)} ∪
          ⋃ i : ι, ({ω | M.stepMark u (ω 0) = i} ∩
            shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'}) := by
    intro ω ⟨hhit, hpos⟩
    rw [Set.mem_ofPred_eq] at hhit
    by_cases h0 : s < M.stepHold u (ω 0)
    · exact Or.inl h0
    · refine Or.inr (Set.mem_iUnion.mpr ⟨M.stepMark u (ω 0), rfl, ?_⟩)
      have hadd := M.hittingTime_eq_jumpTime_add_of_avoid (k := 1) (θ := θ)
        (fun j hj ↦ by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simpa using hu) hpos
      have hst1 : M.stateAtStep u ω 1 = M.step (M.stepMark u (ω 0)) u := by simp [stateAtStep_succ]
      have hjt1 : M.jumpTime u ω 1 = M.stepHold u (ω 0) := by simp [jumpTime_succ]
      rw [hadd, hst1, hjt1, ENNReal.ofReal_add hs ht] at hhit
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      by_contra hnot; rw [not_lt] at hnot
      have hle_sum : ENNReal.ofReal (M.stepHold u (ω 0)) +
          M.hittingTime (M.step (M.stepMark u (ω 0)) u) θ (shiftJumpClock 1 ω) ≤
          ENNReal.ofReal s + ENNReal.ofReal t :=
        add_le_add (ENNReal.ofReal_le_ofReal (not_lt.mp h0)) hnot
      exact not_lt_of_ge hle_sum hhit
  have hae : markJumpClockMeasure ι {ω | ENNReal.ofReal (s + t) < M.hittingTime u θ ω} ≤
      markJumpClockMeasure ι ({ω | s < M.stepHold u (ω 0)} ∪
        ⋃ i : ι, ({ω | M.stepMark u (ω 0) = i} ∩
          shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'})) := by
    have hfull : ({ω : JumpClockSpace ι | ENNReal.ofReal (s + t) < M.hittingTime u θ ω} :
        Set (JumpClockSpace ι)) =ᵐ[markJumpClockMeasure ι]
        ({ω | ENNReal.ofReal (s + t) < M.hittingTime u θ ω} ∩
          {ω | ∀ m : ℕ, 0 < M.holdAtStep u ω m}) := by
      filter_upwards [M.ae_holdAtStep_pos u] with ω hpos using ⟨fun h ↦ ⟨h, hpos⟩, And.left⟩
    rw [measure_congr hfull]; exact measure_mono hsub
  have h1 : markJumpClockMeasure ι {ω | s < M.stepHold u (ω 0)} =
      ENNReal.ofReal (Real.exp (-M.totalRate u * s)) := by
    rw [show {ω : JumpClockSpace ι | s < M.stepHold u (ω 0)} =
        (fun ω ↦ ω 0) ⁻¹' {w | s < M.stepHold u w} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_lt measurable_const
        (M.measurable_stepHold u)), jumpClockStepMeasure_finOne_map]
    exact M.jumpClockStepMeasure_stepHold_gt u hs
  have h2 : markJumpClockMeasure ι (⋃ i : ι, ({ω | M.stepMark u (ω 0) = i} ∩
      shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'})) ≤ c := by
    rw [show (⋃ i : ι, ({ω | M.stepMark u (ω 0) = i} ∩
          shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'})) =
        ⋃ i ∈ (Finset.univ : Finset ι), ({ω | M.stepMark u (ω 0) = i} ∩
          shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'})
        by ext ω; simp,
      measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω hwi hwj ↦ by
        have h1' : M.stepMark u (ω 0) = i := hwi.1
        have h2' : M.stepMark u (ω 0) = j := hwj.1
        exact hij (h1'.symm.trans h2')) fun i _ ↦ (M.measurableSet_step0_eq u i).inter
        ((measurableSet_lt measurable_const (M.measurable_hittingTime _ θ)).preimage
          (measurable_shiftJumpClock 1))]
    have hpre1 : ∀ i : ι, IsPrefixMeasurableSet 1 {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i} :=
      fun i ↦ isPrefixMeasurableSet_iff.mpr
        ⟨(fun p : Fin 1 → ι → ℝ ↦ p 0) ⁻¹' {w | M.stepMark u w = i},
          (M.measurableSet_stepMark_eq u i).preimage (measurable_pi_apply 0), rfl⟩
    calc
      ∑ i : ι, markJumpClockMeasure ι ({ω | M.stepMark u (ω 0) = i} ∩
          shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'}) =
          ∑ i : ι, jumpClockStepMeasure ι {w | M.stepMark u w = i} *
            markJumpClockMeasure ι {ω' | ENNReal.ofReal t < M.hittingTime (M.step i u) θ ω'} := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hpre1 i)
          (measurableSet_lt measurable_const (M.measurable_hittingTime _ θ))]
        congr 1
        rw [show {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i} =
            (fun ω ↦ ω 0) ⁻¹' {w | M.stepMark u w = i} from rfl,
          ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq u i),
          jumpClockStepMeasure_finOne_map]
      _ ≤ ∑ i : ι, jumpClockStepMeasure ι {w | M.stepMark u w = i} * c :=
        Finset.sum_le_sum fun i _ ↦ by gcongr; exact hc i
      _ = (∑ i : ι, jumpClockStepMeasure ι {w | M.stepMark u w = i}) * c := (Finset.sum_mul ..).symm
      _ = 1 * c := by
        congr 1
        have huniv : (⋃ i ∈ (Finset.univ : Finset ι), {w : ι → ℝ | M.stepMark u w = i}) =
            Set.univ := by ext w; simp
        rw [← measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w h1 h2 ↦ by
            have h1' : M.stepMark u w = i := h1
            have h2' : M.stepMark u w = j := h2
            exact hij (h1'.symm.trans h2')) fun i _ ↦ M.measurableSet_stepMark_eq u i,
          huniv, measure_univ]
      _ = c := one_mul c
  refine hae.trans ((measure_union_le _ _).trans ?_)
  rw [h1]
  gcongr

/-- Step-prefix hitting-time lower bound: if `F` is `K`-prefix measurable, paths in `F` avoid
`θ` before step `K` and hit `L` at step `K`, and every `v ∈ L` has tail probability at least
`c` at time `t`, then `P(F) * c ≤ P_u(R(u, θ) > t)`. -/
theorem markJumpClockMeasure_hittingTime_gt_of_prefix_hit (u : S) (θ L : Set S) {K : ℕ}
    {F : Set (JumpClockSpace ι)} (hF : IsPrefixMeasurableSet K F)
    (havoid : ∀ ω ∈ F, ∀ j < K, M.stateAtStep u ω j ∉ θ)
    (hhit : ∀ ω ∈ F, M.stateAtStep u ω K ∈ L)
    {t : ℝ} {c : ℝ≥0∞}
    (hc : ∀ v ∈ L, c ≤ markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime v θ ω}) :
    markJumpClockMeasure ι F * c ≤
      markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime u θ ω} := by
  classical
  let stateOfMarks : (Fin K → ι) → S := fun σ ↦ Fin.foldl K (fun s j ↦ M.step (σ j) s) u
  have hmarks_const : ∀ (σ : Fin K → ι) (ω : JumpClockSpace ι),
      (∀ j : Fin K, M.markAtStep u ω j.val = σ j) → M.stateAtStep u ω K = stateOfMarks σ := by
    intro σ ω hσ
    have hgen : ∀ (k : ℕ) (hk : k ≤ K), M.stateAtStep u ω k =
        Fin.foldl k (fun s (j : Fin k) ↦ M.step (σ ⟨j.val, j.isLt.trans_le hk⟩) s) u := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.foldl_succ_last, stateAtStep_succ, ih (Nat.le_of_succ_le hk)]
        have hmk : M.stepMark (M.stateAtStep u ω k) (ω k) = σ ⟨k, hk⟩ := by
          simpa [markAtStep_apply] using hσ ⟨k, hk⟩
        have hmk' : M.stepMark (Fin.foldl k
            (fun s (j : Fin k) ↦ M.step (σ ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hk)⟩) s) u)
            (ω k) = σ ⟨k, hk⟩ := by
          simpa [ih (Nat.le_of_succ_le hk)] using hmk
        simp [hmk']
    simpa [stateOfMarks] using hgen K le_rfl
  let Fσ : (Fin K → ι) → Set (JumpClockSpace ι) := fun σ ↦
    F ∩ ⋂ j : Fin K, {ω | M.markAtStep u ω j.val = σ j}
  have hF_union : F = ⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Fσ σ := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, exists_true_left, Fσ]
    exact ⟨fun h ↦ ⟨fun j ↦ M.markAtStep u ω j.val, h, fun _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hFσ_pre : ∀ σ, IsPrefixMeasurableSet K (Fσ σ) := fun σ ↦ by
    have hi : IsPrefixMeasurableSet K (⋂ j ∈ (Finset.univ : Finset (Fin K)),
        {ω : JumpClockSpace ι | M.markAtStep u ω j.val = σ j}) :=
      isPrefixMeasurableSet_biInter _ fun j _ ↦
        (M.isPrefixMeasurableSet_step_mark_pred u j.val (fun _ i ↦ i = σ j)).mono_le j.isLt
    simpa [Fσ] using hF.inter hi
  have hdisj : ((Finset.univ : Finset (Fin K → ι)) : Set (Fin K → ι)).PairwiseDisjoint Fσ :=
    fun σ₁ _ σ₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun j ↦ by
      have a := Set.mem_iInter.mp h1.2 j; have b := Set.mem_iInter.mp h2.2 j
      exact a.symm.trans b)
  let Gσ : (Fin K → ι) → Set (JumpClockSpace ι) := fun σ ↦
    Fσ σ ∩ shiftJumpClock K ⁻¹' {ω' | ENNReal.ofReal t < M.hittingTime (stateOfMarks σ) θ ω'}
  have hG_disj : ((Finset.univ : Finset (Fin K → ι)) : Set (Fin K → ι)).PairwiseDisjoint Gσ :=
    fun σ₁ _ σ₂ _ hne ↦
      (hdisj (Finset.mem_univ σ₁) (Finset.mem_univ σ₂) hne).mono Set.inter_subset_left
        Set.inter_subset_left
  have hG_sub : (⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ) ∩
      {ω | ∀ m : ℕ, 0 < M.holdAtStep u ω m} ⊆
      {ω | ENNReal.ofReal t < M.hittingTime u θ ω} := by
    intro ω ⟨hω, hpos⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, exists_true_left, Gσ] at hω
    rcases hω with ⟨σ, ⟨hFω, hmark⟩, hshift⟩
    have hmarks : ∀ j : Fin K, M.markAtStep u ω j.val = σ j := fun j ↦ Set.mem_iInter.mp hmark j
    have hstK := hmarks_const σ ω hmarks
    rw [Set.mem_ofPred_eq, M.hittingTime_eq_jumpTime_add_of_avoid (havoid ω hFω) hpos, hstK]
    exact lt_of_lt_of_le hshift le_add_self
  have hfull : (⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ) =ᵐ[markJumpClockMeasure ι]
      (⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ) ∩
        {ω | ∀ m : ℕ, 0 < M.holdAtStep u ω m} := by
    filter_upwards [M.ae_holdAtStep_pos u] with ω hpos using ⟨fun h ↦ ⟨h, hpos⟩, And.left⟩
  calc
    markJumpClockMeasure ι F * c =
        (∑ σ : Fin K → ι, markJumpClockMeasure ι (Fσ σ)) * c := by
      conv_lhs => rw [hF_union, measure_biUnion_finset hdisj fun σ _ ↦ (hFσ_pre σ).measurableSet]
    _ = ∑ σ : Fin K → ι, markJumpClockMeasure ι (Fσ σ) * c := Finset.sum_mul ..
    _ ≤ ∑ σ : Fin K → ι, markJumpClockMeasure ι (Gσ σ) := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      change markJumpClockMeasure ι (Fσ σ) * c ≤ markJumpClockMeasure ι (Fσ σ ∩ shiftJumpClock K ⁻¹'
        {ω' | ENNReal.ofReal t < M.hittingTime (stateOfMarks σ) θ ω'})
      rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hFσ_pre σ)
        (measurableSet_lt measurable_const (M.measurable_hittingTime _ θ))]
      by_cases hne : (Fσ σ).Nonempty
      · obtain ⟨ω₀, hω₀⟩ := hne
        have hstL : stateOfMarks σ ∈ L := by
          rw [← hmarks_const σ ω₀ (fun j ↦ Set.mem_iInter.mp hω₀.2 j)]
          exact hhit ω₀ hω₀.1
        gcongr; exact hc _ hstL
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    _ = markJumpClockMeasure ι (⋃ σ ∈ (Finset.univ : Finset (Fin K → ι)), Gσ σ) := by
      rw [measure_biUnion_finset hG_disj fun σ _ ↦ (hFσ_pre σ).measurableSet.inter
        ((measurableSet_lt measurable_const (M.measurable_hittingTime _ θ)).preimage
          (measurable_shiftJumpClock K))]
    _ ≤ markJumpClockMeasure ι {ω | ENNReal.ofReal t < M.hittingTime u θ ω} := by
      rw [measure_congr hfull]; exact measure_mono hG_sub

end ShiftingAndStrongMarkov

/-! ### Deterministic-time Markov factorization via post-time clocks -/

section PostTimeMarkov

/-- Along `markJumpClockMeasure ι`, almost every trajectory has injective rescaled clocks at the
active state for all step indices `k : ℕ`. -/
theorem ae_scaledClock_stateAtStep_injective (u : S) :
    ∀ᵐ ω ∂markJumpClockMeasure ι, ∀ k : ℕ,
      Function.Injective (M.scaledClock (M.stateAtStep u ω k) (ω k)) := by
  let reachStep : ∀ k : ℕ, (Fin k → ι) → S := fun k σ ↦
    Fin.foldl k (fun s j ↦ M.step (σ j) s) u
  have hreach : ∀ k (ω : JumpClockSpace ι), ∃ σ : Fin k → ι,
      M.stateAtStep u ω k = reachStep k σ := fun k ω ↦ by
    induction k with
    | zero => exact ⟨fun j ↦ Fin.elim0 j, by simp [reachStep]⟩
    | succ k ih =>
      obtain ⟨σ, hσ⟩ := ih
      refine ⟨Fin.snoc σ (M.markAtStep u ω k), ?_⟩
      rw [M.stateAtStep_succ, ← M.markAtStep_apply, hσ]
      simp [reachStep, Fin.foldl_succ_last, Fin.snoc]
  have hstep : ∀ (k : ℕ) (σ : Fin k → ι), ∀ᵐ ω ∂markJumpClockMeasure ι,
      Function.Injective (M.scaledClock (reachStep k σ) (ω k)) := fun k σ ↦
    MeasureTheory.ae_of_ae_map (measurable_pi_apply k).aemeasurable
      ((hasLaw_eval_markJumpClockMeasure (ι := ι) k).map_eq ▸
        M.ae_scaledClock_injective (reachStep k σ))
  have hall : ∀ᵐ ω ∂markJumpClockMeasure ι, ∀ (k : ℕ) (σ : Fin k → ι),
      Function.Injective (M.scaledClock (reachStep k σ) (ω k)) :=
    eventually_countable_forall.mpr fun k ↦ eventually_all.mpr fun σ ↦ hstep k σ
  filter_upwards [hall] with ω hω k
  obtain ⟨σ, hσ⟩ := hreach k ω
  rw [hσ]
  exact hω k σ

/-- Step index active at deterministic time `t₀ ≥ 0`, returning the unique `m` with
`jumpTime u ω m ≤ t₀ < jumpTime u ω (m + 1)` when non-explosive (and `0` otherwise). -/
noncomputable def stepAtTime (u : S) (t₀ : ℝ) (ω : JumpClockSpace ι) : ℕ :=
  @dite _ (0 ≤ t₀ ∧ ∃ m : ℕ, t₀ < M.jumpTime u ω (m + 1)) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h.2) (fun _ ↦ 0)

/-- Residual competing exponential clock sequence from deterministic time `t₀ ≥ 0`: subtracts
`rate s_m i * (t₀ - T_m)` from the active step `m = stepAtTime u t₀ ω` and shifts subsequent
step clocks by `m + 1`. -/
noncomputable def postTimeClock (u : S) (t₀ : ℝ) (ω : JumpClockSpace ι) : JumpClockSpace ι
  | 0 => fun i ↦
      let m := M.stepAtTime u t₀ ω
      ω m i - M.rate (M.stateAtStep u ω m) i * (t₀ - M.jumpTime u ω m)
  | n + 1 => ω (M.stepAtTime u t₀ ω + 1 + n)

private theorem stepAtTime_eq_iff (u : S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ω : JumpClockSpace ι) (m : ℕ)
    (_hpos : ∀ k : ℕ, 0 < M.holdAtStep u ω k) (hexp : M.explosionTime u ω = ⊤) :
    M.stepAtTime u t₀ ω = m ↔ M.jumpTime u ω m ≤ t₀ ∧ t₀ < M.jumpTime u ω (m + 1) := by
  have hex : ∃ k : ℕ, t₀ < M.jumpTime u ω (k + 1) := by
    by_contra hnot
    have hle : M.explosionTime u ω ≤ ENNReal.ofReal t₀ := by
      rw [M.explosionTime_apply]
      exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal <|
        (M.jumpTime_mono u ω (Nat.le_succ k)).trans (not_lt.mp fun hlt ↦ hnot ⟨k, hlt⟩)
    exact not_lt_of_ge (hexp ▸ hle) ENNReal.ofReal_lt_top
  have hcond : 0 ≤ t₀ ∧ ∃ k : ℕ, t₀ < M.jumpTime u ω (k + 1) := ⟨ht₀, hex⟩
  unfold stepAtTime; rw [dite_eq_left_of_eq_true (eq_true hcond)]
  constructor
  · rintro rfl
    refine ⟨?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (@Nat.find _ (Classical.decPred _) hex) with h0 | hpos_m
    · rw [h0, M.jumpTime_zero]; exact ht₀
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos_m.ne'
      rw [hk]; exact not_lt.mp (Nat.find_min hex (by omega))
  · rintro ⟨hle, hlt⟩
    refine le_antisymm (Nat.find_min' _ hlt) (not_lt.mp fun hlt' ↦ ?_)
    linarith [Nat.find_spec hex, M.jumpTime_mono u ω (Nat.succ_le_of_lt hlt')]

theorem measurable_stepAtTime (u : S) (t₀ : ℝ) : Measurable (M.stepAtTime u t₀) := by
  rcases lt_or_ge t₀ 0 with ht₀ | ht₀
  · rw [show M.stepAtTime u t₀ = fun _ ↦ 0 by
      ext ω; unfold stepAtTime
      exact dite_eq_right_of_eq_false (eq_false fun h ↦ not_le_of_gt ht₀ h.1)]
    exact measurable_const
  · refine measurable_to_countable' fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [show M.stepAtTime u t₀ ⁻¹' {0} =
          {ω | t₀ < M.jumpTime u ω 1} ∪ ⋂ k : ℕ, {ω | M.jumpTime u ω (k + 1) ≤ t₀} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_iInter, stepAtTime]
        split_ifs with hcond
        · refine ⟨fun h ↦ Or.inl (by simpa [← h] using Nat.find_spec hcond.2), fun h ↦ h.elim
            (fun h1 ↦ Nat.eq_zero_of_le_zero (Nat.find_min' hcond.2 h1))
            (fun hall ↦ absurd hcond.2 (not_exists.mpr fun k hk ↦ not_le_of_gt hk (hall k)))⟩
        · exact ⟨fun _ ↦ Or.inr fun k ↦ not_lt.mp fun hlt ↦ hcond ⟨ht₀, k, hlt⟩, fun _ ↦ rfl⟩]
      exact (measurableSet_lt measurable_const (M.measurable_jumpTime u 1)).union
        (MeasurableSet.iInter fun k ↦ measurableSet_le (M.measurable_jumpTime u (k + 1))
          measurable_const)
    · rw [show M.stepAtTime u t₀ ⁻¹' {m} =
          {ω | t₀ < M.jumpTime u ω (m + 1)} ∩ ⋂ k < m, {ω | M.jumpTime u ω (k + 1) ≤ t₀} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_ofPred_eq, stepAtTime]
        split_ifs with hcond
        · refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hm_lt, hm_min⟩ ↦ ?_⟩
          · simpa [← heq] using Nat.find_spec hcond.2
          · intro k hk; exact not_lt.mp (Nat.find_min hcond.2 (heq ▸ hk))
          · exact le_antisymm (Nat.find_min' _ hm_lt)
              (not_lt.mp fun hlt ↦ not_lt_of_ge (hm_min _ hlt) (Nat.find_spec hcond.2))
        · refine ⟨fun heq ↦ absurd heq hmpos.ne, fun ⟨hm_lt, _⟩ ↦
            absurd ⟨ht₀, m, hm_lt⟩ hcond⟩]
      exact (measurableSet_lt measurable_const (M.measurable_jumpTime u (m + 1))).inter
        (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
          measurableSet_le (M.measurable_jumpTime u (k + 1)) measurable_const)

private theorem measurable_compose_stepAtTime {α : Type*} [MeasurableSpace α]
    (u : S) (t₀ : ℝ) (f : ℕ → JumpClockSpace ι → α) (hf : ∀ m, Measurable (f m)) :
    Measurable (fun ω ↦ f (M.stepAtTime u t₀ ω) ω) := by
  intro B hB
  rw [show (fun ω ↦ f (M.stepAtTime u t₀ ω) ω) ⁻¹' B =
      ⋃ m : ℕ, {ω | M.stepAtTime u t₀ ω = m} ∩ (f m) ⁻¹' B by ext ω; simp]
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_singleton m).preimage (M.measurable_stepAtTime u t₀)).inter (hB.preimage (hf m))

theorem measurable_postTimeClock (u : S) (t₀ : ℝ) : Measurable (M.postTimeClock u t₀) := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n with
  | zero =>
    refine Measurable.of_eval fun i ↦ ?_
    have hωm : Measurable fun ω : JumpClockSpace ι ↦ ω (M.stepAtTime u t₀ ω) i :=
      M.measurable_compose_stepAtTime u t₀ (fun m ω ↦ ω m i) fun m ↦
        (measurable_pi_apply i).comp (measurable_pi_apply m)
    have hr : Measurable fun ω : JumpClockSpace ι ↦
        M.rate (M.stateAtStep u ω (M.stepAtTime u t₀ ω)) i :=
      M.measurable_compose_stepAtTime u t₀ (fun m ω ↦ M.rate (M.stateAtStep u ω m) i) fun m ↦ by
        let _ : MeasurableSpace S := ⊤
        exact (Measurable.of_discrete (f := fun s : S ↦ M.rate s i)).comp
          (M.measurable_stateAtStep u m)
    have hjt : Measurable fun ω : JumpClockSpace ι ↦ M.jumpTime u ω (M.stepAtTime u t₀ ω) :=
      M.measurable_compose_stepAtTime u t₀ (fun m ω ↦ M.jumpTime u ω m) (M.measurable_jumpTime u)
    exact hωm.sub (hr.mul (measurable_const.sub hjt))
  | succ n =>
    exact M.measurable_compose_stepAtTime u t₀ (fun m ω ↦ ω (m + 1 + n))
      fun m ↦ measurable_pi_apply (m + 1 + n)

/-- For `t₀ ≥ 0` and non-explosive positive-clock paths whose active rescaled clocks are injective,
`M.processAt` after `t₀` agrees pathwise with running `M` from `M.processAt u t₀ ω` under
`M.postTimeClock u t₀ ω`. -/
theorem processAt_postTimeClock (u : S) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    {ω : JumpClockSpace ι} (hpos : ∀ n i, 0 < ω n i) (hexp : M.explosionTime u ω = ⊤)
    (hinj : Function.Injective
      (M.scaledClock (M.stateAtStep u ω (M.stepAtTime u t₀ ω)) (ω (M.stepAtTime u t₀ ω)))) :
    M.processAt (M.processAt u t₀ ω) s (M.postTimeClock u t₀ ω) = M.processAt u (t₀ + s) ω := by
  have hpos_h : ∀ k : ℕ, 0 < M.holdAtStep u ω k := fun k ↦ by
    rw [holdAtStep_apply, M.lt_stepHold_iff]
    intro i; rw [scaledClock_apply, max_eq_left (hpos k i).le]
    exact div_pos (hpos k i) (M.rate_pos _ _)
  let m := M.stepAtTime u t₀ ω
  obtain ⟨hm_le, hm_lt⟩ := (M.stepAtTime_eq_iff u ht₀ ω m hpos_h hexp).mp rfl
  have hproc0 : M.processAt u t₀ ω = M.stateAtStep u ω m :=
    M.processAt_eq_of_jumpTime_le_lt u ω hm_le hm_lt
  rw [hproc0]
  let ω' := M.postTimeClock u t₀ ω
  let v := M.stateAtStep u ω m
  have hrem_pos : ∀ i : ι, 0 < ω' 0 i := fun i ↦ by
    change 0 < ω m i - M.rate v i * (t₀ - M.jumpTime u ω m)
    have hsc : t₀ - M.jumpTime u ω m < M.scaledClock v (ω m) i := by
      have : t₀ - M.jumpTime u ω m < M.holdAtStep u ω m := by
        rw [jumpTime_succ] at hm_lt; linarith
      exact this.trans_le (M.holdAtStep_apply u ω m ▸ M.stepHold_le_scaledClock v (ω m) i)
    exact sub_pos.mpr ((M.lt_scaledClock_iff_of_nonneg v (ω m) i (sub_nonneg.mpr hm_le)).mp hsc)
  have hsc0 : ∀ i : ι, M.scaledClock v (ω' 0) i =
      M.scaledClock v (ω m) i - (t₀ - M.jumpTime u ω m) := fun i ↦ by
    rw [scaledClock_apply, scaledClock_apply, max_eq_left (hrem_pos i).le,
      max_eq_left (hpos m i).le]
    change (ω m i - M.rate v i * (t₀ - M.jumpTime u ω m)) / M.rate v i =
      ω m i / M.rate v i - (t₀ - M.jumpTime u ω m)
    have hr : M.rate v i ≠ 0 := (M.rate_pos v i).ne'; field_simp
  have hhold0 : M.stepHold v (ω' 0) = M.stepHold v (ω m) - (t₀ - M.jumpTime u ω m) := by
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le]; nth_rw 2 [M.stepHold_apply]; rw [Finset.le_inf'_iff]
      intro i _; have := M.stepHold_le_scaledClock v (ω' 0) i; rw [hsc0] at this; linarith
    · rw [M.stepHold_apply v (ω' 0), Finset.le_inf'_iff]
      intro i _; rw [hsc0]; exact sub_le_sub_right (M.stepHold_le_scaledClock v (ω m) i) _
  have hmark0 : M.stepMark v (ω' 0) = M.stepMark v (ω m) := by
    change Function.Injective (M.scaledClock v (ω m)) at hinj
    refine M.stepMark_eq_of_lt v (ω' 0) fun j hj ↦ ?_
    rw [hsc0, hsc0]
    refine sub_lt_sub_right (lt_of_le_of_ne ?_ fun heq ↦ hj (hinj heq.symm)) _
    exact M.scaledClock_stepMark v (ω m) ▸ M.stepHold_le_scaledClock v (ω m) j
  have hst : ∀ n : ℕ, M.stateAtStep v ω' (n + 1) = M.stateAtStep u ω (m + n + 1) := fun n ↦ by
    induction n with
    | zero => simp [ω', stateAtStep_succ, hmark0, v]
    | succ n ih =>
      have hω' : ω' (n + 1) = ω (m + n + 1) := by
        dsimp [ω', postTimeClock]; congr 1; omega
      rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega,
        M.stateAtStep_succ v ω' (n + 1), ih, hω', M.stateAtStep_succ u ω (m + n + 1)]
  have hjt : ∀ n : ℕ, M.jumpTime v ω' (n + 1) = M.jumpTime u ω (m + n + 1) - t₀ := fun n ↦ by
    induction n with
    | zero =>
      rw [jumpTime_succ, jumpTime_zero, zero_add, M.holdAtStep_apply, stateAtStep_zero, hhold0,
        ← M.holdAtStep_apply u ω m, add_zero, jumpTime_succ]; ring
    | succ n ih =>
      have hω' : ω' (n + 1) = ω (m + n + 1) := by
        dsimp [ω', postTimeClock]; congr 1; omega
      have hst_n := hst n
      have h1 : m + (n + 1) = m + n + 1 := by omega
      have h2 : m + (n + 1) + 1 = (m + n + 1) + 1 := by omega
      rw [M.jumpTime_succ, ih, M.holdAtStep_apply, hst_n, hω',
        ← M.holdAtStep_apply u ω (m + n + 1), h2, M.jumpTime_succ u ω (m + n + 1)]
      ring
  have hex_k : ∃ k : ℕ, t₀ + s < M.jumpTime u ω (k + 1) := by
    by_contra hnot
    have hle : M.explosionTime u ω ≤ ENNReal.ofReal (t₀ + s) := by
      rw [M.explosionTime_apply]
      exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal <|
        (M.jumpTime_mono u ω (Nat.le_succ k)).trans (not_lt.mp fun hlt ↦ hnot ⟨k, hlt⟩)
    exact not_lt_of_ge (hexp ▸ hle) ENNReal.ofReal_lt_top
  let k₀ := @Nat.find _ (Classical.decPred _) hex_k
  have hk₀_lt : t₀ + s < M.jumpTime u ω (k₀ + 1) := Nat.find_spec hex_k
  have hk₀_le : M.jumpTime u ω k₀ ≤ t₀ + s := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hkpos
    · rw [h0, M.jumpTime_zero]; exact add_nonneg ht₀ hs
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      rw [hj]; exact not_lt.mp (Nat.find_min hex_k (by omega))
  have hm_le_k₀ : m ≤ k₀ := not_lt.mp fun hlt ↦ by
    have := M.jumpTime_mono u ω hlt
    linarith [hm_lt, hs]
  have hproc_rhs : M.processAt u (t₀ + s) ω = M.stateAtStep u ω k₀ :=
    M.processAt_eq_of_jumpTime_le_lt u ω hk₀_le hk₀_lt
  rw [hproc_rhs]
  rcases eq_or_lt_of_le hm_le_k₀ with hmk | hmk_lt
  · rw [← hmk]
    exact M.processAt_eq_of_jumpTime_le_lt v ω' (m := 0) (by simpa using hs)
      (by rw [hjt 0, add_zero, hmk]; linarith [hk₀_lt]) |>.trans (by simp [v])
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hmk_lt
    have hk₀_eq : k₀ = m + d + 1 := by omega
    rw [hk₀_eq, ← hst d]
    exact M.processAt_eq_of_jumpTime_le_lt v ω' (m := d + 1)
      (by rw [hjt d, ← hk₀_eq]; linarith [hk₀_le])
      (by rw [hjt (d + 1), show m + (d + 1) + 1 = k₀ + 1 by omega]; linarith [hk₀_lt])

/-- Additive decomposition of `hittingTime` past deterministic time `t₀ ≥ 0` on non-explosive
positive-clock paths with injective active rescaled clocks. -/
theorem hittingTime_postTimeClock_of_lt (u : S) (θ : Set S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {ω : JumpClockSpace ι} (hpos : ∀ n i, 0 < ω n i) (hexp : M.explosionTime u ω = ⊤)
    (hinj : Function.Injective
      (M.scaledClock (M.stateAtStep u ω (M.stepAtTime u t₀ ω)) (ω (M.stepAtTime u t₀ ω))))
    (hlt : ENNReal.ofReal t₀ < M.hittingTime u θ ω) :
    M.hittingTime u θ ω =
      ENNReal.ofReal t₀ + M.hittingTime (M.processAt u t₀ ω) θ (M.postTimeClock u t₀ ω) := by
  let S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ M.processAt u t ω ∈ θ}
  let S₂ : Set ℝ :=
    {s : ℝ | 0 ≤ s ∧ M.processAt (M.processAt u t₀ ω) s (M.postTimeClock u t₀ ω) ∈ θ}
  have hset_eq : S₁ = (fun s : ℝ ↦ t₀ + s) '' S₂ := by
    ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, S₁, S₂]
    refine ⟨fun ⟨ht0, htθ⟩ ↦ ?_, fun ⟨s, ⟨hs0, hsθ⟩, hts⟩ ↦ ?_⟩
    · have ht_gt : t₀ < t := by
        by_contra hle; push Not at hle
        rw [M.hittingTime_apply] at hlt
        have hmem : ENNReal.ofReal t ∈
            (fun r : ℝ ↦ ENNReal.ofReal r) '' {r : ℝ | 0 ≤ r ∧ M.processAt u r ω ∈ θ} :=
          ⟨t, ⟨ht0, htθ⟩, rfl⟩
        exact not_lt_of_ge ((sInf_le hmem).trans (ENNReal.ofReal_le_ofReal hle)) hlt
      refine ⟨t - t₀, ⟨sub_nonneg.mpr ht_gt.le, ?_⟩, add_sub_cancel t₀ t⟩
      rw [M.processAt_postTimeClock u ht₀ (sub_nonneg.mpr ht_gt.le) hpos hexp hinj,
        add_sub_cancel]
      exact htθ
    · subst hts
      exact ⟨add_nonneg ht₀ hs0, by
        rwa [← M.processAt_postTimeClock u ht₀ hs0 hpos hexp hinj]⟩
  rw [M.hittingTime_apply, M.hittingTime_apply]
  change sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' S₁) =
    ENNReal.ofReal t₀ + sInf ((fun s : ℝ ↦ ENNReal.ofReal s) '' S₂)
  rw [hset_eq]
  refine le_antisymm ?_ ?_
  · rw [← tsub_le_iff_left]
    refine le_sInf fun y ⟨s, hs, hsy⟩ ↦ tsub_le_iff_left.mpr ?_
    rw [← hsy, ← ENNReal.ofReal_add ht₀ hs.1]
    exact sInf_le ⟨t₀ + s, ⟨s, hs, rfl⟩, rfl⟩
  · refine le_sInf fun x ⟨t, ⟨s, hs, hts⟩, hxt⟩ ↦ ?_
    dsimp only at hxt hts
    rw [← hxt, ← hts, ENNReal.ofReal_add ht₀ hs.1]
    gcongr
    exact sInf_le ⟨s, hs, rfl⟩

/-- Almost-sure post-time path shift identity for `M.processAt`. -/
theorem ae_processAt_postTimeClock (u : S) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    ∀ᵐ ω ∂markJumpClockMeasure ι,
      M.processAt (M.processAt u t₀ ω) s (M.postTimeClock u t₀ ω) =
        M.processAt u (t₀ + s) ω := by
  filter_upwards [ae_traj_clock_pos (ι := ι), hexp,
    M.ae_scaledClock_stateAtStep_injective u] with ω hpos hexp_ω hinj
  exact M.processAt_postTimeClock u ht₀ hs hpos hexp_ω (hinj _)

/-- Almost-sure additive post-time decomposition of `M.hittingTime` on `{ENNReal.ofReal t₀ <
M.hittingTime u θ ω}`. -/
theorem ae_hittingTime_postTimeClock_of_lt (u : S) (θ : Set S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    ∀ᵐ ω ∂markJumpClockMeasure ι,
      ENNReal.ofReal t₀ < M.hittingTime u θ ω →
        M.hittingTime u θ ω =
          ENNReal.ofReal t₀ + M.hittingTime (M.processAt u t₀ ω) θ (M.postTimeClock u t₀ ω) := by
  filter_upwards [ae_traj_clock_pos (ι := ι), hexp,
    M.ae_scaledClock_stateAtStep_injective u] with ω hpos hexp_ω hinj hlt
  exact M.hittingTime_postTimeClock_of_lt u θ ht₀ hpos hexp_ω (hinj _) hlt

private theorem map_sub_restrict_stepHold (v : S) {a : ℝ} (ha : 0 ≤ a) :
    ((jumpClockStepMeasure ι).restrict {w : ι → ℝ | a < M.stepHold v w}).map
      (fun w i ↦ w i - M.rate v i * a) =
      jumpClockStepMeasure ι {w | a < M.stepHold v w} • jumpClockStepMeasure ι := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let T : (ι → ℝ) → (ι → ℝ) := fun w i ↦ w i - M.rate v i * a
  have hT_meas : Measurable T := Measurable.of_eval fun i ↦
    (measurable_pi_apply i).sub measurable_const
  let c : ℝ≥0∞ := jumpClockStepMeasure ι {w | a < M.stepHold v w}
  have hc_eq : c = ENNReal.ofReal (Real.exp (-M.totalRate v * a)) :=
    M.jumpClockStepMeasure_stepHold_gt v ha
  have hc_pos : c ≠ 0 := by rw [hc_eq]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_top : c ≠ ⊤ := by rw [hc_eq]; exact ENNReal.ofReal_ne_top
  have hpi_eq : {w : ι → ℝ | a < M.stepHold v w} = Set.univ.pi fun i ↦ Ioi (M.rate v i * a) := by
    ext w; simp only [Set.mem_ofPred_eq, M.lt_stepHold_iff, Set.mem_univ_pi, Set.mem_Ioi]
    exact forall_congr' fun i ↦ M.lt_scaledClock_iff_of_nonneg v w i ha
  have hpi_inv : c⁻¹ • (((jumpClockStepMeasure ι).restrict {w | a < M.stepHold v w}).map T) =
      jumpClockStepMeasure ι := by
    rw [jumpClockStepMeasure_def, Measure.infinitePi_eq_pi]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre_eq : T ⁻¹' (Set.univ.pi s) ∩ {w | a < M.stepHold v w} =
        Set.univ.pi fun i ↦ Ioi (M.rate v i * a) ∩ (fun x ↦ x - M.rate v i * a) ⁻¹' s i := by
      rw [hpi_eq]; ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_Ioi, T]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
    rw [smul_apply, smul_eq_mul, Measure.map_apply hT_meas (MeasurableSet.univ_pi hs),
      Measure.restrict_apply' (measurableSet_lt measurable_const (M.measurable_stepHold v)),
      hpre_eq, Measure.pi_pi]
    have hcoord : ∀ i : ι, expMeasure 1 (Ioi (M.rate v i * a) ∩
        (fun x ↦ x - M.rate v i * a) ⁻¹' s i) =
        ENNReal.ofReal (Real.exp (-(M.rate v i * a))) * expMeasure 1 (s i) := fun i ↦ by
      rw [Set.inter_comm, ← Measure.restrict_apply' measurableSet_Ioi,
        ← Measure.map_apply (f := fun x : ℝ ↦ x - M.rate v i * a) (by fun_prop) (hs i),
        map_sub_restrict_expMeasure zero_lt_one (mul_nonneg (M.rate_pos v i).le ha),
        smul_apply, smul_eq_mul, one_mul]
    simp_rw [hcoord, Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
      Real.exp_nonneg _, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← totalRate_apply, neg_mul_eq_neg_mul]
    rw [← hc_eq, ← mul_assoc, ENNReal.inv_mul_cancel hc_pos hc_top, one_mul]
  calc
    ((jumpClockStepMeasure ι).restrict {w | a < M.stepHold v w}).map T =
        c • (c⁻¹ • (((jumpClockStepMeasure ι).restrict {w | a < M.stepHold v w}).map T)) := by
      rw [smul_smul, ENNReal.mul_inv_cancel hc_pos hc_top, one_smul]
    _ = c • jumpClockStepMeasure ι := by rw [hpi_inv]

/-- Deterministic-time continuous-time Markov factorization: for `t₀ ≥ 0`, on the event
`{ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v}`, the post-time clock
`M.postTimeClock u t₀ ω` is independent of the pre-`t₀` trajectory and has law
`markJumpClockMeasure ι`. -/
theorem markJumpClockMeasure_postTime_markov (u : S) (θ : Set S) (v : S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    {B : Set (JumpClockSpace ι)} (hB : MeasurableSet B) :
    markJumpClockMeasure ι
        {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
          M.processAt u t₀ ω = v ∧ M.postTimeClock u t₀ ω ∈ B} =
      markJumpClockMeasure ι
          {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v} *
        markJumpClockMeasure ι B := by
  classical
  by_cases hvθ : v ∈ θ
  · have hbot : ∀ ω, ¬ (ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v) := by
      rintro ω ⟨hlt, hproc⟩
      rw [M.hittingTime_apply] at hlt
      have hle : sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 ≤ t ∧ M.processAt u t ω ∈ θ}) ≤
          ENNReal.ofReal t₀ := sInf_le ⟨t₀, ⟨ht₀, hproc.symm ▸ hvθ⟩, rfl⟩
      exact not_lt_of_ge hle hlt
    have hempty1 : {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.processAt u t₀ ω = v ∧ M.postTimeClock u t₀ ω ∈ B} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h1, h2, _⟩ ↦ hbot ω ⟨h1, h2⟩
    have hempty2 : {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.processAt u t₀ ω = v} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact hbot ω
    rw [hempty1, hempty2, measure_empty, zero_mul]
  · let good : Set (JumpClockSpace ι) :=
      {ω | ∀ n i, 0 < ω n i} ∩ {ω | M.explosionTime u ω = ⊤}
    have hgood : good ∈ ae (markJumpClockMeasure ι) := (ae_traj_clock_pos (ι := ι)).and hexp
    let Em : ℕ → Set (JumpClockSpace ι) := fun m ↦
      {ω | M.stepAtTime u t₀ ω = m ∧ ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.processAt u t₀ ω = v}
    have hEm_meas : ∀ m, MeasurableSet (Em m) := fun m ↦
      ((measurableSet_singleton m).preimage (M.measurable_stepAtTime u t₀)).inter
        ((measurableSet_lt measurable_const (M.measurable_hittingTime u θ)).inter
          (by let _ : MeasurableSpace S := ⊤
              exact (measurableSet_singleton v).preimage (M.measurable_processAt u t₀)))
    have hEm_disj : Pairwise (fun m₁ m₂ ↦ Disjoint (Em m₁) (Em m₂)) := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hEm_union_B :
        {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v ∧
          M.postTimeClock u t₀ ω ∈ B} =
          ⋃ m : ℕ, (Em m ∩ M.postTimeClock u t₀ ⁻¹' B) := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Em]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨M.stepAtTime u t₀ ω, ⟨rfl, h1, h2⟩, h3⟩,
        fun ⟨_, ⟨_, h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hEm_union :
        {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v} =
          ⋃ m : ℕ, Em m := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Em]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M.stepAtTime u t₀ ω, rfl, h1, h2⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hstep_m : ∀ m : ℕ,
        markJumpClockMeasure ι (Em m ∩ M.postTimeClock u t₀ ⁻¹' B) =
          markJumpClockMeasure ι (Em m) * markJumpClockMeasure ι B := fun m ↦ by
      let Fm : Set (JumpClockSpace ι) :=
        {ω | M.jumpTime u ω m ≤ t₀ ∧ M.stateAtStep u ω m = v ∧
          ∀ j < m, M.stateAtStep u ω j ∉ θ}
      have hFm_pre : IsPrefixMeasurableSet m Fm := by
        have h1 : IsPrefixMeasurableSet m {ω : JumpClockSpace ι | M.jumpTime u ω m ≤ t₀} :=
          M.isPrefixMeasurableSet_jumpTime_preimage u m measurableSet_Iic
        have h2 : IsPrefixMeasurableSet m {ω : JumpClockSpace ι | M.stateAtStep u ω m = v} :=
          M.isPrefixMeasurableSet_stateAtStep_pred u m (· = v)
        have h3 : IsPrefixMeasurableSet m
            (⋂ j ∈ Finset.range m, {ω : JumpClockSpace ι | M.stateAtStep u ω j ∉ θ}) :=
          isPrefixMeasurableSet_biInter _ fun j hj ↦
            (M.isPrefixMeasurableSet_stateAtStep_pred u j (· ∉ θ)).mono_le
              (Finset.mem_range.mp hj).le
        rw [show Fm = {ω | M.jumpTime u ω m ≤ t₀} ∩ {ω | M.stateAtStep u ω m = v} ∩
            (⋂ j ∈ Finset.range m, {ω | M.stateAtStep u ω j ∉ θ}) by
          ext ω; simp [Fm, and_assoc]]
        exact (h1.inter h2).inter h3
      rcases isPrefixMeasurableSet_iff.mp hFm_pre with ⟨Am, hAm_meas, hFm_eq⟩
      let pad : (Fin m → ι → ℝ) → JumpClockSpace ι := fun p n ↦ if h : n < m then p ⟨n, h⟩ else 0
      have hpad : Measurable pad := Measurable.of_eval fun n ↦ by
        dsimp [pad]; split_ifs with h
        · exact measurable_pi_apply (⟨n, h⟩ : Fin m)
        · exact measurable_const
      let Tm : (Fin m → ι → ℝ) → ℝ := fun p ↦ M.jumpTime u (pad p) m
      have hTm_meas : Measurable Tm := (M.measurable_jumpTime u m).comp hpad
      have hTm_eq : ∀ ω, M.jumpTime u ω m = Tm (fun j : Fin m ↦ ω j) := fun ω ↦ by
        obtain ⟨g, hg⟩ := dependsOnPrefix_iff.mp (M.dependsOnPrefix_jumpTime u m)
        dsimp [Tm]; rw [hg, hg]
        congr 1; ext j i; simp [pad, j.isLt]
      let HC : Set (JumpClockSpace ι) → Set ((Fin m → ι → ℝ) × ((ι → ℝ) × JumpClockSpace ι)) :=
        fun C ↦ {q | q.1 ∈ Am ∧ (t₀ - Tm q.1 < M.stepHold v q.2.1 ∧
          consClock (fun i ↦ q.2.1 i - M.rate v i * (t₀ - Tm q.1)) q.2.2 ∈ C)}
      let ψm : JumpClockSpace ι → (Fin m → ι → ℝ) × ((ι → ℝ) × JumpClockSpace ι) :=
        fun ω ↦ (fun j : Fin m ↦ ω j, (ω m, shiftJumpClock (m + 1) ω))
      have hψm_meas : Measurable ψm :=
        (Measurable.of_eval fun j : Fin m ↦ measurable_pi_apply j.val).prodMk
          ((measurable_pi_apply m).prodMk (measurable_shiftJumpClock (m + 1)))
      have hae_C : ∀ C : Set (JumpClockSpace ι),
          Em m ∩ M.postTimeClock u t₀ ⁻¹' C =ᵐ[markJumpClockMeasure ι] ψm ⁻¹' HC C := fun C ↦ by
        filter_upwards [hgood] with ω ⟨hpos_c, hexp_ω⟩
        have hpos_h : ∀ k : ℕ, 0 < M.holdAtStep u ω k := fun k ↦ by
          rw [holdAtStep_apply, M.lt_stepHold_iff]
          intro i; rw [scaledClock_apply, max_eq_left (hpos_c k i).le]
          exact div_pos (hpos_c k i) (M.rate_pos _ _)
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Em, HC, ψm]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hm_step, hhit, hproc⟩, hpost⟩
          obtain ⟨hle, hlt⟩ := (M.stepAtTime_eq_iff u ht₀ ω m hpos_h hexp_ω).mp hm_step
          have hst_v : M.stateAtStep u ω m = v := by
            rwa [← M.processAt_eq_of_jumpTime_le_lt u ω hle hlt]
          have havoid_m : ∀ j < m, M.stateAtStep u ω j ∉ θ := by
            obtain ⟨m', hm'_lt, hm'_av⟩ :=
              (M.ofReal_lt_hittingTime_iff_of_pos u θ ht₀ hpos_h hexp_ω).mp hhit
            have hmm' : m ≤ m' := not_lt.mp fun hlt' ↦ by
              linarith [M.jumpTime_mono u ω hlt', hle, hm'_lt]
            exact fun j hj ↦ hm'_av j (hj.trans_le hmm').le
          have hFm_mem : ω ∈ Fm := ⟨hle, hst_v, havoid_m⟩
          have hAm_mem : (fun j : Fin m ↦ ω j) ∈ Am := by rwa [hFm_eq] at hFm_mem
          have hsh : t₀ - Tm (fun j ↦ ω j) < M.stepHold v (ω m) := by
            rw [← hTm_eq ω, ← hst_v, ← M.holdAtStep_apply u ω m]
            rw [jumpTime_succ] at hlt; linarith
          have hpost_eq : consClock (fun i ↦ ω m i - M.rate v i * (t₀ - Tm (fun j ↦ ω j)))
              (shiftJumpClock (m + 1) ω) = M.postTimeClock u t₀ ω := by
            ext n i; cases n with
            | zero => simp [consClock, postTimeClock, hm_step, hst_v, ← hTm_eq ω]
            | succ n =>
              simp [consClock, postTimeClock, hm_step, shiftJumpClock_apply, Nat.add_comm]
          exact ⟨hAm_mem, hsh, hpost_eq ▸ hpost⟩
        · rintro ⟨hAm_mem, hsh, hpost⟩
          have hFm_mem : ω ∈ Fm := by rw [hFm_eq]; exact hAm_mem
          rcases hFm_mem with ⟨hle, hst_v, havoid_m⟩
          have hlt : t₀ < M.jumpTime u ω (m + 1) := by
            rw [jumpTime_succ, holdAtStep_apply, hst_v, ← hTm_eq ω] at *; linarith
          have hm_step : M.stepAtTime u t₀ ω = m :=
            (M.stepAtTime_eq_iff u ht₀ ω m hpos_h hexp_ω).mpr ⟨hle, hlt⟩
          have hproc : M.processAt u t₀ ω = v :=
            (M.processAt_eq_of_jumpTime_le_lt u ω hle hlt).trans hst_v
          have hhit : ENNReal.ofReal t₀ < M.hittingTime u θ ω :=
            (M.ofReal_lt_hittingTime_iff_of_pos u θ ht₀ hpos_h hexp_ω).mpr
              ⟨m, hlt, fun j hj ↦ by
                rcases lt_or_eq_of_le hj with hj_lt | rfl
                · exact havoid_m j hj_lt
                · rwa [hst_v]⟩
          have hpost_eq : M.postTimeClock u t₀ ω = consClock
              (fun i ↦ ω m i - M.rate v i * (t₀ - Tm (fun j ↦ ω j)))
              (shiftJumpClock (m + 1) ω) := by
            ext n i; cases n with
            | zero => simp [consClock, postTimeClock, hm_step, hst_v, ← hTm_eq ω]
            | succ n =>
              simp [consClock, postTimeClock, hm_step, shiftJumpClock_apply, Nat.add_comm]
          exact ⟨⟨hm_step, hhit, hproc⟩, hpost_eq ▸ hpost⟩
      let f_rate : (Fin m → ι → ℝ) → ℝ≥0∞ :=
        fun p ↦ ENNReal.ofReal (Real.exp (-M.totalRate v * (t₀ - Tm p)))
      have hf_rate : Measurable f_rate := ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.sub hTm_meas)))
      have hAm_le : ∀ p ∈ Am, 0 ≤ t₀ - Tm p := fun p hp ↦ by
        have hpad_mem : pad p ∈ Fm := by rw [hFm_eq]; simpa [pad] using hp
        exact sub_nonneg.mpr hpad_mem.1
      have heval_C : ∀ (C : Set (JumpClockSpace ι)) (hC : MeasurableSet C),
          markJumpClockMeasure ι (ψm ⁻¹' HC C) =
            (∫⁻ p in Am, f_rate p ∂((markJumpClockMeasure ι).map fun ω (j : Fin m) ↦ ω j)) *
              markJumpClockMeasure ι C := fun C hC ↦ by
        have hm_cons : Measurable fun q : (Fin m → ι → ℝ) × ((ι → ℝ) × JumpClockSpace ι) ↦
            consClock (fun i ↦ q.2.1 i - M.rate v i * (t₀ - Tm q.1)) q.2.2 :=
          measurable_consClock.comp ((Measurable.of_eval fun i ↦
            ((measurable_pi_apply i).comp measurable_snd.fst).sub
              (measurable_const.mul (measurable_const.sub (hTm_meas.comp measurable_fst)))).prodMk
            measurable_snd.snd)
        have hHC_meas : MeasurableSet (HC C) := (hAm_meas.preimage measurable_fst).inter
          ((measurableSet_lt (measurable_const.sub (hTm_meas.comp measurable_fst))
            ((M.measurable_stepHold v).comp measurable_snd.fst)).inter (hC.preimage hm_cons))
        rw [← Measure.map_apply hψm_meas hHC_meas, map_prefix_step_tail m,
          Measure.prod_apply hHC_meas]
        have hsec : ∀ p ∈ Am, ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι))
            (Prod.mk p ⁻¹' HC C) = f_rate p * markJumpClockMeasure ι C := fun p hp ↦ by
          have hle_a := hAm_le p hp
          let Ta : (ι → ℝ) → (ι → ℝ) := fun w i ↦ w i - M.rate v i * (t₀ - Tm p)
          have hTa : Measurable Ta := Measurable.of_eval fun i ↦
            (measurable_pi_apply i).sub measurable_const
          let Φ : (ι → ℝ) × JumpClockSpace ι → JumpClockSpace ι :=
            fun q ↦ consClock (Ta q.1) q.2
          have hΦ_meas : Measurable Φ := measurable_consClock.comp (hTa.prodMap measurable_id)
          have hslice_eq : Prod.mk p ⁻¹' HC C =
              {q : (ι → ℝ) × JumpClockSpace ι | t₀ - Tm p < M.stepHold v q.1} ∩ Φ ⁻¹' C := by
            ext q; simp [HC, hp, Φ, Ta]
          have hprod_res :
              ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι)).restrict
                ({w | t₀ - Tm p < M.stepHold v w} ×ˢ Set.univ) =
                ((jumpClockStepMeasure ι).restrict {w | t₀ - Tm p < M.stepHold v w}).prod
                  (markJumpClockMeasure ι) :=
            (Measure.restrict_prod_eq_prod_univ {w | t₀ - Tm p < M.stepHold v w}).symm
          have hres_eq :
              (((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι)).restrict
                {q : (ι → ℝ) × JumpClockSpace ι | t₀ - Tm p < M.stepHold v q.1}).map Φ =
                f_rate p • markJumpClockMeasure ι := by
            rw [show {q : (ι → ℝ) × JumpClockSpace ι | t₀ - Tm p < M.stepHold v q.1} =
                {w | t₀ - Tm p < M.stepHold v w} ×ˢ Set.univ by ext q; simp,
              hprod_res, show Φ = Function.uncurry (consClock (ι := ι)) ∘ Prod.map Ta id from rfl,
              ← Measure.map_map measurable_consClock (hTa.prodMap measurable_id),
              ← Measure.map_prod_map _ _ hTa measurable_id, Measure.map_id,
              M.map_sub_restrict_stepHold v hle_a, Measure.prod_smul_left,
              Measure.map_smul _ measurable_consClock.aemeasurable,
              map_consClock_step_prod, M.jumpClockStepMeasure_stepHold_gt v hle_a]
          have hset_res : ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι))
              ({q : (ι → ℝ) × JumpClockSpace ι | t₀ - Tm p < M.stepHold v q.1} ∩ Φ ⁻¹' C) =
              ((((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι)).restrict
                {q : (ι → ℝ) × JumpClockSpace ι | t₀ - Tm p < M.stepHold v q.1}).map Φ) C := by
            rw [Measure.map_apply hΦ_meas hC, Measure.restrict_apply (hC.preimage hΦ_meas),
              Set.inter_comm]
          rw [hslice_eq, hset_res, hres_eq, smul_apply, smul_eq_mul]
        have hnotin : ∀ p ∉ Am, ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι))
            (Prod.mk p ⁻¹' HC C) = 0 := fun p hp ↦ by
          rw [show Prod.mk p ⁻¹' HC C = ∅ by ext q; simp [HC, hp]]; simp
        have hlin : ∫⁻ p, ((jumpClockStepMeasure ι).prod (markJumpClockMeasure ι))
            (Prod.mk p ⁻¹' HC C) ∂((markJumpClockMeasure ι).map fun ω (j : Fin m) ↦ ω j) =
            ∫⁻ p in Am, f_rate p * markJumpClockMeasure ι C
              ∂((markJumpClockMeasure ι).map fun ω (j : Fin m) ↦ ω j) := by
          rw [← lintegral_indicator hAm_meas]
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p ∈ Am
          · rw [Set.indicator_of_mem hp, hsec p hp]
          · rw [Set.indicator_of_notMem hp, hnotin p hp]
        rw [hlin, lintegral_mul_const _ hf_rate]
      have hB_eq : markJumpClockMeasure ι (Em m ∩ M.postTimeClock u t₀ ⁻¹' B) =
          (∫⁻ p in Am, f_rate p ∂((markJumpClockMeasure ι).map fun ω (j : Fin m) ↦ ω j)) *
            markJumpClockMeasure ι B := by
        rw [measure_congr (hae_C B), heval_C B hB]
      have huniv_eq : markJumpClockMeasure ι (Em m) =
          ∫⁻ p in Am, f_rate p ∂((markJumpClockMeasure ι).map fun ω (j : Fin m) ↦ ω j) := by
        have hEm_u : Em m = Em m ∩ M.postTimeClock u t₀ ⁻¹' Set.univ := by simp
        rw [hEm_u, measure_congr (hae_C Set.univ), heval_C Set.univ MeasurableSet.univ,
          measure_univ, mul_one]
      rw [hB_eq, huniv_eq]
    rw [hEm_union_B, measure_iUnion (fun i j hij ↦ (hEm_disj hij).mono Set.inter_subset_left
        Set.inter_subset_left)
        fun m ↦ (hEm_meas m).inter (hB.preimage (M.measurable_postTimeClock u t₀)),
      hEm_union, measure_iUnion hEm_disj hEm_meas]
    simp_rw [hstep_m]; exact ENNReal.tsum_mul_right

/-- Countable state-decomposition version of the deterministic-time Markov property: for any
state-indexed family of measurable post-`t₀` events `E : S → Set (JumpClockSpace ι)`,
`P_u(t₀ < R(u, θ), postTimeClock ∈ E(processAt t₀))` decomposes as a sum over `v ∉ θ`. -/
theorem markJumpClockMeasure_postTime_eval_eq [Countable S] (u : S) (θ : Set S) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    (E : S → Set (JumpClockSpace ι)) (hE : ∀ v, MeasurableSet (E v)) :
    markJumpClockMeasure ι
        {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
          M.postTimeClock u t₀ ω ∈ E (M.processAt u t₀ ω)} =
      ∑' v : S, {v | v ∉ θ}.indicator (fun v ↦
        markJumpClockMeasure ι
            {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v} *
          markJumpClockMeasure ι (E v)) v := by
  let _ : MeasurableSpace S := ⊤
  have hsplit :
      {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.postTimeClock u t₀ ω ∈ E (M.processAt u t₀ ω)} =
        ⋃ v : S, {ω | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
          M.processAt u t₀ ω = v ∧ M.postTimeClock u t₀ ω ∈ E v} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M.processAt u t₀ ω, h1, rfl, h2⟩,
      fun ⟨v, h1, hv, h2⟩ ↦ ⟨h1, hv ▸ h2⟩⟩
  have hdisj : Pairwise (fun v₁ v₂ : S ↦
      Disjoint {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
          M.processAt u t₀ ω = v₁ ∧ M.postTimeClock u t₀ ω ∈ E v₁}
        {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
          M.processAt u t₀ ω = v₂ ∧ M.postTimeClock u t₀ ω ∈ E v₂}) :=
    fun v₁ v₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.1.symm.trans h2.2.1)
  have hmeas : ∀ v : S, MeasurableSet {ω : JumpClockSpace ι |
      ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.processAt u t₀ ω = v ∧ M.postTimeClock u t₀ ω ∈ E v} := fun v ↦
    (measurableSet_lt measurable_const (M.measurable_hittingTime u θ)).inter
      (((measurableSet_singleton v).preimage (M.measurable_processAt u t₀)).inter
        ((hE v).preimage (M.measurable_postTimeClock u t₀)))
  rw [hsplit, measure_iUnion hdisj hmeas]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ θ
  · rw [Set.indicator_of_notMem (by simpa using hv)]
    have hbot : ∀ ω, ¬ (ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧ M.processAt u t₀ ω = v) := by
      rintro ω ⟨hlt, hproc⟩
      rw [M.hittingTime_apply] at hlt
      have hle : sInf ((fun t : ℝ ↦ ENNReal.ofReal t) ''
          {t : ℝ | 0 ≤ t ∧ M.processAt u t ω ∈ θ}) ≤ ENNReal.ofReal t₀ :=
        sInf_le ⟨t₀, ⟨ht₀, hproc.symm ▸ hv⟩, rfl⟩
      exact not_lt_of_ge hle hlt
    have hempty : {ω : JumpClockSpace ι | ENNReal.ofReal t₀ < M.hittingTime u θ ω ∧
        M.processAt u t₀ ω = v ∧ M.postTimeClock u t₀ ω ∈ E v} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h1, h2, _⟩ ↦ hbot ω ⟨h1, h2⟩
    rw [hempty, measure_empty]
  · rw [Set.indicator_of_mem (by simpa using hv),
      M.markJumpClockMeasure_postTime_markov u θ v ht₀ hexp (hE v)]

end PostTimeMarkov

end MarkJumpProcess
end ProbabilityTheory
