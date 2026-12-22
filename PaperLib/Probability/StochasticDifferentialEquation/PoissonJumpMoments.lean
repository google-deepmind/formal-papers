module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpFlow
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Measurability, Right-Continuity, and Moment Bounds for Poisson Jump SDE Flows

This module develops adaptedness, almost-sure right-continuity, pooled Poisson increment laws,
and $L^2$ / Bochner integrability for multi-channel and single-channel Poisson jump-driven SDE
flows on real Banach spaces:

1. **Countable hitting-time representation and adaptedness**
   (`ProbabilityTheory.adapted_multiPoissonJumpSDEFlow`,
   `ProbabilityTheory.aestronglyMeasurable_multiPoissonJumpSDEFlow`,
   `ProbabilityTheory.adapted_poissonJumpSDEFlow`):
   encoding hitting times of monotone right-continuous paths via a countable dense rational
   grid yields a strongly measurable countable representation on Borel Banach spaces, proving
   $\{\mathcal{F}_t\}$-adaptedness and almost-everywhere strong measurability.
2. **Sample-path almost-sure right-continuity**
   (`ProbabilityTheory.ae_tendsto_multiPoissonJumpSDEFlow`):
   for every $t \ge t_0$, $X(t_0, x_0, s, \omega) \to X(t_0, x_0, t, \omega)$ as
   $s \downarrow t$ for $P$-almost every $\omega$, derived from sample-path right-continuity of
   simple disjoint counting paths and local constancy along
   `multiPoissonJumpSDEFlow_eq_on_const_count`.
3. **Pooled Poisson increment law and $L^2$ / Bochner integrability**
   (`ProbabilityTheory.hasLaw_sum_sub_poissonMeasure`,
   `ProbabilityTheory.memLp_two_multiPoissonJumpSDEFlow`,
   `ProbabilityTheory.integrable_multiPoissonJumpSDEFlow`,
   `ProbabilityTheory.memLp_two_poissonJumpSDEFlow`,
   `ProbabilityTheory.integrable_poissonJumpSDEFlow`):
   the pooled increment $\sum_{k \in \kappa} (N_k(t) - N_k(s))$ has law
   $\mathrm{Po}((\sum_k r_k)(t - s))$, which combines with exponential pathwise bounds and
   exponential moments of Poisson variables to give global $L^2(P)$ membership and Bochner
   integrability.

## Main declarations

* `ProbabilityTheory.adapted_multiPoissonJumpSDEFlow`,
  `ProbabilityTheory.aestronglyMeasurable_multiPoissonJumpSDEFlow`,
  `ProbabilityTheory.ae_tendsto_multiPoissonJumpSDEFlow`.
* `ProbabilityTheory.hasLaw_sum_sub_poissonMeasure`,
  `ProbabilityTheory.memLp_two_multiPoissonJumpSDEFlow`,
  `ProbabilityTheory.integrable_multiPoissonJumpSDEFlow`.
* `ProbabilityTheory.adapted_poissonJumpSDEFlow`,
  `ProbabilityTheory.memLp_two_poissonJumpSDEFlow`,
  `ProbabilityTheory.integrable_poissonJumpSDEFlow`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function Metric
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Countable hitting-time representation, adaptedness, and right-continuity -/

section AdaptedAndRightContinuous

private lemma jumpTimeSeq_eq_countable {M : ℝ≥0 → ℕ} (hrc : IsRightContinuous M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (j : ℕ) :
    let D : Set ℝ≥0 := Set.range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t) ∪ {t₀, t}
    jumpTimeSeq M t₀ t j =
      sInf ({r : ℝ≥0 | ∃ s : D, t₀ ≤ s.val ∧ M t₀ + j ≤ M s.val ∧ r = s.val} ∪ {t}) := by
  dsimp only
  let D : Set ℝ≥0 := Set.range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t) ∪ {t₀, t}
  let B : Set ℝ≥0 := {r : ℝ≥0 | ∃ s : D, t₀ ≤ s.val ∧ M t₀ + j ≤ M s.val ∧ r = s.val} ∪ {t}
  have hB_sub : B ⊆ {s ∈ Set.Icc t₀ t | M t₀ + j ≤ M s} ∪ {t} := by
    rintro r (⟨s, hs0, hsM, rfl⟩ | rfl)
    · have hst : s.val ≤ t := by
        rcases s.property with ⟨q, hq⟩ | (hq | hq)
        · rw [← hq]; exact min_le_right _ _
        · rw [hq]; exact ht
        · rw [hq]
      exact Or.inl ⟨⟨hs0, hst⟩, hsM⟩
    · exact Or.inr rfl
  rw [jumpTimeSeq_def]
  refine le_antisymm (csInf_le_csInf ⟨0, fun _ _ ↦ bot_le⟩ ⟨t, Or.inr rfl⟩ hB_sub) ?_
  rw [← NNReal.coe_le_coe]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle_nn : sInf B ≤ sInf ({s ∈ Set.Icc t₀ t | M t₀ + j ≤ M s} ∪ {t}) + Real.toNNReal ε := by
    rw [← tsub_le_iff_right]
    refine le_csInf ⟨t, Or.inr rfl⟩ ?_
    rintro r (⟨⟨hr0, hrt⟩, hrM⟩ | rfl)
    · rw [tsub_le_iff_right]
      rcases eq_or_lt_of_le hrt with rfl | hlt
      · exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)).trans le_self_add
      · have hrc' := hrc r
        rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff,
          Metric.eventually_nhds_iff] at hrc'
        obtain ⟨δ, hδ, hball⟩ := hrc'
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (r : ℝ) <
          (min t (r + Real.toNNReal (min δ ε / 2)) : ℝ) from
            lt_min hlt (lt_add_of_pos_right r (Real.toNNReal_pos.mpr (half_pos (lt_min hδ hε)))))
        let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
        have hq_coe : (qnn : ℝ) = (q : ℝ) :=
            Real.coe_toNNReal _ (le_trans r.val_nonneg (le_of_lt hq_gt))
        have hq_gt' : r < qnn := by rw [← NNReal.coe_lt_coe, hq_coe]; exact hq_gt
        have hq_lt' : qnn < min t (r + Real.toNNReal (min δ ε / 2)) := by
          rw [← NNReal.coe_lt_coe, hq_coe]; exact hq_lt
        have hq_mem_D : qnn ∈ D :=
          Or.inl ⟨q, min_eq_left (le_of_lt (lt_of_lt_of_le hq_lt' (min_le_left _ _)))⟩
        have hq_sub_lt : (qnn : ℝ) - (r : ℝ) < min δ ε / 2 := by
          have h2 : (qnn : ℝ) < ((r + Real.toNNReal (min δ ε / 2) : ℝ≥0) : ℝ) :=
            NNReal.coe_lt_coe.mpr (lt_of_lt_of_le hq_lt' (min_le_right _ _))
          have hpos : 0 ≤ min δ ε / 2 := div_nonneg (le_min hδ.le hε.le) (by norm_num)
          rw [NNReal.coe_add, Real.coe_toNNReal _ hpos] at h2
          linarith
        have hq_dist : dist qnn r < δ := by
          change |(qnn : ℝ) - (r : ℝ)| < δ
          rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hq_gt'))]
          linarith [min_le_left δ ε]
        have hMq : M qnn = M r := hball hq_dist hq_gt'
        have hle_q : sInf B ≤ qnn := csInf_le ⟨0, fun _ _ ↦ bot_le⟩
          (Or.inl ⟨⟨qnn, hq_mem_D⟩, hr0.trans (le_of_lt hq_gt'), hMq ▸ hrM, rfl⟩)
        have hq_le_add : qnn ≤ r + Real.toNNReal ε := by
          change (qnn : ℝ) ≤ (r : ℝ) + ((Real.toNNReal ε : ℝ≥0) : ℝ)
          rw [Real.coe_toNNReal _ hε.le]
          linarith [min_le_right δ ε]
        exact hle_q.trans hq_le_add
    · rw [tsub_le_iff_right]
      exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)).trans le_self_add
  dsimp only [B, D] at hle_nn
  simpa [NNReal.coe_add, Real.coe_toNNReal _ hε.le] using NNReal.coe_le_coe.mpr hle_nn

private lemma exists_countable_flow_rep {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [Finite κ]
    {f : ℝ → E → E} {Lf : ℝ≥0}
    (hfc : ∀ x, Continuous fun s ↦ f s x)
    (hf_lip : ∀ s, LipschitzWith Lf (f s))
    {g : κ → ℝ → E → E} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (x₀ : E) :
    let D : Set ℝ≥0 := Set.range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t) ∪ {t₀, t}
    ∃ F : (κ → D → ℕ) → E, StronglyMeasurable F ∧
      ∀ {Ω : Type*} (N : κ → ℝ≥0 → Ω → ℕ) (ω : Ω),
        (∀ k, Monotone (fun s ↦ N k s ω)) → (∀ k, IsRightContinuous (fun s ↦ N k s ω)) →
        F (fun k s ↦ N k s.val ω) = multiPoissonJumpSDEFlow f g N t₀ x₀ t ω := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let D : Set ℝ≥0 := Set.range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t) ∪ {t₀, t}
  have : Countable D :=
    (Set.Countable.union (Set.countable_range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t))
      (Set.toFinite _).countable).to_subtype
  let s₀ : D := ⟨t₀, Or.inr (Or.inl rfl)⟩
  let st : D := ⟨t, Or.inr (Or.inr rfl)⟩
  let W := κ → D → ℕ
  let MW : W → D → ℕ := fun w s ↦ ∑ k : κ, w k s
  have hMW_meas : ∀ d : D, Measurable (fun w : W ↦ MW w d) := fun d ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_pi_apply d).comp (measurable_pi_apply k)
  let τW : W → ℕ → ℝ≥0 := fun w j ↦
    sInf ({r : ℝ≥0 | ∃ s : D, t₀ ≤ s.val ∧ MW w s₀ + j ≤ MW w s ∧ r = s.val} ∪ {t})
  have hτW_meas : ∀ j : ℕ, Measurable (fun w : W ↦ τW w j) := fun j ↦ by
    refine measurable_of_Iio fun u ↦ ?_
    change MeasurableSet {w : W | τW w j < u}
    by_cases hu0 : u ≤ t₀
    · have hemp : {w : W | τW w j < u} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hu0.trans (le_csInf ⟨t, Or.inr rfl⟩ fun r hr ↦ by
          rcases hr with ⟨s, hs0, _, rfl⟩ | rfl <;> assumption)
      rw [hemp]; exact MeasurableSet.empty
    · push Not at hu0
      by_cases hut : t < u
      · have huniv : {w : W | τW w j < u} = Set.univ := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inr rfl)).trans_lt hut
        rw [huniv]; exact MeasurableSet.univ
      · push Not at hut
        have heq_set : {w : W | τW w j < u} =
            ⋃ s : D, if t₀ ≤ s.val ∧ s.val < u then {w : W | MW w s₀ + j ≤ MW w s} else ∅ := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · intro hlt
            obtain ⟨r, hr_mem, hr_lt⟩ :=
              (csInf_lt_iff ⟨0, fun _ _ ↦ bot_le⟩ ⟨t, Or.inr rfl⟩).mp hlt
            rcases hr_mem with ⟨s, hs0, hsM, rfl⟩ | rfl
            · exact ⟨s, by simp [hs0, hr_lt, hsM]⟩
            · exact absurd hr_lt (not_lt_of_ge hut)
          · rintro ⟨s, hs⟩; split_ifs at hs with hcond
            · exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨s, hcond.1, hs, rfl⟩)).trans_lt hcond.2
            · simp at hs
        rw [heq_set]
        refine MeasurableSet.iUnion fun s ↦ ?_; split_ifs
        · exact measurableSet_le ((hMW_meas s₀).add measurable_const) (hMW_meas s)
        · exact MeasurableSet.empty
  let jumpPredW : W → ℕ → κ → Prop := fun w j k ↦
    ∀ s : D, s.val < τW w (j + 1) → ∀ q : D, τW w (j + 1) ≤ q.val → w k s < w k q
  have hpred_meas : ∀ j k, MeasurableSet {w : W | jumpPredW w j k} := fun j k ↦ by
    have heq : {w : W | jumpPredW w j k} = ⋂ s : D, ⋂ q : D,
        {w : W | ¬ (s.val < τW w (j + 1))} ∪ {w : W | ¬ (τW w (j + 1) ≤ q.val)} ∪
          {w : W | w k s < w k q} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, jumpPredW]
      refine ⟨fun h s q ↦ ?_, fun h s hs q hq ↦ ?_⟩
      · by_cases hs : s.val < τW w (j + 1)
        · by_cases hq : τW w (j + 1) ≤ q.val
          · exact Or.inr (h s hs q hq)
          · exact Or.inl (Or.inr hq)
        · exact Or.inl (Or.inl hs)
      · rcases h s q with (h1 | h2) | h3
        · exact absurd hs h1
        · exact absurd hq h2
        · exact h3
    rw [heq]
    refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun q ↦ ?_
    exact ((measurableSet_lt measurable_const (hτW_meas (j + 1))).compl.union
      (measurableSet_le (hτW_meas (j + 1)) measurable_const).compl).union
      (measurableSet_lt ((measurable_pi_apply s).comp (measurable_pi_apply k))
        ((measurable_pi_apply q).comp (measurable_pi_apply k)))
  let mOpt : MeasurableSpace (Option κ) := ⊤
  let kW : W → ℕ → Option κ := fun w j ↦
    if h : ∃ k : κ, jumpPredW w j k then some h.choose else none
  have hkW_meas : ∀ j, @Measurable W (Option κ) _ mOpt (fun w : W ↦ kW w j) := fun j ↦ by
    let mSet : MeasurableSpace (Set κ) := ⊤
    let supp : W → Set κ := fun w ↦ {k : κ | jumpPredW w j k}
    have hsupp : @Measurable W (Set κ) _ mSet supp := fun U _ ↦ by
      rw [← Set.biUnion_of_singleton U, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.to_countable U) fun S _ ↦ ?_
      have heq : supp ⁻¹' {S} = ⋂ k : κ,
          if k ∈ S then {w : W | jumpPredW w j k} else {w : W | jumpPredW w j k}ᶜ := by
        ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, supp]
        exact ⟨fun h k ↦ by rw [← h]; by_cases hk : jumpPredW w j k <;> simp [hk],
          fun h ↦ by
            ext k; have hk := h k
            by_cases hkS : k ∈ S
            · simp only [hkS, ite_true, Set.mem_ofPred_eq] at hk ⊢
              exact ⟨fun _ ↦ trivial, fun _ ↦ hk⟩
            · simp only [hkS, ite_false, Set.mem_ofPred_eq, Set.mem_compl_iff] at hk ⊢
              exact ⟨fun h' ↦ hk h', False.elim⟩⟩
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ ?_; split_ifs
      · exact hpred_meas j k
      · exact (hpred_meas j k).compl
    let gOpt : Set κ → Option κ := fun S ↦ if h : ∃ k : κ, k ∈ S then some h.choose else none
    have hgOpt : @Measurable (Set κ) (Option κ) mSet mOpt gOpt := fun _ _ ↦ trivial
    have hk_eq : (fun w : W ↦ kW w j) = gOpt ∘ supp := by
      ext w; dsimp only [Function.comp_apply, kW, gOpt, supp]; rfl
    rw [hk_eq]
    exact hgOpt.comp hsupp
  let stepFn : ∀ {m : ℕ} (ks : Fin m → Option κ) (ts : Fin (m + 1) → ℝ), E → Fin m → E :=
    fun {m} ks ts xj j ↦
      let xM := ODE.nonautonomousSolution f hfc hf_lip (ts j.castSucc) xj (ts j.succ)
      match ks j with
      | some k => xM + g k (ts j.succ) xM
      | none => xM
  let evalBranch : ∀ (m : ℕ) (ks : Fin m → Option κ), (Fin (m + 1) → ℝ) → E := fun m ks ts ↦
    ODE.nonautonomousSolution f hfc hf_lip (ts (Fin.last m)) (Fin.foldl m (stepFn ks ts) x₀) (t : ℝ)
  have heval_cont : ∀ m ks, Continuous (evalBranch m ks) := fun m ks ↦ by
    have hode := ODE.continuous_nonautonomousSolution f hfc hf_lip
    have hfold : ∀ (n : ℕ) (ks' : Fin n → Option κ),
        Continuous (fun ts : Fin (n + 1) → ℝ ↦ Fin.foldl n (stepFn ks' ts) x₀) := by
      intro n; induction n with
      | zero => intro _; exact continuous_const
      | succ n ih =>
        intro ks'
        simp only [Fin.foldl_succ_last]
        have hstep_congr : (fun ts : Fin (n + 2) → ℝ ↦
            Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀) =
            fun ts : Fin (n + 2) → ℝ ↦
              Fin.foldl n
                (stepFn (fun j ↦ ks' j.castSucc) (fun i : Fin (n + 1) ↦ ts i.castSucc))
                x₀ := by
          funext ts
          refine congrArg (fun fn ↦ Fin.foldl n fn x₀) ?_
          funext acc j
          have h2 : (j.castSucc.succ : Fin (n + 2)) = (j.succ : Fin (n + 1)).castSucc := by
            ext; simp
          simp only [stepFn, h2]
        have hprev : Continuous (fun ts : Fin (n + 2) → ℝ ↦
            Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀) := by
          rw [hstep_congr]
          exact (ih (fun j ↦ ks' j.castSucc)).comp
            (continuous_pi fun i : Fin (n + 1) ↦
              (@continuous_apply (Fin (n + 2)) (fun _ ↦ ℝ) _ i.castSucc))
        have hxm : Continuous (fun ts : Fin (n + 2) → ℝ ↦
            ODE.nonautonomousSolution f hfc hf_lip (ts (Fin.last n).castSucc)
              (Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀)
              (ts (Fin.last n).succ)) :=
          hode.comp ((continuous_apply _).prodMk (hprev.prodMk (continuous_apply _)))
        cases hks : ks' (Fin.last n) with
        | none =>
          have hgoal_eq : (fun ts : Fin (n + 2) → ℝ ↦
              stepFn ks' ts
                (Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀)
                (Fin.last n)) =
              fun ts : Fin (n + 2) → ℝ ↦
                ODE.nonautonomousSolution f hfc hf_lip (ts (Fin.last n).castSucc)
                  (Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀)
                  (ts (Fin.last n).succ) := by
            funext ts; simp only [stepFn, hks]
          rw [hgoal_eq]
          exact hxm
        | some k =>
          have hgoal_eq : (fun ts : Fin (n + 2) → ℝ ↦
              stepFn ks' ts
                (Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀)
                (Fin.last n)) =
              fun ts : Fin (n + 2) → ℝ ↦
                let xM := ODE.nonautonomousSolution f hfc hf_lip (ts (Fin.last n).castSucc)
                  (Fin.foldl n (fun acc (j : Fin n) ↦ stepFn ks' ts acc j.castSucc) x₀)
                  (ts (Fin.last n).succ)
                xM + g k (ts (Fin.last n).succ) xM := by
            funext ts; simp only [stepFn, hks]
          rw [hgoal_eq]
          exact hxm.add ((hg_cont k).comp ((continuous_apply _).prodMk hxm))
    exact hode.comp ((continuous_apply (Fin.last m)).prodMk
      ((hfold m ks).prodMk continuous_const))
  let Idx := Σ m : ℕ, Fin m → Option κ
  let mIdx : MeasurableSpace Idx := ⊤
  let idx : W → Idx := fun w ↦ ⟨MW w st - MW w s₀, fun j : Fin (MW w st - MW w s₀) ↦ kW w j.val⟩
  let branchMap : Idx → W → E := fun p w ↦
    evalBranch p.1 p.2 (fun j : Fin (p.1 + 1) ↦ (τW w j.val : ℝ))
  let F : W → E := fun w ↦ branchMap (idx w) w
  have hidx_meas : @Measurable W Idx _ mIdx idx := fun U _ ↦ by
    rw [← Set.biUnion_of_singleton U, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable U) fun ⟨m, ks⟩ _ ↦ ?_
    have heq : idx ⁻¹' {⟨m, ks⟩} = {w : W | MW w st - MW w s₀ = m} ∩
        ⋂ j : Fin m, {w : W | kW w j.val = ks j} := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, idx]
      refine ⟨fun h ↦ ?_, fun ⟨hm, hks⟩ ↦ ?_⟩
      · obtain ⟨hm, hks⟩ := Sigma.mk.inj_iff.mp h; refine ⟨hm, fun j ↦ ?_⟩
        subst hm; exact congrFun (eq_of_heq hks) j
      · refine Sigma.mk.inj_iff.mpr ⟨hm, ?_⟩; subst hm; exact heq_of_eq (funext hks)
    rw [heq]
    exact (((hMW_meas st).sub (hMW_meas s₀)) (measurableSet_singleton m)).inter
      (MeasurableSet.iInter fun j ↦ @hkW_meas j.val {ks j} trivial)
  refine ⟨F, ?_, ?_⟩
  · change StronglyMeasurable F
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨fun U hU ↦ ?_, TopologicalSpace.IsSeparable.mono
      (TopologicalSpace.isSeparable_iUnion.mpr fun p : Idx ↦
        TopologicalSpace.isSeparable_range (heval_cont p.1 p.2))
      (by
        rintro _ ⟨w, rfl⟩
        exact Set.mem_iUnion.mpr ⟨idx w, ⟨(fun j : Fin ((idx w).1 + 1) ↦ (τW w j.val : ℝ)), rfl⟩⟩)⟩
    have heq : F ⁻¹' U = ⋃ p : Idx, (idx ⁻¹' {p}) ∩ (branchMap p ⁻¹' U) := by
      ext w; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun hF ↦ ⟨idx w, rfl, hF⟩, ?_⟩
      rintro ⟨p, hp, hbp⟩
      have hp' : idx w = p := hp
      simpa [F, hp'] using hbp
    rw [heq]
    exact MeasurableSet.iUnion fun p ↦ (@hidx_meas {p} trivial).inter
      ((((heval_cont p.1 p.2).measurable).comp
        (measurable_pi_iff.mpr fun j ↦ NNReal.continuous_coe.measurable.comp (hτW_meas j.val))) hU)
  · intro Ω N ω hmono hrc
    let M : ℝ≥0 → ℕ := fun s ↦ ∑ k : κ, N k s ω
    have hM_rc : IsRightContinuous M := fun u ↦ by
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [eventually_all.mpr fun k ↦ by
        have hk := hrc k u
        rwa [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hk] with v hv
      exact Finset.sum_congr rfl fun k _ ↦ hv k
    have hτ_eq : ∀ j : ℕ, τW (fun k s ↦ N k s.val ω) j = jumpTimeSeq M t₀ t j := fun j ↦
      (jumpTimeSeq_eq_countable hM_rc ht j).symm
    have hpred_eq : ∀ j k, jumpPredW (fun k s ↦ N k s.val ω) j k ↔
        ∀ s < jumpTimeSeq M t₀ t (j + 1), N k s ω < N k (jumpTimeSeq M t₀ t (j + 1)) ω := by
      intro j k; dsimp only [jumpPredW]; rw [hτ_eq (j + 1)]
      let τ₂ := jumpTimeSeq M t₀ t (j + 1)
      have hτ₂_le := (jumpTimeSeq_mem_Icc M ht (j + 1)).2
      refine ⟨fun h s hs ↦ ?_, fun h s hs q hq ↦ lt_of_lt_of_le (h s.val hs) (hmono k hq)⟩
      rcases eq_or_lt_of_le hτ₂_le with hτt | hτlt
      · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) < (t : ℝ) from hτt ▸ hs)
        let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
        have hq_coe : (qnn : ℝ) = (q : ℝ) :=
            Real.coe_toNNReal _ (le_trans s.val_nonneg (le_of_lt hq_gt))
        have hq_gt' : s < qnn := by rw [← NNReal.coe_lt_coe, hq_coe]; exact hq_gt
        have hq_lt' : qnn < t := by rw [← NNReal.coe_lt_coe, hq_coe]; exact hq_lt
        have hq_mem_D : qnn ∈ D := Or.inl ⟨q, min_eq_left (le_of_lt hq_lt')⟩
        have hq_lt_tau : qnn < τ₂ := by dsimp [τ₂]; rw [hτt]; exact hq_lt'
        have htau_le_st : τ₂ ≤ st.val := by dsimp [τ₂, st]; rw [hτt]
        have h1 := h ⟨qnn, hq_mem_D⟩ hq_lt_tau st htau_le_st
        have hNt : N k st.val ω = N k τ₂ ω := by dsimp [τ₂, st]; rw [hτt]
        exact lt_of_le_of_lt (hmono k (le_of_lt hq_gt')) (hNt ▸ h1)
      · have hrc' := hrc k τ₂
        rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff,
          Metric.eventually_nhds_iff] at hrc'
        obtain ⟨δ, hδ, hball⟩ := hrc'
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (τ₂ : ℝ) <
          (min t (τ₂ + Real.toNNReal (δ / 2)) : ℝ) from
            lt_min hτlt (lt_add_of_pos_right τ₂ (Real.toNNReal_pos.mpr (half_pos hδ))))
        let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
        have hq_coe : (qnn : ℝ) = (q : ℝ) :=
            Real.coe_toNNReal _ (le_trans τ₂.val_nonneg (le_of_lt hq_gt))
        have hq_gt' : τ₂ < qnn := by rw [← NNReal.coe_lt_coe, hq_coe]; exact hq_gt
        have hq_lt' : qnn < min t (τ₂ + Real.toNNReal (δ / 2)) := by
          rw [← NNReal.coe_lt_coe, hq_coe]; exact hq_lt
        have hq_mem : qnn ∈ D :=
          Or.inl ⟨q, min_eq_left (le_of_lt (lt_of_lt_of_le hq_lt' (min_le_left _ _)))⟩
        have hq_dist : dist qnn τ₂ < δ := by
          change |(qnn : ℝ) - (τ₂ : ℝ)| < δ
          rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hq_gt')), hq_coe]
          have h1 : (q : ℝ) < (τ₂ : ℝ) + δ / 2 := by
            have h2 : (qnn : ℝ) < ((τ₂ + Real.toNNReal (δ / 2) : ℝ≥0) : ℝ) :=
              NNReal.coe_lt_coe.mpr (lt_of_lt_of_le hq_lt' (min_le_right _ _))
            rw [hq_coe, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at h2; exact h2
          linarith
        obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show (s : ℝ) < (τ₂ : ℝ) from hs)
        let rnn : ℝ≥0 := Real.toNNReal (r : ℝ)
        have hr_coe : (rnn : ℝ) = (r : ℝ) :=
            Real.coe_toNNReal _ (le_trans s.val_nonneg (le_of_lt hr_gt))
        have hr_gt' : s < rnn := by rw [← NNReal.coe_lt_coe, hr_coe]; exact hr_gt
        have hr_lt' : rnn < τ₂ := by rw [← NNReal.coe_lt_coe, hr_coe]; exact hr_lt
        have hr_mem : rnn ∈ D :=
          Or.inl ⟨r, min_eq_left (le_of_lt (hr_lt'.trans hτlt))⟩
        have h1 := h ⟨rnn, hr_mem⟩ hr_lt' ⟨qnn, hq_mem⟩ (le_of_lt hq_gt')
        have hNq : N k qnn ω = N k τ₂ ω := hball hq_dist hq_gt'
        exact lt_of_le_of_lt (hmono k (le_of_lt hr_gt')) (hNq ▸ h1)
    rw [multiPoissonJumpSDEFlow_def hfc hf_lip, ite_eq_left ht]
    dsimp only [F, branchMap, idx, evalBranch, MW, s₀, st]
    have hts_fun : (fun j : Fin ((∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω) + 1) ↦
        (τW (fun k s ↦ N k s.val ω) j.val : ℝ)) =
        (fun j : Fin ((∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω) + 1) ↦
          (jumpTimeSeq (fun s ↦ ∑ k : κ, N k s ω) t₀ t j.val : ℝ)) := by
      funext j; exact congrArg ((↑) : ℝ≥0 → ℝ) (hτ_eq j.val)
    rw [Fin.val_last, hτ_eq (∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω), hts_fun]
    congr 1
    let m := ∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω
    suffices ∀ (n : ℕ) (_hn : n ≤ m),
        Fin.foldl n (stepFn (fun j : Fin n ↦ kW (fun k s ↦ N k s.val ω) j.val)
          (fun j : Fin (n + 1) ↦ (jumpTimeSeq M t₀ t j.val : ℝ))) x₀ =
        Nat.rec x₀ (fun j xj ↦
          let τ₁ := jumpTimeSeq M t₀ t j
          let τ₂ := jumpTimeSeq M t₀ t (j + 1)
          let xMinus := ODE.nonautonomousSolution f hfc hf_lip (τ₁ : ℝ) xj (τ₂ : ℝ)
          @dite E (∃ k : κ, ∀ s < τ₂, N k s ω < N k τ₂ ω) (Classical.propDecidable _)
            (fun h ↦ xMinus + g h.choose (τ₂ : ℝ) xMinus)
            (fun _ ↦ xMinus)) n by
      have hres := this m le_rfl
      dsimp only [M, m] at hres
      exact hres
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Fin.foldl_succ_last, stepFn]
      have hfold_congr : Fin.foldl n
          (fun x1 (j : Fin n) ↦
            match kW (fun k s ↦ N k s.val ω) j.castSucc.val with
            | some k =>
                ODE.nonautonomousSolution f hfc hf_lip
                    (jumpTimeSeq M t₀ t j.castSucc.castSucc.val : ℝ) x1
                    (jumpTimeSeq M t₀ t j.castSucc.succ.val : ℝ) +
                  g k (jumpTimeSeq M t₀ t j.castSucc.succ.val : ℝ)
                    (ODE.nonautonomousSolution f hfc hf_lip
                      (jumpTimeSeq M t₀ t j.castSucc.castSucc.val : ℝ) x1
                      (jumpTimeSeq M t₀ t j.castSucc.succ.val : ℝ))
            | none =>
                ODE.nonautonomousSolution f hfc hf_lip
                  (jumpTimeSeq M t₀ t j.castSucc.castSucc.val : ℝ) x1
                  (jumpTimeSeq M t₀ t j.castSucc.succ.val : ℝ)) x₀ =
          Fin.foldl n
            (stepFn (fun j : Fin n ↦ kW (fun k s ↦ N k s.val ω) j.val)
              (fun j : Fin (n + 1) ↦ (jumpTimeSeq M t₀ t j.val : ℝ))) x₀ := by
        refine congrArg (fun fn ↦ Fin.foldl n fn x₀) ?_
        funext x1 j
        simp only [stepFn, Fin.val_castSucc, Fin.val_succ]
      rw [hfold_congr, ih (Nat.le_of_succ_le hn)]
      have hpred_fun : (fun k ↦ jumpPredW (fun k s ↦ N k s.val ω) n k) =
          (fun k ↦ ∀ s < jumpTimeSeq M t₀ t (n + 1),
            N k s ω < N k (jumpTimeSeq M t₀ t (n + 1)) ω) :=
        funext fun k ↦ propext (hpred_eq n k)
      simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ]
      dsimp only [kW]
      by_cases h1 : ∃ k : κ, jumpPredW (fun k s ↦ N k s.val ω) n k
      · have h2 : ∃ k : κ, ∀ s < jumpTimeSeq M t₀ t (n + 1),
            N k s ω < N k (jumpTimeSeq M t₀ t (n + 1)) ω := hpred_fun ▸ h1
        rw [dite_eq_left h1, dite_eq_left h2]
        have hc : h1.choose = h2.choose := by
          let ch : {P : κ → Prop // ∃ k, P k} → κ := fun p ↦ p.property.choose
          have hsub : (⟨fun k ↦ jumpPredW (fun k s ↦ N k s.val ω) n k, h1⟩ :
              {P : κ → Prop // ∃ k, P k}) =
              ⟨fun k ↦ ∀ s < jumpTimeSeq M t₀ t (n + 1),
                N k s ω < N k (jumpTimeSeq M t₀ t (n + 1)) ω, h2⟩ := Subtype.ext hpred_fun
          exact congrArg ch hsub
        rw [hc]
      · have h2 : ¬ ∃ k : κ, ∀ s < jumpTimeSeq M t₀ t (n + 1),
            N k s ω < N k (jumpTimeSeq M t₀ t (n + 1)) ω := hpred_fun ▸ h1
        rw [dite_eq_right h1, dite_eq_right h2]

/-- When `N` is `ℱ`-adapted and every sample path of every channel is monotone and
right-continuous, `ProbabilityTheory.multiPoissonJumpSDEFlow` is `ℱ`-adapted. -/
theorem adapted_multiPoissonJumpSDEFlow {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (_hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    {N : κ → ℝ≥0 → Ω → ℕ}
    (hN_adp : ∀ k, Adapted ℱ (N k))
    (hN_mono : ∀ k ω, Monotone (fun s ↦ N k s ω))
    (hN_rc : ∀ k ω, IsRightContinuous (fun s ↦ N k s ω))
    (t₀ : ℝ≥0) (x₀ : E) :
    Adapted ℱ (multiPoissonJumpSDEFlow f g N t₀ x₀) := by
  intro t
  by_cases ht : t₀ ≤ t
  · have hfc : ∀ x, Continuous fun s ↦ f s x := fun x ↦
      hf_cont.comp (continuous_id.prodMk continuous_const)
    have hf_lip' : ∀ s, LipschitzWith Lf (f s) := fun s ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip s x y
    obtain ⟨F, hF_smeas, hF_eq⟩ := exists_countable_flow_rep hfc hf_lip' hg_cont ht x₀
    let D : Set ℝ≥0 := Set.range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t) ∪ ({t₀, t} : Set ℝ≥0)
    have hD_le : ∀ s : D, s.val ≤ t := fun s ↦ by
      rcases s.property with ⟨q, hq⟩ | (hq | hq)
      · rw [← hq]; exact min_le_right _ _
      · rw [hq]; exact ht
      · rw [hq]
    have hZ : Measurable[ℱ t] (fun ω k (s : D) ↦ N k s.val ω) :=
      (@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr fun k ↦
        (@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr fun s ↦
          (hN_adp k s.val).mono (ℱ.mono (hD_le s)) le_rfl
    have hcomp : F ∘ (fun ω k (s : D) ↦ N k s.val ω) = multiPoissonJumpSDEFlow f g N t₀ x₀ t :=
      funext fun ω ↦ hF_eq N ω (fun k ↦ hN_mono k ω) (fun k ↦ hN_rc k ω)
    rw [← hcomp]; exact (hF_smeas.comp_measurable hZ).measurable
  · have heq : multiPoissonJumpSDEFlow f g N t₀ x₀ t = fun _ ↦ x₀ :=
      funext fun ω ↦ multiPoissonJumpSDEFlow_of_lt f g N (not_le.mp ht) x₀ ω
    rw [heq]; exact measurable_const

/-- Under `ProbabilityTheory.IsFilteredIndepPoisson`, `ProbabilityTheory.multiPoissonJumpSDEFlow`
is almost-everywhere strongly measurable at every time $t \ge 0$. -/
theorem aestronglyMeasurable_multiPoissonJumpSDEFlow {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (_hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) :
    AEStronglyMeasurable (multiPoissonJumpSDEFlow f g N t₀ x₀ t) P := by
  by_cases ht : t₀ ≤ t
  · have hfc : ∀ x, Continuous fun s ↦ f s x := fun x ↦
      hf_cont.comp (continuous_id.prodMk continuous_const)
    have hf_lip' : ∀ s, LipschitzWith Lf (f s) := fun s ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip s x y
    obtain ⟨F, hF_smeas, hF_eq⟩ := exists_countable_flow_rep hfc hf_lip' hg_cont ht x₀
    let D : Set ℝ≥0 := Set.range (fun q : ℚ ↦ min (Real.toNNReal (q : ℝ)) t) ∪ ({t₀, t} : Set ℝ≥0)
    have hD_le : ∀ s : D, s.val ≤ t := fun s ↦ by
      rcases s.property with ⟨q, hq⟩ | (hq | hq)
      · rw [← hq]; exact min_le_right _ _
      · rw [hq]; exact ht
      · rw [hq]
    have hZ : Measurable[ℱ t] (fun ω k (s : D) ↦ N k s.val ω) :=
      (@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr fun k ↦
        (@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr fun s ↦
          ((hN.coord k).adapted s.val).mono (ℱ.mono (hD_le s)) le_rfl
    refine (hF_smeas.comp_measurable (hZ.mono (ℱ.le t) le_rfl)).aestronglyMeasurable.congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ k, Monotone (fun v ↦ N k v ω) ∧ IsRightContinuous (fun v ↦ N k v ω) :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [(hN.coord k).mono_ae, (hN.coord k).rightContinuous_ae] with ω hm hrc
        exact ⟨hm, hrc⟩
    filter_upwards [hall] with ω hω
    exact hF_eq N ω (fun k ↦ (hω k).1) (fun k ↦ (hω k).2)
  · have heq : multiPoissonJumpSDEFlow f g N t₀ x₀ t = fun _ ↦ x₀ :=
      funext fun ω ↦ multiPoissonJumpSDEFlow_of_lt f g N (not_le.mp ht) x₀ ω
    rw [heq]; exact stronglyMeasurable_const.aestronglyMeasurable

/-- At every fixed time $t \ge t_0$, `ProbabilityTheory.multiPoissonJumpSDEFlow` is almost surely
right-continuous at $t$: for $P$-almost every $\omega$, $X(t_0, x_0, s, \omega) \to
X(t_0, x_0, t, \omega)$ as $s \to t$ within $\mathbb{R}_{\ge 0}$ on $[t, \infty)$. -/
theorem ae_tendsto_multiPoissonJumpSDEFlow {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (_hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    (g : κ → ℝ → E → E)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) {t : ℝ≥0} (ht : t₀ ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℝ≥0 ↦ multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)
      (𝓝[≥] t) (𝓝 (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hfc : ∀ x, Continuous fun s ↦ f s x := fun x ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hf_lip' : ∀ s, LipschitzWith Lf (f s) := fun s ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip s x y
  filter_upwards [ae_isSimpleDisjointCounting hN] with ω hpath
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  obtain ⟨_, hm_path, hrc_path, _, _⟩ := hpath'
  have hrc_sum : IsRightContinuous (fun s ↦ ∑ k : κ, N k s ω) := fun u ↦ by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [eventually_all.mpr fun k ↦ by
      have hk := hrc_path k u
      rwa [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hk] with v hv
    exact Finset.sum_congr rfl fun k _ ↦ hv k
  have hev_eq : ∀ᶠ s in 𝓝[>] t, ∑ k : κ, N k s ω = ∑ k : κ, N k t ω := by
    have htend := hrc_sum t
    rwa [ContinuousWithinAt, nhds_discrete, tendsto_pure] at htend
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_eq
  obtain ⟨δ, hδ, hball⟩ := hev_eq
  let v₂ : ℝ≥0 := t + Real.toNNReal (δ / 2)
  have ht_lt_v₂ : t < v₂ := lt_add_of_pos_right t (Real.toNNReal_pos.mpr (half_pos hδ))
  have hv₂_dist : dist v₂ t < δ := by
    change |(v₂ : ℝ) - (t : ℝ)| < δ
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), add_sub_cancel_left,
      abs_of_pos (half_pos hδ)]
    linarith
  have hv₂_eq : ∑ k : κ, N k v₂ ω = ∑ k : κ, N k t ω := hball hv₂_dist ht_lt_v₂
  have hode_cont : Continuous (fun s : ℝ≥0 ↦
      ODE.nonautonomousSolution f hfc hf_lip' (t : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω) (s : ℝ)) :=
    (ODE.continuous_nonautonomousSolution_apply f hfc hf_lip' (t : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)).comp NNReal.continuous_coe
  have htend_ode : Tendsto (fun s : ℝ≥0 ↦
      ODE.nonautonomousSolution f hfc hf_lip' (t : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω) (s : ℝ))
      (𝓝[≥] t) (𝓝 (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) := by
    have hcont_at : ContinuousWithinAt (fun s : ℝ≥0 ↦
        ODE.nonautonomousSolution f hfc hf_lip' (t : ℝ)
          (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω) (s : ℝ))
        (Set.Ici t) t := hode_cont.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt, ODE.nonautonomousSolution_self] using hcont_at
  refine htend_ode.congr' ?_
  filter_upwards [Ico_mem_nhdsGE ht_lt_v₂] with s hs
  exact (multiPoissonJumpSDEFlow_eq_on_const_count hfc hf_lip' g N hpath ht
    (le_of_lt ht_lt_v₂) x₀ hv₂_eq s ⟨hs.1, le_of_lt hs.2⟩).symm

end AdaptedAndRightContinuous

/-! ### Pooled Poisson increment laws and $L^2$ / Bochner moment bounds -/

section MomentsAndIntegrability

/-- The pooled increment $\sum_{k \in \kappa} (N_k(t) - N_k(s))$ of an independent filtered
Poisson family has law $\mathrm{Po}\bigl((\sum_{k \in \kappa} r_k)(t - s)\bigr)$ for $s \le t$. -/
theorem hasLaw_sum_sub_poissonMeasure {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ ∑ k : κ, (N k t ω - N k s ω))
      (poissonMeasure ((∑ k : κ, r k) * (t - s))) P := by
  simpa only [Finset.sum_mul] using
    (hN.iIndepFun_sub hst).hasLaw_sum_poissonMeasure (s := Finset.univ)
      (fun k _ ↦ (hN.coord k).hasLaw_sub hst)

private lemma integrable_exp_mul_sum_sub {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * ((∑ k : κ, (N k t ω - N k s ω) : ℕ) : ℝ))) P := by
  have hlaw := hasLaw_sum_sub_poissonMeasure hN hst
  refine hlaw.integrable_comp (f := fun n : ℕ ↦ Real.exp (c * (n : ℝ))) ?_
  have hint := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
    ((∑ k : κ, r k) * (t - s)) c
  exact hint.comp_measurable (measurable_of_countable Nat.cast)

/-- Under global Lipschitz and linear-growth bounds on $f$ and $(g_k)_{k \in \kappa}$, the solution
flow `ProbabilityTheory.multiPoissonJumpSDEFlow` belongs to $L^2(P)$ at every time $t \ge 0$. -/
theorem memLp_two_multiPoissonJumpSDEFlow {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) :
    MemLp (multiPoissonJumpSDEFlow f g N t₀ x₀ t) 2 P := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hasm :=
    aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ t
  rw [memLp_two_iff_integrable_sq_norm hasm]
  by_cases ht : t₀ ≤ t
  · let C := (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((t : ℝ) - (t₀ : ℝ)))
    let b := 1 + (Lg : ℝ) + (Bg : ℝ)
    have hb_pos : 0 < b := by dsimp [b]; positivity
    let c := 2 * Real.log b
    have hint := (integrable_exp_mul_sum_sub hN ht c).const_mul (C ^ 2)
    refine hint.mono' (hasm.norm.pow 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfc : ∀ x, Continuous fun s ↦ f s x := fun x ↦
      hf_cont.comp (continuous_id.prodMk continuous_const)
    have hf_lip' : ∀ s, LipschitzWith Lf (f s) := fun s ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip s x y
    have hnorm := norm_multiPoissonJumpSDEFlow_le hfc hf_lip' hf_zero hg_lip hg_zero N ht x₀ ω
    have hsum_le : ∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω ≤ ∑ k : κ, (N k t ω - N k t₀ ω) := by
      have h1 : ∑ k : κ, N k t ω ≤ ∑ k : κ, (N k t ω - N k t₀ ω) + ∑ k : κ, N k t₀ ω := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by omega
      omega
    have hpow : b ^ (∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω) ≤
        b ^ (∑ k : κ, (N k t ω - N k t₀ ω)) :=
      pow_le_pow_right₀
        (by dsimp [b]; linarith [NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg]) hsum_le
    have hnx : ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ≤
        C * b ^ (∑ k : κ, (N k t ω - N k t₀ ω)) := by
      have h0 : 0 ≤ C * b ^ (∑ k : κ, N k t ω - ∑ k : κ, N k t₀ ω) := by positivity
      linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ C by positivity)]
    have hsq : ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ^ 2 ≤
        C ^ 2 * (b ^ (∑ k : κ, (N k t ω - N k t₀ ω))) ^ 2 := by
      nlinarith [norm_nonneg (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω),
        show 0 ≤ C * b ^ (∑ k : κ, (N k t ω - N k t₀ ω)) by positivity]
    refine hsq.trans_eq ?_
    congr 1
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos,
      Nat.cast_mul, Nat.cast_ofNat]
    congr 1; dsimp [c]; ring
  · have heq : (fun ω ↦ ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ^ 2) = fun _ ↦ ‖x₀‖ ^ 2 := by
      ext ω; rw [multiPoissonJumpSDEFlow_of_lt f g N (not_le.mp ht)]
    rw [heq]; exact integrable_const _

/-- Under global Lipschitz and linear-growth bounds, `ProbabilityTheory.multiPoissonJumpSDEFlow`
is Bochner integrable with respect to $P$ at every time $t \ge 0$. -/
theorem integrable_multiPoissonJumpSDEFlow {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) :
    Integrable (multiPoissonJumpSDEFlow f g N t₀ x₀ t) P :=
  (memLp_two_multiPoissonJumpSDEFlow
    hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀ t).integrable one_le_two

/-- When $N$ is $\mathcal{F}$-adapted with monotone right-continuous paths,
`ProbabilityTheory.poissonJumpSDEFlow` is $\mathcal{F}$-adapted. -/
theorem adapted_poissonJumpSDEFlow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ}
    {f g : E → E} {Lf : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g)
    {N : ℝ≥0 → Ω → ℕ}
    (hN_adp : Adapted ℱ N) (hN_mono : ∀ ω, Monotone (fun s ↦ N s ω))
    (hN_rc : ∀ ω, IsRightContinuous (fun s ↦ N s ω))
    (t₀ : ℝ≥0) (x₀ : E) :
    Adapted ℱ (poissonJumpSDEFlow f g N t₀ x₀) := by
  have heq : poissonJumpSDEFlow f g N t₀ x₀ =
      multiPoissonJumpSDEFlow (fun _ x ↦ f x) (fun (_ : Unit) _ x ↦ g x) (fun _ : Unit ↦ N)
        t₀ x₀ := by
    ext t ω; rw [poissonJumpSDEFlow_def]
  rw [heq]
  exact adapted_multiPoissonJumpSDEFlow (f := fun _ x ↦ f x) (g := fun (_ : Unit) _ x ↦ g x)
    (hf_cont.comp continuous_snd) (fun _ x y ↦ hf_lip x y)
    (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl) (fun _ ↦ hg_cont.comp continuous_snd) (fun _ ↦ hN_adp)
    (fun _ ↦ hN_mono) (fun _ ↦ hN_rc) t₀ x₀

/-- Under global Lipschitz bounds on $f$ and $g$, `ProbabilityTheory.poissonJumpSDEFlow` belongs to
$L^2(P)$ at every time $t \ge 0$. -/
theorem memLp_two_poissonJumpSDEFlow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) :
    MemLp (poissonJumpSDEFlow f g N t₀ x₀ t) 2 P := by
  have heq : poissonJumpSDEFlow f g N t₀ x₀ t =
      multiPoissonJumpSDEFlow (fun _ x ↦ f x) (fun (_ : Unit) _ x ↦ g x) (fun _ : Unit ↦ N)
        t₀ x₀ t := by
    ext ω; rw [poissonJumpSDEFlow_def]
  rw [heq]
  exact memLp_two_multiPoissonJumpSDEFlow (f := fun _ x ↦ f x) (g := fun (_ : Unit) _ x ↦ g x)
    (hf_cont.comp continuous_snd) (fun _ x y ↦ hf_lip x y)
    (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl) (fun _ ↦ hg_cont.comp continuous_snd)
    (fun _ _ x y ↦ hg_lip x y) (Bg := ‖g 0‖₊) (fun _ _ ↦ le_rfl)
    hN.isFilteredIndepPoisson t₀ x₀ t

/-- Under global Lipschitz bounds on $f$ and $g$, `ProbabilityTheory.poissonJumpSDEFlow` is
Bochner integrable with respect to $P$ at every time $t \ge 0$. -/
theorem integrable_poissonJumpSDEFlow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) :
    Integrable (poissonJumpSDEFlow f g N t₀ x₀ t) P :=
  (memLp_two_poissonJumpSDEFlow hf_cont hf_lip hg_cont hg_lip hN t₀ x₀ t).integrable one_le_two

end MomentsAndIntegrability

end ProbabilityTheory
