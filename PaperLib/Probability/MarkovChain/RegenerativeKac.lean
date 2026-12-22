/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.NummelinSplitting

import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Kac's Regenerative Block Formula, i.i.d. Blocks, and Geometric Drift Moments

Regenerative excursion theory, mutual independence of post-initial blocks, and Foster–Lyapunov
geometric drift exponential moments for the `m = 1` Nummelin split Markov chain
(`ProbabilityTheory.nummelinSplitKernel`) on `(S, 𝒮)` (Nummelin 1978, 1984; Athreya–Ney 1978;
Baxendale 2005; Meyn–Tweedie 2009):

1. **Excursion measure and Kac's regenerative block integration formula**:
   `ProbabilityTheory.nummelinExcursionMeasure` accumulates occupation measure strictly before
   `splitRegenTime` starting from `nummelinLiftMeasure ν hC δ`. Under almost-sure regeneration it
   is `nummelinSplitKernel`-invariant (`invariant_nummelinExcursionMeasure`), and under
   `IsAccessibleSmallSetMinorized κ 1 C δ ν` with stationary `π` and finite mean regeneration time
   it equals `(ENNReal.ofReal δ * π C)⁻¹ • nummelinLiftMeasure π`, yielding Kac's integration
   identity `lintegral_nummelinExcursion_eq_inv_mul` and mean regeneration-time formulas
   `nummelinMeanRegenTime_eq_inv` (`ℝ≥0∞`) and `integral_nummelinRegenTime_eq_inv` (`ℝ`).
2. **Mutual independence and common law of post-initial regeneration blocks**:
   `hasLaw_nummelinRegenBlock`, `iIndepFun_nummelinRegenBlock`, `iIndepFun_nummelinRegenTime`, and
   `hasLaw_nummelinRegenTime`.
3. **Foster–Lyapunov geometric drift to exponential regeneration moments**: if `V : S → ℝ≥0∞` (or
   `V : S → ℝ` with `1 ≤ V x`) satisfies `IsSmallSetGeometricDrift κ C V lam b` (`0 ≤ lam < 1`,
   `0 ≤ b`) alongside small-set minorization `IsSmallSetDoeblinMinorized κ C δ ν` (`0 < δ ≤ 1`),
   concave power tilting of `V` yields a strict split-chain survival contraction, geometric tail
   bounds `exists_lt_one_markovChainLaw_lt_splitRegenTime_le`, almost-sure finiteness
   `splitRegenTime ω ≠ ⊤`, and `∃ r > 1` with finite exponential regeneration moments under both
   `nummelinLiftMeasure ξ` and `nummelinLiftMeasure ν`
   (`exists_gt_one_lintegral_pow_splitRegenTime_lt_top`,
   `exists_gt_one_lintegral_pow_splitRegenTime_lt_top_real`).
4. **`[Nontrivial]` two-state witnesses**: `integral_nummelinRegenTime_twoStateSplitWitness`
   (`E_ν[splitRegenTime] = 4`), `isSmallSetGeometricDrift_twoStateSplitWitness`, and
   `exists_gt_one_lintegral_pow_twoStateSplitWitness`.

## Main declarations

* `ProbabilityTheory.nummelinExcursionMeasure`,
  `ProbabilityTheory.invariant_nummelinExcursionMeasure`,
  `ProbabilityTheory.nummelinExcursionMeasure_eq_inv_smul_lift`,
  `ProbabilityTheory.lintegral_nummelinExcursion_eq_inv_mul`,
  `ProbabilityTheory.nummelinMeanRegenTime_eq_inv`,
  `ProbabilityTheory.integral_nummelinRegenTime_eq_inv`.
* `ProbabilityTheory.hasLaw_nummelinRegenBlock`, `ProbabilityTheory.iIndepFun_nummelinRegenBlock`,
  `ProbabilityTheory.iIndepFun_nummelinRegenTime`, `ProbabilityTheory.hasLaw_nummelinRegenTime`.
* `ProbabilityTheory.IsSmallSetGeometricDrift`,
  `ProbabilityTheory.exists_lt_one_markovChainLaw_lt_splitRegenTime_le`,
  `ProbabilityTheory.exists_gt_one_lintegral_pow_splitRegenTime_lt_top`,
  `ProbabilityTheory.exists_gt_one_lintegral_pow_splitRegenTime_lt_top_real`.
* `ProbabilityTheory.integral_nummelinRegenTime_twoStateSplitWitness`,
  `ProbabilityTheory.isSmallSetGeometricDrift_twoStateSplitWitness`,
  `ProbabilityTheory.exists_gt_one_lintegral_pow_twoStateSplitWitness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Excursion Measure and Kac's Regenerative Block Integration Formula -/

section SplitHitAux
variable {S : Type*}

private abbrev splitHit (S : Type*) : (ℕ → S × Bool) → WithTop ℕ :=
  fun w ↦ Function.hittingAfter (fun n ↦ (w n).2) {true} 0

private lemma setOf_zero_lt_splitRegenTime :
    {ω : ℕ → S × Bool | ((0 : ℕ) : WithTop ℕ) < splitRegenTime ω} = univ := by
  ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
  change ((0 : ℕ) : WithTop ℕ) < splitHit S ω + 1
  cases splitHit S ω with
  | top => simp
  | coe m => exact WithTop.coe_lt_coe.mpr (Nat.succ_pos m)

private lemma setOf_succ_lt_splitRegenTime_eq (n : ℕ) :
    {ω : ℕ → S × Bool | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} =
      {ω : ℕ → S × Bool | (n : WithTop ℕ) < splitHit S ω} := by
  ext ω; simp only [mem_ofPred_eq]
  change ((n + 1 : ℕ) : WithTop ℕ) < splitHit S ω + 1 ↔
    ((n : ℕ) : WithTop ℕ) < splitHit S ω
  cases splitHit S ω with
  | top => simp
  | coe m =>
    change ((n + 1 : ℕ) : WithTop ℕ) < ((m + 1 : ℕ) : WithTop ℕ) ↔
      ((n : ℕ) : WithTop ℕ) < ((m : ℕ) : WithTop ℕ)
    exact ⟨fun h ↦ WithTop.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (WithTop.coe_lt_coe.mp h)),
      fun h ↦ WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ (WithTop.coe_lt_coe.mp h))⟩

private lemma iUnion_splitHit_eq :
    (⋃ n : ℕ, {ω : ℕ → S × Bool | splitHit S ω = (n : WithTop ℕ)}) =
      {ω : ℕ → S × Bool | splitRegenTime ω ≠ ⊤} := by
  ext ω; simp only [mem_iUnion, mem_ofPred_eq]
  change (∃ n : ℕ, splitHit S ω = (n : WithTop ℕ)) ↔ splitHit S ω + 1 ≠ ⊤
  refine ⟨fun ⟨n, hn⟩ ↦ by rw [hn]; exact WithTop.coe_ne_top, fun hne ↦ ?_⟩
  have hH : splitHit S ω ≠ ⊤ := fun htop ↦ hne (by simp [htop])
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hH
  exact ⟨n, hn.symm⟩

private lemma pairwise_disjoint_splitHit_eq : Pairwise fun i j : ℕ ↦
    Disjoint {ω : ℕ → S × Bool | splitHit S ω = (i : WithTop ℕ)}
      {ω : ℕ → S × Bool | splitHit S ω = (j : WithTop ℕ)} :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (WithTop.coe_inj.mp (hi.symm.trans hj))

private lemma snd_eq_true_of_splitHit_eq {ω : ℕ → S × Bool} {n : ℕ}
    (h : splitHit S ω = (n : WithTop ℕ)) : (ω n).2 = true := by
  have hne : Function.hittingAfter (fun k ↦ (ω k).2) {true} 0 ≠ ⊤ := by
    rw [show Function.hittingAfter (fun k ↦ (ω k).2) {true} 0 = splitHit S ω from rfl, h]
    exact WithTop.coe_ne_top
  have hmem := Function.hittingAfter_mem_of_ne_top hne
  have hu : (splitHit S ω).untopA = n := by rw [h]; rfl
  exact mem_singleton_iff.mp (hu ▸ hmem)

private lemma snd_eq_false_of_lt_splitHit {ω : ℕ → S × Bool} {k : ℕ}
    (h : (k : WithTop ℕ) < splitHit S ω) : (ω k).2 = false := by
  by_contra hnf
  have ht : (ω k).2 = true := Bool.eq_true_of_not_eq_false hnf
  exact not_lt_of_ge (Function.hittingAfter_le_iff.mpr ⟨k, ⟨Nat.zero_le k, le_rfl⟩, ht⟩) h

end SplitHitAux

section KacAndIID
variable {S : Type*} [MeasurableSpace S]

private lemma isStoppingTime_splitHit :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × Bool)) (splitHit S) :=
  adapted_snd_piLE.isStoppingTime_hittingAfter (n := 0) (measurableSet_singleton true)

private lemma measurableSet_lt_splitRegenTime_piLE (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × Bool) n]
      {ω : ℕ → S × Bool | (n : WithTop ℕ) < splitRegenTime ω} := by
  cases n with
  | zero => rw [setOf_zero_lt_splitRegenTime]; exact MeasurableSet.univ
  | succ n =>
    rw [setOf_succ_lt_splitRegenTime_eq]
    exact Filtration.mono _ (Nat.le_succ n) _ (isStoppingTime_splitHit.measurableSet_gt n)

private lemma measurableSet_lt_splitRegenTime (n : ℕ) :
    MeasurableSet {ω : ℕ → S × Bool | (n : WithTop ℕ) < splitRegenTime ω} :=
  Filtration.le _ n _ (measurableSet_lt_splitRegenTime_piLE n)

private lemma measurableSet_splitHit_eq (n : ℕ) :
    MeasurableSet {ω : ℕ → S × Bool | splitHit S ω = (n : WithTop ℕ)} :=
  (measurableSet_singleton (n : WithTop ℕ)).preimage isStoppingTime_splitHit.measurable'

private lemma delta_le_one_of_accessible {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S}
    {δ : ℝ} {ν : Measure S} (hacc : IsAccessibleSmallSetMinorized κ 1 C δ ν)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hmin : IsSmallSetDoeblinMinorized κ C δ ν) : δ ≤ 1 :=
  hmin.eps_le_one <| by
    have hC_pos := hacc.measure_smallSet_pos hπ
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hC_pos
    exact lt_irrefl 0 hC_pos

section ExcursionMeasure
variable (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (ν : Measure S)
  (hmin : IsSmallSetDoeblinMinorized κ C δ ν) [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]

/-- **Split-chain regenerative excursion measure**: expected occupation measure on `S × Bool`
accumulated strictly before `splitRegenTime` starting from `nummelinLiftMeasure ν hC δ`. -/
def nummelinExcursionMeasure : Measure (S × Bool) := Measure.sum fun n : ℕ ↦
  ((markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)).restrict
    {ω | (n : WithTop ℕ) < splitRegenTime ω}).map (fun ω ↦ ω n)

/-- Definitional expansion of `ProbabilityTheory.nummelinExcursionMeasure`. -/
theorem nummelinExcursionMeasure_def : nummelinExcursionMeasure κ hC δ ν hmin =
    Measure.sum fun n : ℕ ↦ ((markovChainLaw (nummelinLiftMeasure ν hC δ)
      (nummelinSplitKernel κ hC δ ν hmin)).restrict
      {ω | (n : WithTop ℕ) < splitRegenTime ω}).map (fun ω ↦ ω n) := rfl

/-- Evaluation of `nummelinExcursionMeasure` on a measurable set `A`. -/
@[simp, grind =]
theorem nummelinExcursionMeasure_apply {A : Set (S × Bool)} (hA : MeasurableSet A) :
    nummelinExcursionMeasure κ hC δ ν hmin A =
      ∑' n : ℕ, markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)
        {ω | (n : WithTop ℕ) < splitRegenTime ω ∧ ω n ∈ A} := by
  rw [nummelinExcursionMeasure_def, Measure.sum_apply _ hA]; refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply n) hA,
    Measure.restrict_apply (hA.preimage (measurable_pi_apply n))]
  exact congrArg _ (Set.ext fun _ ↦ and_comm)

/-- Lebesgue integration against `nummelinExcursionMeasure` as an expected pre-regeneration sum. -/
theorem lintegral_nummelinExcursionMeasure {g : S × Bool → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂nummelinExcursionMeasure κ hC δ ν hmin =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < splitRegenTime ω}.indicator (fun ω ↦ g (ω n)) ω
        ∂markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin) := by
  have hm (n : ℕ) : Measurable fun ω : ℕ → S × Bool ↦
      {ω | (n : WithTop ℕ) < splitRegenTime ω}.indicator (fun ω ↦ g (ω n)) ω :=
    (hg.comp (measurable_pi_apply n)).indicator (measurableSet_lt_splitRegenTime n)
  rw [nummelinExcursionMeasure_def, lintegral_sum_measure,
    lintegral_tsum fun n ↦ (hm n).aemeasurable]
  exact tsum_congr fun n ↦ by
    rw [MeasureTheory.lintegral_map hg (measurable_pi_apply n),
      lintegral_indicator (measurableSet_lt_splitRegenTime n)]

/-- Total mass of `nummelinExcursionMeasure` equals `E_ν[splitRegenTime]`. -/
theorem nummelinExcursionMeasure_univ :
    nummelinExcursionMeasure κ hC δ ν hmin univ =
      ∫⁻ ω, ENat.toENNReal (splitRegenTime ω)
        ∂markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin) := by
  rw [nummelinExcursionMeasure_apply κ hC δ ν hmin MeasurableSet.univ]
  have henc (t : WithTop ℕ) :
      ENat.toENNReal t = ({n : ℕ | (n : WithTop ℕ) < t}.encard : ℝ≥0∞) := by
    induction t using WithTop.recTopCoe with
    | top =>
      rw [(Set.eq_univ_of_forall WithTop.coe_lt_top : {n : ℕ | (n : WithTop ℕ) < ⊤} = univ),
        Set.encard_univ, ENat.card_eq_top_of_infinite]; rfl
    | coe m =>
      have hcard : ({n : ℕ | (n : WithTop ℕ) < (m : WithTop ℕ)}.encard : ℝ≥0∞) = (m : ℝ≥0∞) := by
        rw [(Set.ext fun _ ↦ WithTop.coe_lt_coe : {n : ℕ | (n : WithTop ℕ) < m} = {n | n < m}),
          Set.Nat.encard_range]; exact ENat.toENNReal_coe m
      exact (ENat.toENNReal_coe m).trans hcard.symm
  simp_rw [henc, mem_univ, and_true]
  exact (lintegral_encard_setOf_eq_tsum _ measurableSet_lt_splitRegenTime).symm

/-- Atom mass of `nummelinExcursionMeasure` on `univ ×ˢ {true}` equals the regeneration
probability `P_ν(splitRegenTime ≠ ⊤)`. -/
theorem nummelinExcursionMeasure_atom :
    nummelinExcursionMeasure κ hC δ ν hmin (univ ×ˢ ({true} : Set Bool)) =
      markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)
        {ω | splitRegenTime ω ≠ ⊤} := by
  rw [nummelinExcursionMeasure_apply κ hC δ ν hmin
    (MeasurableSet.univ.prod (measurableSet_singleton true))]
  have hpiece (n : ℕ) :
      {ω : ℕ → S × Bool | (n : WithTop ℕ) < splitRegenTime ω ∧ ω n ∈ univ ×ˢ ({true} : Set Bool)} =
        {ω : ℕ → S × Bool | splitHit S ω = (n : WithTop ℕ)} := by
    ext ω; simp only [mem_ofPred_eq, mem_prod, mem_univ, mem_singleton_iff, true_and]
    change ((n : ℕ) : WithTop ℕ) < splitHit S ω + 1 ∧ (ω n).2 = true ↔
      splitHit S ω = (n : WithTop ℕ)
    refine ⟨fun ⟨hlt, htrue⟩ ↦ le_antisymm
      (Function.hittingAfter_le_iff.mpr ⟨n, ⟨Nat.zero_le n, le_rfl⟩, htrue⟩) ?_,
      fun heq ↦ ⟨by rw [heq]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n),
        snd_eq_true_of_splitHit_eq heq⟩⟩
    cases hH : splitHit S ω with
    | top => exact le_top
    | coe m =>
      rw [hH] at hlt
      exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt))
  simp_rw [hpiece]
  rw [← measure_iUnion pairwise_disjoint_splitHit_eq measurableSet_splitHit_eq, iUnion_splitHit_eq]

/-- **Cycle stationarity of `nummelinExcursionMeasure`**. -/
theorem invariant_nummelinExcursionMeasure (hδ1 : δ ≤ 1)
    (hrec : markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)
      {ω | splitRegenTime ω ≠ ⊤} = 1) :
    (nummelinSplitKernel κ hC δ ν hmin).Invariant (nummelinExcursionMeasure κ hC δ ν hmin) := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_nummelinLiftMeasure ν hC hmin.eps_nonneg hδ1
  set K := nummelinSplitKernel κ hC δ ν hmin; set P := markovChainLaw (nummelinLiftMeasure ν hC δ) K
  rw [Kernel.Invariant]; refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA K.aemeasurable,
    lintegral_nummelinExcursionMeasure κ hC δ ν hmin (K.measurable_coe hA),
    nummelinExcursionMeasure_apply κ hC δ ν hmin hA]
  have hm_ind (n : ℕ) : Measurable fun ω : ℕ → S × Bool ↦
      {ω | (n : WithTop ℕ) < splitRegenTime ω}.indicator (fun ω ↦ K (ω n) A) ω :=
    ((K.measurable_coe hA).comp (measurable_pi_apply n)).indicator
      (measurableSet_lt_splitRegenTime n)
  have hstep : ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < splitRegenTime ω}.indicator
        (fun ω ↦ K (ω n) A) ω ∂P =
      ∑' n : ℕ, P ({ω | (n : WithTop ℕ) < splitRegenTime ω} ∩ (fun ω ↦ ω (n + 1)) ⁻¹' A) := by
    rw [lintegral_tsum fun n ↦ (hm_ind n).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_indicator (measurableSet_lt_splitRegenTime n)]
    simpa only [pow_one] using
      (Measure.markovChainLaw_inter_preimage_eval_add (nummelinLiftMeasure ν hC δ) K n 1
        (measurableSet_lt_splitRegenTime_piLE n) hA).symm
  have hterm : ∑' n : ℕ, P ({ω | splitHit S ω = (n : WithTop ℕ)} ∩ (fun ω ↦ ω (n + 1)) ⁻¹' A) =
      nummelinLiftMeasure ν hC δ A := by
    have heach (n : ℕ) : P ({ω | splitHit S ω = (n : WithTop ℕ)} ∩ (fun ω ↦ ω (n + 1)) ⁻¹' A) =
        P {ω | splitHit S ω = (n : WithTop ℕ)} * nummelinLiftMeasure ν hC δ A := by
      have hHn := isStoppingTime_splitHit (S := S).measurableSet_eq_of_countable n
      rw [show P ({ω | splitHit S ω = (n : WithTop ℕ)} ∩ (fun ω ↦ ω (n + 1)) ⁻¹' A) = _ from
          Measure.markovChainLaw_inter_preimage_eval_add (nummelinLiftMeasure ν hC δ) K n 1 hHn hA,
        pow_one, setLIntegral_congr_fun (Filtration.le _ n _ hHn) (fun ω hω ↦ by
          rw [show ω n = ((ω n).1, true) from Prod.ext rfl (snd_eq_true_of_splitHit_eq hω),
            nummelinSplitKernel_apply_true]),
        setLIntegral_const, mul_comm]; rfl
    simp_rw [heach, ENNReal.tsum_mul_right]
    rw [← measure_iUnion pairwise_disjoint_splitHit_eq measurableSet_splitHit_eq,
      iUnion_splitHit_eq, hrec, one_mul]
  have hrhs : (∑' n : ℕ, P {ω | (n : WithTop ℕ) < splitRegenTime ω ∧ ω n ∈ A}) =
      nummelinLiftMeasure ν hC δ A +
        ∑' n : ℕ, P ({ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} ∩
          (fun ω ↦ ω (n + 1)) ⁻¹' A) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    congr 1
    have h0_pos (ω : ℕ → S × Bool) : ((0 : ℕ) : WithTop ℕ) < splitRegenTime ω := by
      have : ω ∈ ({ω | ((0 : ℕ) : WithTop ℕ) < splitRegenTime ω} : Set _) := by
        rw [setOf_zero_lt_splitRegenTime]; trivial
      exact this
    have hset0 : {ω : ℕ → S × Bool | ((0 : ℕ) : WithTop ℕ) < splitRegenTime ω ∧ ω 0 ∈ A} =
        (fun ω ↦ ω 0) ⁻¹' A :=
      Set.ext fun ω ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h0_pos ω, h⟩⟩
    rw [hset0, ← Measure.map_apply (measurable_pi_apply 0) hA, markovChainLaw_map_eval_zero]
  rw [hstep, hrhs, ← hterm, add_comm, ← tsum_add]
  refine tsum_congr fun n ↦ ?_
  have hdisj : Disjoint {ω : ℕ → S × Bool | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}
      {ω : ℕ → S × Bool | splitHit S ω = (n : WithTop ℕ)} := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    change ((n + 1 : ℕ) : WithTop ℕ) < splitHit S ω + 1 at h1; rw [h2] at h1; exact lt_irrefl _ h1
  have hunion : {ω : ℕ → S × Bool | (n : WithTop ℕ) < splitRegenTime ω} =
      {ω : ℕ → S × Bool | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} ∪
        {ω : ℕ → S × Bool | splitHit S ω = (n : WithTop ℕ)} := by
    ext ω; simp only [mem_ofPred_eq, mem_union]
    change ((n : ℕ) : WithTop ℕ) < splitHit S ω + 1 ↔
      ((n + 1 : ℕ) : WithTop ℕ) < splitHit S ω + 1 ∨ splitHit S ω = (n : WithTop ℕ)
    cases splitHit S ω with
    | top => simp
    | coe m =>
      change ((n : ℕ) : WithTop ℕ) < ((m + 1 : ℕ) : WithTop ℕ) ↔
        ((n + 1 : ℕ) : WithTop ℕ) < ((m + 1 : ℕ) : WithTop ℕ) ∨
          ((m : ℕ) : WithTop ℕ) = ((n : ℕ) : WithTop ℕ)
      exact ⟨fun h ↦ by
        have hm : n ≤ m := Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp h)
        by_cases he : m = n
        · exact Or.inr (WithTop.coe_eq_coe.mpr he)
        · exact Or.inl (WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ (lt_of_le_of_ne hm (Ne.symm he)))),
        fun h ↦ h.elim (fun h1 ↦ lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h1)
          fun h2 ↦ WithTop.coe_lt_coe.mpr (WithTop.coe_inj.mp h2 ▸ Nat.lt_succ_self m)⟩
  rw [hunion, Set.union_inter_distrib_right,
    measure_union (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
      ((measurableSet_splitHit_eq n).inter (hA.preimage (measurable_pi_apply (n + 1))))]

end ExcursionMeasure

section KacIdentities
variable (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S} {δ : ℝ} {ν : Measure S}
  (hacc : IsAccessibleSmallSetMinorized κ 1 C δ ν) {π : Measure S} [IsProbabilityMeasure π]
  (hπ : κ.Invariant π) (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
  [IsMarkovKernel (nummelinSplitKernel κ hacc.measurableSet δ ν hmin)]
  (hmean_lt : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω)
    ∂markovChainLaw (nummelinLiftMeasure ν hacc.measurableSet δ)
      (nummelinSplitKernel κ hacc.measurableSet δ ν hmin) < ∞)

include hπ hmean_lt

/-- **Excursion-measure identification**:
`nummelinExcursionMeasure = (ENNReal.ofReal δ * π C)⁻¹ • nummelinLiftMeasure π`. -/
theorem nummelinExcursionMeasure_eq_inv_smul_lift :
    nummelinExcursionMeasure κ hacc.measurableSet δ ν hmin =
      (ENNReal.ofReal δ * π C)⁻¹ • nummelinLiftMeasure π hacc.measurableSet δ := by
  have := hmin.isProbabilityMeasure; have hδ1 := delta_le_one_of_accessible hacc hπ hmin
  have := isProbabilityMeasure_nummelinLiftMeasure ν hacc.measurableSet hmin.eps_nonneg hδ1
  set K := nummelinSplitKernel κ hacc.measurableSet δ ν hmin
  set P := markovChainLaw (nummelinLiftMeasure ν hacc.measurableSet δ) K
  set γ := nummelinExcursionMeasure κ hacc.measurableSet δ ν hmin
  have hm_regen : Measurable fun ω : ℕ → S × Bool ↦ ENat.toENNReal (splitRegenTime ω) :=
    (measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      measurable_splitRegenTime
  have hrec : P {ω | splitRegenTime ω ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff ((measurableSet_singleton ⊤).compl.preimage
      measurable_splitRegenTime)).mp (ae_iff.mp <| (ae_lt_top hm_regen hmean_lt.ne).mono
        fun ω (hω : ENat.toENNReal (splitRegenTime ω) < ∞) htop ↦
          hω.ne (by rw [mem_singleton_iff.mp htop]; rfl))
  have hγ_inv := invariant_nummelinExcursionMeasure κ hacc.measurableSet δ ν hmin hδ1 hrec
  have hγ_univ := nummelinExcursionMeasure_univ κ hacc.measurableSet δ ν hmin
  have hγ_pos : 0 < γ univ := by
    rw [hγ_univ]
    have hge1 (ω : ℕ → S × Bool) : (1 : ℝ≥0∞) ≤ ENat.toENNReal (splitRegenTime ω) := by
      have h1 : (1 : ℕ) ≤ splitRegenTime ω := by
        change ((1 : ℕ) : WithTop ℕ) ≤ splitHit S ω + 1
        cases splitHit S ω with
        | top => exact le_top
        | coe m => exact WithTop.coe_le_coe.mpr (Nat.succ_pos m)
      exact_mod_cast ENat.natCast_le_toENNReal.mpr h1
    exact lt_of_lt_of_le zero_lt_one (by simpa using lintegral_mono (μ := P) hge1)
  have hγ_ne_top : γ univ ≠ ∞ := by rw [hγ_univ]; exact hmean_lt.ne
  set μ : Measure (S × Bool) := (γ univ)⁻¹ • γ
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_mul_cancel hγ_pos.ne' hγ_ne_top]⟩
  have hμ_inv : K.Invariant μ := by rw [Kernel.Invariant, Measure.comp_smul, hγ_inv.def]
  set π' : Measure S := nummelinStepKernel κ hacc.measurableSet δ ν hmin ∘ₘ μ
  have hμ_lift : μ = nummelinLiftMeasure π' hacc.measurableSet δ := by
    calc μ = K ∘ₘ μ := hμ_inv.def.symm
      _ = nummelinCoinKernel hacc.measurableSet δ ∘ₘ π' := (Measure.comp_assoc).symm
      _ = nummelinLiftMeasure π' hacc.measurableSet δ := rfl
  have := isMarkovKernel_nummelinStepKernel κ hacc.measurableSet hmin
  have hπ'_inv : κ.Invariant π' := by
    rw [Kernel.Invariant, ← nummelinStepKernel_comp_coinKernel κ hacc.measurableSet hmin,
      ← Measure.comp_assoc, ← nummelinLiftMeasure_def, ← hμ_lift]
  have hμ_eq : μ = nummelinLiftMeasure π hacc.measurableSet δ :=
    (hacc.eq_of_invariant hπ'_inv hπ) ▸ hμ_lift
  have hatom := congrArg (fun m : Measure (S × Bool) ↦ m (univ ×ˢ ({true} : Set Bool))) hμ_eq
  have hγ_atom : γ (univ ×ˢ ({true} : Set Bool)) = 1 :=
    (nummelinExcursionMeasure_atom κ hacc.measurableSet δ ν hmin).trans hrec
  rw [nummelinLiftMeasure_atom] at hatom
  simp only [μ, _root_.smul_apply, smul_eq_mul, hγ_atom, mul_one] at hatom
  calc γ = γ univ • μ := by simp [μ, smul_smul, ENNReal.mul_inv_cancel hγ_pos.ne' hγ_ne_top]
    _ = (ENNReal.ofReal δ * π C)⁻¹ • nummelinLiftMeasure π hacc.measurableSet δ := by
        rw [← hatom, inv_inv, hμ_eq]

/-- **Kac's regenerative block integration formula**. -/
theorem lintegral_nummelinExcursion_eq_inv_mul {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < splitRegenTime ω}.indicator (fun ω ↦ g (ω n).1) ω
        ∂markovChainLaw (nummelinLiftMeasure ν hacc.measurableSet δ)
          (nummelinSplitKernel κ hacc.measurableSet δ ν hmin) =
      (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, g x ∂π := by
  have hδ1 := delta_le_one_of_accessible hacc hπ hmin
  rw [← lintegral_nummelinExcursionMeasure κ hacc.measurableSet δ ν hmin
        (g := fun p : S × Bool ↦ g p.1) (hg.comp measurable_fst),
    nummelinExcursionMeasure_eq_inv_smul_lift κ hacc hπ hmin hmean_lt,
    lintegral_smul_measure, smul_eq_mul, ← MeasureTheory.lintegral_map hg measurable_fst,
    nummelinLiftMeasure_map_fst π hacc.measurableSet hmin.eps_nonneg hδ1]

/-- **Mean regeneration-time identity (`ℝ≥0∞`)**:
`E_ν[splitRegenTime] = (ENNReal.ofReal δ * π C)⁻¹`. -/
theorem nummelinMeanRegenTime_eq_inv :
    ∫⁻ ω, ENat.toENNReal (splitRegenTime ω)
        ∂markovChainLaw (nummelinLiftMeasure ν hacc.measurableSet δ)
          (nummelinSplitKernel κ hacc.measurableSet δ ν hmin) = (ENNReal.ofReal δ * π C)⁻¹ := by
  have := isProbabilityMeasure_nummelinLiftMeasure π hacc.measurableSet hmin.eps_nonneg
    (delta_le_one_of_accessible hacc hπ hmin)
  rw [← nummelinExcursionMeasure_univ κ hacc.measurableSet δ ν hmin,
    nummelinExcursionMeasure_eq_inv_smul_lift κ hacc hπ hmin hmean_lt,
    _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- **Mean regeneration-time identity (`ℝ`)**:
`E_ν[(splitRegenTime).toReal] = (δ * π.real C)⁻¹`. -/
theorem integral_nummelinRegenTime_eq_inv :
    ∫ ω, (ENat.toENNReal (splitRegenTime ω)).toReal
        ∂markovChainLaw (nummelinLiftMeasure ν hacc.measurableSet δ)
          (nummelinSplitKernel κ hacc.measurableSet δ ν hmin) = (δ * π.real C)⁻¹ := by
  have hm : Measurable fun ω : ℕ → S × Bool ↦ ENat.toENNReal (splitRegenTime ω) :=
    (measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      measurable_splitRegenTime
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hmean_lt.ne),
    nummelinMeanRegenTime_eq_inv κ hacc hπ hmin hmean_lt, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hmin.eps_nonneg, Measure.real]

end KacIdentities

/-! ### 2. Mutual Independence and Common Law of Post-Initial Blocks -/

private lemma measurableSet_preimage_postRegen_splitVisit_succ {k : ℕ} {E : Set (ℕ → S × Bool)}
    (hE : MeasurableSet[(isStoppingTime_splitHit (S := S)).measurableSpace] E) :
    MeasurableSet[(isStoppingTime_splitVisit (S := S) (k + 1)).measurableSpace]
      (nummelinPostRegen k ⁻¹' E) := by
  have hH := isStoppingTime_splitHit (S := S); have hτk := isStoppingTime_splitVisit (S := S) k
  have hiSup_eq : (⨆ t, Filtration.piLE (X := fun _ : ℕ ↦ S × Bool) t) = MeasurableSpace.pi :=
    le_antisymm (iSup_le (Filtration.le _)) (iSup_le fun n ↦
      MeasurableSpace.comap_le_iff_le_map.mpr fun _ hs ↦ le_iSup
        (Filtration.piLE (X := fun _ : ℕ ↦ S × Bool)) n _
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S × Bool) n hs))
  rw [IsStoppingTime.measurableSet, hiSup_eq]
  refine ⟨(hH.measurableSpace_le _ hE).preimage (measurable_nummelinPostRegen k), fun n ↦ ?_⟩
  have hdecomp : nummelinPostRegen k ⁻¹' E ∩ {ω | splitVisit (k + 1) ω ≤ (n : WithTop ℕ)} =
      ⋃ j ∈ Finset.range n, ({ω | splitVisit k ω = (j : WithTop ℕ)} ∩
        ((shift (S × Bool))^[j + 1] ⁻¹'
          (E ∩ {w | splitHit S w ≤ ((n - (j + 1) : ℕ) : WithTop ℕ)}))) := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hωE, hle⟩
      have hfin0 : splitVisit k ω ≠ ⊤ :=
        ne_top_of_le_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
          (successiveVisit_monotone _ true ω (Nat.le_succ k))
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hfin0
      have hjn : j < n :=
        WithTop.coe_lt_coe.mp (lt_of_lt_of_le (hj ▸ successiveVisit_lt_succ hfin0) hle)
      refine ⟨j, hjn, hj.symm, (nummelinPostRegen_eq_shift_of_eq hj.symm) ▸ hωE, ?_⟩
      rw [splitVisit_def, successiveVisit_succ_eq_hittingAfter hj.symm] at hle
      obtain ⟨r, ⟨hjr, hrn⟩, hr⟩ := Function.hittingAfter_le_iff.mp hle
      exact Function.hittingAfter_le_iff.mpr
        ⟨r - (j + 1), ⟨Nat.zero_le _, Nat.sub_le_sub_right hrn (j + 1)⟩, by
          simpa only [shift_iterate_apply, Nat.sub_add_cancel hjr] using hr⟩
    · rintro ⟨j, hjn, hj, hωE, hHle⟩
      refine ⟨(nummelinPostRegen_eq_shift_of_eq hj).symm ▸ hωE, ?_⟩
      rw [splitVisit_def, successiveVisit_succ_eq_hittingAfter hj]
      obtain ⟨r, ⟨_, hrle⟩, hr⟩ := Function.hittingAfter_le_iff.mp hHle
      exact Function.hittingAfter_le_iff.mpr
        ⟨r + (j + 1), ⟨Nat.le_add_left _ _, (Nat.add_le_add_right hrle (j + 1)).trans
          (Nat.sub_add_cancel hjn).le⟩, by simpa [shift_iterate_apply] using hr⟩
  have hmeas_rhs : MeasurableSet[Filtration.piLE n]
      (⋃ j ∈ Finset.range n, ({ω | splitVisit k ω = (j : WithTop ℕ)} ∩
        ((shift (S × Bool))^[j + 1] ⁻¹'
          (E ∩ {w | splitHit S w ≤ ((n - (j + 1) : ℕ) : WithTop ℕ)})))) := by
    refine Finset.measurableSet_biUnion _ fun j hj ↦ MeasurableSet.inter
      (Filtration.mono _ (Finset.mem_range.mp hj).le _ (hτk.measurableSet_eq_of_countable j)) ?_
    have hjn := Finset.mem_range.mp hj
    have hEm := ((hH.measurableSet E).mp hE).2 (n - (j + 1))
    rw [Filtration.piLE_eq_comap_prefix] at hEm ⊢
    obtain ⟨B, hB, hBeq⟩ := hEm
    let proj : (Fin (n + 1) → S × Bool) → (Fin (n - (j + 1) + 1) → S × Bool) :=
      fun w i ↦ w ⟨i.val + (j + 1), by omega⟩
    refine ⟨proj ⁻¹' B, hB.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), ?_⟩
    have hpre_eq : (fun x (i : Fin (n + 1)) ↦ x i.val) ⁻¹' (proj ⁻¹' B) =
        (shift (S × Bool))^[j + 1] ⁻¹'
          ((fun x (i : Fin (n - (j + 1) + 1)) ↦ x i.val) ⁻¹' B) := by
      ext ω; simp only [mem_preimage, proj, shift_iterate_apply]
    exact hpre_eq.trans (congrArg _ hBeq)
  exact hdecomp.symm ▸ hmeas_rhs

section StrongMarkovIID
variable (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} {ν : Measure S}
  (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
  [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] (μ₀ : Measure (S × Bool))

/-- **Common law of post-initial regeneration blocks**. -/
theorem hasLaw_nummelinRegenBlock {α : Type*} [MeasurableSpace α] [IsProbabilityMeasure μ₀]
    {F : (ℕ → S × Bool) → α} (hF : Measurable F) {k : ℕ}
    (hfin : ∀ᵐ ω ∂markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin), splitVisit k ω ≠ ⊤) :
    HasLaw (nummelinRegenBlock F k)
      ((markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)).map F)
      (markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin)) := by
  set K := nummelinSplitKernel κ hC δ ν hmin; set P := markovChainLaw μ₀ K
  have hlaw_post : P.map (nummelinPostRegen k) = markovChainLaw (nummelinLiftMeasure ν hC δ) K := by
    have h := markovChainLaw_nummelinSplitKernel_restrict_map_postRegen κ hC hmin μ₀ k
      (A := univ) MeasurableSet.univ
    have hP1 : P {ω | splitVisit k ω ≠ ⊤} = 1 :=
      (prob_compl_eq_zero_iff
        ((measurableSet_singleton ⊤).compl.preimage (measurable_splitVisit k))).mp (ae_iff.mp hfin)
    rwa [univ_inter, Measure.restrict_eq_self_of_ae_mem hfin, hP1, one_smul] at h
  refine ⟨(hF.comp (measurable_nummelinPostRegen k)).aemeasurable, ?_⟩
  change P.map (F ∘ nummelinPostRegen k) = _
  rw [← Measure.map_map hF (measurable_nummelinPostRegen k), hlaw_post]

/-- **Mutual independence of post-initial regeneration blocks**. -/
theorem iIndepFun_nummelinRegenBlock {α : Type*} [MeasurableSpace α] [IsProbabilityMeasure μ₀]
    {F : (ℕ → S × Bool) → α} (hF : Measurable F)
    (hF_stop : ∀ {s : Set α}, MeasurableSet s →
      MeasurableSet[(adapted_snd_piLE (S := S).isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton true)).measurableSpace] (F ⁻¹' s))
    (hfin : ∀ k, ∀ᵐ ω ∂markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin),
      splitVisit k ω ≠ ⊤) :
    iIndepFun (nummelinRegenBlock F) (markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin)) := by
  set K := nummelinSplitKernel κ hC δ ν hmin; set P := markovChainLaw μ₀ K
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro t₀ f hf₀
  suffices hrec : ∀ N : ℕ, ∀ t : Finset ℕ, (∀ i ∈ t, i < N) → (∀ i ∈ t, MeasurableSet (f i)) →
      P (⋂ i ∈ t, nummelinRegenBlock F i ⁻¹' f i) = ∏ i ∈ t, P (nummelinRegenBlock F i ⁻¹' f i) from
    hrec (t₀.sup id + 1) t₀ (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hf₀
  intro N; induction N with
  | zero =>
    intro t ht _; simp [Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero i (ht i hi)]
  | succ N ih =>
    intro t ht hf
    by_cases hmem : N ∈ t
    · set t' := t.erase N
      have ht' : ∀ i ∈ t', i < N := fun i hi ↦ by
        have := ht i (Finset.mem_of_mem_erase hi); have := Finset.ne_of_mem_erase hi; omega
      have hft' : ∀ i ∈ t', MeasurableSet (f i) := fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
      rw [← Finset.insert_erase hmem, Finset.prod_insert (Finset.notMem_erase N t)]
      set A := ⋂ i ∈ t', nummelinRegenBlock F i ⁻¹' f i
      have hA_stop : MeasurableSet[(isStoppingTime_splitVisit (S := S) N).measurableSpace] A :=
        Finset.measurableSet_biInter t' fun i hi ↦
          ((isStoppingTime_splitVisit (S := S) (i + 1)).measurableSpace_mono
            (isStoppingTime_splitVisit (S := S) N)
            (fun ω ↦ successiveVisit_monotone _ true ω (ht' i hi))) _
            (measurableSet_preimage_postRegen_splitVisit_succ (hF_stop (hft' i hi)))
      rw [show (⋂ i ∈ insert N t', nummelinRegenBlock F i ⁻¹' f i) =
          (nummelinPostRegen N ⁻¹' (F ⁻¹' f N)) ∩ A by ext ω; simp [A]]
      have hdrop : P ((nummelinPostRegen N ⁻¹' (F ⁻¹' f N)) ∩ A) =
          P ((nummelinPostRegen N ⁻¹' (F ⁻¹' f N)) ∩ (A ∩ {ω | splitVisit N ω ≠ ⊤})) :=
        measure_congr ((hfin N).mono fun _ hω ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hω⟩,
          fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩)
      have hdropA : P (A ∩ {ω | splitVisit N ω ≠ ⊤}) = P A :=
        measure_congr ((hfin N).mono fun _ hω ↦ ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hω⟩⟩)
      have hsm := congrArg (fun m : Measure (ℕ → S × Bool) ↦ m (F ⁻¹' f N))
        (markovChainLaw_nummelinSplitKernel_restrict_map_postRegen κ hC hmin μ₀ N hA_stop)
      rw [Measure.map_apply (measurable_nummelinPostRegen N) (hF (hf N hmem)),
        Measure.restrict_apply ((hF (hf N hmem)).preimage (measurable_nummelinPostRegen N)),
        _root_.smul_apply, smul_eq_mul, hdropA] at hsm
      have hPN : P (nummelinRegenBlock F N ⁻¹' f N) =
          markovChainLaw (nummelinLiftMeasure ν hC δ) K (F ⁻¹' f N) := by
        have hmap := congrArg (fun m : Measure α ↦ m (f N))
          (hasLaw_nummelinRegenBlock κ hC hmin μ₀ hF (hfin N)).map_eq
        have hmN : Measurable (nummelinRegenBlock F N) := hF.comp (measurable_nummelinPostRegen N)
        rwa [Measure.map_apply hmN (hf N hmem), Measure.map_apply hF (hf N hmem)] at hmap
      rw [hdrop, hsm, mul_comm, ← hPN, ih t' ht' hft']
    · exact ih t (fun i hi ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp (ht i hi)) fun e ↦ hmem (e ▸ hi)) hf

/-- **Mutual independence of post-initial inter-regeneration times**. -/
theorem iIndepFun_nummelinRegenTime [IsProbabilityMeasure μ₀]
    (hfin : ∀ k, ∀ᵐ ω ∂markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin),
      splitVisit k ω ≠ ⊤) :
    iIndepFun (nummelinRegenBlock (splitRegenTime (S := S)))
      (markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin)) :=
  iIndepFun_nummelinRegenBlock κ hC hmin μ₀ measurable_splitRegenTime
    (fun hs ↦ (Measurable.add isStoppingTime_splitHit.measurable measurable_const) hs) hfin

/-- **Identical distribution of post-initial inter-regeneration times**. -/
theorem hasLaw_nummelinRegenTime [IsProbabilityMeasure μ₀] {k : ℕ}
    (hfin : ∀ᵐ ω ∂markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin), splitVisit k ω ≠ ⊤) :
    HasLaw (nummelinRegenBlock (splitRegenTime (S := S)) k)
      ((markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin)).map
        splitRegenTime) (markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin)) :=
  hasLaw_nummelinRegenBlock κ hC hmin μ₀ measurable_splitRegenTime hfin

end StrongMarkovIID

end KacAndIID

/-! ### 3. Foster–Lyapunov Geometric Drift to Exponential Regeneration Moments -/

section GeometricDrift
variable {S : Type*} [MeasurableSpace S]

/-- **Foster–Lyapunov small-set geometric drift condition** (`m = 1`): `V : S → ℝ≥0∞` is measurable
with `1 ≤ V x` everywhere, `(κV)(x) ≤ ENNReal.ofReal lam * V x` outside `C` (`0 ≤ lam < 1`), and
`(κV)(x) ≤ ENNReal.ofReal b` on `C` (`0 ≤ b`). -/
def IsSmallSetGeometricDrift (κ : Kernel S S) (C : Set S) (V : S → ℝ≥0∞) (lam b : ℝ) : Prop :=
  Measurable V ∧ (∀ x, 1 ≤ V x) ∧ 0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b ∧
    (∀ x, x ∉ C → ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal lam * V x) ∧
    (∀ x, x ∈ C → ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal b)

/-- Definitional expansion of `ProbabilityTheory.IsSmallSetGeometricDrift`. -/
theorem isSmallSetGeometricDrift_def (κ : Kernel S S) (C : Set S) (V : S → ℝ≥0∞) (lam b : ℝ) :
    IsSmallSetGeometricDrift κ C V lam b = (Measurable V ∧ (∀ x, 1 ≤ V x) ∧ 0 ≤ lam ∧ lam < 1 ∧
      0 ≤ b ∧ (∀ x, x ∉ C → ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal lam * V x) ∧
      (∀ x, x ∈ C → ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal b)) := rfl

/-- Logical characterization of `ProbabilityTheory.IsSmallSetGeometricDrift`. -/
@[simp, grind =] theorem isSmallSetGeometricDrift_iff {κ : Kernel S S} {C : Set S} {V : S → ℝ≥0∞}
    {lam b : ℝ} : IsSmallSetGeometricDrift κ C V lam b ↔ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
      0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b ∧
      (∀ x, x ∉ C → ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal lam * V x) ∧
      (∀ x, x ∈ C → ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal b) := Iff.rfl

private lemma lintegral_rpow_le_rpow_lintegral {μ : Measure S} [IsProbabilityMeasure μ]
    {f : S → ℝ≥0∞} (hf : Measurable f) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫⁻ y, f y ^ s ∂μ ≤ (∫⁻ y, f y ∂μ) ^ s := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hf.aemeasurable measurable_one.aemeasurable
    hs0 (sub_nonneg.mpr hs1) (add_sub_cancel s 1)
  simpa using h

private lemma lintegral_coin_false_indicator {C : Set S} (hC : MeasurableSet C) (δ : ℝ)
    {U : S → ℝ≥0∞} (hU : Measurable U) (x : S) [Decidable (x ∈ C)] :
    ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
        ∂nummelinCoinKernel hC δ x =
      if x ∈ C then ENNReal.ofReal (1 - δ) * U x else U x := by
  have hF : MeasurableSet {q : S × Bool | q.2 = false} :=
    (measurableSet_singleton false).preimage measurable_snd
  have hgm : Measurable fun z : S × Bool ↦
      {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z :=
    (hU.comp measurable_fst).indicator hF
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx, nummelinCoinKernel_apply_of_mem hC δ hx, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hgm,
      lintegral_dirac' _ hgm]
    simp
  · rw [ite_eq_right hx, nummelinCoinKernel_apply_of_notMem hC δ hx, lintegral_dirac' _ hgm]
    simp

private theorem exists_split_survival_contraction {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C δ ν) {V : S → ℝ≥0∞} {lam b : ℝ}
    (hdr : IsSmallSetGeometricDrift κ C V lam b) :
    ∃ (U : S → ℝ≥0∞) (M ρ : ℝ), Measurable U ∧ 0 ≤ M ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ x, 1 ≤ U x) ∧ (∀ x, U x ≤ ENNReal.ofReal M * V x) ∧
      (∀ x, ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
        ∂nummelinCoinKernel hC δ x ≤ U x) ∧
      ∀ x : S, x ∉ C ∨ δ < 1 →
        ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
          ∂nummelinSplitKernel κ hC δ ν hmin (x, false) ≤ ENNReal.ofReal ρ * U x := by
  classical
  rcases hdr with ⟨hVm, hV1, hlam0, hlam1, _, hout, hin⟩
  set B : ℝ := if δ < 1 then max b 1 / (1 - δ) else max b 1
  have hB_one : 1 ≤ B := by
    dsimp only [B]; split_ifs with hlt
    · exact (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [le_max_right b 1])
    · exact le_max_right b 1
  have hlog_pos : 0 < Real.log (2 * B) := Real.log_pos (by linarith)
  set s : ℝ := min (1 / 2) (δ / (2 * Real.log (2 * B)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hδ0 (mul_pos (by norm_num) hlog_pos))
  have hs_le_one : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set A : ℝ := B ^ s
  have hA_one : 1 ≤ A := Real.one_le_rpow hB_one hs_pos.le
  have hA_contract : (1 - δ) * A ≤ 1 - δ / 2 := by
    by_cases hδ_eq : δ = 1
    · rw [hδ_eq]; norm_num
    · have hlt : δ < 1 := lt_of_le_of_ne hδ1 hδ_eq
      have hs_log : s * Real.log B ≤ δ / 2 := by
        calc s * Real.log B ≤ s * Real.log (2 * B) :=
              mul_le_mul_of_nonneg_left
                (Real.log_le_log (by linarith) (by linarith)) hs_pos.le
          _ ≤ (δ / (2 * Real.log (2 * B))) * Real.log (2 * B) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hlog_pos.le
          _ = δ / 2 := by field_simp [hlog_pos.ne']
      have hsub_pos : 0 < 1 - δ / 2 := by linarith
      have h1d_pos : 0 < 1 - δ := sub_pos.mpr hlt
      have hlog_ratio : Real.log ((1 - δ) / (1 - δ / 2)) ≤ -(δ / 2) := by
        refine (Real.log_le_sub_one_of_pos (div_pos h1d_pos hsub_pos)).trans ?_
        have hle : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
        have hdiv : (1 - δ) / (1 - δ / 2) ≤ 1 - δ / 2 := (div_le_iff₀ hsub_pos).mpr hle
        linarith
      have hsum_neg : Real.log ((1 - δ) / (1 - δ / 2)) + s * Real.log B ≤ 0 := by linarith
      have hexp := Real.exp_le_one_iff.mpr hsum_neg
      rw [Real.exp_add, Real.exp_log (div_pos h1d_pos hsub_pos), mul_comm s,
        ← Real.rpow_def_of_pos (by linarith : 0 < B)] at hexp
      have hexp' : (1 - δ) * A / (1 - δ / 2) ≤ 1 := by
        rwa [← div_mul_eq_mul_div]
      exact (div_le_one hsub_pos).mp hexp'
  have hd4_pos : 0 < 1 - δ / 4 := by linarith
  set cC : ℝ := A / (1 - δ / 4)
  have hcC_one : 1 ≤ cC := (le_div_iff₀ hd4_pos).mpr (by linarith)
  set ρ : ℝ := max (lam ^ s) (1 - δ / 4)
  have hlam_s_lt : lam ^ s < 1 := by
    rcases eq_or_lt_of_le hlam0 with rfl | _
    · rw [Real.zero_rpow hs_pos.ne']; exact zero_lt_one
    · exact Real.rpow_lt_one hlam0 hlam1 hs_pos
  have hρ0 : 0 ≤ ρ := le_trans hd4_pos.le (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt hlam_s_lt (by linarith)
  let U : S → ℝ≥0∞ := fun x ↦ if x ∈ C then ENNReal.ofReal cC else V x ^ s
  have hUm : Measurable U := Measurable.ite hC measurable_const (hVm.pow_const s)
  refine ⟨U, cC, ρ, hUm, zero_le_one.trans hcC_one, hρ0, hρ1, fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_, fun x hx_cond ↦ ?_⟩
  · dsimp only [U]; split_ifs
    · exact ENNReal.one_le_ofReal.mpr hcC_one
    · exact ENNReal.one_le_rpow (hV1 x) hs_pos
  · dsimp only [U]; split_ifs
    · calc ENNReal.ofReal cC = ENNReal.ofReal cC * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal cC * V x := mul_le_mul_right (hV1 x) _
    · calc V x ^ s ≤ V x ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (hV1 x) hs_le_one
        _ = 1 * V x := by rw [ENNReal.rpow_one, one_mul]
        _ ≤ ENNReal.ofReal cC * V x := mul_le_mul_left (ENNReal.one_le_ofReal.mpr hcC_one) _
  · rw [lintegral_coin_false_indicator hC δ hUm x]
    split_ifs
    · exact mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr (by linarith))
    · exact le_rfl
  · have hF : MeasurableSet {q : S × Bool | q.2 = false} :=
      (measurableSet_singleton false).preimage measurable_snd
    have hgm : Measurable fun z : S × Bool ↦
        {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z :=
      (hUm.comp measurable_fst).indicator hF
    rw [nummelinSplitKernel_apply_false, nummelinLiftMeasure_def,
      Measure.lintegral_bind (nummelinCoinKernel hC δ).aemeasurable hgm.aemeasurable]
    have hpoint (y : S) : ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
        ∂nummelinCoinKernel hC δ y ≤ V y ^ s := by
      rw [lintegral_coin_false_indicator hC δ hUm y]
      dsimp only [U]; split_ifs with hy
      · have hle1 : (1 - δ) * cC ≤ 1 := by
          dsimp only [cC]
          rw [← mul_div_assoc]
          exact (div_le_one hd4_pos).mpr (hA_contract.trans (by linarith))
        calc ENNReal.ofReal (1 - δ) * ENNReal.ofReal cC
            = ENNReal.ofReal ((1 - δ) * cC) := (ENNReal.ofReal_mul (by linarith)).symm
          _ ≤ 1 := ENNReal.ofReal_le_one.mpr hle1
          _ ≤ V y ^ s := ENNReal.one_le_rpow (hV1 y) hs_pos
      · exact le_rfl
    have := isMarkovKernel_nummelinResidualKernel κ hC hmin
    by_cases hx : x ∈ C
    · have hlt : δ < 1 := hx_cond.resolve_left (not_not.mpr hx)
      have hres_le : nummelinResidualKernel κ hC δ ν hmin x ≤
          (ENNReal.ofReal (1 - δ))⁻¹ • κ x := by
        rw [nummelinResidualKernel_apply_of_mem_of_lt κ hC hmin hx hlt]
        exact Measure.le_iff'.mpr fun E ↦ by
          simp only [_root_.smul_apply, smul_eq_mul]
          exact mul_le_mul_right (Measure.sub_le E) _
      have hint_B : ∫⁻ y, V y ∂nummelinResidualKernel κ hC δ ν hmin x ≤ ENNReal.ofReal B := by
        have hB_eq : B = max b 1 / (1 - δ) := ite_eq_left hlt
        calc ∫⁻ y, V y ∂nummelinResidualKernel κ hC δ ν hmin x
            ≤ ∫⁻ y, V y ∂((ENNReal.ofReal (1 - δ))⁻¹ • κ x) := lintegral_mono' hres_le le_rfl
          _ = (ENNReal.ofReal (1 - δ))⁻¹ * ∫⁻ y, V y ∂κ x := by
                rw [lintegral_smul_measure, smul_eq_mul]
          _ ≤ (ENNReal.ofReal (1 - δ))⁻¹ * ENNReal.ofReal b := mul_le_mul_right (hin x hx) _
          _ ≤ (ENNReal.ofReal (1 - δ))⁻¹ * ENNReal.ofReal (max b 1) :=
                mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
          _ = ENNReal.ofReal B := by
                rw [hB_eq, div_eq_mul_inv,
                  ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ max b 1),
                  ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt), mul_comm]
      have hU_C : U x = ENNReal.ofReal cC := ite_eq_left hx
      rw [hU_C]
      calc ∫⁻ y, ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
              ∂nummelinCoinKernel hC δ y ∂nummelinResidualKernel κ hC δ ν hmin x
          ≤ ∫⁻ y, V y ^ s ∂nummelinResidualKernel κ hC δ ν hmin x := lintegral_mono hpoint
        _ ≤ (∫⁻ y, V y ∂nummelinResidualKernel κ hC δ ν hmin x) ^ s :=
              lintegral_rpow_le_rpow_lintegral hVm hs_pos.le hs_le_one
        _ ≤ ENNReal.ofReal B ^ s := ENNReal.rpow_le_rpow hint_B hs_pos.le
        _ = ENNReal.ofReal A :=
              ENNReal.ofReal_rpow_of_pos (x := B) (by linarith : 0 < B)
        _ = ENNReal.ofReal ((1 - δ / 4) * cC) := by
              congr 1; exact (mul_div_cancel₀ A hd4_pos.ne').symm
        _ = ENNReal.ofReal (1 - δ / 4) * ENNReal.ofReal cC := ENNReal.ofReal_mul hd4_pos.le
        _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal cC :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
    · have hU_nC : U x = V x ^ s := ite_eq_right hx
      rw [nummelinResidualKernel_apply_of_notMem κ hC hmin hx, hU_nC]
      calc ∫⁻ y, ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
              ∂nummelinCoinKernel hC δ y ∂κ x
          ≤ ∫⁻ y, V y ^ s ∂κ x := lintegral_mono hpoint
        _ ≤ (∫⁻ y, V y ∂κ x) ^ s := lintegral_rpow_le_rpow_lintegral hVm hs_pos.le hs_le_one
        _ ≤ (ENNReal.ofReal lam * V x) ^ s := ENNReal.rpow_le_rpow (hout x hx) hs_pos.le
        _ = ENNReal.ofReal (lam ^ s) * V x ^ s := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
                ← ENNReal.ofReal_rpow_of_nonneg hlam0 hs_pos.le]
        _ ≤ ENNReal.ofReal ρ * V x ^ s :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _

/-- **Geometric tail decay of `splitRegenTime` under small-set geometric drift**: there exist
`M ≥ 0` and `ρ ∈ [0, 1)` depending only on `(δ, lam, b)` such that for every finite initial
measure `ξ` on `S` and every `n : ℕ`,
`P_{\tilde{ξ}}(n + 1 < splitRegenTime) ≤ (ENNReal.ofReal M * ∫⁻ V ∂ξ) * (ENNReal.ofReal ρ) ^ n`. -/
theorem exists_lt_one_markovChainLaw_lt_splitRegenTime_le
    (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    {V : S → ℝ≥0∞} {lam b : ℝ} (hdr : IsSmallSetGeometricDrift κ C V lam b) :
    ∃ (M ρ : ℝ), 0 ≤ M ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (ξ : Measure S) [IsFiniteMeasure ξ] (n : ℕ),
      markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin)
        {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} ≤
          (ENNReal.ofReal M * ∫⁻ x, V x ∂ξ) * (ENNReal.ofReal ρ) ^ n := by
  obtain ⟨U, M, ρ, hUm, hM0, hρ0, hρ1, hU1, hUV, hU_coin, hU_step⟩ :=
    exists_split_survival_contraction hC hδ0 hδ1 hmin hdr
  refine ⟨M, ρ, hM0, hρ0, hρ1, fun ξ _ n ↦ ?_⟩
  have := isMarkovKernel_nummelinCoinKernel hC hδ0.le hδ1
  have : IsFiniteMeasure (nummelinLiftMeasure ξ hC δ) := by
    rw [nummelinLiftMeasure_def]; infer_instance
  set K := nummelinSplitKernel κ hC δ ν hmin
  set P := markovChainLaw (nummelinLiftMeasure ξ hC δ) K
  have hiter (k : ℕ) :
      ∫⁻ ω in {ω | ((k + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}, U (ω k).1 ∂P ≤
        (ENNReal.ofReal M * ∫⁻ x, V x ∂ξ) * (ENNReal.ofReal ρ) ^ k := by
    induction k with
    | zero =>
      have h0_eq : {ω : ℕ → S × Bool | ((1 : ℕ) : WithTop ℕ) < splitRegenTime ω} =
          (fun ω ↦ ω 0) ⁻¹' {q : S × Bool | q.2 = false} := by
        rw [setOf_succ_lt_splitRegenTime_eq 0]; ext ω; simp only [mem_ofPred_eq, mem_preimage]
        refine ⟨snd_eq_false_of_lt_splitHit, fun hf ↦ ?_⟩
        by_contra hle
        have h0 : splitHit S ω = ((0 : ℕ) : WithTop ℕ) :=
          le_antisymm (not_lt.mp hle) bot_le
        exact Bool.false_ne_true (hf.symm.trans (snd_eq_true_of_splitHit_eq h0))
      have hF : MeasurableSet {q : S × Bool | q.2 = false} :=
        (measurableSet_singleton false).preimage measurable_snd
      have hgm : Measurable fun z : S × Bool ↦
          {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z :=
        (hUm.comp measurable_fst).indicator hF
      rw [pow_zero, mul_one, h0_eq, ← lintegral_indicator (hF.preimage (measurable_pi_apply 0))]
      change ∫⁻ ω, (fun z : S × Bool ↦
          {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z) (ω 0) ∂P ≤ _
      rw [← MeasureTheory.lintegral_map hgm (measurable_pi_apply 0), markovChainLaw_map_eval_zero,
        nummelinLiftMeasure_def,
        Measure.lintegral_bind (nummelinCoinKernel hC δ).aemeasurable hgm.aemeasurable]
      calc ∫⁻ x, ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
              ∂nummelinCoinKernel hC δ x ∂ξ
          ≤ ∫⁻ x, U x ∂ξ := lintegral_mono hU_coin
        _ ≤ ∫⁻ x, ENNReal.ofReal M * V x ∂ξ := lintegral_mono hUV
        _ = ENNReal.ofReal M * ∫⁻ x, V x ∂ξ := lintegral_const_mul _ hdr.1
    | succ k ih =>
      have hF : MeasurableSet {q : S × Bool | q.2 = false} :=
        (measurableSet_singleton false).preimage measurable_snd
      have hgm : Measurable fun z : S × Bool ↦
          {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z :=
        (hUm.comp measurable_fst).indicator hF
      let Sk : Set (ℕ → S × Bool) := {ω | ((k + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}
      have hSk_piLE : MeasurableSet[Filtration.piLE k] Sk := by
        change MeasurableSet[Filtration.piLE k] {ω | ((k + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}
        rw [setOf_succ_lt_splitRegenTime_eq]
        exact isStoppingTime_splitHit.measurableSet_gt k
      have hSk_m : MeasurableSet Sk := Filtration.le _ k _ hSk_piLE
      have hsub : {ω : ℕ → S × Bool | ((k + 2 : ℕ) : WithTop ℕ) < splitRegenTime ω} ⊆
          Sk ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {q : S × Bool | q.2 = false} := by
        intro ω hω
        have hk1 : (k : WithTop ℕ) < splitHit S ω := by
          have hk2 : ((k + 1 : ℕ) : WithTop ℕ) < splitHit S ω :=
            (setOf_succ_lt_splitRegenTime_eq (k + 1)).subset hω
          exact lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) hk2
        exact ⟨(setOf_succ_lt_splitRegenTime_eq k).symm.subset hk1,
          snd_eq_false_of_lt_splitHit ((setOf_succ_lt_splitRegenTime_eq (k + 1)).subset hω)⟩
      have hmarkov : ∫⁻ ω in Sk ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {q : S × Bool | q.2 = false},
            U (ω (k + 1)).1 ∂P =
          ∫⁻ ω in Sk, (∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
            ∂K (ω k)) ∂P := by
        let pref : (ℕ → S × Bool) → (Fin (k + 1) → S × Bool) × (S × Bool) :=
          fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.val), ω (k + 1))
        have hpref_m : Measurable pref :=
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
            (measurable_pi_apply (k + 1))
        rw [Filtration.piLE_eq_comap_prefix] at hSk_piLE
        obtain ⟨Bk, hBk, hBk_eq⟩ := hSk_piLE
        have hG : Measurable fun r : (Fin (k + 1) → S × Bool) × (S × Bool) ↦
            Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1 *
              {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) r.2 :=
          Measurable.mul ((measurable_const.indicator hBk).comp measurable_fst)
            (hgm.comp measurable_snd)
        rw [← lintegral_indicator (hSk_m.inter (hF.preimage (measurable_pi_apply (k + 1))))]
        have hind_eq (ω : ℕ → S × Bool) :
            (Sk ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {q : S × Bool | q.2 = false}).indicator
              (fun ω ↦ U (ω (k + 1)).1) ω =
            (fun r : (Fin (k + 1) → S × Bool) × (S × Bool) ↦
              Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1 *
                {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) r.2) (pref ω) := by
          have hmem : ω ∈ Sk ↔ (fun i : Fin (k + 1) ↦ ω i.val) ∈ Bk := by
            rw [← hBk_eq]; rfl
          by_cases h1 : ω ∈ Sk <;> by_cases h2 : (ω (k + 1)).2 = false <;>
            simp [pref, h1, h2, hmem.mp, mt hmem.mpr]
        simp_rw [hind_eq]
        rw [← MeasureTheory.lintegral_map hG hpref_m, markovChainLaw_map_prefix_succ_eq_compProd,
          Measure.lintegral_compProd hG]
        have hK_int_m : Measurable fun p : S × Bool ↦
            ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z ∂K p :=
          Measurable.lintegral_kernel (κ := K) hgm
        rw [← lintegral_indicator hSk_m]
        have hpre_m : Measurable fun ω : ℕ → S × Bool ↦ (fun i : Fin (k + 1) ↦ ω i.val) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
        have hH : Measurable fun w : Fin (k + 1) → S × Bool ↦
            Bk.indicator (fun v ↦ ∫⁻ z,
              {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z ∂K (v (Fin.last k))) w :=
          (hK_int_m.comp (measurable_pi_apply (Fin.last k))).indicator hBk
        have hrhs_eq : ∫⁻ ω, Sk.indicator (fun ω ↦ ∫⁻ z,
              {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z ∂K (ω k)) ω ∂P =
            ∫⁻ w, Bk.indicator (fun v ↦ ∫⁻ z,
              {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z ∂K (v (Fin.last k))) w
              ∂(P.map fun ω (i : Fin (k + 1)) ↦ ω i.val) := by
          rw [MeasureTheory.lintegral_map hH hpre_m]
          refine lintegral_congr fun ω ↦ ?_
          have hmem : ω ∈ Sk ↔ (fun i : Fin (k + 1) ↦ ω i.val) ∈ Bk := by
            rw [← hBk_eq]; rfl
          by_cases h1 : ω ∈ Sk
          · simp [h1, hmem.mp h1]
          · simp [h1, mt hmem.mpr h1]
        rw [hrhs_eq]
        refine lintegral_congr fun w ↦ ?_
        simp only [Kernel.comap_apply]
        by_cases hw : w ∈ Bk <;> simp [hw]
      have hae_bound : ∀ᵐ ω ∂P.restrict Sk,
          ∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z ∂K (ω k) ≤
            ENNReal.ofReal ρ * U (ω k).1 := by
        by_cases hlt : δ < 1
        · exact ae_restrict_of_forall_mem hSk_m fun ω hω ↦ by
            have hf : (ω k).2 = false :=
              snd_eq_false_of_lt_splitHit ((setOf_succ_lt_splitRegenTime_eq k).subset hω)
            rw [show ω k = ((ω k).1, false) from Prod.ext rfl hf]
            exact hU_step (ω k).1 (Or.inr hlt)
        · have hδ_eq : δ = 1 := le_antisymm hδ1 (not_lt.mp hlt)
          have hnull : P {ω | (ω k).1 ∈ C ∧ (ω k).2 = false} = 0 := by
            have hset_eq : {ω : ℕ → S × Bool | (ω k).1 ∈ C ∧ (ω k).2 = false} =
                (fun ω ↦ ω k) ⁻¹' (C ×ˢ ({false} : Set Bool)) := by ext ω; simp
            have hCF : MeasurableSet (C ×ˢ ({false} : Set Bool)) :=
              hC.prod (measurableSet_singleton false)
            have hzero_lift (μ : Measure S) : nummelinLiftMeasure μ hC δ (C ×ˢ {false}) = 0 := by
              rw [nummelinLiftMeasure_def,
                Measure.bind_apply hCF (nummelinCoinKernel hC δ).aemeasurable]
              refine (lintegral_eq_zero_iff ((nummelinCoinKernel hC δ).measurable_coe hCF)).mpr
                (Eventually.of_forall fun y ↦ ?_)
              by_cases hy : y ∈ C <;> simp [hy, hδ_eq, Measure.dirac_apply' _ hCF]
            rw [hset_eq, ← Measure.map_apply (measurable_pi_apply k) hCF]
            cases k with
            | zero => rw [markovChainLaw_map_eval_zero]; exact hzero_lift ξ
            | succ j =>
              let prefj : (ℕ → S × Bool) → (Fin (j + 1) → S × Bool) × (S × Bool) :=
                fun ω ↦ ((fun i : Fin (j + 1) ↦ ω i.val), ω (j + 1))
              have hprefj_m : Measurable prefj :=
                (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
                  (measurable_pi_apply (j + 1))
              rw [show (fun ω : ℕ → S × Bool ↦ ω (j + 1)) = Prod.snd ∘ prefj from rfl,
                ← Measure.map_map measurable_snd hprefj_m,
                markovChainLaw_map_prefix_succ_eq_compProd, Measure.map_apply measurable_snd hCF,
                show Prod.snd ⁻¹' (C ×ˢ {false}) =
                  (univ : Set (Fin (j + 1) → S × Bool)) ×ˢ (C ×ˢ {false}) by ext ⟨_, _⟩; simp,
                Measure.compProd_apply_prod MeasurableSet.univ hCF, setLIntegral_univ]
              refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hCF)).mpr
                (Eventually.of_forall fun w ↦ ?_)
              simp only [Kernel.comap_apply]
              exact hzero_lift (nummelinStepKernel κ hC δ ν hmin (w (Fin.last j)))
          have hae_notC : ∀ᵐ ω ∂P.restrict Sk, ¬ ((ω k).1 ∈ C ∧ (ω k).2 = false) :=
            ae_restrict_of_ae (ae_iff.mpr (by simpa [Classical.not_not] using hnull))
          filter_upwards [ae_restrict_mem hSk_m, hae_notC] with ω hω hnot
          have hf : (ω k).2 = false :=
            snd_eq_false_of_lt_splitHit ((setOf_succ_lt_splitRegenTime_eq k).subset hω)
          have hnC : (ω k).1 ∉ C := fun hC' ↦ hnot ⟨hC', hf⟩
          rw [show ω k = ((ω k).1, false) from Prod.ext rfl hf]
          exact hU_step (ω k).1 (Or.inl hnC)
      calc ∫⁻ ω in {ω | ((k + 2 : ℕ) : WithTop ℕ) < splitRegenTime ω}, U (ω (k + 1)).1 ∂P
          ≤ ∫⁻ ω in Sk ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {q : S × Bool | q.2 = false},
              U (ω (k + 1)).1 ∂P := lintegral_mono_set hsub
        _ = ∫⁻ ω in Sk, (∫⁻ z, {q : S × Bool | q.2 = false}.indicator (fun q ↦ U q.1) z
              ∂K (ω k)) ∂P := hmarkov
        _ ≤ ∫⁻ ω in Sk, ENNReal.ofReal ρ * U (ω k).1 ∂P := lintegral_mono_ae hae_bound
        _ = ENNReal.ofReal ρ * ∫⁻ ω in Sk, U (ω k).1 ∂P :=
              lintegral_const_mul _ (hUm.comp (measurable_fst.comp (measurable_pi_apply k)))
        _ ≤ ENNReal.ofReal ρ * ((ENNReal.ofReal M * ∫⁻ x, V x ∂ξ) * (ENNReal.ofReal ρ) ^ k) :=
              mul_le_mul_right ih _
        _ = (ENNReal.ofReal M * ∫⁻ x, V x ∂ξ) * (ENNReal.ofReal ρ) ^ (k + 1) := by
              rw [pow_succ]; ring
  calc P {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}
      = ∫⁻ _ in {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}, (1 : ℝ≥0∞) ∂P := by simp
    _ ≤ ∫⁻ ω in {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω}, U (ω n).1 ∂P :=
          lintegral_mono fun ω ↦ hU1 (ω n).1
    _ ≤ (ENNReal.ofReal M * ∫⁻ x, V x ∂ξ) * (ENNReal.ofReal ρ) ^ n := hiter n

/-- **Foster–Lyapunov geometric drift implies uniform exponential regeneration moments**: if
`IsSmallSetGeometricDrift κ C V lam b` holds alongside `IsSmallSetDoeblinMinorized κ C δ ν`
(`0 < δ ≤ 1`), then there exists `r > 1` depending only on `(δ, lam, b)` such that for every finite
initial measure `ξ` on `S` with `∫⁻ V ∂ξ < ∞`, `splitRegenTime` is almost surely finite and
`∫⁻ ω, (ENNReal.ofReal r) ^ (splitRegenTime ω).untopD 0 ∂P_{\tilde{ξ}} < ∞` (in particular for
both `ξ` and `ν` whenever `∫⁻ V ∂ξ < ∞` and `∫⁻ V ∂ν < ∞`). -/
theorem exists_gt_one_lintegral_pow_splitRegenTime_lt_top
    (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    {V : S → ℝ≥0∞} {lam b : ℝ} (hdr : IsSmallSetGeometricDrift κ C V lam b) :
    ∃ r : ℝ, 1 < r ∧ ∀ (ξ : Measure S) [IsFiniteMeasure ξ], ∫⁻ x, V x ∂ξ < ∞ →
      (∀ᵐ ω ∂markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin),
        splitRegenTime ω ≠ ⊤) ∧
      ∫⁻ ω, (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0)
        ∂markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin) < ∞ := by
  obtain ⟨M, ρ, hM0, hρ0, hρ1, htail⟩ :=
    exists_lt_one_markovChainLaw_lt_splitRegenTime_le κ hC hδ0 hδ1 hmin hdr
  let ρ' : ℝ := (1 + ρ) / 2
  have hρ'_gt : ρ < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; linarith
  set r : ℝ := ρ'⁻¹
  have hr_gt : 1 < r := (one_lt_inv₀ hρ'_pos).mpr hρ'_lt
  refine ⟨r, hr_gt, fun ξ _ hVξ ↦ ?_⟩
  have := isMarkovKernel_nummelinCoinKernel hC hδ0.le hδ1
  have : IsFiniteMeasure (nummelinLiftMeasure ξ hC δ) := by
    rw [nummelinLiftMeasure_def]; infer_instance
  set K := nummelinSplitKernel κ hC δ ν hmin
  set P := markovChainLaw (nummelinLiftMeasure ξ hC δ) K
  set C₀ : ℝ≥0∞ := ENNReal.ofReal M * ∫⁻ x, V x ∂ξ
  have hC₀_lt : C₀ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVξ
  have htop_sub (n : ℕ) : {ω : ℕ → S × Bool | splitRegenTime ω = ⊤} ⊆
      {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢; rw [hω]; exact WithTop.coe_lt_top _
  have hsum_tail : ∑' n : ℕ, P {ω | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} < ∞ := by
    refine lt_of_le_of_lt (tsum_le_tsum (fun n ↦ htail ξ n)) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top hC₀_lt
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ1)))
  have htop_zero : P {ω | splitRegenTime ω = ⊤} = 0 := by
    by_contra hne
    have hconst : ∑' _ : ℕ, P {ω | splitRegenTime ω = ⊤} = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hne
    have hle := tsum_le_tsum fun n : ℕ ↦ P.mono (htop_sub n)
    exact hsum_tail.ne (top_unique (hconst ▸ hle))
  have hae_fin : ∀ᵐ ω ∂P, splitRegenTime ω ≠ ⊤ := ae_iff.mpr (by simpa using htop_zero)
  refine ⟨hae_fin, ?_⟩
  have hpoint (ω : ℕ → S × Bool) :
      (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0) ≤
        ENNReal.ofReal r + ∑' n : ℕ,
          {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
            (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω := by
    cases hT : splitRegenTime ω with
    | top =>
      change ENNReal.ofReal r ^ 0 ≤ _
      rw [pow_zero]
      exact (ENNReal.one_le_ofReal.mpr hr_gt.le).trans le_self_add
    | coe m =>
      change ENNReal.ofReal r ^ m ≤ _
      rcases m with _ | _ | k
      · rw [pow_zero]
        exact (ENNReal.one_le_ofReal.mpr hr_gt.le).trans le_self_add
      · rw [pow_one]; exact le_self_add
      · have hmem : ω ∈ {w : ℕ → S × Bool | ((k + 1 : ℕ) : WithTop ℕ) < splitRegenTime w} := by
          simp only [mem_ofPred_eq, hT]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self (k + 1))
        calc ENNReal.ofReal r ^ (k + 2)
            = {w | ((k + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
                (fun _ ↦ ENNReal.ofReal r ^ (k + 2)) ω :=
              (indicator_of_mem hmem (fun _ ↦ ENNReal.ofReal r ^ (k + 2))).symm
          _ ≤ ∑' n : ℕ, {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
                (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω :=
              le_tsum (fun n : ℕ ↦ {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
                (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω) k
          _ ≤ _ := le_add_self
  have hm_ind (n : ℕ) : Measurable fun ω : ℕ → S × Bool ↦
      {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
        (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω :=
    measurable_const.indicator (measurableSet_lt_splitRegenTime (n + 1))
  calc ∫⁻ ω, (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal r + ∑' n : ℕ,
          {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
            (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω) ∂P := lintegral_mono hpoint
    _ = (∫⁻ _, ENNReal.ofReal r ∂P) +
          ∑' n : ℕ, ∫⁻ ω, {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
            (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω ∂P := by
          rw [lintegral_add_left measurable_const,
            lintegral_tsum fun n ↦ (hm_ind n).aemeasurable]
    _ < ∞ := by
        rw [lintegral_const]
        refine ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _), ?_⟩
        have hterm_le (n : ℕ) :
            ∫⁻ ω, {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}.indicator
              (fun _ ↦ ENNReal.ofReal r ^ (n + 2)) ω ∂P ≤
              (C₀ * ENNReal.ofReal r ^ 2) * ENNReal.ofReal (r * ρ) ^ n := by
          rw [lintegral_indicator_const (measurableSet_lt_splitRegenTime (n + 1))]
          calc ENNReal.ofReal r ^ (n + 2) * P {w | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime w}
              ≤ ENNReal.ofReal r ^ (n + 2) * (C₀ * ENNReal.ofReal ρ ^ n) :=
                  mul_le_mul_right (htail ξ n) _
            _ = (C₀ * ENNReal.ofReal r ^ 2) * (ENNReal.ofReal r * ENNReal.ofReal ρ) ^ n := by
                  rw [pow_add, mul_pow]; ring
            _ = (C₀ * ENNReal.ofReal r ^ 2) * ENNReal.ofReal (r * ρ) ^ n := by
                  rw [ENNReal.ofReal_mul (le_trans zero_le_one hr_gt.le)]
        refine lt_of_le_of_lt (tsum_le_tsum hterm_le) ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have hrρ_lt : r * ρ < 1 := by
          dsimp only [r]
          rw [inv_mul_eq_div]
          exact (div_lt_one hρ'_pos).mpr hρ'_gt
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top hC₀_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
          (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hrρ_lt)))

/-- **Real-valued Foster–Lyapunov specialization (Baxendale)**:
if `V : S → ℝ` is measurable with `1 ≤ V x`, `(κV)(x) ≤ lam * V x` outside `C` (`0 ≤ lam < 1`),
`(κV)(x) ≤ b` on `C` (`0 ≤ b`), and `V` is integrable under both `ξ` and `ν`, then there exists
`r > 1` such that `splitRegenTime` is almost surely finite and `(ENNReal.ofReal r) ^ T_1` has
finite integral under both `nummelinLiftMeasure ξ` and `nummelinLiftMeasure ν`. -/
theorem exists_gt_one_lintegral_pow_splitRegenTime_lt_top_real
    (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x) {lam b : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hb0 : 0 ≤ b)
    (hV_int_κ : ∀ x, Integrable V (κ x))
    (hout : ∀ x, x ∉ C → ∫ y, V y ∂κ x ≤ lam * V x)
    (hin : ∀ x, x ∈ C → ∫ y, V y ∂κ x ≤ b)
    (ξ : Measure S) [IsFiniteMeasure ξ] (hVξ : Integrable V ξ) (hVν : Integrable V ν) :
    ∃ r : ℝ, 1 < r ∧
      (∀ᵐ ω ∂markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin),
        splitRegenTime ω ≠ ⊤) ∧
      ∫⁻ ω, (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0)
        ∂markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin) < ∞ ∧
      (∀ᵐ ω ∂markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin),
        splitRegenTime ω ≠ ⊤) ∧
      ∫⁻ ω, (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0)
        ∂markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin) < ∞ := by
  have := hmin.isProbabilityMeasure
  let Ve : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (V x)
  have hV_nonneg : 0 ≤ V := fun x ↦ zero_le_one.trans (hV1 x)
  have hdr : IsSmallSetGeometricDrift κ C Ve lam b := by
    refine ⟨hVm.ennreal_ofReal, fun x ↦ ENNReal.one_le_ofReal.mpr (hV1 x), hlam0, hlam1, hb0,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← ofReal_integral_eq_lintegral_ofReal (hV_int_κ x) (Eventually.of_forall hV_nonneg),
        ← ENNReal.ofReal_mul hlam0]
      exact ENNReal.ofReal_le_ofReal (hout x hx)
    · rw [← ofReal_integral_eq_lintegral_ofReal (hV_int_κ x) (Eventually.of_forall hV_nonneg)]
      exact ENNReal.ofReal_le_ofReal (hin x hx)
  obtain ⟨r, hr, hmain⟩ :=
    exists_gt_one_lintegral_pow_splitRegenTime_lt_top κ hC hδ0 hδ1 hmin hdr
  have hlt_ξ : ∫⁻ x, Ve x ∂ξ < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hVξ (Eventually.of_forall hV_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hlt_ν : ∫⁻ x, Ve x ∂ν < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hVν (Eventually.of_forall hV_nonneg)]
    exact ENNReal.ofReal_lt_top
  rcases hmain ξ hlt_ξ with ⟨h1, h2⟩
  rcases hmain ν hlt_ν with ⟨h3, h4⟩
  exact ⟨r, hr, h1, h2, h3, h4⟩

end GeometricDrift

/-! ### 4. `[Nontrivial]` Witnesses -/

section Witnesses

/-- Small-set geometric drift witness on `Bool` for `twoStateSplitWitnessKernel` with `C = {true}`,
`V(false) = 2`, `V(true) = 1`, `lam = 7 / 8`, and `b = 2`. -/
theorem isSmallSetGeometricDrift_twoStateSplitWitness :
    IsSmallSetGeometricDrift twoStateSplitWitnessKernel ({true} : Set Bool)
      (fun x : Bool ↦ ENNReal.ofReal (if x then 1 else 2)) (7 / 8) 2 := by
  have hint_V (x : Bool) :
      ∫⁻ y : Bool, ENNReal.ofReal (if y then 1 else 2) ∂twoStateSplitWitnessKernel x ≤
        ENNReal.ofReal (7 / 4) := by
    have hmV : Measurable fun y : Bool ↦ ENNReal.ofReal (if y then (1 : ℝ) else 2) :=
      measurable_of_countable _
    rw [twoStateSplitWitnessKernel_def, resetMixtureKernel_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hmV,
      twoStateSplitWitnessMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hmV, lintegral_dirac' _ hmV]
    cases x <;> dsimp only [smul_eq_mul]
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨measurable_of_countable _,
    fun x ↦ ENNReal.one_le_ofReal.mpr (by cases x <;> norm_num), by norm_num, by norm_num,
    by norm_num, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · have hxf : x = false := by cases x <;> simp at hx ⊢
    subst hxf
    refine (hint_V false).trans ?_
    dsimp only
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · exact (hint_V x).trans (ENNReal.ofReal_le_ofReal (by norm_num))

/-- Exponential regeneration-moment witness on `Bool` deduced from
`isSmallSetGeometricDrift_twoStateSplitWitness`. -/
theorem exists_gt_one_lintegral_pow_twoStateSplitWitness :
    ∃ r : ℝ, 1 < r ∧
      ∫⁻ ω, (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0)
        ∂markovChainLaw
          (nummelinLiftMeasure twoStateSplitWitnessMeasure (measurableSet_singleton true) (1 / 2))
          (nummelinSplitKernel twoStateSplitWitnessKernel (measurableSet_singleton true) (1 / 2)
            twoStateSplitWitnessMeasure isSmallSetDoeblinMinorized_twoStateSplitWitness) < ∞ := by
  obtain ⟨r, hr, hmain⟩ := exists_gt_one_lintegral_pow_splitRegenTime_lt_top
    twoStateSplitWitnessKernel (measurableSet_singleton true) (by norm_num) (by norm_num)
    isSmallSetDoeblinMinorized_twoStateSplitWitness isSmallSetGeometricDrift_twoStateSplitWitness
  have hV_lt : ∫⁻ x : Bool, ENNReal.ofReal (if x then 1 else 2)
      ∂twoStateSplitWitnessMeasure < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x : Bool ↦
      ENNReal.ofReal_le_ofReal (show (if x then (1 : ℝ) else 2) ≤ 2 by cases x <;> norm_num)) ?_
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  exact ⟨r, hr, (hmain twoStateSplitWitnessMeasure hV_lt).2⟩

/-- Kac's mean regeneration-time witness on the explicit two-state split chain:
`E_ν[splitRegenTime] = ((1 / 2) * (1 / 2))⁻¹ = 4`. -/
theorem integral_nummelinRegenTime_twoStateSplitWitness :
    ∫ ω, (ENat.toENNReal (splitRegenTime ω)).toReal
        ∂markovChainLaw
          (nummelinLiftMeasure twoStateSplitWitnessMeasure (measurableSet_singleton true) (1 / 2))
          (nummelinSplitKernel twoStateSplitWitnessKernel (measurableSet_singleton true) (1 / 2)
            twoStateSplitWitnessMeasure isSmallSetDoeblinMinorized_twoStateSplitWitness) = 4 := by
  have hmin := isSmallSetDoeblinMinorized_twoStateSplitWitness
  set P := markovChainLaw
    (nummelinLiftMeasure twoStateSplitWitnessMeasure (measurableSet_singleton true) (1 / 2))
    (nummelinSplitKernel twoStateSplitWitnessKernel (measurableSet_singleton true) (1 / 2)
      twoStateSplitWitnessMeasure hmin)
  obtain ⟨M, ρ, _, _, hρ1, htail⟩ := exists_lt_one_markovChainLaw_lt_splitRegenTime_le
    twoStateSplitWitnessKernel (measurableSet_singleton true) (by norm_num) (by norm_num)
    hmin isSmallSetGeometricDrift_twoStateSplitWitness
  have hV_lt : ∫⁻ x : Bool, ENNReal.ofReal (if x then 1 else 2)
      ∂twoStateSplitWitnessMeasure < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x : Bool ↦
      ENNReal.ofReal_le_ofReal (show (if x then (1 : ℝ) else 2) ≤ 2 by cases x <;> norm_num)) ?_
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have hmean_lt : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω) ∂P < ∞ := by
    rw [← nummelinExcursionMeasure_univ twoStateSplitWitnessKernel
        (measurableSet_singleton true) (1 / 2) twoStateSplitWitnessMeasure hmin,
      nummelinExcursionMeasure_apply _ _ _ _ _ MeasurableSet.univ]
    simp_rw [mem_univ, and_true]
    have := isProbabilityMeasure_nummelinLiftMeasure twoStateSplitWitnessMeasure
      (measurableSet_singleton true) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine ENNReal.add_lt_top.mpr
      ⟨measure_lt_top P _, lt_of_le_of_lt (tsum_le_tsum (htail twoStateSplitWitnessMeasure)) ?_⟩
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt)
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ1)))
  have hnu_true : twoStateSplitWitnessMeasure ({true} : Set Bool) = ENNReal.ofReal (1 / 2) := by
    simp [twoStateSplitWitnessMeasure_def, Measure.dirac_apply' _ (measurableSet_singleton true)]
  have hKac := integral_nummelinRegenTime_eq_inv twoStateSplitWitnessKernel
    isAccessibleSmallSetMinorized_twoStateSplitWitness invariant_twoStateSplitWitness hmin hmean_lt
  rw [hKac, Measure.real, hnu_true, ENNReal.toReal_ofReal (by norm_num)]; norm_num

end Witnesses

end ProbabilityTheory
