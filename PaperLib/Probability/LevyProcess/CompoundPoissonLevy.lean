/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import PaperLib.Probability.SkorokhodSpace.UnitInterval

import PaperLib.Probability.LevyProcess.BillingsleyMetric
import PaperLib.Probability.LevyProcess.SkorokhodAldous
import PaperLib.Probability.LevyProcess.UnitPoissonProcess
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Compound Poisson Lévy Processes and Skorokhod Space Witnesses

Constructs the canonical càdlàg compound Poisson Lévy process on any second-countable Borel
normed additive group by summing i.i.d. jumps along `poissonCountingProcess`, proves its Lévy
process property, characteristic function, and unique Lévy characteristic triplet representation,
and provides non-degenerate canonical witnesses and sharpness counterexamples in `SkorokhodD01`
and `IsLevyProcess`.

## Main declarations

- Compound Poisson Lévy process: `ProbabilityTheory.compoundPoissonLevyProcess`,
  `ProbabilityTheory.compoundPoissonLevyProcess_def`,
  `ProbabilityTheory.compoundPoissonLevyProcess_of_nonpos`,
  `ProbabilityTheory.compoundPoissonLevyProcess_zero_time`,
  `ProbabilityTheory.compoundPoissonLevyProcess_zero_rate`,
  `ProbabilityTheory.isCadlag_compoundPoissonLevyProcess`,
  `ProbabilityTheory.measurable_compoundPoissonLevyProcess`,
  `ProbabilityTheory.compoundPoissonLevyProcess_isLevy`,
  `ProbabilityTheory.compoundPoissonLevyProcess_charFun`,
  `ProbabilityTheory.compoundPoissonLevyProcess_isLevyTripletProcess`.
- Witnesses and sharpness counterexamples:
  `ProbabilityTheory.isCadlagOnIcc_of_isCadlag_nnreal_mul`,
  `ProbabilityTheory.unitPoissonD01`, `ProbabilityTheory.unitPoissonD01_def`,
  `ProbabilityTheory.unitPoissonD01_apply`, `ProbabilityTheory.measurable_unitPoissonD01`,
  `ProbabilityTheory.isLevyProcess_poissonCountingProcess`,
  `ProbabilityTheory.isTightMeasureSet_scaled_unitPoissonD01`,
  `ProbabilityTheory.not_isTightMeasureSet_scaled_indicator_half`,
  `ProbabilityTheory.not_isTightMeasureSet_shrinking_bump`,
  `ProbabilityTheory.not_isLevyProcess_deterministic_step`.

## References

* Fausto Colantoni, *Variance Gamma (non-local) equations*, arXiv:2210.09816 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Section 1: Canonical Compound Poisson Lévy Process -/

section CompoundPoissonProcess

/-- Canonical rate-`r` compound Poisson Lévy process on `(ℕ → ℝ≥0) × (ℕ → E)`, obtained by
summing i.i.d. jumps `ω.2` up to `poissonCountingProcess r t.toNNReal ω.1`. -/
def compoundPoissonLevyProcess {E : Type*} [AddCommMonoid E] (r : ℝ≥0) (t : ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → E)) : E :=
  ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal ω.1), ω.2 k

/-- Defining formula for `compoundPoissonLevyProcess`. -/
theorem compoundPoissonLevyProcess_def {E : Type*} [AddCommMonoid E] (r : ℝ≥0) (t : ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → E)) :
    compoundPoissonLevyProcess r t ω =
      ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal ω.1), ω.2 k := by rfl

/-- At nonpositive times `t ≤ 0`, `compoundPoissonLevyProcess` vanishes identically. -/
theorem compoundPoissonLevyProcess_of_nonpos {E : Type*} [AddCommMonoid E] (r : ℝ≥0)
    {t : ℝ} (ht : t ≤ 0) (ω : (ℕ → ℝ≥0) × (ℕ → E)) :
    compoundPoissonLevyProcess r t ω = 0 := by
  simp [compoundPoissonLevyProcess_def, Real.toNNReal_of_nonpos ht]

/-- At time `t = 0`, `compoundPoissonLevyProcess` vanishes identically. -/
@[simp, grind =]
theorem compoundPoissonLevyProcess_zero_time {E : Type*} [AddCommMonoid E] (r : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → E)) : compoundPoissonLevyProcess r 0 ω = 0 :=
  compoundPoissonLevyProcess_of_nonpos r le_rfl ω

/-- At rate `r = 0`, `compoundPoissonLevyProcess` vanishes identically. -/
@[simp, grind =]
theorem compoundPoissonLevyProcess_zero_rate {E : Type*} [AddCommMonoid E] (t : ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → E)) : compoundPoissonLevyProcess 0 t ω = 0 := by
  simp [compoundPoissonLevyProcess_def]

/-- Every sample path of `compoundPoissonLevyProcess` on `[0, ∞)` is càdlàg. -/
theorem isCadlag_compoundPoissonLevyProcess {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (r : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → E)) :
    IsCadlag fun t : ℝ≥0 ↦ compoundPoissonLevyProcess r (t : ℝ) ω := by
  simp only [compoundPoissonLevyProcess_def, Real.toNNReal_coe]
  change IsCadlag ((fun n : ℕ ↦ ∑ k ∈ Finset.range n, ω.2 k) ∘
    fun t : ℝ≥0 ↦ poissonCountingProcess r t ω.1)
  exact (isCadlag_poissonCountingProcess r ω.1).continuous_comp continuous_of_discreteTopology

/-- At every time `t`, `compoundPoissonLevyProcess r t` is measurable. -/
@[fun_prop]
theorem measurable_compoundPoissonLevyProcess {E : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (r : ℝ≥0) (t : ℝ) :
    Measurable (compoundPoissonLevyProcess (E := E) r t) := by
  have hsum : Measurable fun p : ℕ × (ℕ → E) ↦ ∑ k ∈ Finset.range p.1, p.2 k :=
    measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → E) ↦ ∑ k ∈ Finset.range p.1, p.2 k)
      fun n ↦ Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k
  have hcomp : compoundPoissonLevyProcess (E := E) r t =
      (fun p : ℕ × (ℕ → E) ↦ ∑ k ∈ Finset.range p.1, p.2 k) ∘
        fun ω : (ℕ → ℝ≥0) × (ℕ → E) ↦ (poissonCountingProcess r t.toNNReal ω.1, ω.2) := by
    ext ω; simp [compoundPoissonLevyProcess_def]
  rw [hcomp]
  exact hsum.comp (((measurable_poissonCountingProcess r t.toNNReal).comp measurable_fst).prodMk
    measurable_snd)

private lemma hasIndepIncrements_poissonCountingProcess (r : ℝ≥0) :
    HasIndepIncrements (poissonCountingProcess r) unitExpSeqLaw := by
  let ℱ : Filtration ℝ≥0 inferInstance :=
    { seq := fun s ↦ TauCeti.Probability.blockSigma (poissonCountingProcess r) (Set.Iic s)
      mono' := fun _ _ hst ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hst)
      le' := fun s ↦ TauCeti.Probability.blockSigma_le _ fun u _ ↦
        measurable_poissonCountingProcess r u }
  refine MeasureTheory.Adapted.hasIndepIncrements (ℱ := ℱ)
    (fun s ↦ TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := poissonCountingProcess r) (S := Set.Iic s) (Set.mem_Iic.mpr le_rfl))
    fun s t hst ↦ ?_
  dsimp only [ℱ]
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
  exact indepFun_poissonCountingProcess_sub_history r hst

private lemma measure_inter_finset_sum_infinitePi {E : Type*} [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] (η : Measure E) [IsProbabilityMeasure η]
    {A : ℕ → Finset ℕ} (hA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (S : Finset ℕ) (B : ℕ → Set E) (hB : ∀ i ∈ S, MeasurableSet (B i)) :
    (Measure.infinitePi fun _ : ℕ ↦ η)
        (⋂ i ∈ S, {y : ℕ → E | (∑ k ∈ A i, y k) ∈ B i}) =
      ∏ i ∈ S, (η.convolutionPower (A i).card) (B i) := by
  classical
  let Q := Measure.infinitePi fun _ : ℕ ↦ η
  have hindQ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ η)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hdisj : Disjoint (A a : Set ℕ) (⋃ i ∈ S, (A i : Set ℕ)) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        Finset.disjoint_coe.mpr (hA fun heq ↦ ha (heq ▸ hi))
    have hInd : Indep (TauCeti.Probability.blockSigma (fun k (y : ℕ → E) ↦ y k) (A a : Set ℕ))
        (TauCeti.Probability.blockSigma (fun k (y : ℕ → E) ↦ y k)
          (⋃ i ∈ S, (A i : Set ℕ))) Q :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hindQ (fun k ↦ measurable_pi_apply k) hdisj
    have hm1 : MeasurableSet[TauCeti.Probability.blockSigma (fun k (y : ℕ → E) ↦ y k) (A a)]
        {y : ℕ → E | (∑ k ∈ A a, y k) ∈ B a} := by
      let : MeasurableSpace (ℕ → E) :=
        TauCeti.Probability.blockSigma (fun k (y : ℕ → E) ↦ y k) (A a)
      exact (Finset.measurable_sum (A a) (f := fun k (y : ℕ → E) ↦ y k) fun k hk ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun k (y : ℕ → E) ↦ y k) (S := (A a : Set ℕ)) hk)
        (hB a (Finset.mem_insert_self _ _))
    have hm2 : MeasurableSet[TauCeti.Probability.blockSigma (fun k (y : ℕ → E) ↦ y k)
        (⋃ i ∈ S, (A i : Set ℕ))] (⋂ i ∈ S, {y : ℕ → E | (∑ k ∈ A i, y k) ∈ B i}) := by
      let : MeasurableSpace (ℕ → E) :=
        TauCeti.Probability.blockSigma (fun k (y : ℕ → E) ↦ y k) (⋃ i ∈ S, (A i : Set ℕ))
      exact Finset.measurableSet_biInter S fun i hi ↦
        (Finset.measurable_sum (A i) (f := fun k (y : ℕ → E) ↦ y k) fun k hk ↦
          TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun k (y : ℕ → E) ↦ y k) (S := ⋃ i ∈ S, (A i : Set ℕ)) (mem_biUnion hi hk))
          (hB i (Finset.mem_insert_of_mem hi))
    have hlaw_a :
        Q {y : ℕ → E | (∑ k ∈ A a, y k) ∈ B a} = (η.convolutionPower (A a).card) (B a) := by
      have hlaw := hindQ.hasLaw_finset_sum_convolutionPower
        (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ η) k).hasLaw) (A a)
      have hm_sum : Measurable (∑ i ∈ A a, fun x : ℕ → E ↦ x i) := by
        simpa only [Finset.sum_fn] using Finset.measurable_sum (A a) fun k _ ↦ measurable_pi_apply k
      rw [← hlaw.map_eq, Measure.map_apply hm_sum (hB a (Finset.mem_insert_self _ _))]
      congr 1; ext y; simp [Finset.sum_apply]
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (Indep_iff _ _ _).mp hInd _ _ hm1 hm2, hlaw_a,
      ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)]

private lemma prod_inter_compoundPoisson_increments {E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    (η : Measure E) [IsProbabilityMeasure η] (r : ℝ≥0) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (S : Finset ℕ) (B : ℕ → Set E) (hB : ∀ i ∈ S, MeasurableSet (B i)) :
    (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η))
        (⋂ i ∈ S, (fun ω ↦ compoundPoissonLevyProcess r (t (i + 1)) ω -
          compoundPoissonLevyProcess r (t i) ω) ⁻¹' B i) =
      ∏ i ∈ S, TauCeti.Probability.compoundPoissonMeasure (r * (t (i + 1) - t i)) η (B i) := by
  classical
  let Q := Measure.infinitePi fun _ : ℕ ↦ η
  have hE_m : MeasurableSet (⋂ i ∈ S, (fun ω : (ℕ → ℝ≥0) × (ℕ → E) ↦
      compoundPoissonLevyProcess r (t (i + 1)) ω -
        compoundPoissonLevyProcess r (t i) ω) ⁻¹' B i) :=
    Finset.measurableSet_biInter S fun i hi ↦
      ((measurable_compoundPoissonLevyProcess r _).sub
        (measurable_compoundPoissonLevyProcess r _)) (hB i hi)
  rw [Measure.prod_apply hE_m]
  have hfiber : ∀ w : ℕ → ℝ≥0,
      Q (Prod.mk w ⁻¹' ⋂ i ∈ S, (fun ω : (ℕ → ℝ≥0) × (ℕ → E) ↦
        compoundPoissonLevyProcess r (t (i + 1)) ω -
          compoundPoissonLevyProcess r (t i) ω) ⁻¹' B i) =
      ∏ i ∈ S, (η.convolutionPower
        (poissonCountingProcess r (t (i + 1)) w - poissonCountingProcess r (t i) w)) (B i) := by
    intro w
    let N := fun i ↦ poissonCountingProcess r (t i) w
    let A : ℕ → Finset ℕ := fun i ↦ Finset.Ico (N i) (N (i + 1))
    have hN_mono : Monotone N := fun i j hij ↦ monotone_poissonCountingProcess r w (ht hij)
    have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (Finset.Ico_disjoint_Ico_consecutive (N i) (N (i + 1)) (N (j + 1))).mono le_rfl
          (Finset.Ico_subset_Ico (hN_mono (Nat.succ_le_of_lt h)) le_rfl)
      · exact ((Finset.Ico_disjoint_Ico_consecutive (N j) (N (j + 1)) (N (i + 1))).mono le_rfl
          (Finset.Ico_subset_Ico (hN_mono (Nat.succ_le_of_lt h)) le_rfl)).symm
    have hset : Prod.mk w ⁻¹' ⋂ i ∈ S, (fun ω : (ℕ → ℝ≥0) × (ℕ → E) ↦
        compoundPoissonLevyProcess r (t (i + 1)) ω -
          compoundPoissonLevyProcess r (t i) ω) ⁻¹' B i =
        ⋂ i ∈ S, {y : ℕ → E | (∑ k ∈ A i, y k) ∈ B i} := by
      ext y; simp only [mem_preimage, mem_iInter, mem_ofPred_eq]
      refine forall₂_congr fun i _ ↦ ?_
      have hle : N i ≤ N (i + 1) := hN_mono (Nat.le_succ i)
      have hsum : compoundPoissonLevyProcess r (t (i + 1)) (w, y) -
          compoundPoissonLevyProcess r (t i) (w, y) = ∑ k ∈ A i, y k := by
        rw [compoundPoissonLevyProcess_def, compoundPoissonLevyProcess_def,
          Real.toNNReal_coe, Real.toNNReal_coe]
        change (∑ k ∈ Finset.range (N (i + 1)), y k) - ∑ k ∈ Finset.range (N i), y k =
          ∑ k ∈ Finset.Ico (N i) (N (i + 1)), y k
        rw [← Finset.sum_range_add_sum_Ico y hle, add_sub_cancel_left]
      rw [hsum]
    rw [hset, measure_inter_finset_sum_infinitePi η hA_disj S B hB]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_Ico]
  rw [lintegral_congr hfiber]
  have hindN := (hasIndepIncrements_poissonCountingProcess r).nat ht
  have hm_sub : ∀ i, Measurable (fun w ↦ poissonCountingProcess r (t (i + 1)) w -
      poissonCountingProcess r (t i) w) := fun i ↦
    (measurable_poissonCountingProcess r _).sub (measurable_poissonCountingProcess r _)
  let f : ℕ → (ℕ → ℝ≥0) → ℝ≥0∞ := fun i w ↦
    (η.convolutionPower (poissonCountingProcess r (t (i + 1)) w -
      poissonCountingProcess r (t i) w)) (B i)
  have hf_ind : iIndepFun f unitExpSeqLaw :=
    hindN.comp (fun i n ↦ (η.convolutionPower n) (B i)) (fun _ ↦ measurable_from_top)
  have hf_m : ∀ i, Measurable (f i) := fun i ↦
    (measurable_from_top : Measurable fun n : ℕ ↦ (η.convolutionPower n) (B i)).comp (hm_sub i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S f hf_ind hf_m]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlaw : HasLaw (fun w ↦ poissonCountingProcess r (t (i + 1)) w -
      poissonCountingProcess r (t i) w)
      (poissonMeasure (r * (t (i + 1) - t i))) unitExpSeqLaw :=
    hasLaw_poissonCountingProcess_sub r (ht (Nat.le_succ i))
  rw [TauCeti.Probability.compoundPoissonMeasure_apply, ← hlaw.map_eq,
    lintegral_map (f := fun n ↦ (η.convolutionPower n) (B i)) measurable_from_top (hm_sub i)]

private lemma tendsto_measure_poissonCountingProcess_ne (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℝ ↦ unitExpSeqLaw
      {w | poissonCountingProcess r s.toNNReal w ≠ poissonCountingProcess r t.toNNReal w})
      (𝓝[Ici 0] t) (𝓝 0) := by
  have hle : ∀ s ∈ Ici (0 : ℝ), unitExpSeqLaw
      {w | poissonCountingProcess r s.toNNReal w ≠ poissonCountingProcess r t.toNNReal w} ≤
      1 - ENNReal.ofReal (Real.exp (-(r : ℝ) * |s - t|)) := fun s hs ↦ by
    rcases le_total t s with hts | hst
    · have hsub_nn : t.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hts
      have hset : {w | poissonCountingProcess r s.toNNReal w ≠
          poissonCountingProcess r t.toNNReal w} =
          {w | poissonCountingProcess r s.toNNReal w -
            poissonCountingProcess r t.toNNReal w = 0}ᶜ := by
        ext w; simp only [mem_ofPred_eq, mem_compl_iff, ne_eq]
        have hmo := monotone_poissonCountingProcess r w hsub_nn
        dsimp only at hmo; omega
      have hm : MeasurableSet
          {w | poissonCountingProcess r s.toNNReal w -
            poissonCountingProcess r t.toNNReal w = 0} :=
        ((measurable_poissonCountingProcess r _).sub
          (measurable_poissonCountingProcess r _)) (measurableSet_singleton 0)
      rw [hset, measure_compl hm (measure_ne_top _ _), measure_univ]
      have hlaw := hasLaw_poissonCountingProcess_sub r hsub_nn
      have h0 : unitExpSeqLaw {w | poissonCountingProcess r s.toNNReal w -
          poissonCountingProcess r t.toNNReal w = 0} =
          ENNReal.ofReal (Real.exp (-(r : ℝ) * |s - t|)) := by
        let g : (ℕ → ℝ≥0) → ℕ :=
          fun w ↦ poissonCountingProcess r s.toNNReal w - poissonCountingProcess r t.toNNReal w
        have hgm : Measurable g :=
          (measurable_poissonCountingProcess r s.toNNReal).sub
            (measurable_poissonCountingProcess r t.toNNReal)
        change unitExpSeqLaw (g ⁻¹' {0}) = _
        rw [← Measure.map_apply hgm (measurableSet_singleton 0), hlaw.map_eq,
          poissonMeasure_singleton]
        simp [abs_of_nonneg (sub_nonneg.mpr hts), NNReal.coe_sub hsub_nn,
          Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (mem_Ici.mp hs)]
      rw [h0]
    · have hsub_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
      have hset : {w | poissonCountingProcess r s.toNNReal w ≠
          poissonCountingProcess r t.toNNReal w} =
          {w | poissonCountingProcess r t.toNNReal w -
            poissonCountingProcess r s.toNNReal w = 0}ᶜ := by
        ext w; simp only [mem_ofPred_eq, mem_compl_iff, ne_eq]
        have hmo := monotone_poissonCountingProcess r w hsub_nn
        dsimp only at hmo; omega
      have hm : MeasurableSet
          {w | poissonCountingProcess r t.toNNReal w -
            poissonCountingProcess r s.toNNReal w = 0} :=
        ((measurable_poissonCountingProcess r _).sub
          (measurable_poissonCountingProcess r _)) (measurableSet_singleton 0)
      rw [hset, measure_compl hm (measure_ne_top _ _), measure_univ]
      have hlaw := hasLaw_poissonCountingProcess_sub r hsub_nn
      have h0 : unitExpSeqLaw {w | poissonCountingProcess r t.toNNReal w -
          poissonCountingProcess r s.toNNReal w = 0} =
          ENNReal.ofReal (Real.exp (-(r : ℝ) * |s - t|)) := by
        let g : (ℕ → ℝ≥0) → ℕ :=
          fun w ↦ poissonCountingProcess r t.toNNReal w - poissonCountingProcess r s.toNNReal w
        have hgm : Measurable g :=
          (measurable_poissonCountingProcess r t.toNNReal).sub
            (measurable_poissonCountingProcess r s.toNNReal)
        change unitExpSeqLaw (g ⁻¹' {0}) = _
        rw [← Measure.map_apply hgm (measurableSet_singleton 0), hlaw.map_eq,
          poissonMeasure_singleton]
        simp [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, NNReal.coe_sub hsub_nn,
          Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (mem_Ici.mp hs)]
      rw [h0]
  have hlim : Tendsto (fun s : ℝ ↦ 1 - ENNReal.ofReal (Real.exp (-(r : ℝ) * |s - t|)))
      (𝓝[Ici 0] t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ ↦ Real.exp (-(r : ℝ) * |s - t|) := by fun_prop
    have ht0 : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-(r : ℝ) * |s - t|)))
        (𝓝[Ici 0] t) (𝓝 1) := by
      have ht1 := ((ENNReal.continuous_ofReal.comp hc).continuousWithinAt
        (s := Ici (0 : ℝ)) (x := t)).tendsto
      simpa only [Function.comp_def, sub_self, abs_zero, mul_zero, Real.exp_zero,
        ENNReal.ofReal_one] using ht1
    simpa only [tsub_self] using
      ENNReal.Tendsto.sub tendsto_const_nhds ht0 (Or.inl ENNReal.one_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hle)

private lemma hasLaw_compoundPoissonLevyProcess {E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableSub₂ E] (η : Measure E)
    [IsProbabilityMeasure η] (r t : ℝ≥0) :
    HasLaw (compoundPoissonLevyProcess r t) (TauCeti.Probability.compoundPoissonMeasure (r * t) η)
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η)) := by
  refine ⟨(measurable_compoundPoissonLevyProcess r t).aemeasurable, ?_⟩
  let u : ℕ → ℝ≥0 | 0 => 0 | _ => t
  have hu : Monotone u := fun i j hij ↦ by cases i <;> cases j <;> simp_all [u]
  ext B hB
  rw [Measure.map_apply (measurable_compoundPoissonLevyProcess r _) hB]
  have h1 := prod_inter_compoundPoisson_increments η r hu {0} (fun _ ↦ B) (fun _ _ ↦ hB)
  simpa only [Finset.set_biInter_singleton, Finset.prod_singleton, u, NNReal.coe_zero,
    compoundPoissonLevyProcess_zero_time, sub_zero, tsub_zero] using h1

/-- `compoundPoissonLevyProcess r` under `unitExpSeqLaw × infinitePi η` is a càdlàg Lévy
process. -/
theorem compoundPoissonLevyProcess_isLevy {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (η : Measure E) [IsProbabilityMeasure η]
    (r : ℝ≥0) :
    IsLevyProcess (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η))
      (compoundPoissonLevyProcess r) := by
  let P := unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hm_sub : ∀ a b : ℝ, Measurable (fun ω : (ℕ → ℝ≥0) × (ℕ → E) ↦
      compoundPoissonLevyProcess r a ω - compoundPoissonLevyProcess r b ω) := fun a b ↦
    (measurable_compoundPoissonLevyProcess r a).sub (measurable_compoundPoissonLevyProcess r b)
  have hlaw_sub : ∀ {s t : ℝ≥0}, s ≤ t →
      P.map (fun ω ↦ compoundPoissonLevyProcess r t ω - compoundPoissonLevyProcess r s ω) =
        TauCeti.Probability.compoundPoissonMeasure (r * (t - s)) η := fun {s t} hst ↦ by
    let u : ℕ → ℝ≥0 | 0 => s | _ => t
    have hu : Monotone u := fun i j hij ↦ by cases i <;> cases j <;> simp_all [u]
    ext B hB
    rw [Measure.map_apply (hm_sub _ _) hB]
    simpa only [Finset.set_biInter_singleton, Finset.prod_singleton, u] using
      prod_inter_compoundPoisson_increments η r hu {0} (fun _ ↦ B) (fun _ _ ↦ hB)
  have hlaw_t : ∀ t : ℝ≥0,
      P.map (compoundPoissonLevyProcess r t) =
        TauCeti.Probability.compoundPoissonMeasure (r * t) η :=
    fun t ↦ (hasLaw_compoundPoissonLevyProcess η r t).map_eq
  refine ⟨⟨hP_prob, fun t _ ↦ measurable_compoundPoissonLevyProcess r t,
    ae_of_all _ (compoundPoissonLevyProcess_zero_time r), ?_, fun s t hs hst ↦ ?_,
    fun t ht ε hε ↦ ?_⟩, isCadlag_compoundPoissonLevyProcess r,
    compoundPoissonLevyProcess_zero_time r⟩
  · rw [hasIndepIncrements_iff_nat]
    intro t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    have h1 := prod_inter_compoundPoisson_increments η r ht S B fun i hi ↦ hB i hi
    refine h1.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
    rw [← hlaw_sub (ht (Nat.le_succ i)), Measure.map_apply (hm_sub _ _) (hB i hi)]
  · let s' : ℝ≥0 := s.toNNReal; let t' : ℝ≥0 := t.toNNReal
    have hs' : (s' : ℝ) = s := Real.coe_toNNReal s hs
    have ht' : (t' : ℝ) = t := Real.coe_toNNReal t (hs.trans hst)
    have hst' : s' ≤ t' := Real.toNNReal_le_toNNReal hst
    have hdiff : ((t' - s' : ℝ≥0) : ℝ) = t - s := by rw [NNReal.coe_sub hst', ht', hs']
    simpa only [hs', ht', hdiff] using (hlaw_sub hst').trans (hlaw_t (t' - s')).symm
  · have hsub : ∀ s : ℝ, P {ω | ε < ‖compoundPoissonLevyProcess r s ω -
        compoundPoissonLevyProcess r t ω‖} ≤ unitExpSeqLaw
        {w | poissonCountingProcess r s.toNNReal w ≠ poissonCountingProcess r t.toNNReal w} :=
      fun s ↦ by
        let A : Set (ℕ → ℝ≥0) :=
          {w | poissonCountingProcess r s.toNNReal w ≠ poissonCountingProcess r t.toNNReal w}
        have hle_set : {ω : (ℕ → ℝ≥0) × (ℕ → E) | ε < ‖compoundPoissonLevyProcess r s ω -
            compoundPoissonLevyProcess r t ω‖} ⊆ Prod.fst ⁻¹' A := by
          intro ω hω
          change poissonCountingProcess r s.toNNReal ω.1 ≠
            poissonCountingProcess r t.toNNReal ω.1
          intro heq
          change ε < ‖compoundPoissonLevyProcess r s ω - compoundPoissonLevyProcess r t ω‖ at hω
          rw [compoundPoissonLevyProcess_def, compoundPoissonLevyProcess_def, heq, sub_self,
            norm_zero] at hω
          exact absurd hω (not_lt_of_ge hε.le)
        have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ℕ → E)) := by ext ω; simp [A]
        refine (measure_mono hle_set).trans ?_
        rw [hpre]
        change (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η)) (A ×ˢ Set.univ) ≤
          unitExpSeqLaw A
        rw [Measure.prod_prod, measure_univ, mul_one]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_poissonCountingProcess_ne r ht) (fun _ ↦ zero_le) hsub

/-- Characteristic function of `compoundPoissonLevyProcess r` at time `t ≥ 0`:
`φ_{X_t}(u) = exp (r t (φ_η(u) - 1))`. -/
theorem compoundPoissonLevyProcess_charFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (η : Measure E) [IsProbabilityMeasure η] (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (u : E) :
    charFun ((unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η)).map
      (compoundPoissonLevyProcess r t)) u =
      Complex.exp (((r : ℝ) : ℂ) * (t : ℂ) * (charFun η u - 1)) := by
  have ht_eq : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  rw [← ht_eq, (hasLaw_compoundPoissonLevyProcess η r t.toNNReal).map_eq,
    TauCeti.Probability.charFun_compoundPoissonMeasure, NNReal.coe_mul, ht_eq]
  push_cast; ring_nf

/-- Every `compoundPoissonLevyProcess r` on `EuclideanSpace ℝ (Fin d)` admits a unique
Lévy characteristic triplet realizing it as an `IsLevyTripletProcess`. -/
theorem compoundPoissonLevyProcess_isLevyTripletProcess {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η] (r : ℝ≥0) :
    ∃! τ : LevyTriplet d, IsLevyTripletProcess τ
      (fun s : ℝ≥0 ↦ compoundPoissonLevyProcess r (s : ℝ))
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ η)) :=
  isLevyTripletProcess_of_isLevyProcess (compoundPoissonLevyProcess_isLevy η r)

end CompoundPoissonProcess

/-! ### Section 2: Canonical Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Rescaling a càdlàg path on `[0, ∞)` by a nonnegative rate `c : ℝ≥0` yields a càdlàg
function on `[0, 1]`. -/
theorem isCadlagOnIcc_of_isCadlag_nnreal_mul {f : ℝ → ℝ}
    (hf : IsCadlag fun t : ℝ≥0 ↦ f (t : ℝ)) (c : ℝ≥0) :
    IsCadlagOnIcc fun t : I ↦ f ((c : ℝ) * (t : ℝ)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [NNReal.coe_zero, zero_mul]
    exact isCadlagOnIcc_const (f 0)
  · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc
    let φ : I → ℝ≥0 := fun t ↦ c * (t : ℝ).toNNReal
    have hφ_coe : ((↑) ∘ φ : I → ℝ) = fun t : I ↦ (c : ℝ) * (t : ℝ) := funext fun t ↦ by
      simp [φ, Real.coe_toNNReal _ t.property.1]
    have hφ_cont : Continuous φ := NNReal.isEmbedding_coe.isInducing.continuous_iff.mpr
      (hφ_coe ▸ continuous_const.mul continuous_subtypeVal)
    have hφ_mono : StrictMono φ := fun s t hst ↦ by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul,
        Real.coe_toNNReal _ s.property.1, Real.coe_toNNReal _ t.property.1]
      exact mul_lt_mul_of_pos_left hst (NNReal.coe_pos.mpr hc_pos)
    have hcomp : (fun t : I ↦ f ((c : ℝ) * (t : ℝ))) = (fun u : ℝ≥0 ↦ f (u : ℝ)) ∘ φ :=
      funext fun t ↦ by simp [φ, Real.coe_toNNReal _ t.property.1]
    rw [hcomp]
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have htend : Tendsto φ (𝓝[>] t) (𝓝[>] (φ t)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hs ↦ hφ_mono hs)
      exact (hf.isRightContinuous (φ t)).tendsto.comp htend
    · obtain ⟨L, hL⟩ := hf.tendsto_nhdsLT (φ t)
      have htend : Tendsto φ (𝓝[<] t) (𝓝[<] (φ t)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hs ↦ hφ_mono hs)
      exact ⟨L, hL.comp htend⟩

private lemma measurable_skorokhodD01_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → SkorokhodD01} (h : ∀ t : I, Measurable (fun ω ↦ X ω t)) : Measurable X := by
  change Measurable[inferInstance, inferInstance] X
  rw [measurable_iff_comap_le, SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by rw [MeasurableSpace.comap_comp]; exact (h t).comap_le

/-- Canonical path-space realization of the unit-rate Poisson process on `[0, 1]` in
`SkorokhodD01`. -/
def unitPoissonD01 (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  ⟨fun t : I ↦ unitPoissonProcess (t : ℝ) ω,
    (funext fun t : I ↦ congrArg (unitPoissonProcess · ω)
      ((congrArg (· * (t : ℝ)) NNReal.coe_one).trans (one_mul (t : ℝ)))) ▸
      isCadlagOnIcc_of_isCadlag_nnreal_mul (f := fun t ↦ unitPoissonProcess t ω)
        (isUnitPoissonProcess_unitPoissonProcess.isCadlag ω) 1⟩

/-- Definitional characterization of `unitPoissonD01`. -/
theorem unitPoissonD01_def (ω : Measure (ℝ × ℝ)) :
    (unitPoissonD01 ω : I → ℝ) = fun t : I ↦ unitPoissonProcess (t : ℝ) ω := by rfl

/-- Pointwise evaluation of `unitPoissonD01`. -/
@[simp, grind =]
theorem unitPoissonD01_apply (ω : Measure (ℝ × ℝ)) (t : I) :
    unitPoissonD01 ω t = unitPoissonProcess (t : ℝ) ω :=
  congrFun (unitPoissonD01_def ω) t

/-- The canonical `SkorokhodD01`-valued unit-rate Poisson path `unitPoissonD01` is Borel
measurable. -/
@[fun_prop]
theorem measurable_unitPoissonD01 : Measurable unitPoissonD01 :=
  measurable_skorokhodD01_of_eval fun t ↦
    isUnitPoissonProcess_unitPoissonProcess.isLevyProcess.measurable_eval t.property.1

/-- The real-valued rate-`r` Poisson counting process under `unitExpSeqLaw` is a càdlàg
Lévy process. -/
theorem isLevyProcess_poissonCountingProcess (r : ℝ≥0) :
    IsLevyProcess unitExpSeqLaw (fun t ω ↦ (poissonCountingProcess r t.toNNReal ω : ℝ)) := by
  have hm : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable (fun ω ↦ (poissonCountingProcess r t.toNNReal ω : ℝ)) := fun t _ ↦
    measurable_from_top.comp (measurable_poissonCountingProcess r t.toNNReal)
  have h0 : ∀ ω, (poissonCountingProcess r (0 : ℝ).toNNReal ω : ℝ) = 0 := fun ω ↦ by simp
  refine ⟨⟨inferInstance, hm, ae_of_all _ h0, ?_, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    fun ω ↦ ?_, h0⟩
  · rw [hasIndepIncrements_iff_nat]
    intro t ht
    have hind := ((hasIndepIncrements_poissonCountingProcess r).nat ht).comp
      (fun (_ : ℕ) (n : ℕ) ↦ (n : ℝ)) (fun _ ↦ measurable_from_top)
    refine hind.congr fun i ↦ ae_of_all _ fun ω ↦ ?_
    simp only [Function.comp_apply, Real.toNNReal_coe]
    exact Nat.cast_sub (monotone_poissonCountingProcess r ω (ht (Nat.le_succ i)))
  · have hst' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
    have hdiff : t.toNNReal - s.toNNReal = (t - s).toNNReal := by
      apply NNReal.coe_inj.mp
      rw [NNReal.coe_sub hst', Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst),
        Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)]
    have hfun_sub : (fun ω ↦ (poissonCountingProcess r t.toNNReal ω : ℝ) -
        (poissonCountingProcess r s.toNNReal ω : ℝ)) =
        (Nat.cast : ℕ → ℝ) ∘
          (fun ω ↦ poissonCountingProcess r t.toNNReal ω -
            poissonCountingProcess r s.toNNReal ω) := funext fun ω ↦ by
      simp only [Function.comp_apply]
      exact (Nat.cast_sub (monotone_poissonCountingProcess r ω hst')).symm
    have hfun_diff : (fun ω ↦ (poissonCountingProcess r (t - s).toNNReal ω : ℝ)) =
        (Nat.cast : ℕ → ℝ) ∘ poissonCountingProcess r (t - s).toNNReal := rfl
    have hm_sub : Measurable (fun ω ↦ poissonCountingProcess r t.toNNReal ω -
        poissonCountingProcess r s.toNNReal ω) :=
      (measurable_poissonCountingProcess r _).sub (measurable_poissonCountingProcess r _)
    dsimp only
    rw [hfun_sub, hfun_diff,
      ← Measure.map_map measurable_from_top hm_sub,
      ← Measure.map_map measurable_from_top (measurable_poissonCountingProcess r _),
      (hasLaw_poissonCountingProcess_sub r hst').map_eq,
      (hasLaw_poissonCountingProcess r (t - s).toNNReal).map_eq, hdiff]
  · have hsub : ∀ s : ℝ, unitExpSeqLaw
        {ω | ε < ‖(poissonCountingProcess r s.toNNReal ω : ℝ) -
          (poissonCountingProcess r t.toNNReal ω : ℝ)‖} ≤
        unitExpSeqLaw
          {w | poissonCountingProcess r s.toNNReal w ≠ poissonCountingProcess r t.toNNReal w} :=
      fun s ↦ measure_mono fun ω hω ↦ by
        change poissonCountingProcess r s.toNNReal ω ≠ poissonCountingProcess r t.toNNReal ω
        intro heq
        change ε < ‖(poissonCountingProcess r s.toNNReal ω : ℝ) -
          (poissonCountingProcess r t.toNNReal ω : ℝ)‖ at hω
        rw [heq, sub_self, norm_zero] at hω
        exact absurd hω (not_lt_of_ge hε.le)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_poissonCountingProcess_ne r ht) (fun _ ↦ zero_le) hsub
  · simp only [Real.toNNReal_coe]
    change IsCadlag ((Nat.cast : ℕ → ℝ) ∘ fun t : ℝ≥0 ↦ poissonCountingProcess r t ω)
    exact (isCadlag_poissonCountingProcess r ω).continuous_comp continuous_of_discreteTopology

/-- Positive tightness witness on `SkorokhodD01`: the laws of the diffusively scaled unit-rate
Poisson processes `t ↦ N(n t) / n` converge weakly to the deterministic identity path and hence
form a tight family of probability measures. -/
theorem isTightMeasureSet_scaled_unitPoissonD01 :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw).map
        fun ω ↦ (1 / (n : ℝ)) •
          (⟨fun t : I ↦ unitPoissonProcess (((n : ℝ≥0) : ℝ) * (t : ℝ)) ω,
            isCadlagOnIcc_of_isCadlag_nnreal_mul (f := fun t ↦ unitPoissonProcess t ω)
              (unitPoissonProcess_def.symm ▸
                (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1.2.1 ω)
              n⟩ : SkorokhodD01)) := by
  let Q := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hQ : IsProbabilityMeasure Q := isUnitPoissonProcess_unitPoissonProcess.isProbabilityMeasure
  let X : ℕ → Measure (ℝ × ℝ) → SkorokhodD01 := fun n ω ↦
    (1 / (n : ℝ)) •
      (⟨fun t : I ↦ unitPoissonProcess (((n : ℝ≥0) : ℝ) * (t : ℝ)) ω,
        isCadlagOnIcc_of_isCadlag_nnreal_mul (f := fun t ↦ unitPoissonProcess t ω)
          (isUnitPoissonProcess_unitPoissonProcess.isCadlag ω) n⟩ : SkorokhodD01)
  have hXm : ∀ n, Measurable (X n) := fun n ↦
    measurable_skorokhodD01_of_eval fun t ↦ by
      have ht_nn : 0 ≤ (((n : ℝ≥0) : ℝ) * (t : ℝ)) := mul_nonneg (NNReal.coe_nonneg _) t.property.1
      simpa only [X, SkorokhodD01.smul_apply, SkorokhodD01.mk_apply, smul_eq_mul] using
        (isUnitPoissonProcess_unitPoissonProcess.isLevyProcess.measurable_eval ht_nn).const_mul
          (1 / (n : ℝ))
  let id01 : SkorokhodD01 := SkorokhodD01.ofContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  let Z : Measure (ℝ × ℝ) → SkorokhodD01 := fun _ ↦ id01
  have hae : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [isUnitPoissonProcess_unitPoissonProcess.ae_tendstoUniformlyOn_scaled]
      with ω hω
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hω 1 zero_le_one)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (hunif (ε / 2) (half_pos hε)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    refine (dist_le_sup_abs (X n ω) id01 (half_pos hε).le fun t ↦ ?_).trans_lt (half_lt_self hε)
    have hpt := hN n hn (t : ℝ) t.property
    rw [Real.dist_eq, abs_sub_comm] at hpt
    have hval : X n ω t - id01 t =
        unitPoissonProcess ((n : ℝ) * (t : ℝ)) ω / (n : ℝ) - (t : ℝ) := by
      simp only [X, id01, SkorokhodD01.smul_apply, SkorokhodD01.mk_apply,
        SkorokhodD01.ofContinuous_apply, ContinuousMap.coe_mk, NNReal.coe_natCast, smul_eq_mul,
        one_div, inv_mul_eq_div]
    rw [hval]
    exact hpt.le
  have htend := (MeasureTheory.tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (hXm n).aemeasurable) measurable_const.aemeasurable hae).tendsto
  have htight : IsTightMeasureSet (Set.range fun n ↦ Q.map (X n)) := by
    simpa only [Measure.coe_toProbabilityMeasure] using
      TauCeti.isTightMeasureSet_range_of_tendsto htend
  exact htight

/-- Negative tightness witness: deterministic scaled indicators `n • 1_{[1/2, 1]}` have zero
step modulus for `δ < 1/2`, yet fail tightness in `SkorokhodD01` because their time-`1`
evaluations diverge. -/
theorem not_isTightMeasureSet_scaled_indicator_half :
    ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦ Measure.dirac
      ((n : ℝ) • (⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0,
        isCadlagOnIcc_indicator_Ici_half⟩ : SkorokhodD01))) := by
  intro h
  let f₀ : SkorokhodD01 :=
    ⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0, isCadlagOnIcc_indicator_Ici_half⟩
  obtain ⟨K, hK_cpt, hK_le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h) (1 / 2) (by norm_num)
  have hmem : ∀ n : ℕ, (n : ℝ) • f₀ ∈ K := fun n ↦ by
    by_contra hnot
    have h1 := hK_le (Measure.dirac ((n : ℝ) • f₀)) (Set.mem_range_self n)
    rw [Measure.dirac_apply' _ hK_cpt.measurableSet.compl,
      Set.indicator_of_mem hnot, Pi.one_apply] at h1
    norm_num at h1
  obtain ⟨M, hM⟩ := (hK_cpt.image continuous_eval_one).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : (n : ℝ) ≤ M := by
    have h1 : (((n : ℝ) • f₀) 1) ≤ M := hM ⟨(n : ℝ) • f₀, hmem n, rfl⟩
    norm_num [f₀] at h1
    exact h1
  linarith

private lemma exists_mem_Ico_of_partition {k : ℕ} {t : Fin (k + 2) → I}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) {s : I} (hs : s < 1) :
    ∃ j : Fin (k + 1), t j.castSucc ≤ s ∧ s < t j.succ := by
  let S := Finset.univ.filter fun i : Fin (k + 2) ↦ t i ≤ s
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0.symm ▸ s.property.1⟩⟩
  let i := S.max' hSne
  have hi_le : t i ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hi_lt : i.val < k + 1 := by
    by_contra! hge
    have hi_last : i = Fin.last (k + 1) := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) hge)
    rw [hi_last, ht1] at hi_le; exact absurd (hi_le.trans_lt hs) (lt_irrefl _)
  refine ⟨⟨i.val, hi_lt⟩, hi_le, ?_⟩
  by_contra! hle
  exact absurd (Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (not_le.mpr (Nat.lt_succ_self i.val))

/-- Negative tightness witness: shrinking bumps `1_{[1/2, 1/2 + 1/(n+3))}` have uniformly
bounded 1D marginals in `[0, 1]`, yet fail tightness in `SkorokhodD01` because their
`skorokhodStepModulus` stays `1`. -/
theorem not_isTightMeasureSet_shrinking_bump :
    ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦ Measure.dirac
      (⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0,
        isCadlagOnIcc_indicator_Ici_half⟩ -
       ⟨fun t : I ↦ if (1 / 2 + 1 / ((n : ℝ) + 3)) ≤ (t : ℝ) then (1 : ℝ) else 0, by
          convert isCadlagOnIcc_flatRight (fun k ↦ if n + 5 ≤ k then (1 : ℝ) else 0)
            (2 * (n + 3)) using 1
          ext t
          have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 3) := by positivity
          have hne : ((n : ℝ) + 3) ≠ 0 := by positivity
          simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
            Nat.le_floor_iff (mul_nonneg hpos.le t.property.1)]
          congr 1; apply propext
          constructor <;> intro h <;> nlinarith [div_mul_cancel₀ (1 : ℝ) hne]⟩ :
        SkorokhodD01)) := by
  intro h
  let f : ℕ → SkorokhodD01 := fun n ↦
    ⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0,
      isCadlagOnIcc_indicator_Ici (1 / 2)⟩ -
    ⟨fun t : I ↦ if (1 / 2 + 1 / ((n : ℝ) + 3)) ≤ (t : ℝ) then (1 : ℝ) else 0,
      isCadlagOnIcc_indicator_Ici (1 / 2 + 1 / ((n : ℝ) + 3))⟩
  obtain ⟨K, hK_cpt, hK_le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h) (1 / 2) (by norm_num)
  have hfK : ∀ n : ℕ, f n ∈ K := fun n ↦ by
    by_contra hnot
    have h1 := hK_le (Measure.dirac (f n)) (Set.mem_range_self n)
    rw [Measure.dirac_apply' _ hK_cpt.measurableSet.compl,
      Set.indicator_of_mem hnot, Pi.one_apply] at h1
    norm_num at h1
  obtain ⟨δ, hδ0, hδ1, hmod⟩ :=
    exists_skorokhodStepModulus_lt_of_isCompact hK_cpt (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ0
  have hm3 : 1 / ((m : ℝ) + 3) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hm
  obtain ⟨k, t, ht0, ht1, hgap, hosc⟩ :=
    exists_partition_of_skorokhodStepModulus_lt hδ1 (hmod (f m) (hfK m))
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf_lt1 : half < 1 := by
    rw [← Subtype.coe_lt_coe]; change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_of_partition ht0 ht1 hhalf_lt1
  have hpos_gap : t j.castSucc < t j.succ := by
    rw [← Subtype.coe_lt_coe]; linarith [hgap j]
  have hf_lt : ∀ s : I, (s : ℝ) < 1 / 2 → f m s = 0 := fun s hs ↦ by
    have hs2 : ¬ (1 / 2 + 1 / ((m : ℝ) + 3)) ≤ (s : ℝ) :=
      not_le.mpr (hs.trans (lt_add_of_pos_right _ (by positivity)))
    dsimp only [f]
    rw [SkorokhodD01.sub_apply, SkorokhodD01.mk_apply, SkorokhodD01.mk_apply,
      ite_eq_right (not_le.mpr hs), ite_eq_right hs2, sub_zero]
  have hf_mid : ∀ s : I, 1 / 2 ≤ (s : ℝ) → (s : ℝ) < 1 / 2 + 1 / ((m : ℝ) + 3) → f m s = 1 :=
    fun s hs1 hs2 ↦ by
      dsimp only [f]
      rw [SkorokhodD01.sub_apply, SkorokhodD01.mk_apply, SkorokhodD01.mk_apply,
        ite_eq_left hs1, ite_eq_right (not_le.mpr hs2), sub_zero]
  have hf_ge : ∀ s : I, 1 / 2 + 1 / ((m : ℝ) + 3) ≤ (s : ℝ) → f m s = 0 := fun s hs ↦ by
    have hs1 : (1 / 2 : ℝ) ≤ (s : ℝ) := (le_add_of_nonneg_right (by positivity)).trans hs
    dsimp only [f]
    rw [SkorokhodD01.sub_apply, SkorokhodD01.mk_apply, SkorokhodD01.mk_apply,
      ite_eq_left hs1, ite_eq_left hs, sub_self]
  rcases lt_or_ge (t j.castSucc : ℝ) (1 / 2 : ℝ) with hlt | hge
  · have hbd := hosc j half (t j.castSucc) hj1 hj2 le_rfl hpos_gap
    rw [hf_mid half le_rfl (lt_add_of_pos_right _ (by positivity)),
      hf_lt (t j.castSucc) hlt] at hbd
    norm_num at hbd
  · have heq_half : (t j.castSucc : ℝ) = 1 / 2 :=
      le_antisymm (show (t j.castSucc : ℝ) ≤ 1 / 2 from hj1) hge
    have hm3_le : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    let b : I := ⟨1 / 2 + 1 / ((m : ℝ) + 3), by positivity, by linarith⟩
    have hb_ge : t j.castSucc ≤ b := by
      rw [← Subtype.coe_le_coe, heq_half]; exact le_add_of_nonneg_right (by positivity)
    have hb_lt : b < t j.succ := by
      rw [← Subtype.coe_lt_coe]; change 1 / 2 + 1 / ((m : ℝ) + 3) < (t j.succ : ℝ)
      linarith [hgap j]
    have hbd := hosc j (t j.castSucc) b le_rfl hpos_gap hb_ge hb_lt
    rw [hf_mid (t j.castSucc) hge (by rw [heq_half]; exact lt_add_of_pos_right _ (by positivity)),
      hf_ge b le_rfl] at hbd
    norm_num at hbd

/-- Negative sharpness witness: the deterministic càdlàg unit step process `t ↦ 1_{[1, ∞)}(t)`
vanishes at `0` and has independent increments, yet fails `IsLevyProcess` (violating stationary
increments). -/
theorem not_isLevyProcess_deterministic_step :
    ¬ IsLevyProcess (Measure.dirac (0 : ℝ)) (fun t _ ↦ if (1 : ℝ) ≤ t then (1 : ℝ) else 0) := by
  intro h
  have hstat := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)})
    (h.map_sub_eq zero_le_one (by norm_num : (1 : ℝ) ≤ 2))
  simp only [Measure.map_const, measure_univ, one_smul] at hstat
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0)] at hstat
  norm_num at hstat

end Witnesses

end ProbabilityTheory
