module

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Probability.Renewal.LadderDuality
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import TauCeti.Probability.BrownianMotion.NormalizedIncrements
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Discrete Persistence of Random Walks and Brownian Grid Inequalities

This module formalizes exact discrete persistence for symmetric atomless random walks via
Sparre Andersen / Feller combinatorial time-reversal duality, transfers it to finite-grid positivity
probabilities of pre-Brownian motion with sharp two-sided Wallis / Feller bounds, and proves the
Brownian grid-comparison inequalities (scaling, deletion, right translation, tail contraction, and
the $\tfrac{1}{2}$-tail lower bound) culminating in the non-equidistant grid upper bound:

1. **Random-walk positive persistence (`ProbabilityTheory.walkPositivePersistenceProb`,
   `ProbabilityTheory.walkPositivePersistenceProb_eq_centralBinomHalf`)**: for any symmetric,
   atomless (`NullSingletonClass`) Borel probability measure $\nu$ on $\mathbb{R}$,
   $\mathbf{P}_0(\forall k \in \{1, \dots, m\},\, S_k > 0) = \binom{2m}{m} / 4^m$ for all $m$.
2. **Pre-Brownian finite-grid persistence & Feller's bounds (`ProbabilityTheory.finiteGridPosProb`,
   `ProbabilityTheory.finiteGridNegProb`, `ProbabilityTheory.posGridProb`)**: equality of
   `finiteGridPosProb` and `finiteGridNegProb` across any `IsPreBrownianReal` process, exact
   evaluation `posGridProb_fin_succ` on $\{1, \dots, n\}$, and Feller's $n^{-1/2}$ bounds.
3. **Brownian grid transformations and maximum-gap reduction**: scaling invariance
   (`posGridProb_smul`), deletion/subgrid monotonicity (`posGridProb_le_comp`,
   `posGridProb_le_erase`), right translation (`posGridProb_le_add_const`), tail increment
   contraction (`posGridProb_le_contract_tail`), the $1/2$-tail inequality
   (`half_mul_posGridProb_tail_le`), and the non-equidistant upper bound
   (`posGridProb_le_unit_of_maxGap`, `posGridProb_le_unit_of_gridMaxGap`).
4. **Exact and sharpness witnesses**: exact grid comparison `3 / 8 < 1 / 2` on `![1, 2]` versus
   `![2]`, atomless sharpness on `Measure.dirac 0`, symmetry sharpness on `gaussianReal 1 1`, and an
   active canonical pre-Brownian witness.

## Main declarations

* `ProbabilityTheory.walkPositivePersistenceProb`,
  `ProbabilityTheory.walkPositivePersistenceProb_eq_centralBinomHalf`.
* `ProbabilityTheory.finiteGridPosProb`, `ProbabilityTheory.finiteGridNegProb`,
  `ProbabilityTheory.posGridProb`,
  `ProbabilityTheory.IsPreBrownianReal.finiteGridPosProb_eq_posGridProb`,
  `ProbabilityTheory.IsPreBrownianReal.finiteGridNegProb_eq_finiteGridPosProb`,
  `ProbabilityTheory.posGridProb_fin_succ`,
  `ProbabilityTheory.IsPreBrownianReal.finiteGridPosProb_fin_succ`,
  `ProbabilityTheory.inv_two_mul_sqrt_le_posGridProb_fin_succ`,
  `ProbabilityTheory.posGridProb_fin_succ_le_inv_sqrt`,
  `ProbabilityTheory.half_mul_rpow_le_posGridProb_fin_succ`,
  `ProbabilityTheory.posGridProb_fin_succ_le_rpow`.
* `ProbabilityTheory.posGridProb_smul`, `ProbabilityTheory.posGridProb_le_comp`,
  `ProbabilityTheory.posGridProb_le_of_range_subset`, `ProbabilityTheory.posGridProb_le_erase`,
  `ProbabilityTheory.posGridProb_le_add_const`, `ProbabilityTheory.posGridProb_le_contract_tail`,
  `ProbabilityTheory.half_mul_posGridProb_tail_le`, `ProbabilityTheory.gridMaxGap`,
  `ProbabilityTheory.posGridProb_le_unit_of_maxGap`,
  `ProbabilityTheory.posGridProb_le_unit_of_gridMaxGap`.
* `ProbabilityTheory.posGridProb_vec_one_two`, `ProbabilityTheory.posGridProb_vec_two`,
  `ProbabilityTheory.posGridProb_vec_one_two_lt_two`,
  `ProbabilityTheory.not_walkPositivePersistenceProb_eq_centralBinomHalf_dirac`,
  `ProbabilityTheory.not_walkPositivePersistenceProb_eq_centralBinomHalf_gaussian_drift`,
  `ProbabilityTheory.exists_canonical_preBrownian_persistence_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measurableSet_forall_pos {α : Type*} {mα : MeasurableSpace α} {ι : Type*}
    [Finite ι] {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) :
    MeasurableSet {x | ∀ i, 0 < f i x} := by
  have : Countable ι := Finite.to_countable
  have heq : {x | ∀ i, 0 < f i x} = ⋂ i, {x | 0 < f i x} := by ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hf i)

/-! ### 1. Discrete Random-Walk Persistence and Sparre Andersen / Feller Theorem -/

section DiscreteWalkPersistence

private def walkPersistPosEvent (m : ℕ) : Set WalkStepSpace :=
  {ω | ∀ k ∈ Finset.Icc 1 m, 0 < walkPartialSum k ω}

private lemma measurableSet_walkPersistPosEvent (m : ℕ) :
    MeasurableSet (walkPersistPosEvent m) := by
  have heq : walkPersistPosEvent m = ⋂ k ∈ Finset.Icc 1 m, {ω | 0 < walkPartialSum k ω} := by
    ext ω; simp [walkPersistPosEvent]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_lt measurable_const (measurable_walkPartialSum k)

/-- Exact $m$-step strict positive persistence probability
$\mathbf{P}_0(\forall k \in \{1, \dots, m\},\, S_k > 0)$ of a random walk with step law $\nu$. -/
noncomputable def walkPositivePersistenceProb (ν : Measure ℝ) (m : ℕ) : ℝ :=
  (walkStepLaw ν).real {ω | ∀ k ∈ Finset.Icc 1 m, 0 < walkPartialSum k ω}

/-- Definitional unfolding of `ProbabilityTheory.walkPositivePersistenceProb`. -/
theorem walkPositivePersistenceProb_def (ν : Measure ℝ) (m : ℕ) :
    walkPositivePersistenceProb ν m =
      (walkStepLaw ν).real {ω | ∀ k ∈ Finset.Icc 1 m, 0 < walkPartialSum k ω} := rfl

/-- At horizon $m = 0$, strict positive persistence holds vacuously with probability $1$. -/
@[simp, grind =]
theorem walkPositivePersistenceProb_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    walkPositivePersistenceProb ν 0 = 1 := by
  rw [walkPositivePersistenceProb_def]
  have h : {ω : WalkStepSpace | ∀ k ∈ Finset.Icc 1 0, 0 < walkPartialSum k ω} = Set.univ := by
    ext ω; simp
  rw [h, measureReal_def]; simp

/-- At horizon $m = 1$, strict positive persistence equals the first-step tail $\nu((0, \infty))$.
-/
@[simp]
theorem walkPositivePersistenceProb_one (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    walkPositivePersistenceProb ν 1 = ν.real (Ioi 0) := by
  rw [walkPositivePersistenceProb_def]
  have h : {ω : WalkStepSpace | ∀ k ∈ Finset.Icc 1 1, 0 < walkPartialSum k ω} =
      (fun ω : WalkStepSpace ↦ ω 0) ⁻¹' Ioi 0 := by
    ext ω; simp [Finset.Icc_self]
  rw [h, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi,
    (hasLaw_eval_walkStepLaw ν 0).map_eq]

/-- Random-walk positive persistence probabilities are nonnegative. -/
theorem walkPositivePersistenceProb_nonneg (ν : Measure ℝ) (m : ℕ) :
    0 ≤ walkPositivePersistenceProb ν m :=
  measureReal_nonneg

/-- Random-walk positive persistence probabilities are at most $1$ for any probability step law.
-/
theorem walkPositivePersistenceProb_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) :
    walkPositivePersistenceProb ν m ≤ 1 :=
  measureReal_le_one

/-- Strict positive persistence probability is antitone in the discrete horizon $m$. -/
theorem antitone_walkPositivePersistenceProb (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Antitone (walkPositivePersistenceProb ν) := fun _ b hab ↦
  measureReal_mono fun _ hω k hk ↦
    hω k (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2.trans hab⟩)

private lemma iIndepFun_walkStepLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun k (ω : WalkStepSpace) ↦ ω k) (walkStepLaw ν) := by
  rw [walkStepLaw_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma walkPartialSum_sub_of_lt {i j : ℕ} (hij : i < j) (ω : WalkStepSpace) :
    walkPartialSum j ω - walkPartialSum i ω = ω i + ∑ t ∈ Finset.Ico (i + 1) j, ω t := by
  rw [walkPartialSum_def, walkPartialSum_def, ← Finset.sum_range_add_sum_Ico ω hij.le,
    add_sub_cancel_left, Finset.sum_eq_sum_Ico_succ_bot hij]

private lemma ae_ne_walkPartialSum_of_lt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {i j : ℕ} (hij : i < j) :
    ∀ᵐ ω ∂(walkStepLaw ν), walkPartialSum i ω ≠ walkPartialSum j ω := by
  let P := walkStepLaw ν
  let X : WalkStepSpace → ℝ := fun ω ↦ ω i
  let Y : WalkStepSpace → ℝ := fun ω ↦ ∑ a : Finset.Ico (i + 1) j, ω a.val
  have hind_XY : IndepFun X Y P := by
    have hset := (iIndepFun_walkStepLaw ν).indepFun_finset {i} (Finset.Ico (i + 1) j)
      (Finset.disjoint_singleton_left.mpr (by simp)) fun k ↦ measurable_pi_apply k
    exact hset.comp (_mγ := inferInstance) (_mγ' := inferInstance)
      (φ := fun g ↦ g ⟨i, Finset.mem_singleton_self i⟩)
      (ψ := fun g ↦ ∑ a : Finset.Ico (i + 1) j, g a) (measurable_pi_apply _)
      (Finset.measurable_sum _ fun a _ ↦ measurable_pi_apply a)
  have hX_meas : Measurable X := measurable_pi_apply i
  have hY_meas : Measurable Y := Finset.measurable_sum _ fun a _ ↦ measurable_pi_apply a.val
  have hmap_prod : P.map (fun ω ↦ (Y ω, X ω)) = (P.map Y).prod ν := by
    rw [hind_XY.symm.map_prod_eq_prod_map_map hY_meas.aemeasurable hX_meas.aemeasurable,
      (hasLaw_eval_walkStepLaw ν i).map_eq]
  have hnull_eq : P {ω | X ω + Y ω = 0} = 0 := by
    have hpre : {ω : WalkStepSpace | X ω + Y ω = 0} =
        (fun ω ↦ (Y ω, X ω)) ⁻¹' {p : ℝ × ℝ | p.2 + p.1 = 0} := rfl
    have hmeas_S : MeasurableSet ({p : ℝ × ℝ | p.2 + p.1 = 0}) :=
      measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
    rw [hpre, ← Measure.map_apply (hY_meas.prodMk hX_meas) hmeas_S, hmap_prod,
      Measure.prod_apply hmeas_S]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (ν := ν) hmeas_S)).2 ?_
    filter_upwards with y
    have hsec : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.2 + p.1 = 0} = {-y} := by
      ext x; simp [eq_neg_iff_add_eq_zero]
    rw [hsec, measure_singleton, Pi.zero_apply]
  have hev : {ω : WalkStepSpace | walkPartialSum i ω = walkPartialSum j ω} =
      {ω : WalkStepSpace | X ω + Y ω = 0} := by
    ext ω
    have hsum : Y ω = ∑ t ∈ Finset.Ico (i + 1) j, ω t := Finset.sum_coe_sort _ ω
    have hsub := walkPartialSum_sub_of_lt hij ω
    rw [← hsum] at hsub
    simp only [mem_ofPred_eq, X]
    constructor <;> intro h <;> linarith
  rw [ae_iff]
  simpa [not_not, hev] using hnull_eq

private lemma ae_pairwise_ne_walkPartialSum (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (m : ℕ) :
    ∀ᵐ ω ∂(walkStepLaw ν), ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1), i ≠ j →
      walkPartialSum i ω ≠ walkPartialSum j ω := by
  have hpair : ∀ p : Fin (m + 1) × Fin (m + 1), ∀ᵐ ω ∂(walkStepLaw ν),
      p.1.val ≠ p.2.val → walkPartialSum p.1.val ω ≠ walkPartialSum p.2.val ω := fun ⟨i, j⟩ ↦ by
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · filter_upwards [ae_ne_walkPartialSum_of_lt ν hij] with ω hω _ using hω
    · exact ae_of_all _ fun _ hne ↦ False.elim (hne hij)
    · filter_upwards [ae_ne_walkPartialSum_of_lt ν hji] with ω hω _ heq using hω heq.symm
  filter_upwards [ae_all_iff.2 hpair] with ω hω i hi j hj hij
  rw [Finset.mem_range] at hi hj
  exact hω (⟨i, hi⟩, ⟨j, hj⟩) hij

private lemma walkPartialSum_add (k l : ℕ) (ω : WalkStepSpace) :
    walkPartialSum (k + l) ω = walkPartialSum k ω + walkPartialSum l (fun t ↦ ω (k + t)) := by
  rw [walkPartialSum_def, walkPartialSum_def, walkPartialSum_def, Finset.sum_range_add]

private lemma walkPartialSum_neg (n : ℕ) (ω : WalkStepSpace) :
    walkPartialSum n (fun t ↦ -ω t) = -walkPartialSum n ω := by
  simp [walkPartialSum_def, Finset.sum_neg_distrib]

private lemma measurePreserving_walkNeg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.neg = ν) :
    MeasurePreserving (fun (ω : WalkStepSpace) i ↦ -ω i) (walkStepLaw ν) (walkStepLaw ν) := by
  refine ⟨by rw [measurable_pi_iff]; exact fun i ↦ (measurable_pi_apply i).neg, ?_⟩
  rw [walkStepLaw_def, Measure.infinitePi_map_pi (fun _ : ℕ ↦ ν) fun _ ↦ measurable_neg]
  congr 1; funext _; simpa [Measure.neg_def] using hsymm

private lemma measurePreserving_walkShiftNeg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.neg = ν) (k : ℕ) :
    MeasurePreserving (fun (ω : WalkStepSpace) t ↦ -(ω (k + t)))
      (walkStepLaw ν) (walkStepLaw ν) := by
  have hshift : MeasurePreserving (fun (ω : WalkStepSpace) t ↦ ω (k + t))
      (walkStepLaw ν) (walkStepLaw ν) := by
    refine ⟨by rw [measurable_pi_iff]; exact fun t ↦ measurable_pi_apply (k + t), ?_⟩
    rw [walkStepLaw_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν) (add_right_injective k)
  exact (measurePreserving_walkNeg ν hsymm).comp hshift

private def walkArgmaxEvent (m k : ℕ) : Set WalkStepSpace :=
  {ω | ∀ j ∈ Finset.range (m + 1), j ≠ k → walkPartialSum j ω < walkPartialSum k ω}

private lemma measurableSet_walkArgmaxEvent (m k : ℕ) :
    MeasurableSet (walkArgmaxEvent m k) := by
  have heq : walkArgmaxEvent m k =
      ⋂ j ∈ Finset.range (m + 1), ⋂ (_ : j ≠ k),
        {ω | walkPartialSum j ω < walkPartialSum k ω} := by ext ω; simp [walkArgmaxEvent]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_walkPartialSum j) (measurable_walkPartialSum k)

private def prefixPeakEvent (k : ℕ) : Set WalkStepSpace :=
  {ω | ∀ j < k, walkPartialSum j ω < walkPartialSum k ω}

private lemma measurableSet_prefixPeakEvent (k : ℕ) : MeasurableSet (prefixPeakEvent k) := by
  have heq : prefixPeakEvent k =
      ⋂ j ∈ Finset.range k, {ω | walkPartialSum j ω < walkPartialSum k ω} := by
    ext ω; simp [prefixPeakEvent]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_lt (measurable_walkPartialSum j) (measurable_walkPartialSum k)

private def suffixDeclineEvent (k r : ℕ) : Set WalkStepSpace :=
  {ω | ∀ l ∈ Finset.Icc 1 r, walkPartialSum (k + l) ω < walkPartialSum k ω}

private lemma walkArgmaxEvent_eq_inter {m k : ℕ} (hkm : k ≤ m) :
    walkArgmaxEvent m k = prefixPeakEvent k ∩ suffixDeclineEvent k (m - k) := by
  ext ω
  simp only [walkArgmaxEvent, prefixPeakEvent, suffixDeclineEvent, mem_inter_iff, mem_ofPred_eq,
    Finset.mem_range, Finset.mem_Icc]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (by omega) hj.ne, fun l hl ↦ h (k + l) (by omega) (by omega)⟩,
    fun ⟨hpre, hsuf⟩ j hj hjk ↦ ?_⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hpre j hlt
  · simpa [Nat.add_sub_cancel' hgt.le] using hsuf (j - k) ⟨by omega, by omega⟩

private lemma walkStepLaw_prefixPeakEvent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.neg = ν) (k : ℕ) :
    walkStepLaw ν (prefixPeakEvent k) = walkStepLaw ν (walkPersistPosEvent k) := by
  let fneg : WalkStepSpace → WalkStepSpace := fun ω i ↦ -ω i
  have hneg := measurePreserving_walkNeg ν hsymm
  have hrev := measurePreserving_walkPrefixRev ν k
  have hpre_pos : fneg ⁻¹' walkPersistNegEvent k = walkPersistPosEvent k := by
    ext ω; simp [fneg, walkPersistPosEvent, walkPartialSum_neg]
  have hpre_peak : (walkPrefixRev k ∘ fneg) ⁻¹' walkPersistNegEvent k = prefixPeakEvent k := by
    ext ω
    rw [Set.preimage_comp, preimage_walkPrefixRev_walkPersistNegEvent]
    simp [fneg, prefixPeakEvent, walkPartialSum_neg]
  rw [← hpre_peak, (hrev.comp hneg).measure_preimage
    (measurableSet_walkPersistNegEvent k).nullMeasurableSet,
    ← hpre_pos, hneg.measure_preimage (measurableSet_walkPersistNegEvent k).nullMeasurableSet]

private lemma walkStepLaw_suffixDeclineEvent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.neg = ν) (k r : ℕ) :
    walkStepLaw ν (suffixDeclineEvent k r) = walkStepLaw ν (walkPersistPosEvent r) := by
  let f : WalkStepSpace → WalkStepSpace := fun ω t ↦ -(ω (k + t))
  have hpre : f ⁻¹' walkPersistPosEvent r = suffixDeclineEvent k r := by
    ext ω
    simp only [Set.mem_preimage, walkPersistPosEvent, suffixDeclineEvent, mem_ofPred_eq,
      Finset.mem_Icc, f, walkPartialSum_neg, walkPartialSum_add]
    constructor <;> intro h l hl <;> linarith [h l hl]
  rw [← hpre, (measurePreserving_walkShiftNeg ν hsymm k).measure_preimage
    (measurableSet_walkPersistPosEvent r).nullMeasurableSet]

private lemma walkStepLaw_real_walkArgmaxEvent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.neg = ν) {m k : ℕ} (hkm : k ≤ m) :
    (walkStepLaw ν).real (walkArgmaxEvent m k) =
      walkPositivePersistenceProb ν k * walkPositivePersistenceProb ν (m - k) := by
  have hind_LR := (iIndepFun_walkStepLaw ν).indepFun_set (Set.Iio k) (Set.Ici k)
    (Set.Iio_disjoint_Ici le_rfl) fun i ↦ measurable_pi_apply i
  let extL : (Set.Iio k → ℝ) → WalkStepSpace := fun g i ↦ if hi : i < k then g ⟨i, hi⟩ else 0
  let shiftR : (Set.Ici k → ℝ) → WalkStepSpace := fun g t ↦ -(g ⟨k + t, Nat.le_add_right k t⟩)
  have hmL : Measurable extL := measurable_pi_iff.2 fun i ↦ by
    by_cases hi : i < k
    · simp only [extL, hi, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [extL, hi, ↓reduceDIte]; exact measurable_const
  have hmR : Measurable shiftR := measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).neg
  have hpreL : (fun ω (i : Set.Iio k) ↦ ω i) ⁻¹' (extL ⁻¹' prefixPeakEvent k) =
      prefixPeakEvent k := by
    ext ω
    have hsum : ∀ j ≤ k, walkPartialSum j (extL fun i ↦ ω i) = walkPartialSum j ω := fun j hj ↦ by
      simp only [walkPartialSum_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < k := (Finset.mem_range.1 hi).trans_le hj
      simp [extL, hlt]
    simp only [Set.mem_preimage, prefixPeakEvent, mem_ofPred_eq]
    constructor <;> intro h j hj <;> simpa [hsum j hj.le, hsum k le_rfl] using h j hj
  have hpreR : (fun ω (i : Set.Ici k) ↦ ω i) ⁻¹' (shiftR ⁻¹' walkPersistPosEvent (m - k)) =
      suffixDeclineEvent k (m - k) := by
    ext ω
    simp only [Set.mem_preimage, walkPersistPosEvent, suffixDeclineEvent, mem_ofPred_eq,
      Finset.mem_Icc, shiftR, walkPartialSum_neg, walkPartialSum_add]
    constructor <;> intro h l hl <;> linarith [h l hl]
  have hmInter := hind_LR.measure_inter_preimage_eq_mul (extL ⁻¹' prefixPeakEvent k)
    (shiftR ⁻¹' walkPersistPosEvent (m - k)) (hmL (measurableSet_prefixPeakEvent k))
    (hmR (measurableSet_walkPersistPosEvent (m - k)))
  rw [hpreL, hpreR] at hmInter
  rw [walkArgmaxEvent_eq_inter hkm, measureReal_def, hmInter, ENNReal.toReal_mul,
    walkStepLaw_prefixPeakEvent ν hsymm k, walkStepLaw_suffixDeclineEvent ν hsymm k (m - k)]
  simp only [walkPositivePersistenceProb_def, walkPersistPosEvent, measureReal_def]

private lemma sum_walkPositivePersistenceProb_mul (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hsymm : ν.neg = ν) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      walkPositivePersistenceProb ν k * walkPositivePersistenceProb ν (m - k) = 1 := by
  let P := walkStepLaw ν
  have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) (walkArgmaxEvent m) := by
    intro k hk k' hk' hne; rw [Function.onFun, Set.disjoint_left]
    intro ω hω hω'; linarith [hω k' hk' hne.symm, hω' k hk hne]
  have hcov : ∀ᵐ ω ∂P, ω ∈ ⋃ k ∈ Finset.range (m + 1), walkArgmaxEvent m k := by
    filter_upwards [ae_pairwise_ne_walkPartialSum ν m] with ω hω
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1))
      (fun j ↦ walkPartialSum j ω) ⟨0, Finset.mem_range.2 (Nat.succ_pos m)⟩
    exact Set.mem_biUnion hk fun j hj hjk ↦ lt_of_le_of_ne (hmax j hj) (hω j hj k hk hjk)
  have huniv : P (⋃ k ∈ Finset.range (m + 1), walkArgmaxEvent m k) = 1 :=
    le_antisymm ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P)))
      (measure_univ (μ := P) ▸ measure_mono_ae (hcov.mono fun _ hω _ ↦ hω))
  have hsum_real : ∑ k ∈ Finset.range (m + 1), P.real (walkArgmaxEvent m k) = 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_walkArgmaxEvent m k),
      measureReal_def, huniv, ENNReal.toReal_one]
  calc
    ∑ k ∈ Finset.range (m + 1),
        walkPositivePersistenceProb ν k * walkPositivePersistenceProb ν (m - k)
      = ∑ k ∈ Finset.range (m + 1), P.real (walkArgmaxEvent m k) :=
          Finset.sum_congr rfl fun k hk ↦ (walkStepLaw_real_walkArgmaxEvent ν hsymm
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).symm
    _ = 1 := hsum_real

/-- **Sparre Andersen / Feller discrete persistence theorem**: for any symmetric (`ν.neg = ν`),
atomless (`NullSingletonClass`) Borel probability measure `ν` on `ℝ` and any horizon `m : ℕ`,
`walkPositivePersistenceProb ν m = Real.centralBinomHalf m`. -/
theorem walkPositivePersistenceProb_eq_centralBinomHalf (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (hsymm : ν.neg = ν) (m : ℕ) :
    walkPositivePersistenceProb ν m = Real.centralBinomHalf m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hq := sum_walkPositivePersistenceProb_mul ν hsymm (m' + 1)
      have hc := Real.sum_range_centralBinomHalf_mul (m' + 1)
      rw [Finset.sum_range_succ', Finset.sum_range_succ] at hq hc
      have hmid :
          ∑ k ∈ Finset.range m', walkPositivePersistenceProb ν (k + 1) *
            walkPositivePersistenceProb ν (m' + 1 - (k + 1)) =
          ∑ k ∈ Finset.range m',
            Real.centralBinomHalf (k + 1) * Real.centralBinomHalf (m' + 1 - (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [ih (k + 1) (by omega), ih (m' + 1 - (k + 1)) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, walkPositivePersistenceProb_zero,
        Real.centralBinomHalf_zero, mul_one, one_mul] at hq hc
      linarith

/-- Symmetric-class variant of `walkPositivePersistenceProb_eq_centralBinomHalf` for measures
carrying `MeasureTheory.Measure.IsNegInvariant`. -/
theorem walkPositivePersistenceProb_eq_centralBinomHalf_of_isNegInvariant (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] [ν.IsNegInvariant] (m : ℕ) :
    walkPositivePersistenceProb ν m = Real.centralBinomHalf m :=
  walkPositivePersistenceProb_eq_centralBinomHalf ν (Measure.neg_eq_self ν) m

end DiscreteWalkPersistence

/-! ### 2. Pre-Brownian Finite-Grid Persistence and Feller's Equidistant Bounds -/

section BrownianGridPersistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Finite-grid strict positivity probability
`P.real {ω | ∀ i, 0 < B (t i) ω}` of a stochastic process `B` on `(Ω, P)` along `t : Fin n → ℝ≥0`.
-/
noncomputable def finiteGridPosProb (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {n : ℕ}
    (t : Fin n → ℝ≥0) : ℝ :=
  P.real {ω | ∀ i, 0 < B (t i) ω}

/-- Definitional unfolding of `ProbabilityTheory.finiteGridPosProb`. -/
theorem finiteGridPosProb_def (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ≥0) :
    finiteGridPosProb B P t = P.real {ω | ∀ i, 0 < B (t i) ω} := rfl

/-- On an empty grid, `finiteGridPosProb` equals `1` under any probability measure. -/
@[simp, grind =]
theorem finiteGridPosProb_zero (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : Fin 0 → ℝ≥0) : finiteGridPosProb B P t = 1 := by
  rw [finiteGridPosProb_def]
  have h : {ω | ∀ i : Fin 0, 0 < B (t i) ω} = Set.univ := by ext ω; simp
  rw [h, measureReal_def]; simp

/-- Finite-grid positivity probabilities are nonnegative. -/
theorem finiteGridPosProb_nonneg (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ≥0) :
    0 ≤ finiteGridPosProb B P t :=
  measureReal_nonneg

/-- Finite-grid positivity probabilities are at most `1` under any probability measure. -/
theorem finiteGridPosProb_le_one (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (t : Fin n → ℝ≥0) : finiteGridPosProb B P t ≤ 1 :=
  measureReal_le_one

/-- Finite-grid strict negativity probability
`P.real {ω | ∀ i, B (t i) ω < 0}` of a stochastic process `B` on `(Ω, P)` along `t : Fin n → ℝ≥0`.
-/
noncomputable def finiteGridNegProb (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {n : ℕ}
    (t : Fin n → ℝ≥0) : ℝ :=
  P.real {ω | ∀ i, B (t i) ω < 0}

/-- Definitional unfolding of `ProbabilityTheory.finiteGridNegProb`. -/
theorem finiteGridNegProb_def (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ≥0) :
    finiteGridNegProb B P t = P.real {ω | ∀ i, B (t i) ω < 0} := rfl

/-- On an empty grid, `finiteGridNegProb` equals `1` under any probability measure. -/
@[simp, grind =]
theorem finiteGridNegProb_zero (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : Fin 0 → ℝ≥0) : finiteGridNegProb B P t = 1 := by
  rw [finiteGridNegProb_def]
  have h : {ω | ∀ i : Fin 0, B (t i) ω < 0} = Set.univ := by ext ω; simp
  rw [h, measureReal_def]; simp

/-- Finite-grid negativity probabilities are nonnegative. -/
theorem finiteGridNegProb_nonneg (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ≥0) :
    0 ≤ finiteGridNegProb B P t :=
  measureReal_nonneg

/-- Finite-grid negativity probabilities are at most `1` under any probability measure. -/
theorem finiteGridNegProb_le_one (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (t : Fin n → ℝ≥0) : finiteGridNegProb B P t ≤ 1 :=
  measureReal_le_one

/-- Canonical Brownian finite-grid positivity probability
`BrownianReal.canonicalLaw.real {ω | ∀ i, 0 < ω (t i)}` along `t : Fin n → ℝ≥0`. -/
noncomputable def posGridProb {n : ℕ} (t : Fin n → ℝ≥0) : ℝ :=
  BrownianReal.canonicalLaw.real {ω | ∀ i, 0 < ω (t i)}

/-- Definitional unfolding of `ProbabilityTheory.posGridProb`. -/
theorem posGridProb_def {n : ℕ} (t : Fin n → ℝ≥0) :
    posGridProb t = BrownianReal.canonicalLaw.real {ω | ∀ i, 0 < ω (t i)} := rfl

/-- On an empty grid, `posGridProb` equals `1`. -/
@[simp, grind =]
theorem posGridProb_zero (t : Fin 0 → ℝ≥0) : posGridProb t = 1 := by
  rw [posGridProb_def]
  have h : {ω : ℝ≥0 → ℝ | ∀ i : Fin 0, 0 < ω (t i)} = Set.univ := by ext ω; simp
  rw [h, measureReal_def]; simp

/-- Canonical Brownian grid positivity probabilities are nonnegative. -/
theorem posGridProb_nonneg {n : ℕ} (t : Fin n → ℝ≥0) : 0 ≤ posGridProb t :=
  measureReal_nonneg

/-- Canonical Brownian grid positivity probabilities are at most `1`. -/
theorem posGridProb_le_one {n : ℕ} (t : Fin n → ℝ≥0) : posGridProb t ≤ 1 :=
  measureReal_le_one

/-- Any grid containing time `0` has canonical positivity probability `0`. -/
theorem posGridProb_eq_zero_of_exists_zero {n : ℕ} {t : Fin n → ℝ≥0} (h : ∃ i, t i = 0) :
    posGridProb t = 0 := by
  obtain ⟨i, hi⟩ := h
  have hnull : BrownianReal.canonicalLaw {ω | ∀ i, 0 < ω (t i)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_)
      BrownianReal.isPreBrownianReal_eval.eval_zero_ae_eq_zero
    have hpos := hω i
    rw [hi] at hpos
    exact hpos.ne'
  simp [posGridProb_def, measureReal_def, hnull]

/-- Constant-zero grids of positive length have positivity probability `0`. -/
@[simp]
theorem posGridProb_const_zero {n : ℕ} (hn : 0 < n) :
    posGridProb (fun _ : Fin n ↦ 0) = 0 :=
  posGridProb_eq_zero_of_exists_zero ⟨⟨0, hn⟩, rfl⟩

/-- Any constant grid at a strictly positive time `0 < t` has positivity probability `1 / 2`. -/
theorem posGridProb_const_pos {n : ℕ} (hn : 0 < n) {t : ℝ≥0} (ht : 0 < t) :
    posGridProb (fun _ : Fin n ↦ t) = 1 / 2 := by
  rw [posGridProb_def]
  have heq : {ω : ℝ≥0 → ℝ | ∀ _ : Fin n, 0 < ω t} = {ω : ℝ≥0 → ℝ | 0 < ω t} := by
    ext ω; exact ⟨fun h ↦ h ⟨0, hn⟩, fun h _ ↦ h⟩
  rw [heq, (BrownianReal.isPreBrownianReal_eval.hasLaw_eval t).measureReal_eq measurableSet_Ioi]
  change (gaussianReal 0 t).real (Ioi 0) = 1 / 2
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 ht.ne' 0]
  simp [TauCeti.Probability.cdf_gaussianReal_self]

/-- On a single positive grid time `0 < t`, `posGridProb ![t] = 1 / 2`. -/
theorem posGridProb_singleton {t : ℝ≥0} (ht : 0 < t) : posGridProb ![t] = 1 / 2 := by
  have heq : (![t] : Fin 1 → ℝ≥0) = fun _ : Fin 1 ↦ t := by ext i; fin_cases i; rfl
  rw [heq]
  exact posGridProb_const_pos Nat.zero_lt_one ht

/-- **Law invariance of finite-grid positivity**: for every pre-Brownian motion `B` under `P` and
every finite grid `t : Fin n → ℝ≥0`, `finiteGridPosProb B P t = posGridProb t`. -/
theorem IsPreBrownianReal.finiteGridPosProb_eq_posGridProb
    (hB : IsPreBrownianReal B P) {n : ℕ} (t : Fin n → ℝ≥0) :
    finiteGridPosProb B P t = posGridProb t := by
  let I : Finset ℝ≥0 := Finset.univ.image t
  let S : Set (I → ℝ) :=
    {x | ∀ i : Fin n, 0 < x ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩}
  have hS : MeasurableSet S := measurableSet_forall_pos fun _ ↦ measurable_pi_apply _
  exact ((hB.hasLaw I).measureReal_eq hS).trans
    ((BrownianReal.isPreBrownianReal_eval.hasLaw I).measureReal_eq hS).symm

/-- **Sign symmetry on finite grids**: for every pre-Brownian motion `B` under `P`,
`finiteGridNegProb B P t = posGridProb t`. -/
theorem IsPreBrownianReal.finiteGridNegProb_eq_posGridProb
    (hB : IsPreBrownianReal B P) {n : ℕ} (t : Fin n → ℝ≥0) :
    finiteGridNegProb B P t = posGridProb t := by
  have h : finiteGridNegProb B P t = finiteGridPosProb (-B) P t := by
    simp [finiteGridNegProb_def, finiteGridPosProb_def]
  rw [h]
  exact hB.neg.finiteGridPosProb_eq_posGridProb t

/-- For any pre-Brownian motion `B` under `P`, `finiteGridNegProb B P t = finiteGridPosProb B P t`.
-/
theorem IsPreBrownianReal.finiteGridNegProb_eq_finiteGridPosProb
    (hB : IsPreBrownianReal B P) {n : ℕ} (t : Fin n → ℝ≥0) :
    finiteGridNegProb B P t = finiteGridPosProb B P t :=
  (hB.finiteGridNegProb_eq_posGridProb t).trans (hB.finiteGridPosProb_eq_posGridProb t).symm

/-- **Exact Brownian equidistant grid persistence**: for every `n : ℕ`,
`posGridProb (fun i : Fin n ↦ (i : ℝ≥0) + 1) = Real.centralBinomHalf n`. -/
theorem posGridProb_fin_succ (n : ℕ) :
    posGridProb (fun i : Fin n ↦ (i : ℝ≥0) + 1) = Real.centralBinomHalf n := by
  let t0 : Fin (n + 1) → ℝ≥0 := fun j ↦ (j : ℝ≥0)
  have ht0 : StrictMono t0 := fun a b hab ↦ show (a : ℝ≥0) < b from by exact_mod_cast hab
  let Δ : (ℝ≥0 → ℝ) → Fin n → ℝ := fun ω j ↦ ω ((j : ℝ≥0) + 1) - ω (j : ℝ≥0)
  have hΔ_eq : TauCeti.normalizedBrownianIncrements (fun s ω ↦ ω s) t0 = Δ := by
    ext ω j; simp [TauCeti.normalizedBrownianIncrements_apply, Δ, t0]
  have hinc := BrownianReal.isPreBrownianReal_eval.hasLaw_normalizedBrownianIncrements ht0
  rw [hΔ_eq] at hinc
  let G : Set (Fin n → ℝ) := {x | ∀ i : Fin n, 0 < ∑ j : Fin n, if j ≤ i then x j else 0}
  have hG : MeasurableSet G := measurableSet_forall_pos fun i ↦
    Finset.measurable_sum _ fun j _ ↦ by
      by_cases hij : j ≤ i
      · simp only [hij, ↓reduceIte]; exact measurable_pi_apply j
      · simp only [hij, ↓reduceIte]; exact measurable_const
  have hsum_range : ∀ (f : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if j ≤ i then f j else 0) =
        ∑ k ∈ Finset.range (i.val + 1), if hk : k < n then f ⟨k, hk⟩ else 0 := fun f i ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, ?_, rfl⟩) (fun j _ ↦ by simp)
    · rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩
  have hsum_Δ : ∀ ω : ℝ≥0 → ℝ, ω 0 = 0 → ∀ i : Fin n,
      (∑ j : Fin n, if j ≤ i then Δ ω j else 0) = ω ((i : ℝ≥0) + 1) := fun ω hω0 i ↦ by
    rw [hsum_range]
    have hcongr : ∑ k ∈ Finset.range (i.val + 1), (if hk : k < n then Δ ω ⟨k, hk⟩ else 0) =
        ∑ k ∈ Finset.range (i.val + 1), (ω ((k + 1 : ℕ) : ℝ≥0) - ω (k : ℝ≥0)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k < n := by rw [Finset.mem_range] at hk; omega
        simp [hk_lt, Δ, Nat.cast_add, Nat.cast_one]
    rw [hcongr, Finset.sum_range_sub (fun k ↦ ω (k : ℝ≥0)), Nat.cast_zero, hω0, sub_zero,
      Nat.cast_add, Nat.cast_one]
  have hbm_ae : {ω : ℝ≥0 → ℝ | ∀ i : Fin n, 0 < ω ((i : ℝ≥0) + 1)} =ᵐ[BrownianReal.canonicalLaw]
      Δ ⁻¹' G := by
    filter_upwards [BrownianReal.isPreBrownianReal_eval.eval_zero_ae_eq_zero] with ω hω0
    simp only [Set.mem_preimage, G, mem_ofPred_eq]
    exact ⟨fun h i ↦ by simpa [hsum_Δ ω hω0 i] using h i,
      fun h i ↦ by simpa [hsum_Δ ω hω0 i] using h i⟩
  have hwalk_ind : iIndepFun (fun (j : Fin n) (ξ : WalkStepSpace) ↦ ξ j)
      (walkStepLaw (gaussianReal 0 1)) :=
    (iIndepFun_walkStepLaw (gaussianReal 0 1)).precomp Fin.val_injective
  have hwalk_law : HasLaw (fun ξ (j : Fin n) ↦ ξ j)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (walkStepLaw (gaussianReal 0 1)) :=
    hwalk_ind.hasLaw_pi fun j ↦ hasLaw_eval_walkStepLaw (gaussianReal 0 1) j.val
  have hwalk_set : {ξ : WalkStepSpace | ∀ k ∈ Finset.Icc 1 n, 0 < walkPartialSum k ξ} =
      (fun ξ (j : Fin n) ↦ ξ j) ⁻¹' G := by
    ext ξ
    have hsum_w : ∀ i : Fin n, (∑ j : Fin n, if j ≤ i then ξ j else 0) =
        walkPartialSum (i.val + 1) ξ := fun i ↦ by
      rw [hsum_range, walkPartialSum_def]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k < n := by rw [Finset.mem_range] at hk; omega
        simp [hk_lt]
    simp only [Set.mem_preimage, G, mem_ofPred_eq, Finset.mem_Icc]
    simp_rw [hsum_w]
    exact ⟨fun h i ↦ h (i.val + 1) ⟨by omega, i.isLt⟩, fun h k hk ↦ by
      simpa [Nat.sub_add_cancel hk.1] using h ⟨k - 1, by omega⟩⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsymm : (gaussianReal 0 1).neg = gaussianReal 0 1 := by
    rw [Measure.neg_def, gaussianReal_map_neg, neg_zero]
  rw [posGridProb_def, measureReal_congr hbm_ae,
    ← map_measureReal_apply_of_aemeasurable hinc.aemeasurable hG, hinc.map_eq,
    ← hwalk_law.map_eq, map_measureReal_apply_of_aemeasurable hwalk_law.aemeasurable hG,
    ← hwalk_set, ← walkPositivePersistenceProb_def,
    walkPositivePersistenceProb_eq_centralBinomHalf (gaussianReal 0 1) hsymm n]

/-- **Exact equidistant grid persistence for any pre-Brownian motion**:
`finiteGridPosProb B P (fun i : Fin n ↦ (i : ℝ≥0) + 1) = Real.centralBinomHalf n`. -/
theorem IsPreBrownianReal.finiteGridPosProb_fin_succ (hB : IsPreBrownianReal B P) (n : ℕ) :
    finiteGridPosProb B P (fun i : Fin n ↦ (i : ℝ≥0) + 1) = Real.centralBinomHalf n := by
  rw [hB.finiteGridPosProb_eq_posGridProb, posGridProb_fin_succ]

/-- **Feller lower Wallis bound**: `1 / (2 * √n) ≤ posGridProb (1, ..., n)` for `1 ≤ n`. -/
theorem inv_two_mul_sqrt_le_posGridProb_fin_succ {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt n) ≤ posGridProb (fun i : Fin n ↦ (i : ℝ≥0) + 1) := by
  rw [posGridProb_fin_succ]
  exact Real.inv_two_mul_sqrt_le_centralBinomHalf hn

/-- **Feller upper Wallis bound**: `posGridProb (1, ..., n) ≤ 1 / √(2n + 1)` for all `n : ℕ`. -/
theorem posGridProb_fin_succ_le_inv_sqrt (n : ℕ) :
    posGridProb (fun i : Fin n ↦ (i : ℝ≥0) + 1) ≤ 1 / Real.sqrt (2 * (n : ℝ) + 1) := by
  rw [posGridProb_fin_succ]
  exact Real.centralBinomHalf_le_inv_sqrt n

/-- Power-form lower bound `(1 / 2) * n ^ (-1 / 2) ≤ posGridProb (1, ..., n)` for `1 ≤ n`. -/
theorem half_mul_rpow_le_posGridProb_fin_succ {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ posGridProb (fun i : Fin n ↦ (i : ℝ≥0) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have heq : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (2 * Real.sqrt n) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]; ring
  rw [heq]
  exact inv_two_mul_sqrt_le_posGridProb_fin_succ hn

/-- Power-form upper bound `posGridProb (1, ..., n) ≤ n ^ (-1 / 2)` for `1 ≤ n`. -/
theorem posGridProb_fin_succ_le_rpow {n : ℕ} (hn : 1 ≤ n) :
    posGridProb (fun i : Fin n ↦ (i : ℝ≥0) + 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle : 1 / Real.sqrt (2 * (n : ℝ) + 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div,
      inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hn_pos)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact (posGridProb_fin_succ_le_inv_sqrt n).trans hle

end BrownianGridPersistence

/-! ### 3. Brownian Grid Transformations and Non-Equidistant Maximum-Gap Bound -/

section GridTransformations

private lemma indepFun_eval_shift {E : Type*} {mE : MeasurableSpace E} (t₀ : ℝ≥0)
    (f : (ℝ≥0 → ℝ) → E) (hf : Measurable f) :
    IndepFun (fun ω : ℝ≥0 → ℝ ↦ ω t₀) (fun ω : ℝ≥0 → ℝ ↦ f (fun r ↦ ω (t₀ + r) - ω t₀))
      BrownianReal.canonicalLaw :=
  (BrownianReal.isPreBrownianReal_eval.indepFun_shift t₀).symm.comp
    (φ := fun (g : Set.Iic t₀ → ℝ) ↦ g ⟨t₀, Set.mem_Iic.2 le_rfl⟩) (ψ := f)
    (measurable_pi_apply _) hf

private lemma hasLaw_shiftMask {n : ℕ} (t₀ c : ℝ≥0) (hc : c ≠ 0) (r : Fin n → ℝ≥0)
    (p : Fin n → Prop) [DecidablePred p] :
    HasLaw (fun (ω : ℝ≥0 → ℝ) i ↦
        if p i then (Real.sqrt (c : ℝ))⁻¹ * (ω (t₀ + c * r i) - ω t₀) else 0)
      ((BrownianReal.projectiveFamily (Finset.univ.image r)).map fun x i ↦
        if p i then x ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩ else 0)
      BrownianReal.canonicalLaw := by
  let I : Finset ℝ≥0 := Finset.univ.image r
  let evalM : (I → ℝ) → Fin n → ℝ := fun x i ↦
    if p i then x ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩ else 0
  have hm : Measurable evalM := measurable_pi_iff.2 fun i ↦ by
    by_cases hpi : p i <;> simp only [evalM, hpi, ↓reduceIte]
    · exact measurable_pi_apply _
    · exact measurable_const
  have hres := ((BrownianReal.isPreBrownianReal_eval.shift t₀).smul hc).hasLaw I
  have hcomp : evalM ∘ (fun ω : ℝ≥0 → ℝ ↦
      I.restrict fun s ↦ (Real.sqrt (c : ℝ))⁻¹ * (ω (t₀ + c * s) - ω t₀)) =
      fun ω i ↦ if p i then (Real.sqrt (c : ℝ))⁻¹ * (ω (t₀ + c * r i) - ω t₀) else 0 := by
    ext ω i; simp [evalM]
  rw [← hcomp]
  exact (hasLaw_map hm.aemeasurable).comp hres

/-- **Brownian scaling invariance of grid persistence**: for `c > 0`,
`posGridProb (fun i ↦ c * t i) = posGridProb t`. -/
theorem posGridProb_smul {n : ℕ} (t : Fin n → ℝ≥0) {c : ℝ≥0} (hc : 0 < c) :
    posGridProb (fun i ↦ c * t i) = posGridProb t := by
  let B' : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun s ω ↦ (Real.sqrt (c : ℝ))⁻¹ * ω (c * s)
  have hB' := BrownianReal.isPreBrownianReal_eval.smul hc.ne'
  have hscale : 0 < (Real.sqrt (c : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hc))
  have heq : posGridProb (fun i ↦ c * t i) = finiteGridPosProb B' BrownianReal.canonicalLaw t := by
    simp only [posGridProb_def, finiteGridPosProb_def, B']
    congr 2; ext ω; simp [mul_pos_iff_of_pos_left hscale]
  rw [heq, hB'.finiteGridPosProb_eq_posGridProb t]

/-- **Grid reindexing monotonicity**: pulling back a grid by any map `σ : Fin m → Fin n`
increases or preserves `posGridProb`. -/
theorem posGridProb_le_comp {m n : ℕ} (t : Fin n → ℝ≥0) (σ : Fin m → Fin n) :
    posGridProb t ≤ posGridProb (t ∘ σ) :=
  measureReal_mono fun _ hω i ↦ hω (σ i)

/-- **Subgrid monotonicity**: if `Set.range u ⊆ Set.range t`, then
`posGridProb t ≤ posGridProb u`. -/
theorem posGridProb_le_of_range_subset {m n : ℕ} {t : Fin n → ℝ≥0} {u : Fin m → ℝ≥0}
    (hsub : Set.range u ⊆ Set.range t) : posGridProb t ≤ posGridProb u :=
  measureReal_mono fun _ hω i ↦ by
    obtain ⟨j, hj⟩ := hsub ⟨i, rfl⟩; rw [← hj]; exact hω j

/-- **Deleting one grid point**: removing index `k` via `k.succAbove` does not decrease
`posGridProb`. -/
theorem posGridProb_le_erase {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (k : Fin (n + 1)) :
    posGridProb t ≤ posGridProb (t ∘ k.succAbove) :=
  posGridProb_le_comp t k.succAbove

/-- **Right translation of a Brownian grid**: for every `t : Fin n → ℝ≥0` and `s : ℝ≥0`,
`posGridProb t ≤ posGridProb (fun i ↦ t i + s)`. -/
theorem posGridProb_le_add_const {n : ℕ} (t : Fin n → ℝ≥0) (s : ℝ≥0) :
    posGridProb t ≤ posGridProb (fun i ↦ t i + s) := by
  cases n with
  | zero => simp
  | succ n' =>
    by_cases hzero : ∃ i, t i = 0
    · rw [posGridProb_eq_zero_of_exists_zero hzero]; exact posGridProb_nonneg _
    push Not at hzero
    obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n' + 1))) t
      ⟨0, Finset.mem_univ 0⟩
    let t₀ : ℝ≥0 := t i₀
    let d : Fin (n' + 1) → ℝ≥0 := fun i ↦ t i - t₀
    have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.2 (hzero i₀)
    have hd_add (i : Fin (n' + 1)) : t₀ + d i = t i :=
      add_tsub_cancel_of_le (hi₀_min i (Finset.mem_univ i))
    let P := BrownianReal.canonicalLaw
    let hB := BrownianReal.isPreBrownianReal_eval
    let Y : (ℝ≥0 → ℝ) → Fin (n' + 1) → ℝ := fun ω i ↦ ω (t₀ + d i) - ω t₀
    let Y' : (ℝ≥0 → ℝ) → Fin (n' + 1) → ℝ := fun ω i ↦ ω ((t₀ + s) + d i) - ω (t₀ + s)
    let μY : Measure (Fin (n' + 1) → ℝ) :=
      (BrownianReal.projectiveFamily (Finset.univ.image d)).map
        fun x i ↦ x ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩
    have hY_law : HasLaw Y μY P := by
      simpa [Y, μY] using hasLaw_shiftMask t₀ 1 one_ne_zero d (fun _ ↦ True)
    have hY'_law : HasLaw Y' μY P := by
      simpa [Y', μY] using hasLaw_shiftMask (t₀ + s) 1 one_ne_zero d (fun _ ↦ True)
    have hm_sub : Measurable fun (g : ℝ≥0 → ℝ) (i : Fin (n' + 1)) ↦ g (d i) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply (d i)
    let ν₀ : Measure (ℝ × (Fin (n' + 1) → ℝ)) := (gaussianReal 0 1).prod μY
    have hmap_law : ∀ (a : ℝ≥0) (Yₐ : (ℝ≥0 → ℝ) → Fin (n' + 1) → ℝ),
        IndepFun (fun ω ↦ ω a) Yₐ P → HasLaw Yₐ μY P →
        HasLaw (fun ω ↦ (ω a, Yₐ ω)) (ν₀.map (Prod.map (Real.sqrt (a : ℝ) * ·) id)) P := by
      intro a Yₐ hind hYa
      have hl := hind.hasLaw_prod (hB.hasLaw_eval a) hYa
      have hsc : gaussianReal 0 a = (gaussianReal 0 1).map (Real.sqrt (a : ℝ) * ·) := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1; exact NNReal.coe_injective (Real.sq_sqrt a.coe_nonneg).symm
      have hprod : (gaussianReal 0 a).prod μY = ν₀.map (Prod.map (Real.sqrt (a : ℝ) * ·) id) := by
        rw [hsc]
        conv_lhs => rhs; rw [← Measure.map_id (μ := μY)]
        exact Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id
      rwa [hprod] at hl
    have hprod_t := hmap_law t₀ Y (indepFun_eval_shift t₀ _ hm_sub) hY_law
    have hprod_ts := hmap_law (t₀ + s) Y' (indepFun_eval_shift (t₀ + s) _ hm_sub) hY'_law
    have hE_meas : MeasurableSet ({p : ℝ × (Fin (n' + 1) → ℝ) | ∀ i, 0 < p.1 + p.2 i}) :=
      measurableSet_forall_pos fun i ↦
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
    have ht_eq : posGridProb t = ν₀.real {p | ∀ i, 0 < Real.sqrt (t₀ : ℝ) * p.1 + p.2 i} := by
      have hpre : {ω : ℝ≥0 → ℝ | ∀ i, 0 < ω (t i)} =
          (fun ω ↦ (ω t₀, Y ω)) ⁻¹' {p | ∀ i, 0 < p.1 + p.2 i} := by
        ext ω; simp [Y, hd_add]
      rw [posGridProb_def, hpre,
        ← map_measureReal_apply_of_aemeasurable hprod_t.aemeasurable hE_meas, hprod_t.map_eq,
        map_measureReal_apply (Measurable.prodMap (measurable_const_mul _) measurable_id) hE_meas]
      rfl
    have hts_eq : posGridProb (fun i ↦ t i + s) =
        ν₀.real {p | ∀ i, 0 < Real.sqrt ((t₀ : ℝ) + s) * p.1 + p.2 i} := by
      have hpre : {ω : ℝ≥0 → ℝ | ∀ i, 0 < ω (t i + s)} =
          (fun ω ↦ (ω (t₀ + s), Y' ω)) ⁻¹' {p | ∀ i, 0 < p.1 + p.2 i} := by
        ext ω; refine forall_congr' fun i ↦ ?_
        rw [← hd_add i, add_right_comm]; simp [Y']
      rw [posGridProb_def, hpre,
        ← map_measureReal_apply_of_aemeasurable hprod_ts.aemeasurable hE_meas, hprod_ts.map_eq,
        map_measureReal_apply (Measurable.prodMap (measurable_const_mul _) measurable_id) hE_meas]
      rfl
    have hae_y0 : ∀ᵐ p ∂ν₀, p.2 i₀ = 0 := by
      have hd0 : d i₀ = 0 := tsub_self t₀
      have hY0 : ∀ ω, Y ω i₀ = 0 := fun ω ↦ by simp [Y, hd0]
      have hy0 : μY {y : Fin (n' + 1) → ℝ | y i₀ ≠ 0} = 0 := by
        have hpre_ne : {y : Fin (n' + 1) → ℝ | y i₀ ≠ 0} =
            (fun y : Fin (n' + 1) → ℝ ↦ y i₀) ⁻¹' {(0 : ℝ)}ᶜ := rfl
        have hmeas_ne : MeasurableSet {y : Fin (n' + 1) → ℝ | y i₀ ≠ 0} :=
          hpre_ne ▸ (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply i₀)
        rw [← hY_law.map_eq, Measure.map_apply_of_aemeasurable hY_law.aemeasurable hmeas_ne]
        simp [hY0]
      have hprod_eq : {p : ℝ × (Fin (n' + 1) → ℝ) | ¬ p.2 i₀ = 0} =
          Set.univ ×ˢ {y : Fin (n' + 1) → ℝ | y i₀ ≠ 0} := by ext p; simp
      rw [ae_iff, hprod_eq]
      change ((gaussianReal 0 1).prod μY) (Set.univ ×ˢ {y | y i₀ ≠ 0}) = 0
      rw [Measure.prod_prod, hy0, mul_zero]
    rw [ht_eq, hts_eq]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae_y0] with p hp0 hp i
    have hsqrt_pos : 0 < Real.sqrt (t₀ : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 ht₀_pos)
    have hp1_pos : 0 < p.1 := (mul_pos_iff_of_pos_left hsqrt_pos).1 (by linarith [hp i₀])
    have hsqrt_le : Real.sqrt (t₀ : ℝ) ≤ Real.sqrt ((t₀ : ℝ) + s) :=
      Real.sqrt_le_sqrt (by linarith [s.coe_nonneg])
    linarith [hp i, mul_le_mul_of_nonneg_right hsqrt_le hp1_pos.le]

/-- **Contraction of post-index increments**: for any monotone grid `t : Fin n → ℝ≥0`,
index `k : Fin n`, and contraction factor `0 < c ≤ 1`,
`posGridProb t ≤ posGridProb (fun i ↦ if i ≤ k then t i else t k + c * (t i - t k))`. -/
theorem posGridProb_le_contract_tail {n : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t) (k : Fin n)
    {c : ℝ≥0} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    posGridProb t ≤ posGridProb (fun i ↦ if i ≤ k then t i else t k + c * (t i - t k)) := by
  let P := BrownianReal.canonicalLaw
  let hB := BrownianReal.isPreBrownianReal_eval
  let Past : (ℝ≥0 → ℝ) → Set.Iic (t k) → ℝ := fun ω r ↦ ω r.val
  let Future : (ℝ≥0 → ℝ) → Fin n → ℝ :=
    fun ω i ↦ if k < i then ω (t k + (t i - t k)) - ω (t k) else 0
  let FutureC : (ℝ≥0 → ℝ) → Fin n → ℝ :=
    fun ω i ↦ if k < i then (Real.sqrt (c : ℝ))⁻¹ * (ω (t k + c * (t i - t k)) - ω (t k)) else 0
  have hPast_law : HasLaw Past (P.map Past) P :=
    ⟨(measurable_pi_iff.2 fun r ↦ measurable_pi_apply r.val).aemeasurable, rfl⟩
  let μF : Measure (Fin n → ℝ) :=
    (BrownianReal.projectiveFamily (Finset.univ.image fun i ↦ t i - t k)).map fun x i ↦
      if k < i then x ⟨t i - t k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ else 0
  have hF_law : HasLaw Future μF P := by
    simpa [Future, μF] using
      hasLaw_shiftMask (t k) 1 one_ne_zero (fun i ↦ t i - t k) (fun i ↦ k < i)
  have hFC_law : HasLaw FutureC μF P := by
    simpa [FutureC, μF] using
      hasLaw_shiftMask (t k) c hc₀.ne' (fun i ↦ t i - t k) (fun i ↦ k < i)
  have hind_F : IndepFun Past Future P := (hB.indepFun_shift (t k)).symm.comp (φ := id)
    (ψ := fun (g : ℝ≥0 → ℝ) i ↦ if k < i then g (t i - t k) else 0) measurable_id
    (measurable_pi_iff.2 fun i ↦ by
      by_cases hki : k < i <;> simp only [hki, ↓reduceIte]
      · exact measurable_pi_apply _
      · exact measurable_const)
  have hind_FC : IndepFun Past FutureC P := (hB.indepFun_shift (t k)).symm.comp (φ := id)
    (ψ := fun (g : ℝ≥0 → ℝ) i ↦ if k < i then (Real.sqrt (c : ℝ))⁻¹ * g (c * (t i - t k)) else 0)
    measurable_id (measurable_pi_iff.2 fun i ↦ by
      by_cases hki : k < i <;> simp only [hki, ↓reduceIte]
      · exact measurable_const.mul (measurable_pi_apply _)
      · exact measurable_const)
  let tK : Set.Iic (t k) := ⟨t k, Set.mem_Iic.2 le_rfl⟩
  let E (s : ℝ) : Set ((Set.Iic (t k) → ℝ) × (Fin n → ℝ)) :=
    {p | ∀ i : Fin n, 0 < if hi : i ≤ k then
      p.1 ⟨t i, Set.mem_Iic.2 (ht hi)⟩ else p.1 tK + s * p.2 i}
  have hE_meas : ∀ s : ℝ, MeasurableSet (E s) := fun s ↦ measurableSet_forall_pos fun i ↦ by
    by_cases hi : i ≤ k <;> simp only [hi, ↓reduceDIte]
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact ((measurable_pi_apply tK).comp measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hpre₁ : {ω : ℝ≥0 → ℝ | ∀ i, 0 < ω (t i)} = (fun ω ↦ (Past ω, Future ω)) ⁻¹' E 1 := by
    ext ω; simp only [Set.mem_preimage, E, mem_ofPred_eq, Past, Future, tK]
    refine forall_congr' fun i ↦ ?_; by_cases hik : i ≤ k
    · simp [hik]
    · have hki : k < i := not_le.1 hik
      simp [hik, hki, add_tsub_cancel_of_le (ht hki.le)]
  have hpre₂ : {ω : ℝ≥0 → ℝ | ∀ i, 0 < ω (if i ≤ k then t i else t k + c * (t i - t k))} =
      (fun ω ↦ (Past ω, FutureC ω)) ⁻¹' E (Real.sqrt (c : ℝ)) := by
    have hsqrt_ne : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 hc₀)).ne'
    ext ω; simp only [Set.mem_preimage, E, mem_ofPred_eq, Past, FutureC, tK]
    refine forall_congr' fun i ↦ ?_; by_cases hik : i ≤ k
    · simp [hik]
    · have hki : k < i := not_le.1 hik
      simp only [hik, hki, ↓reduceIte, ↓reduceDIte]
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, add_sub_cancel]
  have hsub : E 1 ⊆ E (Real.sqrt (c : ℝ)) := by
    intro ⟨x, y⟩ hp i
    have hx_pos : 0 < x tK := by simpa [tK] using hp k
    by_cases hik : i ≤ k
    · simpa [hik] using hp i
    · have hxy_pos : 0 < x tK + y i := by simpa [hik] using hp i
      have hs_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 hc₀)
      have hs_le : Real.sqrt (c : ℝ) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (show (c : ℝ) ≤ 1 from hc₁)
      have hcomb : x tK + Real.sqrt (c : ℝ) * y i =
          (1 - Real.sqrt (c : ℝ)) * x tK + Real.sqrt (c : ℝ) * (x tK + y i) := by ring
      simp only [hik, ↓reduceDIte]
      rw [hcomb]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs_le) hx_pos.le)
        (mul_pos hs_pos hxy_pos)
  have hL₁ := hind_F.hasLaw_prod hPast_law hF_law
  have hL₂ := hind_FC.hasLaw_prod hPast_law hFC_law
  rw [posGridProb_def, hpre₁,
    ← map_measureReal_apply_of_aemeasurable hL₁.aemeasurable (hE_meas 1), hL₁.map_eq,
    posGridProb_def, hpre₂,
    ← map_measureReal_apply_of_aemeasurable hL₂.aemeasurable (hE_meas (Real.sqrt (c : ℝ))),
    hL₂.map_eq]
  exact measureReal_mono hsub

/-- **Half-tail persistence inequality**: for `t : Fin (n + 1) → ℝ≥0` monotone with
`0 < t 0`, `(1 / 2) * posGridProb (fun i : Fin n ↦ t i.succ - t 0) ≤ posGridProb t`. -/
theorem half_mul_posGridProb_tail_le {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht₀ : 0 < t 0)
    (ht : Monotone t) :
    (1 / 2 : ℝ) * posGridProb (fun i : Fin n ↦ t i.succ - t 0) ≤ posGridProb t := by
  let P := BrownianReal.canonicalLaw
  let Y : (ℝ≥0 → ℝ) → Fin n → ℝ := fun ω i ↦ ω (t 0 + (t i.succ - t 0)) - ω (t 0)
  have hXY := indepFun_eval_shift (t 0) (fun (g : ℝ≥0 → ℝ) (i : Fin n) ↦ g (t i.succ - t 0))
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hEY : MeasurableSet ({y : Fin n → ℝ | ∀ i, 0 < y i}) :=
    measurableSet_forall_pos fun i ↦ measurable_pi_apply i
  have hinter : P ((fun ω ↦ ω (t 0)) ⁻¹' Ioi 0 ∩ Y ⁻¹' {y | ∀ i, 0 < y i}) =
      P ((fun ω ↦ ω (t 0)) ⁻¹' Ioi 0) * P (Y ⁻¹' {y | ∀ i, 0 < y i}) :=
    hXY.measure_inter_preimage_eq_mul (Ioi 0) {y | ∀ i, 0 < y i} measurableSet_Ioi hEY
  have hsub : (fun ω ↦ ω (t 0)) ⁻¹' Ioi 0 ∩ Y ⁻¹' {y | ∀ i, 0 < y i} ⊆
      {ω | ∀ j : Fin (n + 1), 0 < ω (t j)} := fun ω ⟨hX0, hY0⟩ j ↦ by
    refine Fin.cases hX0 (fun i ↦ ?_) j
    have hi : 0 < ω (t i.succ) - ω (t 0) := by
      simpa [Y, add_tsub_cancel_of_le (ht (Fin.zero_le i.succ))] using hY0 i
    linarith [show 0 < ω (t 0) from hX0]
  have hPX : P.real ((fun ω ↦ ω (t 0)) ⁻¹' Ioi 0) = 1 / 2 := by
    have hpreX : (fun ω : ℝ≥0 → ℝ ↦ ω (t 0)) ⁻¹' Ioi 0 = {ω | 0 < ω (t 0)} := rfl
    rw [hpreX, (BrownianReal.isPreBrownianReal_eval.hasLaw_eval (t 0)).measureReal_eq
      measurableSet_Ioi]
    change (gaussianReal 0 (t 0)).real (Ioi 0) = 1 / 2
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 ht₀.ne' 0]
    simp [TauCeti.Probability.cdf_gaussianReal_self]
  have hPY : P.real (Y ⁻¹' {y | ∀ i, 0 < y i}) = posGridProb (fun i : Fin n ↦ t i.succ - t 0) := by
    simpa [finiteGridPosProb_def, Y] using
      (BrownianReal.isPreBrownianReal_eval.shift (t 0)).finiteGridPosProb_eq_posGridProb
        (fun i : Fin n ↦ t i.succ - t 0)
  calc
    (1 / 2 : ℝ) * posGridProb (fun i : Fin n ↦ t i.succ - t 0)
      = P.real ((fun ω ↦ ω (t 0)) ⁻¹' Ioi 0) * P.real (Y ⁻¹' {y | ∀ i, 0 < y i}) := by rw [hPX, hPY]
    _ = P.real ((fun ω ↦ ω (t 0)) ⁻¹' Ioi 0 ∩ Y ⁻¹' {y | ∀ i, 0 < y i}) := by
          simp only [measureReal_def, hinter, ENNReal.toReal_mul]
    _ ≤ posGridProb t := measureReal_mono hsub

/-- Maximum increment gap $\max\{t_0, t_1 - t_0, \dots, t_n - t_{n-1}\}$ of a non-empty finite
time grid `t : Fin (n + 1) → ℝ≥0`. -/
noncomputable def gridMaxGap {n : ℕ} (t : Fin (n + 1) → ℝ≥0) : ℝ≥0 :=
  max (t 0) (Finset.univ.sup fun i : Fin n ↦ t i.succ - t i.castSucc)

/-- Definitional unfolding of `ProbabilityTheory.gridMaxGap`. -/
theorem gridMaxGap_def {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    gridMaxGap t = max (t 0) (Finset.univ.sup fun i : Fin n ↦ t i.succ - t i.castSucc) := rfl

/-- The initial grid point `t 0` is at most `gridMaxGap t`. -/
theorem le_gridMaxGap_zero {n : ℕ} (t : Fin (n + 1) → ℝ≥0) : t 0 ≤ gridMaxGap t :=
  le_max_left _ _

/-- Every consecutive grid increment `t i.succ - t i.castSucc` is at most `gridMaxGap t`. -/
theorem sub_le_gridMaxGap {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (i : Fin n) :
    t i.succ - t i.castSucc ≤ gridMaxGap t :=
  le_trans (Finset.le_sup (f := fun i : Fin n ↦ t i.succ - t i.castSucc) (Finset.mem_univ i))
    (le_max_right _ _)

/-- A grid with `0 < t 0` has strictly positive `gridMaxGap t`. -/
theorem gridMaxGap_pos {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht₀ : 0 < t 0) : 0 < gridMaxGap t :=
  lt_of_lt_of_le ht₀ (le_gridMaxGap_zero t)

private def GridContractInv {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (h : ℝ≥0) (m : ℕ)
    (u : Fin (n + 1) → ℝ≥0) (p : ℝ≥0) (σ : Fin m → Fin (n + 1)) : Prop :=
  posGridProb t ≤ posGridProb u ∧ Monotone u ∧ 0 < p ∧ p ≤ 1 ∧ 1 / (m : ℝ≥0) ≤ p ∧
    p * t (Fin.last n) ≤ u (Fin.last n) ∧
    (∀ r : Fin m, u (σ r) = ((r : ℝ≥0) + 1) * h) ∧
    StrictMono σ ∧
    (∀ r : Fin m, ∀ j : Fin n, σ r ≤ j.castSucc → (r : ℕ) = m - 1 →
      u j.succ - u j.castSucc ≤ p * h)

private lemma gridContractInv_target_le_last {n N m : ℕ} {t : Fin (n + 1) → ℝ≥0} {h : ℝ≥0}
    (hbound : (N : ℝ) ^ 2 * (h : ℝ) ≤ (t (Fin.last n) : ℝ)) (hm1 : 1 ≤ m) (hmN : m + 1 ≤ N)
    {p ulast : ℝ≥0} (hpm : 1 / (m : ℝ≥0) ≤ p) (hlast : p * t (Fin.last n) ≤ ulast) :
    ((m : ℝ≥0) + 1) * h ≤ ulast := by
  have hN_coe : (N : ℝ≥0) ^ 2 * h ≤ t (Fin.last n) := by exact_mod_cast hbound
  have hm_pos : (0 : ℝ≥0) < m := Nat.cast_pos.2 hm1
  have hmN_le : (m : ℝ≥0) * ((m : ℝ≥0) + 1) ≤ (N : ℝ≥0) ^ 2 := by
    exact_mod_cast (show m * (m + 1) ≤ N ^ 2 from by
      nlinarith [Nat.mul_le_mul (show m ≤ N by omega) hmN])
  have h1 : (m : ℝ≥0) * (((m : ℝ≥0) + 1) * h) ≤ (m : ℝ≥0) * (p * (N : ℝ≥0) ^ 2 * h) := by
    calc (m : ℝ≥0) * (((m : ℝ≥0) + 1) * h) = ((m : ℝ≥0) * ((m : ℝ≥0) + 1)) * h := by ring
      _ ≤ (N : ℝ≥0) ^ 2 * h := mul_le_mul_of_nonneg_right hmN_le zero_le
      _ = 1 * ((N : ℝ≥0) ^ 2 * h) := (one_mul _).symm
      _ ≤ (p * (m : ℝ≥0)) * ((N : ℝ≥0) ^ 2 * h) :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).1 hpm) zero_le
      _ = (m : ℝ≥0) * (p * (N : ℝ≥0) ^ 2 * h) := by ring
  calc ((m : ℝ≥0) + 1) * h ≤ p * (N : ℝ≥0) ^ 2 * h := le_of_mul_le_mul_left h1 hm_pos
    _ = p * ((N : ℝ≥0) ^ 2 * h) := by ring
    _ ≤ p * t (Fin.last n) := mul_le_mul_of_nonneg_left hN_coe zero_le
    _ ≤ ulast := hlast

private lemma gridContractInv_step {n N : ℕ} {t : Fin (n + 1) → ℝ≥0} {h : ℝ≥0} (hh_pos : 0 < h)
    (hbound : (N : ℝ) ^ 2 * (h : ℝ) ≤ (t (Fin.last n) : ℝ)) {m : ℕ} (hm1 : 1 ≤ m)
    (hmN : m + 1 ≤ N) {u : Fin (n + 1) → ℝ≥0} {p : ℝ≥0} {σ : Fin m → Fin (n + 1)}
    (hinv : GridContractInv t h m u p σ) :
    ∃ (u' : Fin (n + 1) → ℝ≥0) (p' : ℝ≥0) (σ' : Fin (m + 1) → Fin (n + 1)),
      GridContractInv t h (m + 1) u' p' σ' := by
  rcases hinv with ⟨hprob, hu, hp_pos, hp1, hpm, hlast, hσ_val, hσ_mono, hgap⟩
  let rlast : Fin m := ⟨m - 1, by omega⟩
  let k : Fin (n + 1) := σ rlast
  have huk : u k = (m : ℝ≥0) * h := by
    have hval := hσ_val rlast
    have hrval : (rlast : ℕ) = m - 1 := rfl
    rwa [hrval, show ((m - 1 : ℕ) : ℝ≥0) + 1 = (m : ℝ≥0) from by norm_cast; omega] at hval
  have htarget := gridContractInv_target_le_last hbound hm1 hmN hpm hlast
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ ((m : ℝ≥0) + 1) * h ≤ u j
  have hS_ne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.2 ⟨Finset.mem_univ _, htarget⟩⟩
  let j₁ : Fin (n + 1) := S.min' hS_ne
  have hj₁_mem : ((m : ℝ≥0) + 1) * h ≤ u j₁ := (Finset.mem_filter.1 (S.min'_mem hS_ne)).2
  have hm_lt_m1 : (m : ℝ≥0) * h < ((m : ℝ≥0) + 1) * h :=
    mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hh_pos
  have hk_lt_j₁ : k < j₁ := by
    by_contra! hj₁_le
    exact ((hu hj₁_le).trans huk.le |>.trans_lt hm_lt_m1).not_ge hj₁_mem
  have hj₁_pos : 0 < j₁.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt_j₁
  let j₀ : Fin n := ⟨j₁.val - 1, by omega⟩
  have hj₀_succ : j₀.succ = j₁ := Fin.ext (by simp [j₀]; omega)
  have hk_le_j₀ : k ≤ j₀.castSucc := Nat.le_sub_one_of_lt hk_lt_j₁
  have hj₀_lt_j₁ : j₀.castSucc < j₁ := by change j₁.val - 1 < j₁.val; omega
  have hj₀_lt_target : u j₀.castSucc < ((m : ℝ≥0) + 1) * h := by
    by_contra! hle
    exact (S.min'_le j₀.castSucc (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)).not_gt hj₀_lt_j₁
  have hgap_k_j₁_pos : 0 < u j₁ - u k := tsub_pos_of_lt (huk.symm ▸ hm_lt_m1.trans_le hj₁_mem)
  have hh_le_gap : h ≤ u j₁ - u k := by
    rw [show h = ((m : ℝ≥0) + 1) * h - (m : ℝ≥0) * h by rw [add_mul, one_mul, add_tsub_cancel_left],
      ← huk]
    exact tsub_le_tsub_right hj₁_mem (u k)
  have hgap_le_one_add_p : u j₁ - u k ≤ (1 + p) * h := by
    have hj_sub : u j₁ - u j₀.castSucc ≤ p * h := hj₀_succ ▸ hgap rlast j₀ hk_le_j₀ rfl
    have hj_sub0 : u j₀.castSucc - u k ≤ h := by
      calc u j₀.castSucc - u k ≤ ((m : ℝ≥0) + 1) * h - u k :=
            tsub_le_tsub_right hj₀_lt_target.le (u k)
        _ = ((m : ℝ≥0) + 1) * h - (m : ℝ≥0) * h := by rw [huk]
        _ = h := by rw [add_mul, one_mul, add_tsub_cancel_left]
    have h1 : (u j₀.castSucc : ℝ) - u k ≤ h := by
      rw [← NNReal.coe_sub (hu hk_le_j₀)]; exact_mod_cast hj_sub0
    have h2 : (u j₁ : ℝ) - u j₀.castSucc ≤ p * h := by
      rw [← NNReal.coe_sub (hu hj₀_lt_j₁.le)]; exact_mod_cast hj_sub
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (hu (hk_le_j₀.trans hj₀_lt_j₁.le)),
      NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
    calc (u j₁ : ℝ) - u k = ((u j₀.castSucc : ℝ) - u k) + ((u j₁ : ℝ) - u j₀.castSucc) := by ring
      _ ≤ (h : ℝ) + (p : ℝ) * (h : ℝ) := add_le_add h1 h2
      _ = (1 + (p : ℝ)) * (h : ℝ) := by ring
  let c : ℝ≥0 := h / (u j₁ - u k)
  have hc₀ : 0 < c := div_pos hh_pos hgap_k_j₁_pos
  have hc₁ : c ≤ 1 := (div_le_one hgap_k_j₁_pos).2 hh_le_gap
  have hc_low : 1 / (1 + p) ≤ c := by
    rw [← NNReal.coe_le_coe]; simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, c]
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hgap_k_j₁_pos), one_mul]
    exact_mod_cast hgap_le_one_add_p.trans_eq (mul_comm _ _)
  let u' : Fin (n + 1) → ℝ≥0 := fun i ↦ if i ≤ k then u i else u k + c * (u i - u k)
  let σ' : Fin (m + 1) → Fin (n + 1) := Fin.snoc σ j₁
  refine ⟨u', c * p, σ', hprob.trans (posGridProb_le_contract_tail hu k hc₀ hc₁), ?_,
    mul_pos hc₀ hp_pos, (mul_le_mul' hc₁ hp1).trans_eq (one_mul 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases hak : a ≤ k <;> by_cases hbk : b ≤ k
    · simpa [u', hak, hbk] using hu hab
    · simpa [u', hak, hbk] using (hu hak).trans le_self_add
    · exact absurd (hab.trans hbk) hak
    · have hmul := mul_le_mul_of_nonneg_left (tsub_le_tsub_right (hu hab) (u k)) hc₀.le
      simpa [u', hak, hbk] using add_le_add_right hmul (u k)
  · rw [← NNReal.coe_le_coe]; push_cast
    have hm_p : (1 : ℝ) ≤ (p : ℝ) * (m : ℝ) := by
      exact_mod_cast (div_le_iff₀ (Nat.cast_pos.2 hm1 : (0 : ℝ≥0) < m)).1 hpm
    have hlow : 1 / (1 + (p : ℝ)) ≤ (c : ℝ) := by exact_mod_cast hc_low
    have hc_p : (p : ℝ) / (1 + (p : ℝ)) ≤ (c : ℝ) * (p : ℝ) :=
      calc (p : ℝ) / (1 + (p : ℝ)) = (1 / (1 + (p : ℝ))) * (p : ℝ) := by ring
        _ ≤ (c : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hlow (by positivity)
    have hstep : 1 / ((m : ℝ) + 1) ≤ (p : ℝ) / (1 + (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact hstep.trans hc_p
  · have hnot : ¬ Fin.last n ≤ k := not_le.2 (lt_of_lt_of_le hk_lt_j₁ (Fin.le_last j₁))
    rw [← NNReal.coe_le_coe]
    have hku : u k ≤ u (Fin.last n) := hu (Fin.le_last k)
    simp only [u', hnot, ↓reduceIte, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_sub hku]
    have h1 : (c : ℝ) ≤ 1 := hc₁
    have hu_nn : (0 : ℝ) ≤ u k := NNReal.coe_nonneg (u k)
    have h3 : (p : ℝ) * (t (Fin.last n) : ℝ) ≤ u (Fin.last n) := hlast
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hu_nn, show (0 : ℝ) ≤ c from hc₀.le]
  · refine Fin.lastCases ?_ fun i ↦ ?_
    · have hj₁_not : ¬ j₁ ≤ k := not_le.2 hk_lt_j₁
      have hmul : c * (u j₁ - u k) = h := div_mul_cancel₀ h hgap_k_j₁_pos.ne'
      simp only [σ', Fin.snoc_last, u', hj₁_not, ↓reduceIte, hmul, Fin.val_last]
      nth_rw 1 [huk]; ring
    · have hik : σ i ≤ k := hσ_mono.monotone (Nat.le_sub_one_of_lt i.isLt)
      simp only [σ', Fin.snoc_castSucc, u', hik, ↓reduceIte, Fin.val_castSucc]; exact hσ_val i
  · intro a b hab
    refine Fin.lastCases (fun a hab ↦ ?_) (fun j a hj ↦ ?_) b a hab
    · obtain ⟨i, rfl⟩ : ∃ i : Fin m, a = i.castSucc := ⟨⟨a.val, hab⟩, Fin.ext rfl⟩
      have hik : σ i ≤ k := hσ_mono.monotone (Nat.le_sub_one_of_lt i.isLt)
      simpa [σ'] using lt_of_le_of_lt hik hk_lt_j₁
    · obtain ⟨i, rfl⟩ : ∃ i : Fin m, a = i.castSucc := ⟨⟨a.val, lt_trans hj j.isLt⟩, Fin.ext rfl⟩
      simpa [σ'] using hσ_mono (show i < j from hj)
  · intro r j hrj hrl
    obtain rfl : r = Fin.last m := Fin.ext (by simp [hrl])
    have hj₁_le : j₁ ≤ j.castSucc := by simpa [σ'] using hrj
    have hnot_cast : ¬ j.castSucc ≤ k := not_le.2 (lt_of_lt_of_le hk_lt_j₁ hj₁_le)
    have hnot_succ : ¬ j.succ ≤ k :=
      not_le.2 (lt_of_lt_of_le hk_lt_j₁ (hj₁_le.trans Fin.castSucc_lt_succ.le))
    have hle1 : u k ≤ u j.castSucc := hu (hk_lt_j₁.le.trans hj₁_le)
    have hle2 : u j.castSucc ≤ u j.succ := hu Fin.castSucc_lt_succ.le
    have hle_u' : u' j.castSucc ≤ u' j.succ := by
      simp only [u', hnot_cast, hnot_succ, ↓reduceIte]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (tsub_le_tsub_right hle2 _) hc₀.le) (u k)
    have hsub_u' : u' j.succ - u' j.castSucc = c * (u j.succ - u j.castSucc) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hle_u', NNReal.coe_mul, NNReal.coe_sub hle2]
      simp only [u', hnot_succ, hnot_cast, ↓reduceIte, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub (hle1.trans hle2), NNReal.coe_sub hle1]
      ring
    rw [hsub_u', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgap rlast j (hk_lt_j₁.le.trans hj₁_le) rfl) hc₀.le

/-- **Non-equidistant Brownian grid persistence upper bound**:
for any monotone grid `t : Fin (n + 1) → ℝ≥0` with `0 < t 0` and increment gap bound `h`
(`t 0 ≤ h` and `∀ i : Fin n, t i.succ - t i.castSucc ≤ h`), and any `N ≥ 1` with
`(N : ℝ) ^ 2 * (h : ℝ) ≤ (t (Fin.last n) : ℝ)`,
`posGridProb t ≤ posGridProb (fun k : Fin N ↦ (k : ℝ≥0) + 1)`. -/
theorem posGridProb_le_unit_of_maxGap {n N : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht₀ : 0 < t 0)
    (ht : Monotone t) {h : ℝ≥0} (hh₀ : t 0 ≤ h)
    (hh : ∀ i : Fin n, t i.succ - t i.castSucc ≤ h) (hN : 1 ≤ N)
    (hbound : (N : ℝ) ^ 2 * (h : ℝ) ≤ (t (Fin.last n) : ℝ)) :
    posGridProb t ≤ posGridProb (fun k : Fin N ↦ (k : ℝ≥0) + 1) := by
  have hh_pos : 0 < h := lt_of_lt_of_le ht₀ hh₀
  let u₀ : Fin (n + 1) → ℝ≥0 := fun i ↦ t i + (h - t 0)
  have hu₀_mono : Monotone u₀ := fun _ _ hab ↦ add_le_add (ht hab) le_rfl
  have hu₀_zero : u₀ 0 = h := by simp [u₀, add_tsub_cancel_of_le hh₀]
  have hgap₀ : ∀ i : Fin n, u₀ i.succ - u₀ i.castSucc ≤ h := fun i ↦ by
    have heq : u₀ i.succ - u₀ i.castSucc = t i.succ - t i.castSucc := by
      apply NNReal.coe_injective
      simp only [u₀, NNReal.coe_sub (ht Fin.castSucc_lt_succ.le),
        NNReal.coe_sub (hu₀_mono Fin.castSucc_lt_succ.le), NNReal.coe_add]
      ring
    simpa [heq] using hh i
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∃ (u : Fin (n + 1) → ℝ≥0) (p : ℝ≥0) (σ : Fin m → Fin (n + 1)),
        GridContractInv t h m u p σ := by
    intro m hm1 hmN
    induction m, hm1 using Nat.le_induction with
    | base =>
      exact ⟨u₀, 1, fun _ ↦ 0, posGridProb_le_add_const t (h - t 0), hu₀_mono, one_pos, le_rfl,
        by simp, by simpa only [one_mul] using (le_self_add : t (Fin.last n) ≤ u₀ (Fin.last n)),
        fun _ ↦ by simp [hu₀_zero], fun a b hab ↦ by omega, fun _ j _ _ ↦ by simpa using hgap₀ j⟩
    | succ m hm1 ih =>
      obtain ⟨u, p, σ, hinv⟩ := ih (Nat.le_of_succ_le hmN)
      exact gridContractInv_step hh_pos hbound hm1 hmN hinv
  obtain ⟨u, _, σ, hprob, _, _, _, _, _, hσ_val, _, _⟩ := hind N hN le_rfl
  have hcomp : posGridProb u ≤ posGridProb (u ∘ σ) := posGridProb_le_comp u σ
  have hEq : u ∘ σ = fun k : Fin N ↦ h * ((k : ℝ≥0) + 1) := by ext k; simp [hσ_val k, mul_comm]
  rw [hEq, posGridProb_smul _ hh_pos] at hcomp
  exact hprob.trans hcomp

/-- Exact `gridMaxGap` specialization of `posGridProb_le_unit_of_maxGap`:
for any monotone grid `t : Fin (n + 1) → ℝ≥0` with `0 < t 0` and any `N ≥ 1` with
`(N : ℝ) ^ 2 * (gridMaxGap t : ℝ) ≤ (t (Fin.last n) : ℝ)`,
`posGridProb t ≤ posGridProb (fun k : Fin N ↦ (k : ℝ≥0) + 1)`. -/
theorem posGridProb_le_unit_of_gridMaxGap {n N : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht₀ : 0 < t 0)
    (ht : Monotone t) (hN : 1 ≤ N)
    (hbound : (N : ℝ) ^ 2 * (gridMaxGap t : ℝ) ≤ (t (Fin.last n) : ℝ)) :
    posGridProb t ≤ posGridProb (fun k : Fin N ↦ (k : ℝ≥0) + 1) :=
  posGridProb_le_unit_of_maxGap ht₀ ht (le_gridMaxGap_zero t) (sub_le_gridMaxGap t) hN hbound

end GridTransformations

/-! ### 4. Exact Computations and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Exact canonical persistence probability `posGridProb ![1, 2] = 3 / 8`. -/
theorem posGridProb_vec_one_two : posGridProb (![1, 2] : Fin 2 → ℝ≥0) = 3 / 8 := by
  have heq : (![1, 2] : Fin 2 → ℝ≥0) = fun i : Fin 2 ↦ (i : ℝ≥0) + 1 := by
    ext i; fin_cases i <;> norm_num
  rw [heq, posGridProb_fin_succ 2, Real.centralBinomHalf_two]

/-- Exact canonical persistence probability `posGridProb ![2] = 1 / 2`. -/
theorem posGridProb_vec_two : posGridProb (![2] : Fin 1 → ℝ≥0) = 1 / 2 :=
  posGridProb_singleton (by norm_num : (0 : ℝ≥0) < 2)

/-- Strict grid-deletion inequality `posGridProb ![1, 2] = 3 / 8 < 1 / 2 = posGridProb ![2]`. -/
theorem posGridProb_vec_one_two_lt_two :
    posGridProb (![1, 2] : Fin 2 → ℝ≥0) < posGridProb (![2] : Fin 1 → ℝ≥0) := by
  rw [posGridProb_vec_one_two, posGridProb_vec_two]
  norm_num

/-- For the degenerate Dirac mass `Measure.dirac 0`, strict positive persistence vanishes at
every horizon `1 ≤ m`. -/
theorem walkPositivePersistenceProb_dirac_zero {m : ℕ} (hm : 1 ≤ m) :
    walkPositivePersistenceProb (Measure.dirac (0 : ℝ)) m = 0 := by
  rw [walkPositivePersistenceProb_def, walkStepLaw_dirac, measureReal_def]
  change ((Measure.dirac (fun _ : ℕ ↦ (0 : ℝ))) (walkPersistPosEvent m)).toReal = 0
  rw [Measure.dirac_apply' _ (measurableSet_walkPersistPosEvent m)]
  have hnot : (fun _ : ℕ ↦ (0 : ℝ)) ∉ walkPersistPosEvent m := fun hmem ↦ by
    have h1 := hmem 1 (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
    simp at h1
  simp [Set.indicator_of_notMem hnot]

/-- **Sharpness of `NullSingletonClass`**: `Measure.dirac 0` is symmetric and a probability measure,
yet fails `walkPositivePersistenceProb (Measure.dirac 0) 1 = Real.centralBinomHalf 1`. -/
theorem not_walkPositivePersistenceProb_eq_centralBinomHalf_dirac :
    walkPositivePersistenceProb (Measure.dirac (0 : ℝ)) 1 ≠ Real.centralBinomHalf 1 := by
  rw [walkPositivePersistenceProb_dirac_zero le_rfl, Real.centralBinomHalf_one]
  norm_num

/-- Explicit `[Nontrivial]` witness of a symmetric Borel probability measure violating the
Sparre Andersen / Feller formula due to an atom at `0`. -/
theorem exists_symmetric_probability_ne_centralBinomHalf :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.neg = ν ∧
      walkPositivePersistenceProb ν 1 ≠ Real.centralBinomHalf 1 := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, ?_,
    not_walkPositivePersistenceProb_eq_centralBinomHalf_dirac⟩
  ext s hs
  rw [Measure.neg_def, Measure.map_apply measurable_neg hs,
    Measure.dirac_apply' _ (hs.preimage measurable_neg), Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> simp [Set.indicator, Set.mem_neg, h0]

/-- **Sharpness of symmetry (`ν.neg = ν`)**: `gaussianReal 1 1` is an atomless probability
measure, yet fails `walkPositivePersistenceProb (gaussianReal 1 1) 1 = Real.centralBinomHalf 1`. -/
theorem not_walkPositivePersistenceProb_eq_centralBinomHalf_gaussian_drift :
    walkPositivePersistenceProb (gaussianReal 1 1) 1 ≠ Real.centralBinomHalf 1 := by
  rw [walkPositivePersistenceProb_one, Real.centralBinomHalf_one,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 1 one_ne_zero 0]
  have hgt : 1 / 2 < cdf (gaussianReal 0 1) ((1 - 0) / Real.sqrt ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one, sub_zero, Real.sqrt_one, div_one,
      ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one
  linarith

/-- Explicit `[Nontrivial]` witness of an atomless (`NullSingletonClass`) Borel probability measure
violating the Sparre Andersen / Feller formula due to asymmetry. -/
theorem exists_nullSingleton_probability_ne_centralBinomHalf :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      walkPositivePersistenceProb ν 1 ≠ Real.centralBinomHalf 1 :=
  ⟨gaussianReal 1 1, inferInstance, nullSingletonClass_gaussianReal one_ne_zero,
    not_walkPositivePersistenceProb_eq_centralBinomHalf_gaussian_drift⟩

/-- Active `[Nontrivial]` witness realizing `IsPreBrownianReal` on `ℝ≥0 → ℝ` together with
exact equidistant persistence and a strict non-equidistant grid upper bound. -/
theorem exists_canonical_preBrownian_persistence_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P ∧
        finiteGridPosProb B P (![1, 2] : Fin 2 → ℝ≥0) = 3 / 8 ∧
        finiteGridPosProb B P (![1 / 2, 2, 4] : Fin 3 → ℝ≥0) ≤ 1 / 2 := by
  refine ⟨ℝ≥0 → ℝ, inferInstance, inferInstance, BrownianReal.canonicalLaw, inferInstance,
    fun t ω ↦ ω t, BrownianReal.isPreBrownianReal_eval, ?_, ?_⟩
  · rw [BrownianReal.isPreBrownianReal_eval.finiteGridPosProb_eq_posGridProb,
      posGridProb_vec_one_two]
  · let t : Fin 3 → ℝ≥0 := ![1 / 2, 2, 4]
    have ht₀ : 0 < t 0 := by rw [← NNReal.coe_lt_coe]; simp [t]
    have h01 : t 0 ≤ t 1 := by rw [← NNReal.coe_le_coe]; simp [t]; norm_num
    have h12 : t 1 ≤ t 2 := by rw [← NNReal.coe_le_coe]; simp [t]; norm_num
    have h02 : t 0 ≤ t 2 := h01.trans h12
    have ht : Monotone t := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact h01
      · exact h02
      · exact absurd hab (by decide)
      · exact le_rfl
      · exact h12
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact le_rfl
    have hbound : ((1 : ℕ) : ℝ) ^ 2 * (gridMaxGap t : ℝ) ≤ (t (Fin.last 2) : ℝ) := by
      have hgap_le : gridMaxGap t ≤ 2 := by
        rw [gridMaxGap_def, max_le_iff]
        refine ⟨by rw [← NNReal.coe_le_coe]; simp [t]; norm_num, Finset.sup_le fun i _ ↦ ?_⟩
        fin_cases i
        · change t 1 - t 0 ≤ 2; rw [← NNReal.coe_le_coe, NNReal.coe_sub h01]; simp [t]
        · change t 2 - t 1 ≤ 2; rw [← NNReal.coe_le_coe, NNReal.coe_sub h12]; simp [t]; norm_num
      have ht2 : (t (Fin.last 2) : ℝ) = 4 := by simp [t]
      have hgapR : (gridMaxGap t : ℝ) ≤ 2 := hgap_le
      have h1sq : ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      rw [h1sq, one_mul]
      linarith
    have hle := posGridProb_le_unit_of_gridMaxGap ht₀ ht le_rfl hbound
    rw [show (fun k : Fin 1 ↦ (k : ℝ≥0) + 1) = fun i : Fin 1 ↦ (i : ℝ≥0) + 1 from rfl,
      posGridProb_fin_succ 1, Real.centralBinomHalf_one] at hle
    rw [BrownianReal.isPreBrownianReal_eval.finiteGridPosProb_eq_posGridProb]
    exact hle

end Witnesses

end ProbabilityTheory

end
