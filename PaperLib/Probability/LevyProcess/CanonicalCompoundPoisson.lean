/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import PaperLib.Probability.LevyProcess.ExponentialFunctional
public import PaperLib.Probability.LevyProcess.LargeJumps
public import PaperLib.Probability.LevyProcess.RealLevySemigroup
public import PaperLib.Probability.LevyProcess.TwoSidedExit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.LevyProcess.JumpThinning
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Renewal.ArrivalMeasure
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Canonical Compound Poisson Processes and Jump-Thinning Markov Couplings

Realizes canonical compound Poisson processes on `(ℕ → ℝ≥0) × (ℕ → ℝ)`, develops inter-arrival
and selected-jump formulas, establishes process-level jump-thinning independence and Markov
coupling for real càdlàg Lévy processes, and defines a measurable dyadic interval exponential
functional.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal Nat NNReal NNRat ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Canonical Compound Poisson Process -/

section CanonicalCPP

/-- Product law `unitExpSeqLaw × Q^⊗ℕ` on inter-arrival sequences and jump marks. -/
def canonicalCompoundPoissonLaw (Q : Measure ℝ) : Measure ((ℕ → ℝ≥0) × (ℕ → ℝ)) :=
  unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ Q)

/-- Defining equation for `canonicalCompoundPoissonLaw`. -/
theorem canonicalCompoundPoissonLaw_def (Q : Measure ℝ) :
    canonicalCompoundPoissonLaw Q = unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := (rfl)

/-- `canonicalCompoundPoissonLaw Q` is a probability measure whenever `Q` is. -/
instance isProbabilityMeasure_canonicalCompoundPoissonLaw (Q : Measure ℝ)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (canonicalCompoundPoissonLaw Q) := by
  rw [canonicalCompoundPoissonLaw_def]; infer_instance

/-- Canonical rate-`r` compound Poisson process evaluated at time `t` on `(w, z₂)`. -/
def canonicalCompoundPoisson (r : ℝ≥0) (t : ℝ) (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) : ℝ :=
  if t ≤ 0 then 0 else ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal z.1), z.2 k

/-- Defining equation for `canonicalCompoundPoisson`. -/
theorem canonicalCompoundPoisson_def (r : ℝ≥0) (t : ℝ) (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    canonicalCompoundPoisson r t z = if t ≤ 0 then 0
      else ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal z.1), z.2 k := (rfl)

/-- `canonicalCompoundPoisson` vanishes for nonpositive times `t ≤ 0`. -/
@[simp, grind =]
theorem canonicalCompoundPoisson_of_nonpos (r : ℝ≥0) {t : ℝ} (ht : t ≤ 0)
    (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) : canonicalCompoundPoisson r t z = 0 := by
  simp [canonicalCompoundPoisson_def, ht]

/-- `canonicalCompoundPoisson` vanishes at time `0`. -/
@[grind =]
theorem canonicalCompoundPoisson_zero_time (r : ℝ≥0) (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    canonicalCompoundPoisson r 0 z = 0 := canonicalCompoundPoisson_of_nonpos r le_rfl z

/-- Explicit sum representation of `canonicalCompoundPoisson` for `0 ≤ t`. -/
theorem canonicalCompoundPoisson_apply (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) : canonicalCompoundPoisson r t z =
      ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal z.1), z.2 k := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [canonicalCompoundPoisson_def, ite_eq_right (fun h ↦ absurd hpos h.not_gt)]

/-- Every path `t ↦ canonicalCompoundPoisson r (t : ℝ) z` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_canonicalCompoundPoisson (r : ℝ≥0) (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    IsCadlag fun t : ℝ≥0 ↦ canonicalCompoundPoisson r (t : ℝ) z := by
  have heq : (fun t : ℝ≥0 ↦ canonicalCompoundPoisson r (t : ℝ) z) =
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n, z.2 k) ∘
        (fun t : ℝ≥0 ↦ poissonCountingProcess r t z.1) := funext fun t ↦ by
    rw [Function.comp_apply, canonicalCompoundPoisson_apply r t.coe_nonneg, Real.toNNReal_coe]
  exact heq ▸ (isCadlag_poissonCountingProcess r z.1).continuous_comp continuous_of_discreteTopology

/-- For every `r` and `t`, `canonicalCompoundPoisson r t` is measurable. -/
@[fun_prop]
theorem measurable_canonicalCompoundPoisson (r : ℝ≥0) (t : ℝ) :
    Measurable (canonicalCompoundPoisson r t) := by
  by_cases ht : t ≤ 0
  · rw [show canonicalCompoundPoisson r t = fun _ ↦ 0 from
      funext fun z ↦ canonicalCompoundPoisson_of_nonpos r ht z]; exact measurable_const
  · rw [show canonicalCompoundPoisson r t = fun z ↦
        ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal z.1), z.2 k from
      funext fun z ↦ canonicalCompoundPoisson_apply r (not_le.mp ht).le z]
    intro s hs
    rw [show (fun z : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦
        ∑ k ∈ Finset.range (poissonCountingProcess r t.toNNReal z.1), z.2 k) ⁻¹' s =
        ⋃ n : ℕ, ((fun z : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ poissonCountingProcess r t.toNNReal z.1) ⁻¹' {n} ∩
          (fun z : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, z.2 k) ⁻¹' s) by ext z; simp]
    exact MeasurableSet.iUnion fun n ↦ (((measurable_poissonCountingProcess r t.toNNReal).comp
      measurable_fst) (measurableSet_singleton n)).inter ((Finset.measurable_sum _ fun k _ ↦
        (measurable_pi_apply k).comp measurable_snd) hs)

private lemma compoundPoissonSemigroup_smul_eq (r u : ℝ≥0) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    compoundPoissonSemigroup ((r : ℝ≥0∞) • Q) u = compoundPoissonMeasure (r * u) Q := by
  rw [compoundPoissonSemigroup_def]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [compoundPoissonMeasure_zero]
  · have hmass : ((r : ℝ≥0∞) • Q) Set.univ = (r : ℝ≥0∞) := by simp [smul_apply]
    have hcond : ProbabilityTheory.cond ((r : ℝ≥0∞) • Q) Set.univ = Q := by
      rw [ProbabilityTheory.cond, Measure.restrict_univ, hmass, smul_smul,
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top, one_smul]
    rw [hmass, hcond, ENNReal.toNNReal_coe]

private lemma canonicalCompoundPoisson_sub_eq (r : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) : canonicalCompoundPoisson r t z - canonicalCompoundPoisson r s z =
      ∑ k ∈ Finset.Ico (poissonCountingProcess r s.toNNReal z.1)
        (poissonCountingProcess r t.toNNReal z.1), z.2 k := by
  rw [canonicalCompoundPoisson_apply r (hs.trans hst), canonicalCompoundPoisson_apply r hs,
    ← Finset.sum_range_add_sum_Ico z.2 (monotone_poissonCountingProcess r z.1
      (Real.toNNReal_le_toNNReal hst)), add_sub_cancel_left]

private lemma map_sum_Ico_infinitePi (Q : Measure ℝ) [IsProbabilityMeasure Q] (I : Finset ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun v : ℕ → ℝ ↦ ∑ k ∈ I, v k) =
      Q.convolutionPower I.card := by
  have hlaw := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).hasLaw_finset_sum_convolutionPower
    (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩) I
  rw [show (∑ i ∈ I, fun v : ℕ → ℝ ↦ v i) = fun v ↦ ∑ i ∈ I, v i from by ext v; simp] at hlaw
  exact hlaw.map_eq

private lemma iIndepFun_sum_disjoint_infinitePi {n : ℕ} (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (I : Fin n → Finset ℕ) (hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j)) :
    iIndepFun (fun i (v : ℕ → ℝ) ↦ ∑ k ∈ I i, v k) (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]
    have hdisjS : Disjoint (I a : Set ℕ) (⋃ i ∈ S, (I i : Set ℕ)) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        Finset.disjoint_coe.mpr (hdisj (ne_of_mem_of_not_mem hb ha).symm)
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun k v ↦ v k
    exact (Indep_iff _ _ _).mp (indep_blockSigma_of_disjoint (iIndepFun_eval_infinitePi
      fun _ : ℕ ↦ Q) (fun k ↦ measurable_pi_apply k) hdisjS) _ _
      ((Finset.measurable_sum _ fun k hk ↦ measurable_blockSigma_of_mem (Z := Z) hk)
        (hs a (Finset.mem_insert_self a S)))
      (Finset.measurableSet_biInter S fun i hi ↦ (Finset.measurable_sum _ fun k hk ↦
        measurable_blockSigma_of_mem (Z := Z) (Set.mem_biUnion hi hk))
        (hs i (Finset.mem_insert_of_mem hi)))

private lemma hasIndepIncrements_poissonCountingProcess (r : ℝ≥0) :
    HasIndepIncrements (poissonCountingProcess r) unitExpSeqLaw := by
  intro n t ht; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert fun h ↦ (ha a h).false,
      ← ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]
    refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp
      (indepFun_poissonCountingProcess_sub_history r (ht (Fin.castSucc_le_succ a)))) _ _
      ⟨s a, hs a (Finset.mem_insert_self a S), rfl⟩ (Finset.measurableSet_biInter S fun i hi ↦ ?_)
    let f_hist : (ℕ → ℝ≥0) → Set.Iic (t a.castSucc) → ℕ :=
      fun ω u ↦ poissonCountingProcess r u.val ω
    have hm1 : Measurable[MeasurableSpace.comap f_hist inferInstance]
        (fun ω ↦ poissonCountingProcess r (t i.succ) ω -
          poissonCountingProcess r (t i.castSucc) ω) :=
      ((measurable_pi_apply (⟨t i.succ, ht (Fin.succ_le_castSucc_iff.mpr (ha i hi))⟩ :
            Set.Iic (t a.castSucc))).comp (comap_measurable f_hist)).sub
        ((measurable_pi_apply (⟨t i.castSucc,
            ht (Fin.castSucc_le_castSucc_iff.mpr (ha i hi).le)⟩ :
            Set.Iic (t a.castSucc))).comp (comap_measurable f_hist))
    exact hm1 (hs i (Finset.mem_insert_of_mem hi))

/-- For `0 ≤ s ≤ t`, `canonicalCompoundPoisson r t - canonicalCompoundPoisson r s` has law
`compoundPoissonSemigroup ((r : ℝ≥0∞) • Q) (t - s).toNNReal`. -/
theorem hasLaw_canonicalCompoundPoisson_sub (r : ℝ≥0) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun z ↦ canonicalCompoundPoisson r t z - canonicalCompoundPoisson r s z)
      (compoundPoissonSemigroup ((r : ℝ≥0∞) • Q) (t - s).toNNReal)
      (canonicalCompoundPoissonLaw Q) := by
  have hm : Measurable (fun z ↦ canonicalCompoundPoisson r t z - canonicalCompoundPoisson r s z) :=
    (measurable_canonicalCompoundPoisson r t).sub (measurable_canonicalCompoundPoisson r s)
  refine ⟨hm.aemeasurable, ?_⟩; ext A hA
  have hts : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
  have hsub_nn : (t - s).toNNReal = t.toNNReal - s.toNNReal := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.mpr hst),
      NNReal.coe_sub hts, Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs]
  rw [Measure.map_apply hm hA, canonicalCompoundPoissonLaw_def, Measure.prod_apply (hm hA),
    hsub_nn, compoundPoissonSemigroup_smul_eq, compoundPoissonMeasure_apply]
  have hslice (w : ℕ → ℝ≥0) : (Measure.infinitePi fun _ : ℕ ↦ Q) (Prod.mk w ⁻¹' ((fun z ↦
      canonicalCompoundPoisson r t z - canonicalCompoundPoisson r s z) ⁻¹' A)) =
      Q.convolutionPower (poissonCountingProcess r t.toNNReal w -
        poissonCountingProcess r s.toNNReal w) A := by
    have heq : Prod.mk w ⁻¹' ((fun z ↦ canonicalCompoundPoisson r t z -
        canonicalCompoundPoisson r s z) ⁻¹' A) = (fun v : ℕ → ℝ ↦
        ∑ k ∈ Finset.Ico (poissonCountingProcess r s.toNNReal w)
          (poissonCountingProcess r t.toNNReal w), v k) ⁻¹' A := by
      ext v; simp [canonicalCompoundPoisson_sub_eq r hs hst (w, v)]
    rw [heq, ← Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) hA,
      map_sum_Ico_infinitePi, Nat.card_Ico]
  simp_rw [hslice]
  have hmN : Measurable (fun w ↦ poissonCountingProcess r t.toNNReal w -
      poissonCountingProcess r s.toNNReal w) :=
    (measurable_poissonCountingProcess r t.toNNReal).sub (measurable_poissonCountingProcess r _)
  exact (lintegral_map (measurable_of_countable fun k ↦ Q.convolutionPower k A) hmN).symm.trans
    (by rw [(hasLaw_poissonCountingProcess_sub r hts).map_eq])

/-- The canonical compound Poisson process has independent increments under
`canonicalCompoundPoissonLaw Q`. -/
theorem hasIndepIncrements_canonicalCompoundPoisson (r : ℝ≥0) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    HasIndepIncrements (fun t : ℝ≥0 ↦ canonicalCompoundPoisson r (t : ℝ))
      (canonicalCompoundPoissonLaw Q) := by
  intro n t ht; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let ΔX (i : Fin n) (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) : ℝ :=
    canonicalCompoundPoisson r (t i.succ : ℝ) z - canonicalCompoundPoisson r (t i.castSucc : ℝ) z
  let ΔN (i : Fin n) (w : ℕ → ℝ≥0) : ℕ :=
    poissonCountingProcess r (t i.succ) w - poissonCountingProcess r (t i.castSucc) w
  have hmΔX (i : Fin n) : Measurable (ΔX i) :=
    (measurable_canonicalCompoundPoisson r _).sub (measurable_canonicalCompoundPoisson r _)
  have hmΔN (i : Fin n) : Measurable (ΔN i) :=
    (measurable_poissonCountingProcess r _).sub (measurable_poissonCountingProcess r _)
  change (canonicalCompoundPoissonLaw Q) (⋂ i ∈ S, ΔX i ⁻¹' s i) = _
  rw [canonicalCompoundPoissonLaw_def, Measure.prod_apply
    (Finset.measurableSet_biInter S fun i hi ↦ hmΔX i (hs i hi))]
  have hslice (w : ℕ → ℝ≥0) : (Measure.infinitePi fun _ : ℕ ↦ Q)
      (Prod.mk w ⁻¹' ⋂ i ∈ S, ΔX i ⁻¹' s i) = ∏ i ∈ S, Q.convolutionPower (ΔN i w) (s i) := by
    let I (i : Fin n) : Finset ℕ :=
      Finset.Ico (poissonCountingProcess r (t i.castSucc) w) (poissonCountingProcess r (t i.succ) w)
    have hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt <;> exact Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        have hle := monotone_poissonCountingProcess r w (ht (Fin.succ_le_castSucc_iff.mpr
          (by first | exact hlt | exact hgt)))
        dsimp only at hle; have := (Finset.mem_Ico.mp hk1).1; have := (Finset.mem_Ico.mp hk1).2
        have := (Finset.mem_Ico.mp hk2).1; have := (Finset.mem_Ico.mp hk2).2; omega
    have heq : Prod.mk w ⁻¹' (⋂ i ∈ S, ΔX i ⁻¹' s i) =
        ⋂ i ∈ S, (fun v : ℕ → ℝ ↦ ∑ k ∈ I i, v k) ⁻¹' s i := by
      ext v; simp only [mem_preimage, mem_iInter, ΔX, I]
      refine forall₂_congr fun i _ ↦ ?_
      rw [canonicalCompoundPoisson_sub_eq r (t i.castSucc).coe_nonneg
        (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))) (w, v), Real.toNNReal_coe,
        Real.toNNReal_coe]
    rw [heq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_sum_disjoint_infinitePi Q I hdisj)) S hs]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [← Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) (hs i hi),
        map_sum_Ico_infinitePi, Nat.card_Ico]
  simp_rw [hslice]
  have hindF : iIndepFun (fun i w ↦ Q.convolutionPower (ΔN i w) (s i)) unitExpSeqLaw :=
    (hasIndepIncrements_poissonCountingProcess r n t ht).comp
      (fun i k ↦ Q.convolutionPower k (s i)) (fun _ ↦ measurable_of_countable _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S _ hindF
    (fun i ↦ Measurable.comp (g := fun k ↦ Q.convolutionPower k (s i))
      (measurable_of_countable _) (hmΔN i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hsub_nn : ((t i.succ : ℝ) - (t i.castSucc : ℝ)).toNNReal = t i.succ - t i.castSucc := by
    rw [← NNReal.coe_inj,
      Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i)))),
      NNReal.coe_sub (ht (Fin.castSucc_le_succ i))]
  rw [← Measure.map_apply (hmΔX i) (hs i hi)]
  dsimp only [ΔX]
  rw [← canonicalCompoundPoissonLaw_def Q, (hasLaw_canonicalCompoundPoisson_sub r Q
    (t i.castSucc).coe_nonneg (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i)))).map_eq,
    hsub_nn, compoundPoissonSemigroup_smul_eq, compoundPoissonMeasure_apply,
    ← (hasLaw_poissonCountingProcess_sub r (ht (Fin.castSucc_le_succ i))).map_eq]
  exact (lintegral_map (measurable_of_countable fun k ↦ Q.convolutionPower k (s i)) (hmΔN i)).symm

private lemma tendsto_compoundPoisson_stochCont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hm : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hmap : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      P.map (fun ω ↦ X t ω - X s ω) = compoundPoissonSemigroup ν (t - s).toNNReal)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Set.Ici 0] t) (𝓝 0) := by
  have hcp_le (w : ℝ≥0) : compoundPoissonSemigroup ν w {x : ℝ | ε < |x|} ≤
      ENNReal.ofReal (1 - Real.exp (-(ν.real Set.univ * (w : ℝ)))) := by
    have _ := isProbabilityMeasure_compoundPoissonSemigroup ν w
    have h0 : ENNReal.ofReal (Real.exp (-(ν.real Set.univ * (w : ℝ)))) ≤
        compoundPoissonSemigroup ν w {0} := by
      rw [compoundPoissonSemigroup_apply_eq_tsum]
      refine le_trans ?_ (le_tsum (fun n ↦ _ : ℕ → ℝ≥0∞) 0)
      simp [Measure.convolutionPower_zero]
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    refine (measure_mono (t := ({0}ᶜ : Set ℝ)) fun x hx ↦ by
      simp only [mem_compl_iff, mem_singleton_iff, mem_ofPred_eq] at hx ⊢
      rintro rfl; simp at hx; linarith).trans ?_
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
    exact tsub_le_tsub_left h0 1
  have hbd : ∀ s ∈ Set.Ici (0 : ℝ), P {ω | ε < ‖X s ω - X t ω‖} ≤
      ENNReal.ofReal (1 - Real.exp (-(ν.real Set.univ * |s - t|))) := fun s hs ↦ by
    rcases le_total t s with hts | hst
    · change P ((fun ω ↦ X s ω - X t ω) ⁻¹' {x : ℝ | ε < |x|}) ≤ _
      rw [← Measure.map_apply (f := fun ω ↦ X s ω - X t ω) ((hm hs).sub (hm ht))
        (measurableSet_lt measurable_const continuous_abs.measurable), hmap ht hts]
      simpa [Real.coe_toNNReal _ (sub_nonneg.mpr hts), abs_of_nonneg (sub_nonneg.mpr hts)] using
        hcp_le (s - t).toNNReal
    · rw [show {ω | ε < ‖X s ω - X t ω‖} = (fun ω ↦ X t ω - X s ω) ⁻¹' {x : ℝ | ε < |x|} by
        ext ω; simp [Real.norm_eq_abs, abs_sub_comm],
        ← Measure.map_apply (f := fun ω ↦ X t ω - X s ω) ((hm ht).sub (hm hs))
          (measurableSet_lt measurable_const continuous_abs.measurable), hmap hs hst]
      simpa [Real.coe_toNNReal _ (sub_nonneg.mpr hst), abs_of_nonneg (sub_nonneg.mpr hst),
        abs_sub_comm] using hcp_le (t - s).toNNReal
  have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(ν.real Set.univ * |s - t|))))
      (𝓝[Set.Ici 0] t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(ν.real Set.univ * |s - t|))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub (Real.continuous_exp.comp (by fun_prop)))
    simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ zero_le)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hbd))

/-- The canonical compound Poisson process is a càdlàg Lévy process under
`canonicalCompoundPoissonLaw Q`. -/
theorem isLevyProcess_canonicalCompoundPoisson (r : ℝ≥0) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    IsLevyProcess (canonicalCompoundPoissonLaw Q) (canonicalCompoundPoisson r) := by
  have _ : IsFiniteMeasure ((r : ℝ≥0∞) • Q) := ⟨by simp [smul_apply, ENNReal.coe_lt_top]⟩
  refine ⟨⟨inferInstance, fun t _ ↦ measurable_canonicalCompoundPoisson r t,
      ae_of_all _ (canonicalCompoundPoisson_zero_time r),
      hasIndepIncrements_canonicalCompoundPoisson r Q, fun s t hs hst ↦ ?_,
      fun t ht ε hε ↦ tendsto_compoundPoisson_stochCont
        (fun t _ ↦ measurable_canonicalCompoundPoisson r t) ((r : ℝ≥0∞) • Q)
        (fun s t hs hst ↦ (hasLaw_canonicalCompoundPoisson_sub r Q hs hst).map_eq) ht hε⟩,
    isCadlag_canonicalCompoundPoisson r, canonicalCompoundPoisson_zero_time r⟩
  have h1 := (hasLaw_canonicalCompoundPoisson_sub r Q hs hst).map_eq
  have h2 := (hasLaw_canonicalCompoundPoisson_sub r Q le_rfl (sub_nonneg.mpr hst)).map_eq
  simp only [canonicalCompoundPoisson_zero_time, sub_zero] at h2
  exact h1.trans h2.symm

end CanonicalCPP

/-! ### Section 2: Interarrival Times, Selected Jumps, and Probability Bounds -/

section InterarrivalAndSelectedJumps

/-- The `k`-th canonical inter-arrival time `w k / r` on `ℕ → ℝ≥0`. -/
def canonicalInterarrival (r : ℝ≥0) (k : ℕ) (w : ℕ → ℝ≥0) : ℝ := (w k : ℝ) / (r : ℝ)

/-- Defining equation for `canonicalInterarrival`. -/
theorem canonicalInterarrival_def (r : ℝ≥0) (k : ℕ) (w : ℕ → ℝ≥0) :
    canonicalInterarrival r k w = (w k : ℝ) / (r : ℝ) := (rfl)

/-- The `k`-th canonical jump time `∑ j ∈ Finset.range (k + 1), canonicalInterarrival r j w`. -/
def canonicalJumpTime (r : ℝ≥0) (k : ℕ) (w : ℕ → ℝ≥0) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), canonicalInterarrival r j w

/-- Defining equation for `canonicalJumpTime`. -/
theorem canonicalJumpTime_def (r : ℝ≥0) (k : ℕ) (w : ℕ → ℝ≥0) :
    canonicalJumpTime r k w = ∑ j ∈ Finset.range (k + 1), canonicalInterarrival r j w := (rfl)

private lemma measurable_canonicalInterarrival (r : ℝ≥0) (k : ℕ) :
    Measurable (canonicalInterarrival r k) :=
  (show canonicalInterarrival r k = fun w ↦ (w k : ℝ) / (r : ℝ) from
      funext (canonicalInterarrival_def r k)) ▸
    (NNReal.continuous_coe.measurable.comp (measurable_pi_apply k)).div_const _

private lemma hasLaw_coe_eval_unitExpSeqLaw (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) (expMeasure 1) unitExpSeqLaw := by
  have _ := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hev : HasLaw (fun w : ℕ → ℝ≥0 ↦ w k) (nnrealExpMeasure 1) unitExpSeqLaw := by
    rw [unitExpSeqLaw_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) k).hasLaw
  have hmap : (nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
    rw [nnrealExpMeasure_def, Measure.map_map NNReal.continuous_coe.measurable
      measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure 1] with x hx; exact Real.coe_toNNReal x hx.le
  simpa only [hmap] using (hasLaw_map (P := nnrealExpMeasure 1) (X := NNReal.toReal)
    NNReal.continuous_coe.measurable.aemeasurable).fun_comp hev

private lemma hasLaw_canonicalInterarrival {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    HasLaw (canonicalInterarrival r k) (expMeasure (r : ℝ)) unitExpSeqLaw := by
  have hcomp := (hasLaw_map (P := expMeasure 1) (X := ((r : ℝ)⁻¹ * ·))
    (measurable_const_mul _).aemeasurable).fun_comp (hasLaw_coe_eval_unitExpSeqLaw k)
  rw [expMeasure_map_const_mul (r := 1) (inv_pos.mpr (NNReal.coe_pos.mpr hr)),
    div_inv_eq_mul, one_mul] at hcomp
  exact hcomp.congr (ae_of_all _ fun w ↦ by simp [canonicalInterarrival_def, div_eq_inv_mul])

/-- Almost surely under `unitExpSeqLaw`, every inter-arrival increment `w j` is positive. -/
theorem ae_pos_unitExpSeqLaw : ∀ᵐ w ∂unitExpSeqLaw, ∀ j : ℕ, 0 < w j := by
  rw [ae_all_iff]; intro j
  filter_upwards [ae_pos_of_hasLaw_expMeasure (hasLaw_coe_eval_unitExpSeqLaw j)] with w hw
  exact NNReal.coe_pos.mp hw

/-- Almost surely under `unitExpSeqLaw`, the partial sums `∑ j ∈ Finset.range n, w j` diverge to
`+∞`. -/
theorem ae_tendsto_sum_unitExpSeqLaw :
    ∀ᵐ w ∂unitExpSeqLaw, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w j) atTop atTop := by
  have _ := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hind : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) unitExpSeqLaw := by
    rw [unitExpSeqLaw_def]; exact iIndepFun_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1)
  simpa only [arrival_def] using
    ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0)) hind hasLaw_coe_eval_unitExpSeqLaw

/-- On nonexplosive positive inter-arrival sequences, `k < N_t^{(r)}(w)` iff the `k`-th canonical
jump time is at most `t`. -/
theorem lt_poissonCountingProcess_iff_canonicalJumpTime_le {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht : 0 ≤ t) {w : ℕ → ℝ≥0} (hw : ∀ j : ℕ, 0 < w j)
    (htend : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w j) atTop atTop) (k : ℕ) :
    k < poissonCountingProcess r t.toNNReal w ↔ canonicalJumpTime r k w ≤ t := by
  let T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n u ↦ u n
  have htend' : Tendsto (fun n ↦ arrival T n w) atTop atTop := by simpa [arrival_def] using htend
  have h0 : renewalCountNat T 0 w = 0 := by
    by_contra hne
    have h1 := (le_renewalCountNat_iff htend').mp (Nat.pos_of_ne_zero hne)
    rw [arrival_def, Finset.sum_range_one] at h1; exact (hw 0).not_ge h1
  rw [poissonCountingProcess_def]
  change k < renewalCountNat T (r * t.toNNReal) w - renewalCountNat T 0 w ↔ _
  rw [h0, Nat.sub_zero, Nat.lt_iff_add_one_le, le_renewalCountNat_iff htend', arrival_def]
  have hcoe : (((∑ j ∈ Finset.range (k + 1), w j : ℝ≥0) : ℝ)) =
      ∑ j ∈ Finset.range (k + 1), (w j : ℝ) := by push_cast; rfl
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal t ht, hcoe]
  simp_rw [canonicalJumpTime_def, canonicalInterarrival_def, ← Finset.sum_div]
  rw [div_le_iff₀ (NNReal.coe_pos.mpr hr), mul_comm t (r : ℝ)]

/-- On a nonexplosive positive sequence with `canonicalJumpTime r (m - 1) w ≤ T_c <
canonicalJumpTime r m w` (`1 ≤ m`), `canonicalCompoundPoisson r s (w, z₂)` on `[0, T_c]` is the
explicit sum of selected jump sizes up to time `s`, and equals `∑ j ∈ Finset.range m, z₂ j` at
`T_c`. -/
theorem canonicalCompoundPoisson_eq_sum_of_selectedJumps {r : ℝ≥0} (hr : 0 < r)
    {w : ℕ → ℝ≥0} (hw : ∀ j : ℕ, 0 < w j)
    (htend : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w j) atTop atTop)
    {m : ℕ} (hm : 1 ≤ m) {T_c : ℝ} (hT : 0 ≤ T_c)
    (hle : canonicalJumpTime r (m - 1) w ≤ T_c) (hlt : T_c < canonicalJumpTime r m w)
    (z₂ : ℕ → ℝ) :
    (∀ s ∈ Set.Icc 0 T_c, canonicalCompoundPoisson r s (w, z₂) =
      ∑ j ∈ Finset.range m, if canonicalInterarrival r 0 w +
          ∑ i ∈ Finset.Ico 1 (j + 1), canonicalInterarrival r i w ≤ s then z₂ j else 0) ∧
      canonicalCompoundPoisson r T_c (w, z₂) = ∑ j ∈ Finset.range m, z₂ j := by
  have hm_lt := (lt_poissonCountingProcess_iff_canonicalJumpTime_le hr hT hw htend (m - 1)).mpr hle
  have hm_nlt := mt (lt_poissonCountingProcess_iff_canonicalJumpTime_le hr hT hw htend m).mp
    hlt.not_ge
  have hNT : poissonCountingProcess r T_c.toNNReal w = m := by omega
  have hjump (j : ℕ) : canonicalInterarrival r 0 w +
      ∑ i ∈ Finset.Ico 1 (j + 1), canonicalInterarrival r i w = canonicalJumpTime r j w := by
    rw [canonicalJumpTime_def, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos j)]
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hNs : poissonCountingProcess r s.toNNReal w ≤ m :=
      hNT ▸ monotone_poissonCountingProcess r w (Real.toNNReal_le_toNNReal hs.2)
    rw [canonicalCompoundPoisson_apply r hs.1]
    simp_rw [hjump, ← lt_poissonCountingProcess_iff_canonicalJumpTime_le hr hs.1 hw htend]
    rw [← Finset.sum_filter, show (Finset.range m).filter
        (· < poissonCountingProcess r s.toNNReal w) =
        Finset.range (poissonCountingProcess r s.toNNReal w) from by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  · rw [canonicalCompoundPoisson_apply r hT, hNT]

/-- Exact density integral for the zeroth canonical inter-arrival time on `B ⊆ [0, ∞)`. -/
theorem unitExpSeqLaw_interarrival_zero_mem_eq {r : ℝ≥0} (hr : 0 < r) {B : Set ℝ}
    (hBm : MeasurableSet B) (hB : B ⊆ Set.Ici 0) :
    unitExpSeqLaw {w | canonicalInterarrival r 0 w ∈ B} =
      ∫⁻ x in B, ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * x)) := by
  rw [show {w | canonicalInterarrival r 0 w ∈ B} = canonicalInterarrival r 0 ⁻¹' B from rfl,
    ← Measure.map_apply (measurable_canonicalInterarrival r 0) hBm,
    (hasLaw_canonicalInterarrival hr 0).map_eq, TauCeti.Probability.expMeasure_eq_withDensity,
    withDensity_apply _ hBm]
  exact setLIntegral_congr_fun hBm fun x hx ↦ by rw [exponentialPDF_of_nonneg (hB hx), neg_mul]

/-- Lower bound for the density integral of the zeroth canonical inter-arrival time on
`B ⊆ [a, b]` with `0 ≤ a`. -/
theorem unitExpSeqLaw_interarrival_zero_mem_ge {r : ℝ≥0} (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a)
    {B : Set ℝ} (hBm : MeasurableSet B) (hB : B ⊆ Set.Icc a b) :
    ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * b)) * volume B ≤
      unitExpSeqLaw {w | canonicalInterarrival r 0 w ∈ B} := by
  calc ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * b)) * volume B
      = ∫⁻ _ in B, ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * b)) :=
        (setLIntegral_const B _).symm
    _ ≤ ∫⁻ x in B, ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * x)) :=
        setLIntegral_mono' hBm fun x hx ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(hB hx).2, r.coe_nonneg]))
            r.coe_nonneg)
    _ = unitExpSeqLaw {w | canonicalInterarrival r 0 w ∈ B} :=
        (unitExpSeqLaw_interarrival_zero_mem_eq hr hBm (hB.trans fun _ hx ↦ ha.trans hx.1)).symm

/-- Poisson lower bound for `∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δ` under
`unitExpSeqLaw`. -/
theorem unitExpSeqLaw_sum_interarrival_Ico_le {r : ℝ≥0} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal (Real.exp (-((r : ℝ) * δ)) * ((r : ℝ) * δ) ^ (m - 1) / ((m - 1)! : ℝ)) ≤
      unitExpSeqLaw {w | ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δ} := by
  have _ := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let T' : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k w ↦ w (k + 1)
  have hind : iIndepFun T' unitExpSeqLaw := by
    rw [unitExpSeqLaw_def]
    exact (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1)).precomp Nat.succ_injective
  have hlaw : ∀ k, HasLaw (fun w ↦ (T' k w : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) unitExpSeqLaw :=
    fun k ↦ by simpa only [NNReal.coe_one] using hasLaw_coe_eval_unitExpSeqLaw (k + 1)
  have hprob := measureReal_renewalCountNat_eq_of_expMeasure hind hlaw (r * δ.toNNReal) (m - 1)
  have hsub : {w | renewalCountNat T' (r * δ.toNNReal) w = m - 1} ⊆
      {w | ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δ} := fun w hw ↦ by
    change renewalCountNat T' (r * δ.toNNReal) w = m - 1 at hw
    change ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δ
    rcases eq_or_lt_of_le hm with rfl | hm1
    · simp [hδ]
    · have htend : Tendsto (fun n ↦ arrival T' n w) atTop atTop := by
        by_contra hnot; rw [renewalCountNat_eq_zero_of_not_tendsto T' hnot] at hw; omega
      have harr := (renewalCountNat_eq_iff htend).mp hw |>.1
      have harr_eq : (arrival T' (m - 1) w : ℝ) / (r : ℝ) =
          ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w := by
        simp only [arrival_def, NNReal.coe_sum, Finset.sum_div]
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [canonicalInterarrival_def, T', add_comm]
      rw [← harr_eq, div_le_iff₀ (NNReal.coe_pos.mpr hr)]
      calc (arrival T' (m - 1) w : ℝ) ≤ ((r * δ.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr harr
        _ = δ * (r : ℝ) := by rw [NNReal.coe_mul, Real.coe_toNNReal δ hδ, mul_comm]
  calc ENNReal.ofReal (Real.exp (-((r : ℝ) * δ)) * ((r : ℝ) * δ) ^ (m - 1) / ((m - 1)! : ℝ))
      = unitExpSeqLaw {w | renewalCountNat T' (r * δ.toNNReal) w = m - 1} := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top unitExpSeqLaw _), ← measureReal_def, hprob]
        simp [Real.coe_toNNReal δ hδ]
    _ ≤ unitExpSeqLaw {w | ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δ} :=
        measure_mono hsub

/-- Exact exponential survival probability for `canonicalInterarrival r k`. -/
theorem unitExpSeqLaw_interarrival_gt {r : ℝ≥0} (hr : 0 < r) (k : ℕ) {T_c : ℝ} (hT : 0 ≤ T_c) :
    unitExpSeqLaw {w | T_c < canonicalInterarrival r k w} =
      ENNReal.ofReal (Real.exp (-(r : ℝ) * T_c)) := by
  rw [show {w | T_c < canonicalInterarrival r k w} = canonicalInterarrival r k ⁻¹' Set.Ioi T_c from
      rfl, ← Measure.map_apply (measurable_canonicalInterarrival r k) measurableSet_Ioi,
    (hasLaw_canonicalInterarrival hr k).map_eq,
    measure_Ioi_expMeasure (NNReal.coe_pos.mpr hr) T_c, ite_eq_left hT, neg_mul]

/-- If `Q (Set.Iio a) = 0`, then almost surely under `canonicalCompoundPoissonLaw Q`, every
jump mark satisfies `a ≤ z.2 k`. -/
theorem ae_canonicalCompoundPoissonLaw_jump_ge (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {a : ℝ} (hQ : Q (Set.Iio a) = 0) :
    ∀ᵐ z ∂canonicalCompoundPoissonLaw Q, ∀ k : ℕ, a ≤ z.2 k := by
  rw [ae_all_iff]; intro k
  have hmap : (canonicalCompoundPoissonLaw Q).map (fun z ↦ z.2 k) = Q := by
    rw [canonicalCompoundPoissonLaw_def, show (fun z : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ z.2 k) =
        (fun v : ℕ → ℝ ↦ v k) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  refine ae_iff.mpr ?_
  rw [show {z : (ℕ → ℝ≥0) × (ℕ → ℝ) | ¬ a ≤ z.2 k} =
      (fun z : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ z.2 k) ⁻¹' Set.Iio a by ext z; simp,
    ← Measure.map_apply (f := fun z : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ z.2 k)
      ((measurable_pi_apply k).comp measurable_snd) measurableSet_Iio, hmap, hQ]

end InterarrivalAndSelectedJumps

/-! ### Section 3: Process-Level Jump Thinning and Markov Coupling -/

section ProcessThinning

private lemma measurable_sub_of {Ω : Type*} (m : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ f ω - g ω) := hf.sub hg

private lemma measurable_prodMk_of {Ω β γ : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  hf.prodMk hg

private lemma measurable_pi_of {Ω ι : Type*} (m : MeasurableSpace Ω) {f : Ω → ι → ℝ}
    (hf : ∀ i, Measurable[m] (fun ω ↦ f ω i)) : Measurable[m] f := measurable_pi_iff.mpr hf

private lemma measurable_const_of {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    (c : β) : Measurable[m] (fun _ : Ω ↦ c) := measurable_const

private lemma measurableSet_biInter_of {Ω ι : Type*} (m : MeasurableSpace Ω) (S : Finset ι)
    {s : ι → Set Ω} (hs : ∀ i ∈ S, MeasurableSet[m] (s i)) : MeasurableSet[m] (⋂ i ∈ S, s i) :=
  Finset.measurableSet_biInter S hs

private def jumpRamp' (a ε x : ℝ) : ℝ := max 0 (min 1 ((x - (a - ε)) / ε)) * x

private lemma continuous_jumpRamp' {a ε : ℝ} : Continuous (jumpRamp' a ε) := by
  unfold jumpRamp'; fun_prop

private lemma jumpRamp'_of_le {a ε x : ℝ} (hε : 0 < ε) (hx : x ≤ a - ε) : jumpRamp' a ε x = 0 := by
  have h0 : (x - (a - ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le
  simp [jumpRamp', min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma jumpRamp'_of_ge {a ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : a ≤ x) :
    jumpRamp' a ε x = x := by
  have h1 : 1 ≤ (x - (a - ε)) / ε := (one_le_div hε).mpr (by linarith)
  simp [jumpRamp', min_eq_left h1]

private def largeJumpSkeleton (a t : ℝ) (g : ℝ≥0 → ℝ) : ℝ :=
  if t ≤ 0 then 0 else (liminf (fun m : ℕ ↦ liminf (fun N : ℕ ↦ ENNReal.ofReal
    (dyadicJumpSum (jumpRamp' a (a / ((m : ℝ) + 3))) (fun x ↦ g x.toNNReal) t N))
      atTop) atTop).toReal

private lemma measurable_largeJumpSkeleton (a t : ℝ) : Measurable (largeJumpSkeleton a t) := by
  by_cases ht : t ≤ 0
  · rw [show largeJumpSkeleton a t = fun _ ↦ 0 from funext fun _ ↦ by
      simp [largeJumpSkeleton, ht]]; exact measurable_const
  · rw [show largeJumpSkeleton a t = fun g ↦ (liminf (fun m : ℕ ↦ liminf (fun N : ℕ ↦
        ENNReal.ofReal (dyadicJumpSum (jumpRamp' a (a / ((m : ℝ) + 3))) (fun x ↦ g x.toNNReal)
          t N)) atTop) atTop).toReal from funext fun _ ↦ by simp [largeJumpSkeleton, ht]]
    refine Measurable.ennreal_toReal (Measurable.liminf fun m ↦ Measurable.liminf fun N ↦
      ENNReal.measurable_ofReal.comp ?_)
    simp_rw [dyadicJumpSum_def]
    exact Finset.measurable_sum _ fun k _ ↦ continuous_jumpRamp'.measurable.comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))

private lemma largeJumpSkeleton_eq_of_eqOn {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {g : ℝ≥0 → ℝ} (hg : ∀ x ∈ Set.Icc (0 : ℝ) t, g x.toNNReal = f x) :
    largeJumpSkeleton a t g = largeJumpPart f a t := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp [largeJumpSkeleton, largeJumpPart_of_nonpos]
  let ε (m : ℕ) : ℝ := a / ((m : ℝ) + 3)
  have hεp (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hδp (m : ℕ) : 0 < a - ε m := by
    have : ε m ≤ a / 3 := div_le_div_of_nonneg_left ha.le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hgap (s : ℝ) : ∃ m : ℕ, pathJump f s < a → pathJump f s ≤ a - ε m := by
    by_cases hlt : pathJump f s < a
    · obtain ⟨m, hm⟩ := exists_nat_gt (a / (a - pathJump f s))
      refine ⟨m, fun _ ↦ ?_⟩
      have h1 : ε m < a - pathJump f s := by
        dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
        have h2 : a < (a - pathJump f s) * (m : ℝ) := by
          rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm
        linarith [show 0 < 3 * (a - pathJump f s) by positivity]
      linarith
    · exact ⟨0, fun h ↦ absurd h hlt⟩
  choose m0 hm0 using hgap
  let M := (finite_largeJumpSet hf (half_pos ha) t).toFinset.sup m0
  have hramp : Tendsto (fun m : ℕ ↦ ∑ s ∈ (finite_largeJumpSet hf (hδp m) t).toFinset,
      jumpRamp' a (ε m) (pathJump f s)) atTop (𝓝 (largeJumpPart f a t)) := by
    rw [largeJumpPart_eq_sum hf ha t]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
    dsimp only
    have hδm : a / 2 ≤ a - ε m := by
      have : ε m ≤ a / 3 := div_le_div_of_nonneg_left ha.le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hsub : (finite_largeJumpSet hf ha t).toFinset ⊆
        (finite_largeJumpSet hf (hδp m) t).toFinset := fun s hs ↦ by
      rw [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs ⊢
      exact ⟨hs.1, by linarith [hεp m, hs.2]⟩
    symm; rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun s hs ↦ by
        rw [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs
        exact jumpRamp'_of_ge (hεp m) hs.2
    · intro s hs hnot
      rw [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs
      have hlt : pathJump f s < a := by
        by_contra! hge
        exact hnot ((finite_largeJumpSet hf ha t).mem_toFinset.mpr
          ((mem_largeJumpSet_iff ..).mpr ⟨hs.1, hge⟩))
      have hsS : s ∈ (finite_largeJumpSet hf (half_pos ha) t).toFinset :=
        (finite_largeJumpSet hf (half_pos ha) t).mem_toFinset.mpr
          ((mem_largeJumpSet_iff ..).mpr ⟨hs.1, hδm.trans hs.2⟩)
      have hεm : ε m ≤ ε (m0 s) := by dsimp only [ε]; gcongr; exact (Finset.le_sup hsS).trans hm
      exact jumpRamp'_of_le (hεp m) ((hm0 s hlt).trans (by linarith))
  rw [largeJumpSkeleton, ite_eq_right (not_le.mpr ht0)]
  have hinner (m : ℕ) : liminf (fun N : ℕ ↦ ENNReal.ofReal
      (dyadicJumpSum (jumpRamp' a (ε m)) (fun x ↦ g x.toNNReal) t N)) atTop =
      ENNReal.ofReal (∑ s ∈ (finite_largeJumpSet hf (hδp m) t).toFinset,
        jumpRamp' a (ε m) (pathJump f s)) := by
    have hdyad (N : ℕ) : dyadicJumpSum (jumpRamp' a (ε m)) (fun x ↦ g x.toNNReal) t N =
        dyadicJumpSum (jumpRamp' a (ε m)) f t N := by
      rw [dyadicJumpSum_def, dyadicJumpSum_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 ≤ N + 1 := Finset.mem_range.mp hk
      rw [hg _ ⟨by positivity, mul_le_of_le_one_left ht0.le ((div_le_one (by positivity)).mpr
          (by exact_mod_cast hk1))⟩,
        hg _ ⟨by positivity, mul_le_of_le_one_left ht0.le ((div_le_one (by positivity)).mpr
          (by exact_mod_cast (k.le_succ.trans hk1)))⟩]
    simp_rw [hdyad]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_dyadicJumpSum continuous_jumpRamp'
      (hδp m) (fun _ hx ↦ jumpRamp'_of_le (hεp m) hx) hf ht0.le)).liminf_eq
  simp_rw [show ∀ m : ℕ, liminf (fun N : ℕ ↦ ENNReal.ofReal (dyadicJumpSum
      (jumpRamp' a (a / ((m : ℝ) + 3))) (fun x ↦ g x.toNNReal) t N)) atTop =
      ENNReal.ofReal (∑ s ∈ (finite_largeJumpSet hf (hδp m) t).toFinset,
        jumpRamp' a (ε m) (pathJump f s)) from hinner]
  have hl := ((ENNReal.continuous_ofReal.tendsto _).comp hramp).liminf_eq
  simp only [Function.comp_def] at hl
  rw [hl, ENNReal.toReal_ofReal (largeJumpPart_nonneg f ha.le t)]

/-- `largeJumpPart (ξ · ω) a t` is `levyFiltration ξ T`-measurable for `0 ≤ t ≤ T`. -/
theorem measurable_levyFiltration_largeJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t T : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) : Measurable[levyFiltration ξ T] (fun ω ↦ largeJumpPart (ξ · ω) a t) := by
  let extPath (ω : Ω) (s : ℝ≥0) : ℝ := if (s : ℝ) ≤ T then ξ s.val ω else 0
  have hext : Measurable[levyFiltration ξ T] extPath := measurable_pi_of _ fun s ↦ by
    by_cases hs : (s : ℝ) ≤ T
    · rw [show (fun ω ↦ extPath ω s) = ξ s.val from funext fun ω ↦ by simp [extPath, hs]]
      exact measurable_eval_levyFiltration ξ ⟨s.val_nonneg, hs⟩
    · rw [show (fun ω ↦ extPath ω s) = fun _ ↦ 0 from funext fun ω ↦ by simp [extPath, hs]]
      exact measurable_const_of _ 0
  have heq : (fun ω ↦ largeJumpPart (ξ · ω) a t) = largeJumpSkeleton a t ∘ extPath := by
    ext ω; symm; refine largeJumpSkeleton_eq_of_eqOn ha ht0 (hξ.isCadlag ω) fun x hx ↦ ?_
    simp [extPath, Real.coe_toNNReal x hx.1, hx.2.trans htT]
  exact heq ▸ (measurable_largeJumpSkeleton a t).comp hext

/-- `smallJumpPart ξ a t` is `levyFiltration ξ T`-measurable for `0 ≤ t ≤ T`. -/
theorem measurable_levyFiltration_smallJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t T : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) : Measurable[levyFiltration ξ T] (smallJumpPart ξ a t) := by
  have heq : smallJumpPart ξ a t = fun ω ↦ ξ t ω - largeJumpPart (ξ · ω) a t :=
    funext (smallJumpPart_def ξ a t)
  exact heq ▸ measurable_sub_of (levyFiltration ξ T) (measurable_eval_levyFiltration ξ ⟨ht0, htT⟩)
    (measurable_levyFiltration_largeJumpPart hξ ha ht0 htT)

private lemma hasIndepIncrements_of_indepFun_past {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Sub E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℝ → Ω → ℝ} {Y : ℝ≥0 → Ω → E}
    (hY_past : ∀ s t : ℝ≥0, s ≤ t →
      Measurable[levyFiltration ξ (t : ℝ)] (fun ω ↦ Y t ω - Y s ω))
    (hY_fut : ∀ s t : ℝ≥0, s ≤ t →
      IndepFun (fun ω ↦ Y t ω - Y s ω)
        (fun ω (u : Set.Icc (0 : ℝ) (s : ℝ)) ↦ ξ u.val ω) P) :
    HasIndepIncrements Y P := by
  intro n t ht; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert (fun h ↦ (ha a h).false),
      ← ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]
    have hm_past : MeasurableSet[levyFiltration ξ (t a.castSucc : ℝ)]
        (⋂ i ∈ S, (fun ω ↦ Y (t i.succ) ω - Y (t i.castSucc) ω) ⁻¹' s i) :=
      measurableSet_biInter_of (levyFiltration ξ (t a.castSucc : ℝ)) S fun i hi ↦
        ((hY_past (t i.castSucc) (t i.succ) (ht (Fin.castSucc_le_succ i))).mono
          (levyFiltration_mono ξ (NNReal.coe_le_coe.mpr
            (ht (Fin.succ_le_castSucc_iff.mpr (ha i hi))))) le_rfl)
          (hs i (Finset.mem_insert_of_mem hi))
    rw [levyFiltration_def] at hm_past; obtain ⟨B, hBm, hBeq⟩ := hm_past
    have hm := (indepFun_iff_measure_inter_preimage_eq_mul.mp
      (hY_fut (t a.castSucc) (t a.succ) (ht (Fin.castSucc_le_succ a))))
      (s a) B (hs a (Finset.mem_insert_self a S)) hBm
    rwa [hBeq] at hm

private lemma identDistrib_future_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) (s : ℝ≥0) :
    IdentDistrib (fun ω (u : ℝ≥0) ↦ ξ ((s : ℝ) + u) ω - ξ (s : ℝ) ω)
      (fun ω (u : ℝ≥0) ↦ ξ (u : ℝ) ω) P P := by
  refine hξ.hasIndepIncrements.identDistrib_shift (fun u ↦ hξ.measurable_eval u.coe_nonneg)
    (ae_of_all _ hξ.zero_apply) s fun u v huv ↦ ?_
  have h1 := hξ.identDistrib_sub (add_nonneg s.coe_nonneg u.coe_nonneg)
    (add_le_add_right (NNReal.coe_le_coe.mpr huv) (s : ℝ))
  have h2 := hξ.identDistrib_sub u.coe_nonneg (NNReal.coe_le_coe.mpr huv)
  simp only [add_sub_add_left_eq_sub] at h1
  simpa only [NNReal.coe_add] using h1.trans h2.symm

private lemma smallLargePair_hasIndepIncrements_and_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) :
    let Z : ℝ≥0 → Ω → ℝ × ℝ :=
      fun t ω ↦ (smallJumpPart ξ a (t : ℝ) ω, largeJumpPart (ξ · ω) a (t : ℝ))
    HasIndepIncrements Z P ∧
      ∀ {s t : ℝ≥0}, s ≤ t → IdentDistrib (fun ω ↦ Z t ω - Z s ω) (Z (t - s)) P P := by
  intro Z
  have hprob := hξ.isProbabilityMeasure
  let Φ (u : ℝ≥0) (g : ℝ≥0 → ℝ) : ℝ × ℝ :=
    (g u - largeJumpSkeleton a u g, largeJumpSkeleton a u g)
  have hΦm (u : ℝ≥0) : Measurable (Φ u) :=
    ((measurable_pi_apply u).sub (measurable_largeJumpSkeleton a u)).prodMk
      (measurable_largeJumpSkeleton a u)
  have hLsub {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
      largeJumpPart (ξ · ω) a (t : ℝ) - largeJumpPart (ξ · ω) a (s : ℝ) =
        largeJumpSkeleton a ((t : ℝ) - s) (fun u : ℝ≥0 ↦ ξ ((s : ℝ) + u) ω - ξ (s : ℝ) ω) := by
    rw [largeJumpPart_sub_eq_shift (hξ.isCadlag ω) ha s.coe_nonneg (NNReal.coe_le_coe.mpr hst)]
    symm
    exact largeJumpSkeleton_eq_of_eqOn ha (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
      ((hξ.shift s.coe_nonneg).isCadlag ω) fun x hx ↦ by rw [Real.coe_toNNReal x hx.1]
  have hLeq (u : ℝ≥0) (ω : Ω) :
      largeJumpPart (ξ · ω) a (u : ℝ) = largeJumpSkeleton a u (fun s : ℝ≥0 ↦ ξ (s : ℝ) ω) := by
    symm; exact largeJumpSkeleton_eq_of_eqOn ha u.coe_nonneg (hξ.isCadlag ω) fun x hx ↦ by
      rw [Real.coe_toNNReal x hx.1]
  have hZ_sub {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) : Z t ω - Z s ω =
      Φ (t - s) (fun u : ℝ≥0 ↦ ξ ((s : ℝ) + u) ω - ξ (s : ℝ) ω) := by
    have hs := hLsub hst ω
    ext <;> simp only [Z, Φ, Prod.fst_sub, Prod.snd_sub, smallJumpPart_def, NNReal.coe_sub hst,
      add_sub_cancel] <;> linarith
  have hZ_eq (u : ℝ≥0) (ω : Ω) : Z u ω = Φ u (fun s : ℝ≥0 ↦ ξ (s : ℝ) ω) := by
    ext <;> simp [Z, Φ, smallJumpPart_def, hLeq u ω]
  refine ⟨hasIndepIncrements_of_indepFun_past
    (fun s t hst ↦ measurable_prodMk_of (levyFiltration ξ (t : ℝ))
      (measurable_sub_of (levyFiltration ξ (t : ℝ))
        (measurable_levyFiltration_smallJumpPart hξ ha t.coe_nonneg le_rfl)
        (measurable_levyFiltration_smallJumpPart hξ ha s.coe_nonneg (NNReal.coe_le_coe.mpr hst)))
      (measurable_sub_of (levyFiltration ξ (t : ℝ))
        (measurable_levyFiltration_largeJumpPart hξ ha t.coe_nonneg le_rfl)
        (measurable_levyFiltration_largeJumpPart hξ ha s.coe_nonneg (NNReal.coe_le_coe.mpr hst))))
    fun s t hst ↦ by
      rw [show (fun ω ↦ Z t ω - Z s ω) = Φ (t - s) ∘
          (fun ω (u : ℝ≥0) ↦ ξ ((s : ℝ) + u) ω - ξ (s : ℝ) ω) from funext (hZ_sub hst)]
      exact (hξ.indepFun_past_future s.coe_nonneg).symm.comp (hΦm (t - s)) measurable_id,
    fun {s t} hst ↦ ?_⟩
  rw [show (fun ω ↦ Z t ω - Z s ω) = Φ (t - s) ∘
      (fun ω (u : ℝ≥0) ↦ ξ ((s : ℝ) + u) ω - ξ (s : ℝ) ω) from funext (hZ_sub hst),
    show Z (t - s) = Φ (t - s) ∘ (fun ω (u : ℝ≥0) ↦ ξ (u : ℝ) ω) from funext (hZ_eq (t - s))]
  exact (identDistrib_future_nnreal hξ s).comp (hΦm (t - s))

/-- The large-jump sum process `t ↦ largeJumpPart (ξ · ω) a t` is a càdlàg Lévy process under
`P`. -/
theorem isLevyProcess_largeJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) :
    IsLevyProcess P (fun t ω ↦ largeJumpPart (ξ · ω) a t) := by
  have hprob := hξ.isProbabilityMeasure
  let νa := hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)
  have _ := isFiniteMeasure_levy_restrict_Ici hξ.realLevyTriplet.isLevyMeasure ha
  obtain ⟨hZind, hZid⟩ := smallLargePair_hasIndepIncrements_and_identDistrib hξ ha
  have hmap : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → P.map (fun ω ↦ largeJumpPart (ξ · ω) a t -
      largeJumpPart (ξ · ω) a s) = compoundPoissonSemigroup νa (t - s).toNNReal :=
    fun s t hs hst ↦ by
      have hts := Real.toNNReal_le_toNNReal hst
      have hsub := ((hZid hts).comp measurable_snd).map_eq
      have hsub_nn : (t - s).toNNReal = t.toNNReal - s.toNNReal := by
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.mpr hst), NNReal.coe_sub hts,
          Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs]
      rw [show Prod.snd ∘ (fun ω ↦ (smallJumpPart ξ a _ ω, largeJumpPart (ξ · ω) a _) -
          (smallJumpPart ξ a _ ω, largeJumpPart (ξ · ω) a _)) = fun ω ↦
          largeJumpPart (ξ · ω) a t - largeJumpPart (ξ · ω) a s from by
        ext ω; simp [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)],
        show Prod.snd ∘ (fun ω ↦ (smallJumpPart ξ a _ ω, largeJumpPart (ξ · ω) a _)) =
          fun ω ↦ largeJumpPart (ξ · ω) a ((t.toNNReal - s.toNNReal : ℝ≥0) : ℝ) from rfl,
        (hasLaw_largeJumpPart_compoundPoissonSemigroup hξ ha
          (t.toNNReal - s.toNNReal).coe_nonneg).map_eq, Real.toNNReal_coe, ← hsub_nn] at hsub
      exact hsub
  refine ⟨⟨hprob, fun t _ ↦ measurable_largeJumpPart hξ ha t,
      ae_of_all _ fun _ ↦ largeJumpPart_of_nonpos _ a le_rfl,
      hZind.map' (f := AddMonoidHom.snd ℝ ℝ) measurable_snd, fun s t hs hst ↦ ?_,
      fun t ht ε hε ↦ tendsto_compoundPoisson_stochCont (fun t _ ↦ measurable_largeJumpPart hξ ha t)
        νa hmap ht hε⟩,
    fun ω ↦ isCadlag_largeJumpPart (hξ.isCadlag ω) ha, fun _ ↦ largeJumpPart_of_nonpos _ a le_rfl⟩
  have h0 := hmap le_rfl (sub_nonneg.mpr hst)
  simp only [largeJumpPart_of_nonpos _ a le_rfl, sub_zero] at h0; rw [hmap hs hst, h0]

/-- The small-jump process `t ↦ smallJumpPart ξ a t ω` is a càdlàg Lévy process under `P`. -/
theorem isLevyProcess_smallJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) :
    IsLevyProcess P (smallJumpPart ξ a) := by
  have hL := isLevyProcess_largeJumpPart hξ ha
  have hprob := hξ.isProbabilityMeasure
  obtain ⟨hZind, hZid⟩ := smallLargePair_hasIndepIncrements_and_identDistrib hξ ha
  refine ⟨⟨hprob, fun _ ht ↦ measurable_smallJumpPart hξ ha ht,
      ae_of_all _ (smallJumpPart_zero hξ.zero_apply a),
      hZind.map' (f := AddMonoidHom.fst ℝ ℝ) measurable_fst, fun s t hs hst ↦ ?_,
      fun t ht ε hε ↦ ?_⟩,
    isCadlag_smallJumpPart hξ ha, smallJumpPart_zero hξ.zero_apply a⟩
  · have hts := Real.toNNReal_le_toNNReal hst
    have hid := (hZid hts).comp measurable_fst
    have hsub_nn : (t - s).toNNReal = t.toNNReal - s.toNNReal := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.mpr hst), NNReal.coe_sub hts,
        Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs]
    simpa [Function.comp_def, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst),
      ← hsub_nn, Real.coe_toNNReal _ (sub_nonneg.mpr hst)] using hid.map_eq
  · have hbound : ∀ s ∈ Set.Ici (0 : ℝ), P {ω | ε < ‖smallJumpPart ξ a s ω -
        smallJumpPart ξ a t ω‖} ≤ P {ω | ε / 2 < ‖ξ s ω - ξ t ω‖} +
        P {ω | ε / 2 < ‖largeJumpPart (ξ · ω) a s - largeJumpPart (ξ · ω) a t‖} := fun s _ ↦
      (measure_mono fun ω hω ↦ by
        simp only [mem_union, mem_ofPred_eq] at hω ⊢; by_contra! hle
        have heq : smallJumpPart ξ a s ω - smallJumpPart ξ a t ω =
            (ξ s ω - ξ t ω) - (largeJumpPart (ξ · ω) a s - largeJumpPart (ξ · ω) a t) := by
          simp [smallJumpPart_def]; ring
        simp only [Real.norm_eq_abs] at hle hω; rw [heq] at hω
        linarith [abs_sub (ξ s ω - ξ t ω)
          (largeJumpPart (ξ · ω) a s - largeJumpPart (ξ · ω) a t)]).trans (measure_union_le _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hξ.tendsto_measure_norm_sub_gt ht (half_pos hε)).add
            (hL.tendsto_measure_norm_sub_gt ht (half_pos hε)))
      (Eventually.of_forall fun _ ↦ zero_le)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ hbound s hs))

private lemma hasIndepIncrements_prod_mk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ} (hX : HasIndepIncrements X P)
    (hY : HasIndepIncrements Y P) (hmX : ∀ t, Measurable (X t)) (hmY : ∀ t, Measurable (Y t)) :
    HasIndepIncrements (fun t (p : Ω × Ω) ↦ (X t p.1, Y t p.2)) (P.prod P) := by
  intro n t ht; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let ΔX (i : Fin n) (ω : Ω) : ℝ := X (t i.succ) ω - X (t i.castSucc) ω
  let ΔY (i : Fin n) (ω : Ω) : ℝ := Y (t i.succ) ω - Y (t i.castSucc) ω
  have hmΔX (i : Fin n) : Measurable (ΔX i) := (hmX _).sub (hmX _)
  have hmΔY (i : Fin n) : Measurable (ΔY i) := (hmY _).sub (hmY _)
  have hmZ (i : Fin n) : Measurable (fun p : Ω × Ω ↦ (ΔX i p.1, ΔY i p.2)) :=
    ((hmΔX i).comp measurable_fst).prodMk ((hmΔY i).comp measurable_snd)
  change (P.prod P) (⋂ i ∈ S, (fun p : Ω × Ω ↦ (ΔX i p.1, ΔY i p.2)) ⁻¹' s i) =
    ∏ i ∈ S, (P.prod P) ((fun p : Ω × Ω ↦ (ΔX i p.1, ΔY i p.2)) ⁻¹' s i)
  rw [Measure.prod_apply (Finset.measurableSet_biInter S fun i hi ↦ hmZ i (hs i hi))]
  have hslice (ω₁ : Ω) : P (Prod.mk ω₁ ⁻¹' ⋂ i ∈ S, (fun p : Ω × Ω ↦ (ΔX i p.1, ΔY i p.2)) ⁻¹'
      s i) = ∏ i ∈ S, (P.map (ΔY i)) (Prod.mk (ΔX i ω₁) ⁻¹' s i) := by
    rw [show Prod.mk ω₁ ⁻¹' (⋂ i ∈ S, (fun p : Ω × Ω ↦ (ΔX i p.1, ΔY i p.2)) ⁻¹' s i) =
        ⋂ i ∈ S, ΔY i ⁻¹' (Prod.mk (ΔX i ω₁) ⁻¹' s i) from by ext ω₂; simp,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hY n t ht)) S
        (fun i hi ↦ measurable_prodMk_left (hs i hi))]
    exact Finset.prod_congr rfl fun i hi ↦
      (Measure.map_apply (hmΔY i) (measurable_prodMk_left (hs i hi))).symm
  simp_rw [hslice]
  let g (i : Fin n) (x : ℝ) : ℝ≥0∞ := if h : i ∈ S then (P.map (ΔY i)) (Prod.mk x ⁻¹' s i) else 1
  have hmg (i : Fin n) : Measurable (g i) := by
    by_cases hi : i ∈ S
    · simp only [g, dite_eq_left hi]; exact _root_.measurable_measure_prodMk_left (hs i hi)
    · simp only [g, dite_eq_right hi]; exact measurable_const
  rw [show (∫⁻ ω₁, ∏ i ∈ S, (P.map (ΔY i)) (Prod.mk (ΔX i ω₁) ⁻¹' s i) ∂P) =
      ∫⁻ ω₁, ∏ i ∈ S, g i (ΔX i ω₁) ∂P from lintegral_congr fun ω₁ ↦ Finset.prod_congr rfl
        fun i hi ↦ by simp [g, hi],
    lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω₁ ↦ g i (ΔX i ω₁))
      ((hX n t ht).comp g hmg) (fun i ↦ (hmg i).comp (hmΔX i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.prod_apply (hmZ i (hs i hi))]
  exact lintegral_congr fun ω₁ ↦ by
    simp only [g, dite_eq_left hi, Measure.map_apply (hmΔY i) (measurable_prodMk_left (hs i hi))]
    rfl

private lemma identDistrib_small_large_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ (smallJumpPart ξ a (t : ℝ) ω, largeJumpPart (ξ · ω) a (t : ℝ)))
      (fun (p : Ω × Ω) (t : ℝ≥0) ↦
        (smallJumpPart ξ a (t : ℝ) p.1, largeJumpPart (ξ · p.2) a (t : ℝ))) P (P.prod P) := by
  have hprob := hξ.isProbabilityMeasure
  have hS := isLevyProcess_smallJumpPart hξ ha
  have hL := isLevyProcess_largeJumpPart hξ ha
  obtain ⟨hZind, hZid⟩ := smallLargePair_hasIndepIncrements_and_identDistrib hξ ha
  let Z (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
    (smallJumpPart ξ a (t : ℝ) ω, largeJumpPart (ξ · ω) a (t : ℝ))
  let Z' (t : ℝ≥0) (p : Ω × Ω) : ℝ × ℝ :=
    (smallJumpPart ξ a (t : ℝ) p.1, largeJumpPart (ξ · p.2) a (t : ℝ))
  have hindZ' := hasIndepIncrements_prod_mk hS.hasIndepIncrements hL.hasIndepIncrements
    (fun t ↦ hS.measurable_eval t.coe_nonneg) (fun t ↦ hL.measurable_eval t.coe_nonneg)
  refine hZind.identDistrib hindZ'
    (fun t ↦ (hS.measurable_eval t.coe_nonneg).prodMk (hL.measurable_eval t.coe_nonneg))
    (fun t ↦ ((hS.measurable_eval t.coe_nonneg).comp measurable_fst).prodMk
      ((hL.measurable_eval t.coe_nonneg).comp measurable_snd))
    (ae_of_all _ fun ω ↦ by simp [hS.zero_apply])
    (ae_of_all _ fun p ↦ by simp [hS.zero_apply]) fun s t hst ↦ ?_
  have hmap_Z : P.map (Z (t - s)) = (P.map (smallJumpPart ξ a ((t - s : ℝ≥0) : ℝ))).prod
      (P.map (fun ω ↦ largeJumpPart (ξ · ω) a ((t - s : ℝ≥0) : ℝ))) :=
    (indepFun_smallJumpPart_largeJumpPart_at hξ ha (t - s).coe_nonneg).map_prod_eq_prod_map_map
      (hS.measurable_eval (t - s).coe_nonneg).aemeasurable
      (hL.measurable_eval (t - s).coe_nonneg).aemeasurable
  have hmap_Z' : (P.prod P).map (fun p ↦ Z' t p - Z' s p) =
      (P.map (smallJumpPart ξ a ((t - s : ℝ≥0) : ℝ))).prod
        (P.map (fun ω ↦ largeJumpPart (ξ · ω) a ((t - s : ℝ≥0) : ℝ))) := by
    let f1 : Ω → ℝ := fun ω₁ ↦ smallJumpPart ξ a (t : ℝ) ω₁ - smallJumpPart ξ a (s : ℝ) ω₁
    let f2 : Ω → ℝ := fun ω₂ ↦ largeJumpPart (ξ · ω₂) a (t : ℝ) - largeJumpPart (ξ · ω₂) a (s : ℝ)
    have hf1m : Measurable f1 :=
      (hS.measurable_eval t.coe_nonneg).sub (hS.measurable_eval s.coe_nonneg)
    have hf2m : Measurable f2 :=
      (hL.measurable_eval t.coe_nonneg).sub (hL.measurable_eval s.coe_nonneg)
    have hmap1 : P.map f1 = P.map (smallJumpPart ξ a ((t - s : ℝ≥0) : ℝ)) := by
      dsimp only [f1]
      rw [hS.map_sub_eq s.coe_nonneg (NNReal.coe_le_coe.mpr hst), NNReal.coe_sub hst]
    have hmap2 : P.map f2 = P.map (fun ω ↦ largeJumpPart (ξ · ω) a ((t - s : ℝ≥0) : ℝ)) := by
      dsimp only [f2]
      rw [hL.map_sub_eq s.coe_nonneg (NNReal.coe_le_coe.mpr hst), NNReal.coe_sub hst]
    rw [show (fun p : Ω × Ω ↦ Z' t p - Z' s p) = Prod.map f1 f2 from rfl,
      ← Measure.map_prod_map P P hf1m hf2m, hmap1, hmap2]
  refine ⟨((hS.measurable_eval t.coe_nonneg).sub (hS.measurable_eval s.coe_nonneg) |>.prodMk
    ((hL.measurable_eval t.coe_nonneg).sub (hL.measurable_eval s.coe_nonneg))).aemeasurable,
    (((hS.measurable_eval t.coe_nonneg).sub (hS.measurable_eval s.coe_nonneg) |>.comp
      measurable_fst).prodMk (((hL.measurable_eval t.coe_nonneg).sub
        (hL.measurable_eval s.coe_nonneg)).comp measurable_snd)).aemeasurable, ?_⟩
  rw [(hZid hst).map_eq, hmap_Z, hmap_Z']

/-- For any index family `τ : ι → ℝ≥0`, the small-jump process and large-jump process
evaluated along `τ` are independent under `P`. -/
theorem indepFun_smallJumpPart_largeJumpPart_countable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a)
    {ι : Type*} (τ : ι → ℝ≥0) :
    IndepFun (fun ω (i : ι) ↦ smallJumpPart ξ a (τ i : ℝ) ω)
      (fun ω (i : ι) ↦ largeJumpPart (ξ · ω) a (τ i : ℝ)) P := by
  have hprob := hξ.isProbabilityMeasure
  let π : (ℝ≥0 → ℝ × ℝ) → (ι → ℝ) × (ι → ℝ) := fun f ↦ (fun i ↦ (f (τ i)).1, fun i ↦ (f (τ i)).2)
  have hπ : Measurable π :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply (τ i))).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply (τ i)))
  have hid := (identDistrib_small_large_prod hξ ha).comp hπ
  have hmS : Measurable (fun ω (i : ι) ↦ smallJumpPart ξ a (τ i : ℝ) ω) :=
    Measurable.of_eval fun i ↦ measurable_smallJumpPart hξ ha (τ i).coe_nonneg
  have hmL : Measurable (fun ω (i : ι) ↦ largeJumpPart (ξ · ω) a (τ i : ℝ)) :=
    Measurable.of_eval fun i ↦ measurable_largeJumpPart hξ ha (τ i : ℝ)
  have hindP2 : IndepFun (fun (p : Ω × Ω) (i : ι) ↦ smallJumpPart ξ a (τ i : ℝ) p.1)
      (fun (p : Ω × Ω) (i : ι) ↦ largeJumpPart (ξ · p.2) a (τ i : ℝ)) (P.prod P) :=
    indepFun_prod hmS hmL
  rw [indepFun_iff_map_prod_eq_prod_map_map hmS.aemeasurable hmL.aemeasurable]
  change P.map (π ∘ fun ω t ↦ (smallJumpPart ξ a (t : ℝ) ω, largeJumpPart (ξ · ω) a (t : ℝ))) =
    (P.map (Prod.fst ∘ π ∘ fun ω t ↦ (smallJumpPart ξ a (t : ℝ) ω,
      largeJumpPart (ξ · ω) a (t : ℝ)))).prod
    (P.map (Prod.snd ∘ π ∘ fun ω t ↦ (smallJumpPart ξ a (t : ℝ) ω,
      largeJumpPart (ξ · ω) a (t : ℝ))))
  rw [hid.map_eq, (hid.comp measurable_fst).map_eq, (hid.comp measurable_snd).map_eq]
  exact hindP2.map_prod_eq_prod_map_map (hmS.comp measurable_fst).aemeasurable
    (hmL.comp measurable_snd).aemeasurable

/-- For any finite set of times `J : Finset ℝ≥0`, the small-jump process and large-jump process
restricted to `J` are independent under `P`. -/
theorem indepFun_smallJumpPart_largeJumpPart_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) (J : Finset ℝ≥0) :
    IndepFun (fun ω (j : J) ↦ smallJumpPart ξ a (j.val : ℝ) ω)
      (fun ω (j : J) ↦ largeJumpPart (ξ · ω) a (j.val : ℝ)) P :=
  indepFun_smallJumpPart_largeJumpPart_countable hξ ha fun j : J ↦ j.val

private lemma identDistrib_largeJumpPart_canonicalCompoundPoisson_path {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ)
    {a : ℝ} (ha : 0 < a) (hpos : 0 < hξ.realLevyTriplet.levyMeasure (Set.Ici a)) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ largeJumpPart (ξ · ω) a (t : ℝ))
      (fun z (t : ℝ≥0) ↦ canonicalCompoundPoisson
        (hξ.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal (t : ℝ) z)
      P (canonicalCompoundPoissonLaw
        (ProbabilityTheory.cond (hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a))
          Set.univ)) := by
  let νa := hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)
  let lam := (hξ.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal
  let Q := ProbabilityTheory.cond νa Set.univ
  have _ := isFiniteMeasure_levy_restrict_Ici hξ.realLevyTriplet.isLevyMeasure ha
  have hνa_pos : νa Set.univ ≠ 0 := by simpa [νa, Measure.restrict_apply_univ] using hpos.ne'
  have _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure hνa_pos
  have hsmul : (lam : ℝ≥0∞) • Q = νa := by
    have hmass : νa Set.univ = (lam : ℝ≥0∞) := by
      simp only [lam, νa, Measure.restrict_apply_univ]
      exact (ENNReal.coe_toNNReal (by
        rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ _)).symm
    simp only [Q, ProbabilityTheory.cond, Measure.restrict_univ, hmass, smul_smul]
    rw [ENNReal.mul_inv_cancel (hmass ▸ hνa_pos) ENNReal.coe_ne_top, one_smul]
  have hL := isLevyProcess_largeJumpPart hξ ha
  have hC := isLevyProcess_canonicalCompoundPoisson lam Q
  refine hL.hasIndepIncrements.identDistrib hC.hasIndepIncrements
    (fun t ↦ hL.measurable_eval t.coe_nonneg) (fun t ↦ hC.measurable_eval t.coe_nonneg)
    (ae_of_all _ hL.zero_apply) (ae_of_all _ hC.zero_apply) fun s t hst ↦ ?_
  have hL_law : P.map (fun ω ↦ largeJumpPart (ξ · ω) a (t : ℝ) - largeJumpPart (ξ · ω) a (s : ℝ)) =
      compoundPoissonSemigroup νa (t - s) := by
    rw [hL.map_sub_eq s.coe_nonneg (NNReal.coe_le_coe.mpr hst), ← NNReal.coe_sub hst,
      (hasLaw_largeJumpPart_compoundPoissonSemigroup hξ ha (t - s).coe_nonneg).map_eq,
      Real.toNNReal_coe]
  have hC_law : (canonicalCompoundPoissonLaw Q).map
      (fun z ↦ canonicalCompoundPoisson lam (t : ℝ) z - canonicalCompoundPoisson lam (s : ℝ) z) =
      compoundPoissonSemigroup νa (t - s) := by
    rw [(hasLaw_canonicalCompoundPoisson_sub lam Q s.coe_nonneg (NNReal.coe_le_coe.mpr hst)).map_eq,
      ← NNReal.coe_sub hst, Real.toNNReal_coe, hsmul]
  exact ⟨((hL.measurable_eval t.coe_nonneg).sub (hL.measurable_eval s.coe_nonneg)).aemeasurable,
    ((hC.measurable_eval t.coe_nonneg).sub (hC.measurable_eval s.coe_nonneg)).aemeasurable,
    hL_law.trans hC_law.symm⟩

/-- Finite-dimensional equality in law between `largeJumpPart (ξ ·) a` and the canonical compound
Poisson process. -/
theorem identDistrib_largeJumpPart_canonicalCompoundPoisson_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a)
    (hpos : 0 < hξ.realLevyTriplet.levyMeasure (Set.Ici a)) (J : Finset ℝ≥0) :
    IdentDistrib (fun ω (j : J) ↦ largeJumpPart (ξ · ω) a (j.val : ℝ))
      (fun z (j : J) ↦ canonicalCompoundPoisson
        (hξ.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal (j.val : ℝ) z)
      P (canonicalCompoundPoissonLaw
        (ProbabilityTheory.cond (hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)) Set.univ)) :=
  (identDistrib_largeJumpPart_canonicalCompoundPoisson_path hξ ha hpos).comp
    (Measurable.of_eval fun (j : J) ↦ measurable_pi_apply j.val)

/-- Arbitrary-index equality in law between `largeJumpPart (ξ ·) a` and the canonical compound
Poisson process. -/
theorem identDistrib_largeJumpPart_canonicalCompoundPoisson_countable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ}
    (ha : 0 < a) (hpos : 0 < hξ.realLevyTriplet.levyMeasure (Set.Ici a))
    {ι : Type*} (τ : ι → ℝ≥0) :
    IdentDistrib (fun ω (i : ι) ↦ largeJumpPart (ξ · ω) a (τ i : ℝ))
      (fun z (i : ι) ↦ canonicalCompoundPoisson
        (hξ.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal (τ i : ℝ) z)
      P (canonicalCompoundPoissonLaw
        (ProbabilityTheory.cond (hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)) Set.univ)) :=
  (identDistrib_largeJumpPart_canonicalCompoundPoisson_path hξ ha hpos).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))

/-- Joint coupling in law of the small-jump process on `[0, T]`, the large-jump process on `[0, T]`
(realized as a canonical compound Poisson process), and the post-`T` exponential functional. -/
theorem identDistrib_smallJump_largeJump_expFunctional_future {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a)
    (hpos : 0 < hξ.realLevyTriplet.levyMeasure (Set.Ici a)) {T : ℝ} (hT : 0 ≤ T)
    {ι : Type*} (τ : ι → Set.Icc (0 : ℝ) T) :
    IdentDistrib
      (fun ω ↦ ((fun i ↦ smallJumpPart ξ a (τ i).val ω, fun i ↦ largeJumpPart (ξ · ω) a (τ i).val),
        expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) ω))
      (fun p : Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ)) × Ω ↦
        ((fun i ↦ smallJumpPart ξ a (τ i).val p.1,
          fun i ↦ canonicalCompoundPoisson
            (hξ.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal (τ i).val p.2.1),
          expFunctional ξ p.2.2))
      P (P.prod ((canonicalCompoundPoissonLaw
        (ProbabilityTheory.cond (hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a))
          Set.univ)).prod P)) := by
  let νa := hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)
  let lam := (hξ.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal
  let Q := ProbabilityTheory.cond νa Set.univ
  have hprob := hξ.isProbabilityMeasure
  have _ := isFiniteMeasure_levy_restrict_Ici hξ.realLevyTriplet.isLevyMeasure ha
  have hνa_pos : νa Set.univ ≠ 0 := by simpa [νa, Measure.restrict_apply_univ] using hpos.ne'
  have _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure hνa_pos
  let τ' : ι → ℝ≥0 := fun i ↦ ⟨(τ i).val, (τ i).property.1⟩
  let S_past (ω : Ω) (i : ι) : ℝ := smallJumpPart ξ a (τ' i : ℝ) ω
  let L_past (ω : Ω) (i : ι) : ℝ := largeJumpPart (ξ · ω) a (τ' i : ℝ)
  let L_canon (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) (i : ι) : ℝ := canonicalCompoundPoisson lam (τ' i : ℝ) z
  let E_fut (ω : Ω) : ℝ := expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) ω
  have hmS : Measurable S_past :=
    Measurable.of_eval fun i ↦ measurable_smallJumpPart hξ ha (τ i).property.1
  have hmL : Measurable L_past :=
    Measurable.of_eval fun i ↦ measurable_largeJumpPart hξ ha (τ i).val
  have hmLc : Measurable L_canon :=
    Measurable.of_eval fun i ↦ measurable_canonicalCompoundPoisson lam (τ i).val
  have hmEf : Measurable E_fut := measurable_expFunctional (hξ.shift hT)
  have hmE : Measurable (expFunctional ξ) := measurable_expFunctional hξ
  have hm_filt : Measurable[levyFiltration ξ T] (fun ω ↦ (S_past ω, L_past ω)) :=
    measurable_prodMk_of (levyFiltration ξ T)
      (measurable_pi_of (levyFiltration ξ T) fun i ↦
        measurable_levyFiltration_smallJumpPart hξ ha (τ i).property.1 (τ i).property.2)
      (measurable_pi_of (levyFiltration ξ T) fun i ↦
        measurable_levyFiltration_largeJumpPart hξ ha (τ i).property.1 (τ i).property.2)
  have hind_pf : IndepFun (fun ω ↦ (S_past ω, L_past ω)) E_fut P := by
    change Indep (MeasurableSpace.comap (fun ω ↦ (S_past ω, L_past ω)) inferInstance)
      (MeasurableSpace.comap E_fut inferInstance) P
    exact indep_of_indep_of_le_left (indepFun_past_expFunctional_future hξ hT)
      (by rw [levyFiltration_def] at hm_filt; exact hm_filt.comap_le)
  have hind_SL := indepFun_smallJumpPart_largeJumpPart_countable hξ ha τ'
  have hid_L := identDistrib_largeJumpPart_canonicalCompoundPoisson_countable hξ ha hpos τ'
  have hLHS : P.map (fun ω ↦ ((S_past ω, L_past ω), E_fut ω)) =
      ((P.map S_past).prod ((canonicalCompoundPoissonLaw Q).map L_canon)).prod
        (P.map (expFunctional ξ)) := by
    rw [hind_pf.map_prod_eq_prod_map_map (hmS.prodMk hmL).aemeasurable hmEf.aemeasurable,
      hind_SL.map_prod_eq_prod_map_map hmS.aemeasurable hmL.aemeasurable, hid_L.map_eq,
      (identDistrib_expFunctional_future hξ hT).map_eq]
  have hRHS : (P.prod ((canonicalCompoundPoissonLaw Q).prod P)).map
      (fun p : Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ)) × Ω ↦
        ((S_past p.1, L_canon p.2.1), expFunctional ξ p.2.2)) =
      ((P.map S_past).prod ((canonicalCompoundPoissonLaw Q).map L_canon)).prod
        (P.map (expFunctional ξ)) := by
    let e := (MeasurableEquiv.prodAssoc :
      (Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ))) × Ω ≃ᵐ Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ)) × Ω).symm
    rw [show (fun p : Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ)) × Ω ↦
          ((S_past p.1, L_canon p.2.1), expFunctional ξ p.2.2)) =
        Prod.map (Prod.map S_past L_canon) (expFunctional ξ) ∘ e from rfl,
      ← Measure.map_map ((hmS.prodMap hmLc).prodMap hmE) e.measurable,
      (measurePreserving_prodAssoc P (canonicalCompoundPoissonLaw Q) P).symm.map_eq,
      ← Measure.map_prod_map (P.prod (canonicalCompoundPoissonLaw Q)) P (hmS.prodMap hmLc) hmE,
      ← Measure.map_prod_map P (canonicalCompoundPoissonLaw Q) hmS hmLc]
  exact ⟨((hmS.prodMk hmL).prodMk hmEf).aemeasurable,
    (((hmS.comp measurable_fst).prodMk (hmLc.comp (measurable_fst.comp measurable_snd))).prodMk
      (hmE.comp (measurable_snd.comp measurable_snd))).aemeasurable, hLHS.trans hRHS.symm⟩

/-- Measurable rational-skeleton interval exponential integral on `(0, T]` defined via dyadic
Riemann sum liminf on `(0, 1]` scaled by `T`. -/
def cadlagIntervalExpIntegral (T : ℝ) (g : {q : ℚ≥0 // q ≤ 1} → ℝ) : ℝ :=
  if T ≤ 0 then 0 else (liminf (fun k : ℕ ↦ ENNReal.ofReal ((T / (2 : ℝ) ^ k) *
    ∑ j ∈ Finset.range (2 ^ k),
      Real.exp (-g ⟨min 1 (((j + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)), min_le_left _ _⟩))) atTop).toReal

/-- Defining equation for `cadlagIntervalExpIntegral`. -/
theorem cadlagIntervalExpIntegral_def (T : ℝ) (g : {q : ℚ≥0 // q ≤ 1} → ℝ) :
    cadlagIntervalExpIntegral T g = if T ≤ 0 then 0 else (liminf (fun k : ℕ ↦ ENNReal.ofReal
      ((T / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k),
        Real.exp (-g ⟨min 1 (((j + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)), min_le_left _ _⟩)))
      atTop).toReal := (rfl)

/-- For every `T : ℝ`, `cadlagIntervalExpIntegral T` is measurable. -/
@[fun_prop]
theorem measurable_cadlagIntervalExpIntegral (T : ℝ) :
    Measurable (cadlagIntervalExpIntegral T) := by
  by_cases hT : T ≤ 0
  · rw [show cadlagIntervalExpIntegral T = fun _ ↦ 0 from funext fun g ↦ by
      simp [cadlagIntervalExpIntegral_def, hT]]; exact measurable_const
  · rw [show cadlagIntervalExpIntegral T = fun g ↦ (liminf (fun k : ℕ ↦ ENNReal.ofReal
        ((T / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k),
          Real.exp (-g ⟨min 1 (((j + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)), min_le_left _ _⟩)))
        atTop).toReal from funext fun g ↦ by simp [cadlagIntervalExpIntegral_def, hT]]
    exact Measurable.ennreal_toReal (Measurable.liminf fun k ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        Real.continuous_exp.measurable.comp (measurable_pi_apply _).neg)))

/-- For `T > 0` and any càdlàg path `f`, `cadlagIntervalExpIntegral T` evaluates to the interval
integral `∫ t in (0 : ℝ)..T, Real.exp (-f t)`. -/
theorem cadlagIntervalExpIntegral_eq_intervalIntegral {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) :
    cadlagIntervalExpIntegral T (fun q : {q : ℚ≥0 // q ≤ 1} ↦ f ((q.val : ℝ) * T)) =
      ∫ t in (0 : ℝ)..T, Real.exp (-f t) := by
  have hcad_exp : IsCadlag (fun s : ℝ≥0 ↦ Real.exp (-f (s : ℝ))) :=
    hf.continuous_comp (Real.continuous_exp.comp continuous_neg)
  obtain ⟨M, _, hM⟩ :=
    ((isCadlag_bdd_Icc (f := fun t ↦ Real.exp (-f t)) hcad_exp hT.le).1).exists_ge 0
  let s (k : ℕ) (t : ℝ) : ℝ := T * (((⌊(2 : ℝ) ^ k * (t / T)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k)
  let R (k : ℕ) : ℝ := (T / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k),
    Real.exp (-f (((min 1 (((j + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)) : ℚ≥0) : ℝ) * T))
  have hs_gt (k : ℕ) (t : ℝ) : t < s k t := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc t = T * (((2 : ℝ) ^ k * (t / T)) / (2 : ℝ) ^ k) := by field_simp
      _ < s k t := by dsimp only [s]; gcongr; exact Nat.lt_floor_add_one _
  have hs_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) : s k t ≤ T := by
    have hfl : ⌊(2 : ℝ) ^ k * (t / T)⌋₊ + 1 ≤ 2 ^ k := Nat.succ_le_of_lt
      ((Nat.floor_lt (by positivity)).mpr (by
        calc (2 : ℝ) ^ k * (t / T) < (2 : ℝ) ^ k * 1 :=
              mul_lt_mul_of_pos_left ((div_lt_one hT).mpr htT) (by positivity)
          _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring))
    simpa [s] using mul_le_of_le_one_right hT.le
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hfl))
  have hstep_meas (k : ℕ) : Measurable (fun t : ℝ ↦ Real.exp (-f (s k t))) :=
    Measurable.comp (g := fun n : ℕ ↦ Real.exp (-f (T * (((n : ℝ) + 1) / (2 : ℝ) ^ k))))
      measurable_from_top (Measurable.nat_floor (measurable_const.mul (measurable_id.div_const T)))
  have hint_eq (k : ℕ) : ∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-f (s k t)) = R k := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [setIntegral_congr_set Ico_ae_eq_Ioc.symm]
    let B (j : ℕ) : Set ℝ :=
      Set.Ico ((j : ℝ) * T / (2 : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ k)
    have hfl_iff (t : ℝ) (ht0 : 0 ≤ t) (j : ℕ) : t ∈ B j ↔ ⌊(2 : ℝ) ^ k * (t / T)⌋₊ = j := by
      have heq : (2 : ℝ) ^ k * (t / T) = t * (2 : ℝ) ^ k / T := by ring
      rw [Nat.floor_eq_iff (by positivity), heq, le_div_iff₀ hT, div_lt_iff₀ hT]
      simp only [B, Set.mem_Ico, div_le_iff₀ h2k, lt_div_iff₀ h2k, Nat.cast_add, Nat.cast_one]
    have hU : Set.Ico (0 : ℝ) T = ⋃ j ∈ Finset.range (2 ^ k), B j := by
      ext t; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
      refine ⟨fun ⟨ht0, htT⟩ ↦ ⟨⌊(2 : ℝ) ^ k * (t / T)⌋₊, (Nat.floor_lt (by positivity)).mpr (by
          calc (2 : ℝ) ^ k * (t / T) < (2 : ℝ) ^ k * 1 :=
                mul_lt_mul_of_pos_left ((div_lt_one hT).mpr htT) h2k
            _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring), (hfl_iff t ht0 _).mpr rfl⟩,
        fun ⟨j, hj, h1, h2⟩ ↦ ⟨le_trans (by positivity) h1, h2.trans_le ((div_le_iff₀ h2k).mpr (by
          have : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hj
          nlinarith))⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ k) : Set ℕ) B := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun t hti htj ↦ hij (by
        have ht0 : 0 ≤ t := le_trans (by positivity) hti.1
        rw [← (hfl_iff t ht0 i).mp hti, ← (hfl_iff t ht0 j).mp htj])
    have hconst (j : ℕ) : Set.EqOn (fun t : ℝ ↦ Real.exp (-f (s k t)))
        (fun _ ↦ Real.exp (-f (T * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)))) (B j) := fun t ht ↦ by
      simp only [s, (hfl_iff t (le_trans (by positivity) ht.1) j).mp ht, Nat.cast_add, Nat.cast_one]
    rw [hU, integral_biUnion_finset (Finset.range (2 ^ k)) (fun _ _ ↦ measurableSet_Ico) hdisj
      fun j _ ↦ (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun (hconst j).symm
        measurableSet_Ico]
    simp only [R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : (((j + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (Finset.mem_range.mp hj))
    rw [setIntegral_congr_fun measurableSet_Ico (hconst j), setIntegral_const,
      Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ j)),
      show ((j + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ k - (j : ℝ) * T / (2 : ℝ) ^ k = T / (2 : ℝ) ^ k by
        push_cast; ring, smul_eq_mul, min_eq_right hj1]
    congr 2
    simp only [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_ofNat, NNRat.cast_add, NNRat.cast_one,
      NNRat.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring
  have hneT : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), t ∈ Set.Ico 0 T := by
    have hsub : Set.Ioc (0 : ℝ) T \ Set.Ico 0 T ⊆ ({T} : Set ℝ) := fun t ⟨⟨ht0, htT⟩, hnot⟩ ↦ by
      simp only [Set.mem_Ico, not_and, not_lt] at hnot
      exact Set.mem_singleton_iff.mpr (le_antisymm htT (hnot ht0.le))
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)]
      with t ht hI
    by_contra hnot; exact ht ⟨hI, hnot⟩
  have hlim_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      Tendsto (fun k ↦ Real.exp (-f (s k t))) atTop (𝓝 (Real.exp (-f t))) := hneT.mono fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have hs_tend : Tendsto (fun k ↦ s k t) atTop (𝓝[Set.Ici t] t) := by
      have hle (k : ℕ) : s k t ≤ t + T / (2 : ℝ) ^ k := by
        have hfl : (⌊(2 : ℝ) ^ k * (t / T)⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * (t / T) :=
          Nat.floor_le (by positivity)
        calc s k t = T * ((⌊(2 : ℝ) ^ k * (t / T)⌋₊ : ℝ) / (2 : ℝ) ^ k) + T / (2 : ℝ) ^ k := by
              dsimp only [s]; ring
          _ ≤ T * (((2 : ℝ) ^ k * (t / T)) / (2 : ℝ) ^ k) + T / (2 : ℝ) ^ k := by gcongr
          _ = t + T / (2 : ℝ) ^ k := by field_simp
      have h0 : Tendsto (fun k : ℕ ↦ t + T / (2 : ℝ) ^ k) atTop (𝓝 t) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t)).add
          ((tendsto_const_nhds (x := T)).mul (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
      exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        h0 (fun k ↦ (hs_gt k t).le) hle, Eventually.of_forall fun k ↦ (hs_gt k t).le⟩
    exact (continuousWithinAt_Ici_of_isCadlag (f := fun x ↦ Real.exp (-f x))
      hcad_exp ht0).tendsto.comp hs_tend
  have hbound (k : ℕ) : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      ‖Real.exp (-f (s k t))‖ ≤ M := hneT.mono fun t ht ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hM _ (Set.mem_image_of_mem _ ⟨ht.1.trans (hs_gt k t).le, hs_le k ht.1 ht.2⟩)
  have hten : Tendsto R atTop (𝓝 (∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-f t))) := by
    simpa only [hint_eq] using tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (hstep_meas k).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbound hlim_ae
  rw [cadlagIntervalExpIntegral_def, ite_eq_right (not_le.mpr hT),
    intervalIntegral.integral_of_le hT.le]
  have hlim := ((ENNReal.continuous_ofReal.tendsto _).comp hten).liminf_eq
  simp only [Function.comp_def] at hlim
  rw [show (liminf (fun k : ℕ ↦ ENNReal.ofReal ((T / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k),
      Real.exp (-f (((min 1 (((j + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)) : ℚ≥0) : ℝ) * T))))
      atTop) = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-f t)) from hlim,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le)]

end ProcessThinning

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive path witness: for unit interarrivals `w = fun _ ↦ 1` and constant jumps
`z₂ = fun _ ↦ 2`, `canonicalCompoundPoisson 1 1 (w, z₂) = 2`. -/
theorem canonicalCompoundPoisson_dirac_one_path_witness :
    canonicalCompoundPoisson 1 1 (fun _ ↦ 1, fun _ ↦ 2) = 2 := by
  let T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n u ↦ u n
  have htend : Tendsto (fun n ↦ arrival T n (fun _ ↦ 1)) atTop atTop := by
    simp only [arrival_def, T, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact tendsto_atTop_atTop.mpr fun b ↦ let ⟨n, hn⟩ := exists_nat_ge (b : ℝ)
      ⟨n, fun m hm ↦ by exact_mod_cast hn.trans (Nat.cast_le.mpr hm)⟩
  have h1 : renewalCountNat T 1 (fun _ ↦ 1) = 1 :=
    (renewalCountNat_eq_iff htend).mpr ⟨by simp [arrival_def, T], by simp [arrival_def, T]⟩
  have h0 : renewalCountNat T 0 (fun _ ↦ 1) = 0 :=
    (renewalCountNat_eq_iff htend).mpr ⟨by simp [arrival_def, T], by simp [arrival_def, T]⟩
  rw [canonicalCompoundPoisson_apply 1 zero_le_one, Real.toNNReal_one, poissonCountingProcess_def,
    one_mul]
  change ∑ _ ∈ Finset.range (renewalCountNat T 1 (fun _ ↦ 1) -
      renewalCountNat T 0 (fun _ ↦ 1)), (2 : ℝ) = 2
  rw [h1, h0]; norm_num

/-- Concrete positive law witness: `canonicalCompoundPoisson 1 1` under
`canonicalCompoundPoissonLaw (Measure.dirac 1)` takes value `1` with probability `exp (-1)`. -/
theorem canonicalCompoundPoissonLaw_dirac_one_eq_exp_neg_one :
    canonicalCompoundPoissonLaw (Measure.dirac (1 : ℝ))
      {z | canonicalCompoundPoisson 1 1 z = 1} = ENNReal.ofReal (Real.exp (-1)) := by
  have hlaw := hasLaw_canonicalCompoundPoisson_sub 1 (Measure.dirac (1 : ℝ)) le_rfl zero_le_one
  simp only [canonicalCompoundPoisson_zero_time, sub_zero] at hlaw
  rw [show {z | canonicalCompoundPoisson 1 1 z = 1} = canonicalCompoundPoisson 1 1 ⁻¹' {1} from rfl,
    ← Measure.map_apply (measurable_canonicalCompoundPoisson 1 1) (measurableSet_singleton 1),
    hlaw.map_eq, Real.toNNReal_one, compoundPoissonSemigroup_smul_eq, one_mul,
    compoundPoissonMeasure_dirac,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 1),
    show (fun n : ℕ ↦ n • (1 : ℝ)) ⁻¹' {1} = {1} by ext n; simp]
  simp [poissonMeasure_singleton]

/-- Concrete degenerate rate witness: at rate `r = 0`, `canonicalCompoundPoisson 0 t z = 0`. -/
theorem canonicalCompoundPoisson_zero_rate (t : ℝ) (z : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    canonicalCompoundPoisson 0 t z = 0 := by
  by_cases ht : t ≤ 0
  · exact canonicalCompoundPoisson_of_nonpos 0 ht z
  · rw [canonicalCompoundPoisson_apply 0 (not_le.mp ht).le, poissonCountingProcess_zero_rate]; simp

/-- Concrete degenerate jump-measure witness: with jump law `δ₀`, `canonicalCompoundPoisson r t`
vanishes almost surely for every `r` and `t ≥ 0`. -/
theorem canonicalCompoundPoissonLaw_dirac_zero_eq_one (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    canonicalCompoundPoissonLaw (Measure.dirac (0 : ℝ))
      {z | canonicalCompoundPoisson r t z = 0} = 1 := by
  have hlaw := hasLaw_canonicalCompoundPoisson_sub r (Measure.dirac (0 : ℝ)) le_rfl ht
  simp only [canonicalCompoundPoisson_zero_time, sub_zero] at hlaw
  rw [show {z | canonicalCompoundPoisson r t z = 0} =
      canonicalCompoundPoisson r t ⁻¹' {0} from rfl,
    ← Measure.map_apply (measurable_canonicalCompoundPoisson r t) (measurableSet_singleton 0),
    hlaw.map_eq, compoundPoissonSemigroup_smul_eq, compoundPoissonMeasure_dirac_zero]; simp

end Witnesses

end ProbabilityTheory
