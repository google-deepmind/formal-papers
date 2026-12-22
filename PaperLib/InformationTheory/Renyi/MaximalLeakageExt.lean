/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Maximal Leakage on Finite Channels and Discrete Random Variables

This module develops **maximal leakage** $\mathcal{L}(U \to V)$ in natural logarithmic units on
finite discrete channels `X → PMF Y` and finite-alphabet discrete random variables `(U, V)` on a
probability space `(Ω, P)`. All results in this module are proved unconditionally from standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.pmfMaximalLeakageSum`: partition sum
  $\sum_{y \in Y} \max_{x \in X} \kappa(y \mid x)$ of a finite channel `κ : X → PMF Y`.
* `PaperLib.InformationTheory.pmfMaximalLeakage`: channel maximal leakage
  $\log(\mathrm{pmfMaximalLeakageSum}\,\kappa)$ in nats.
* `PaperLib.InformationTheory.maximalLeakageRVSum`: guarded random-variable maximal leakage
  partition sum $\sum_{y \in Y} \max_{x : P(U = x) > 0} P(V = y \mid U = x)$.
* `PaperLib.InformationTheory.maximalLeakageRV`: random-variable maximal leakage
  $\log(\mathrm{maximalLeakageRVSum}\,U\,V\,P)$ in nats.

## Main results

* `PaperLib.InformationTheory.one_le_pmfMaximalLeakageSum`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_nonneg`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_const`,
  `PaperLib.InformationTheory.exp_pmfMaximalLeakage`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_le_log_card_left`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_le_log_card_right`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_comp_equiv_left`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_map_equiv`:
  nonnegativity, cardinality upper bounds, and alphabet relabeling invariance.
* `PaperLib.InformationTheory.pmfMaximalLeakage_bind_le`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_map_le`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_bind_map_prod_right`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_bind_map_prod_left`,
  `PaperLib.InformationTheory.pmfMaximalLeakageSum_le_sum_mul`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_le_log_sum_mul`,
  `PaperLib.InformationTheory.pmfMaximalLeakageSum_channelMix_le`:
  Markov and deterministic data processing inequalities, side-output invariance, and mixture
  convexity.
* `PaperLib.InformationTheory.maximalLeakageRVSum_eq_sum_sup'`,
  `PaperLib.InformationTheory.maximalLeakageRV_nonneg`,
  `PaperLib.InformationTheory.maximalLeakageRV_eq_zero_of_indepFun`,
  `PaperLib.InformationTheory.maximalLeakageRV_eq_pmfMaximalLeakage`,
  `PaperLib.InformationTheory.maximalLeakageRV_prod_right_eq_of_cond_factor`,
  `PaperLib.InformationTheory.maximalLeakageRV_prod_left_eq_of_cond_factor`,
  `PaperLib.InformationTheory.maximalLeakageRV_comp_equiv_right`,
  `PaperLib.InformationTheory.maximalLeakageRV_comp_measurableEquiv_right`,
  `PaperLib.InformationTheory.maximalLeakageRV_comp_right_le`:
  random-variable independence vanishing, channel bridge, conditionally independent side-variable
  invariance, and post-processing data processing inequality.
* `PaperLib.InformationTheory.pmfMaximalLeakage_pure`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_pure_bool`,
  `PaperLib.InformationTheory.pmfMaximalLeakageSum_binarySymmetricChannel`,
  `PaperLib.InformationTheory.pmfMaximalLeakage_binarySymmetricChannel_mem_Ioo`:
  closed-form evaluations on noiseless identity and binary symmetric channels.

## References

* I. Issa, A. B. Wagner, and S. Kamath, "An Operational Approach to Information Leakage,"
  *IEEE Trans. Inform. Theory* 66(3), 1625–1657, 2020, doi:10.1109/tit.2019.2962804,
  arXiv:1807.07878.
* J. Liao, L. Sankar, F. P. Calmon, and V. Y. F. Tan, "Hypothesis testing under maximal leakage
  privacy constraints," *IEEE International Symposium on Information Theory (ISIT)*, 2017,
  doi:10.1109/isit.2017.8006634, arXiv:1701.07099.
* Shodasakshari Vidya, Chandan Anand, Prasad Krishnan, *Weak Private Information Retrieval for
  Graph-based Storage*, arXiv:2607.21014 (2026) (source licensed under CC BY 4.0).

## Tags

maximal leakage, Sibson mutual information, data processing inequality, discrete channel
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

section Helpers
variable {Ω X Y Z : Type*}

private lemma sup'_mul_of_nonneg {s : Finset X} (hs : s.Nonempty) (f : X → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : (s.sup' hs fun x ↦ f x * c) = s.sup' hs f * c :=
  (Finset.apply_sup'_eq_sup'_comp hs (fun r : ℝ ↦ r * c) fun a b ↦ max_mul_of_nonneg a b hc).symm

private lemma fold_max_zero_eq_sup'_of_nonneg {s : Finset X} (hs : s.Nonempty) {f : X → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : s.fold max 0 f = s.sup' hs f :=
  le_antisymm
    ((Finset.fold_max_le _).2 ⟨(hf _ hs.choose_spec).trans (Finset.le_sup' f hs.choose_spec),
      fun _ ha ↦ Finset.le_sup' f ha⟩)
    (Finset.sup'_le hs f fun _ ha ↦ (Finset.le_fold_max _).2 (.inr ⟨_, ha, le_rfl⟩))

private lemma fold_max_zero_mul_of_nonneg (s : Finset X) (f : X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.fold max 0 (fun a ↦ f a * c) = s.fold max 0 f * c := by
  simpa [zero_mul] using Finset.fold_hom (s := s) (f := f) (b := (0 : ℝ)) (op := max)
    (op' := max) (m := fun x : ℝ ↦ x * c) fun a b ↦ max_mul_of_nonneg a b hc

private lemma pmf_toReal_le_one (p : PMF Y) (y : Y) : (p y).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p y)).trans_eq ENNReal.toReal_one

private lemma pmf_map_equiv_apply {Y' : Type*} (p : PMF Y) (e : Y ≃ Y') (y' : Y') :
    p.map e y' = p (e.symm y') := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm y')]
  · simp
  · intro y hy; refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hy
    simpa using congrArg e.symm h.symm

private lemma sum_measureReal_inter_preimage_eq [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {V : Ω → Y} (P : Measure Ω)
    [IsFiniteMeasure P] (hV : Measurable V) {S : Set Ω} (hS : MeasurableSet S) :
    ∑ y : Y, P.real (S ∩ V ⁻¹' {y}) = P.real S := by
  have hdisj : ((Finset.univ : Finset Y) : Set Y).PairwiseDisjoint fun y ↦ S ∩ V ⁻¹' {y} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Eq.symm h₁.2 |>.trans h₂.2)
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj
    fun y _ ↦ hS.inter (hV (measurableSet_singleton y))]
  congr 1; ext ω; simp

private lemma exists_measureReal_preimage_singleton_pos [MeasurableSpace Ω] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {U : Ω → X} (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : Measurable U) : ∃ x₀ : X, 0 < P.real (U ⁻¹' {x₀}) := by
  cases nonempty_fintype X
  by_contra! hle
  have hsum : ∑ x : X, P.real (U ⁻¹' {x}) = 1 := by
    simpa using sum_measureReal_inter_preimage_eq P hU MeasurableSet.univ
  linarith [Finset.sum_nonpos fun x (_ : x ∈ Finset.univ) ↦ hle x]
end Helpers

section PMFChannel
variable {X X' Y Y' Z ι : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Maximal leakage partition sum $\sum_{y \in Y} \max_{x \in X} \kappa(y \mid x)$ of a finite
discrete channel `κ : X → PMF Y` on a nonempty finite input alphabet `X`. -/
@[expose] noncomputable def pmfMaximalLeakageSum (κ : X → PMF Y) : ℝ :=
  ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal

/-- Definitional unfolding of `pmfMaximalLeakageSum`. -/
lemma pmfMaximalLeakageSum_def (κ : X → PMF Y) : pmfMaximalLeakageSum κ =
    ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal := by rfl

/-- Maximal leakage $\mathcal{L}(\kappa) = \log \sum_{y \in Y} \max_{x \in X} \kappa(y \mid x)$
(in nats) of a finite discrete channel `κ : X → PMF Y`. -/
@[expose] noncomputable def pmfMaximalLeakage (κ : X → PMF Y) : ℝ :=
  Real.log (pmfMaximalLeakageSum κ)

/-- Definitional unfolding of `pmfMaximalLeakage`. -/
lemma pmfMaximalLeakage_def (κ : X → PMF Y) :
    pmfMaximalLeakage κ = Real.log (pmfMaximalLeakageSum κ) := by rfl

/-- The maximal leakage partition sum of any finite channel is at least `1`. -/
theorem one_le_pmfMaximalLeakageSum (κ : X → PMF Y) : 1 ≤ pmfMaximalLeakageSum κ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [pmfMaximalLeakageSum_def, ← PMF.sum_toReal_eq_one (κ x₀)]
  exact Finset.sum_le_sum fun y _ ↦
    Finset.le_sup' (fun x : X ↦ (κ x y).toReal) (Finset.mem_univ x₀)

/-- The maximal leakage partition sum of any finite channel is strictly positive. -/
theorem pmfMaximalLeakageSum_pos (κ : X → PMF Y) : 0 < pmfMaximalLeakageSum κ :=
  zero_lt_one.trans_le (one_le_pmfMaximalLeakageSum κ)

/-- A constant channel `fun _ ↦ ν` has maximal leakage partition sum equal to `1`. -/
@[simp] theorem pmfMaximalLeakageSum_const (ν : PMF Y) :
    pmfMaximalLeakageSum (fun _ : X ↦ ν) = 1 := by
  simp [pmfMaximalLeakageSum_def, PMF.sum_toReal_eq_one]

/-- The maximal leakage partition sum is bounded above by the input alphabet size `|X|`. -/
theorem pmfMaximalLeakageSum_le_card_left (κ : X → PMF Y) :
    pmfMaximalLeakageSum κ ≤ Fintype.card X := by
  rw [pmfMaximalLeakageSum_def]
  calc (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal)
      ≤ ∑ y : Y, ∑ x : X, (κ x y).toReal :=
        Finset.sum_le_sum fun y _ ↦ Finset.sup'_le _ _ fun x hx ↦
          Finset.single_le_sum (f := fun x' : X ↦ (κ x' y).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) hx
    _ = ∑ x : X, ∑ y : Y, (κ x y).toReal := Finset.sum_comm
    _ = Fintype.card X := by simp [PMF.sum_toReal_eq_one]

/-- The maximal leakage partition sum is bounded above by the output alphabet size `|Y|`. -/
theorem pmfMaximalLeakageSum_le_card_right (κ : X → PMF Y) :
    pmfMaximalLeakageSum κ ≤ Fintype.card Y := by
  rw [pmfMaximalLeakageSum_def]
  calc (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal)
      ≤ ∑ _ : Y, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ ↦ Finset.sup'_le _ _ fun x _ ↦ pmf_toReal_le_one (κ x) y
    _ = Fintype.card Y := by simp

/-- Channel maximal leakage is nonnegative. -/
theorem pmfMaximalLeakage_nonneg (κ : X → PMF Y) : 0 ≤ pmfMaximalLeakage κ :=
  Real.log_nonneg (one_le_pmfMaximalLeakageSum κ)

/-- A constant channel `fun _ ↦ ν` has zero maximal leakage. -/
@[simp] theorem pmfMaximalLeakage_const (ν : PMF Y) :
    pmfMaximalLeakage (fun _ : X ↦ ν) = 0 := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakageSum_const, Real.log_one]

/-- Exponential reconstruction `exp (pmfMaximalLeakage κ) = pmfMaximalLeakageSum κ`. -/
theorem exp_pmfMaximalLeakage (κ : X → PMF Y) :
    Real.exp (pmfMaximalLeakage κ) = pmfMaximalLeakageSum κ :=
  Real.exp_log (pmfMaximalLeakageSum_pos κ)

/-- Channel maximal leakage is at most `log |X|`. -/
theorem pmfMaximalLeakage_le_log_card_left (κ : X → PMF Y) :
    pmfMaximalLeakage κ ≤ Real.log (Fintype.card X) :=
  Real.log_le_log (pmfMaximalLeakageSum_pos κ) (pmfMaximalLeakageSum_le_card_left κ)

/-- Channel maximal leakage is at most `log |Y|`. -/
theorem pmfMaximalLeakage_le_log_card_right (κ : X → PMF Y) :
    pmfMaximalLeakage κ ≤ Real.log (Fintype.card Y) :=
  Real.log_le_log (pmfMaximalLeakageSum_pos κ) (pmfMaximalLeakageSum_le_card_right κ)

/-- Input alphabet relabeling along an equivalence preserves `pmfMaximalLeakageSum`. -/
theorem pmfMaximalLeakageSum_comp_equiv_left [Fintype X'] [Nonempty X'] (κ : X → PMF Y)
    (e : X' ≃ X) : pmfMaximalLeakageSum (fun x' ↦ κ (e x')) = pmfMaximalLeakageSum κ := by
  simp only [pmfMaximalLeakageSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun x' _ ↦
      Finset.le_sup' (fun x : X ↦ (κ x y).toReal) (Finset.mem_univ (e x'))
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_; rw [← e.apply_symm_apply x]
    exact Finset.le_sup' (fun x' : X' ↦ (κ (e x') y).toReal) (Finset.mem_univ (e.symm x))

/-- Input alphabet relabeling along an equivalence preserves `pmfMaximalLeakage`. -/
theorem pmfMaximalLeakage_comp_equiv_left [Fintype X'] [Nonempty X'] (κ : X → PMF Y)
    (e : X' ≃ X) : pmfMaximalLeakage (fun x' ↦ κ (e x')) = pmfMaximalLeakage κ := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakage_def, pmfMaximalLeakageSum_comp_equiv_left]

/-- Output alphabet relabeling along an equivalence preserves `pmfMaximalLeakageSum`. -/
theorem pmfMaximalLeakageSum_map_equiv [Fintype Y'] (κ : X → PMF Y) (e : Y ≃ Y') :
    pmfMaximalLeakageSum (fun x ↦ (κ x).map e) = pmfMaximalLeakageSum κ := by
  simp only [pmfMaximalLeakageSum_def, pmf_map_equiv_apply]
  exact Equiv.sum_comp e.symm fun y ↦
    Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal

/-- Output alphabet relabeling along an equivalence preserves `pmfMaximalLeakage`. -/
theorem pmfMaximalLeakage_map_equiv [Fintype Y'] (κ : X → PMF Y) (e : Y ≃ Y') :
    pmfMaximalLeakage (fun x ↦ (κ x).map e) = pmfMaximalLeakage κ := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakage_def, pmfMaximalLeakageSum_map_equiv]

/-- Markov post-processing contracts `pmfMaximalLeakageSum`. -/
theorem pmfMaximalLeakageSum_bind_le [Fintype Z] (κ : X → PMF Y) (η : Y → PMF Z) :
    pmfMaximalLeakageSum (fun x ↦ (κ x).bind η) ≤ pmfMaximalLeakageSum κ := by
  rw [pmfMaximalLeakageSum_def, pmfMaximalLeakageSum_def]
  calc (∑ z : Z, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ ((κ x).bind η z).toReal)
      ≤ ∑ z : Z, ∑ y : Y,
          (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal) *
            (η y z).toReal := by
        refine Finset.sum_le_sum fun z _ ↦ Finset.sup'_le _ _ fun x _ ↦ ?_
        rw [← channelOutputPMF_def, toReal_channelOutputPMF_apply]
        exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun x' : X ↦ (κ x' y).toReal) (Finset.mem_univ x))
          ENNReal.toReal_nonneg
    _ = ∑ y : Y, ∑ z : Z,
          (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal) * (η y z).toReal :=
        Finset.sum_comm
    _ = ∑ y : Y, (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal) *
          ∑ z : Z, (η y z).toReal := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal := by
        simp [PMF.sum_toReal_eq_one]

/-- Data processing inequality for channel maximal leakage under Markov post-processing `η`. -/
theorem pmfMaximalLeakage_bind_le [Fintype Z] (κ : X → PMF Y) (η : Y → PMF Z) :
    pmfMaximalLeakage (fun x ↦ (κ x).bind η) ≤ pmfMaximalLeakage κ :=
  Real.log_le_log (pmfMaximalLeakageSum_pos _) (pmfMaximalLeakageSum_bind_le κ η)

/-- Deterministic post-processing contracts `pmfMaximalLeakageSum`. -/
theorem pmfMaximalLeakageSum_map_le [Fintype Z] (κ : X → PMF Y) (f : Y → Z) :
    pmfMaximalLeakageSum (fun x ↦ (κ x).map f) ≤ pmfMaximalLeakageSum κ := by
  simpa only [PMF.bind_pure_comp] using pmfMaximalLeakageSum_bind_le κ (PMF.pure ∘ f)

/-- Data processing inequality for channel maximal leakage under deterministic post-processing. -/
theorem pmfMaximalLeakage_map_le [Fintype Z] (κ : X → PMF Y) (f : Y → Z) :
    pmfMaximalLeakage (fun x ↦ (κ x).map f) ≤ pmfMaximalLeakage κ :=
  Real.log_le_log (pmfMaximalLeakageSum_pos _) (pmfMaximalLeakageSum_map_le κ f)

/-- Appending an independent right side-output `ν : PMF Z` preserves `pmfMaximalLeakageSum`. -/
theorem pmfMaximalLeakageSum_bind_map_prod_right [Fintype Z] (κ : X → PMF Y) (ν : PMF Z) :
    pmfMaximalLeakageSum (fun x ↦ (κ x).bind fun y ↦ ν.map (y, ·)) = pmfMaximalLeakageSum κ := by
  classical
  have hpoint : ∀ (x : X) (y : Y) (z : Z),
      ((κ x).bind (fun y' ↦ ν.map (y', ·)) (y, z)).toReal = (κ x y).toReal * (ν z).toReal := by
    intro x y z
    have heq : (κ x).bind (fun y' ↦ ν.map (y', ·)) (y, z) = κ x y * ν z := by
      rw [PMF.bind_apply, tsum_eq_single y]
      · congr 1; rw [PMF.map_apply, tsum_eq_single z] <;> [simp; (intro z' hz'; simp [hz'.symm])]
      · intro y' hy'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hy'.symm], mul_zero]
    rw [heq, ENNReal.toReal_mul]
  rw [pmfMaximalLeakageSum_def, pmfMaximalLeakageSum_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  calc (∑ z : Z, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
          ((κ x).bind (fun y' ↦ ν.map (y', ·)) (y, z)).toReal)
      = ∑ z : Z, (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal) *
          (ν z).toReal := Finset.sum_congr rfl fun z _ ↦ by
        simp_rw [hpoint]; exact sup'_mul_of_nonneg Finset.univ_nonempty _ ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ x y).toReal := by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Appending an independent right side-output `ν : PMF Z` preserves `pmfMaximalLeakage`. -/
theorem pmfMaximalLeakage_bind_map_prod_right [Fintype Z] (κ : X → PMF Y) (ν : PMF Z) :
    pmfMaximalLeakage (fun x ↦ (κ x).bind fun y ↦ ν.map (y, ·)) = pmfMaximalLeakage κ := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakage_def, pmfMaximalLeakageSum_bind_map_prod_right]

/-- Prepending an independent left side-output `ν : PMF Z` preserves `pmfMaximalLeakageSum`. -/
theorem pmfMaximalLeakageSum_bind_map_prod_left [Fintype Z] (κ : X → PMF Y) (ν : PMF Z) :
    pmfMaximalLeakageSum (fun x ↦ (κ x).bind fun y ↦ ν.map (·, y)) = pmfMaximalLeakageSum κ := by
  have hswap : (fun x ↦ (κ x).bind fun y ↦ ν.map (·, y)) =
      fun x ↦ ((κ x).bind fun y ↦ ν.map (y, ·)).map (Equiv.prodComm Y Z) := by
    funext x; rw [PMF.map_bind]; congr 1; funext y; rw [PMF.map_comp]; rfl
  rw [hswap, pmfMaximalLeakageSum_map_equiv, pmfMaximalLeakageSum_bind_map_prod_right]

/-- Prepending an independent left side-output `ν : PMF Z` preserves `pmfMaximalLeakage`. -/
theorem pmfMaximalLeakage_bind_map_prod_left [Fintype Z] (κ : X → PMF Y) (ν : PMF Z) :
    pmfMaximalLeakage (fun x ↦ (κ x).bind fun y ↦ ν.map (·, y)) = pmfMaximalLeakage κ := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakage_def, pmfMaximalLeakageSum_bind_map_prod_left]

/-- Convexity / mixture upper bound for `pmfMaximalLeakageSum` under nonnegative weights. -/
theorem pmfMaximalLeakageSum_le_sum_mul [Fintype ι] {w : ι → ℝ} {κ : ι → X → PMF Y}
    {μ : X → PMF Y} (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ x y, (μ x y).toReal = ∑ i, w i * (κ i x y).toReal) :
    pmfMaximalLeakageSum μ ≤ ∑ i, w i * pmfMaximalLeakageSum (κ i) := by
  simp only [pmfMaximalLeakageSum_def]
  calc (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (μ x y).toReal)
      ≤ ∑ y : Y, ∑ i : ι,
          w i * Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ i x y).toReal := by
        refine Finset.sum_le_sum fun y _ ↦ Finset.sup'_le _ _ fun x _ ↦ ?_; rw [hμ x y]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun x' : X ↦ (κ i x' y).toReal) (Finset.mem_univ x)) (hw i)
    _ = ∑ i : ι, ∑ y : Y,
          w i * Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ i x y).toReal :=
        Finset.sum_comm
    _ = ∑ i : ι, w i *
          ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (κ i x y).toReal :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Logarithmic mixture upper bound for `pmfMaximalLeakage` under nonnegative weights. -/
theorem pmfMaximalLeakage_le_log_sum_mul [Fintype ι] {w : ι → ℝ} {κ : ι → X → PMF Y}
    {μ : X → PMF Y} (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ x y, (μ x y).toReal = ∑ i, w i * (κ i x y).toReal) :
    pmfMaximalLeakage μ ≤ Real.log (∑ i, w i * pmfMaximalLeakageSum (κ i)) :=
  Real.log_le_log (pmfMaximalLeakageSum_pos μ) (pmfMaximalLeakageSum_le_sum_mul hw hμ)

/-- Convexity of `pmfMaximalLeakageSum` under binary channel mixtures `channelMix hab W₁ W₂`. -/
theorem pmfMaximalLeakageSum_channelMix_le {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ W₂ : DiscreteChannel X Y) : pmfMaximalLeakageSum (channelMix hab W₁ W₂) ≤
      (a : ℝ) * pmfMaximalLeakageSum W₁ + (b : ℝ) * pmfMaximalLeakageSum W₂ := by
  have hdecomp : ∀ x y, (channelMix hab W₁ W₂ x y).toReal =
      ∑ i : Bool, (if i then (a : ℝ) else (b : ℝ)) * ((if i then W₁ else W₂) x y).toReal := by
    intro x y
    have ha : (a : ℝ≥0∞) * W₁ x y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₁ x).apply_ne_top y)
    have hb : (b : ℝ≥0∞) * W₂ x y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₂ x).apply_ne_top y)
    rw [channelMix_apply, PMF.mix_apply, ENNReal.toReal_add ha hb, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, Fintype.sum_bool]; simp
  simpa [Fintype.sum_bool] using
    pmfMaximalLeakageSum_le_sum_mul (w := fun i : Bool ↦ if i then (a : ℝ) else (b : ℝ))
      (κ := fun i : Bool ↦ if i then W₁ else W₂) (fun i ↦ by cases i <;> positivity) hdecomp
end PMFChannel

section RandomVariables
variable {Ω X Y Y' Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]

/-- Maximal leakage partition sum $\sum_{y \in Y} \max_{x : P(U = x) > 0} P(V = y \mid U = x)$
from `U : Ω → X` to `V : Ω → Y` under `P : Measure Ω`. -/
@[expose] noncomputable def maximalLeakageRVSum (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  ∑ y : Y, Finset.univ.fold max 0 fun x : X ↦
    if P.real (U ⁻¹' {x}) = 0 then 0 else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x})

/-- Definitional unfolding of `maximalLeakageRVSum`. -/
lemma maximalLeakageRVSum_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    maximalLeakageRVSum U V P = ∑ y : Y, Finset.univ.fold max 0 fun x : X ↦
      if P.real (U ⁻¹' {x}) = 0 then 0
      else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x}) := by rfl

/-- Maximal leakage $\mathcal{L}(U \to V) = \log \mathrm{maximalLeakageRVSum}(U, V, P)$ (in nats)
between finite-alphabet random variables `U : Ω → X` and `V : Ω → Y` under `P : Measure Ω`. -/
@[expose] noncomputable def maximalLeakageRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  Real.log (maximalLeakageRVSum U V P)

/-- Definitional unfolding of `maximalLeakageRV`. -/
lemma maximalLeakageRV_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    maximalLeakageRV U V P = Real.log (maximalLeakageRVSum U V P) := by rfl

/-- `maximalLeakageRVSum U V P` is unconditionally nonnegative. -/
theorem maximalLeakageRVSum_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ maximalLeakageRVSum U V P :=
  Finset.sum_nonneg fun _ _ ↦ (Finset.le_fold_max _).2 (.inl le_rfl)

/-- On a nonempty input alphabet `X`, `maximalLeakageRVSum` equals the `Finset.sup'` sum of the
guarded conditional probabilities. -/
theorem maximalLeakageRVSum_eq_sum_sup' [Nonempty X] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    maximalLeakageRVSum U V P = ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
      if P.real (U ⁻¹' {x}) = 0 then 0
      else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x}) := by
  rw [maximalLeakageRVSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ fold_max_zero_eq_sup'_of_nonneg Finset.univ_nonempty ?_
  intro x _; split_ifs <;> [exact le_rfl; exact div_nonneg measureReal_nonneg measureReal_nonneg]

/-- Under a full-support prior (`∀ x, P.real (U ⁻¹' {x}) ≠ 0`) with conditional channel `κ`,
`maximalLeakageRVSum U V P` equals `pmfMaximalLeakageSum κ`. -/
theorem maximalLeakageRVSum_eq_pmfMaximalLeakageSum [Nonempty X] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} (κ : X → PMF Y) (hsupp : ∀ x : X, P.real (U ⁻¹' {x}) ≠ 0)
    (hcond : ∀ x y, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (U ⁻¹' {x}) * (κ x y).toReal) :
    maximalLeakageRVSum U V P = pmfMaximalLeakageSum κ := by
  rw [maximalLeakageRVSum_eq_sum_sup', pmfMaximalLeakageSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1; funext x
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hsupp x), hcond x y,
    mul_div_cancel_left₀ _ (hsupp x)]

/-- Under a full-support prior with conditional channel `κ`, random-variable maximal leakage
coincides with channel maximal leakage `pmfMaximalLeakage κ`. -/
theorem maximalLeakageRV_eq_pmfMaximalLeakage [Nonempty X] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} (κ : X → PMF Y) (hsupp : ∀ x : X, P.real (U ⁻¹' {x}) ≠ 0)
    (hcond : ∀ x y, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (U ⁻¹' {x}) * (κ x y).toReal) :
    maximalLeakageRV U V P = pmfMaximalLeakage κ := by
  rw [maximalLeakageRV_def, pmfMaximalLeakage_def,
    maximalLeakageRVSum_eq_pmfMaximalLeakageSum κ hsupp hcond]

/-- Conditionally independent right side-variable invariance for `maximalLeakageRVSum`. -/
theorem maximalLeakageRVSum_prod_right_eq_of_cond_factor [Fintype Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} {γ : Y → Z → ℝ} (hγ₀ : ∀ y z, 0 ≤ γ y z)
    (hγ₁ : ∀ y, ∑ z, γ y z = 1) (hcond : ∀ x y z,
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {z})) = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) * γ y z) :
    maximalLeakageRVSum U (fun ω ↦ (V ω, W ω)) P = maximalLeakageRVSum U V P := by
  have hpre : ∀ (y : Y) (z : Z),
      (fun ω ↦ (V ω, W ω)) ⁻¹' {(y, z)} = V ⁻¹' {y} ∩ W ⁻¹' {z} := fun _ _ ↦ by ext ω; simp
  rw [maximalLeakageRVSum_def, maximalLeakageRVSum_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ z : Z,
      (Finset.univ.fold max 0 fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
        else P.real (U ⁻¹' {x} ∩ (fun ω ↦ (V ω, W ω)) ⁻¹' {(y, z)}) / P.real (U ⁻¹' {x})) =
      (Finset.univ.fold max 0 fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
        else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x})) * γ y z := fun z ↦ by
    rw [← fold_max_zero_mul_of_nonneg Finset.univ _ (hγ₀ y z)]
    congr 1; funext x; rw [hpre y z, hcond x y z]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, hγ₁ y, mul_one]

/-- Conditionally independent right side-variable invariance for `maximalLeakageRV`. -/
theorem maximalLeakageRV_prod_right_eq_of_cond_factor [Fintype Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} {γ : Y → Z → ℝ} (hγ₀ : ∀ y z, 0 ≤ γ y z)
    (hγ₁ : ∀ y, ∑ z, γ y z = 1) (hcond : ∀ x y z,
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {z})) = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) * γ y z) :
    maximalLeakageRV U (fun ω ↦ (V ω, W ω)) P = maximalLeakageRV U V P := by
  rw [maximalLeakageRV_def, maximalLeakageRV_def,
    maximalLeakageRVSum_prod_right_eq_of_cond_factor hγ₀ hγ₁ hcond]

/-- Bijective relabeling of the output variable `V` preserves `maximalLeakageRVSum`. -/
theorem maximalLeakageRVSum_comp_equiv_right [Fintype Y'] (U : Ω → X) (V : Ω → Y)
    (P : Measure Ω) (e : Y ≃ Y') :
    maximalLeakageRVSum U (e ∘ V) P = maximalLeakageRVSum U V P := by
  have hpre : ∀ y' : Y', (e ∘ V) ⁻¹' {y'} = V ⁻¹' {e.symm y'} := fun _ ↦ by
    ext ω; simp [e.eq_symm_apply]
  simp only [maximalLeakageRVSum_def, hpre]
  exact Equiv.sum_comp e.symm fun y ↦ Finset.univ.fold max 0 fun x : X ↦
    if P.real (U ⁻¹' {x}) = 0 then 0 else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x})

/-- Bijective relabeling of the output variable `V` preserves `maximalLeakageRV`. -/
theorem maximalLeakageRV_comp_equiv_right [Fintype Y'] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    (e : Y ≃ Y') : maximalLeakageRV U (e ∘ V) P = maximalLeakageRV U V P := by
  rw [maximalLeakageRV_def, maximalLeakageRV_def, maximalLeakageRVSum_comp_equiv_right]

/-- Measurable equivalence relabeling `e : Y ≃ᵐ Y'` of `V` preserves `maximalLeakageRV`. -/
theorem maximalLeakageRV_comp_measurableEquiv_right [MeasurableSpace Y] [Fintype Y']
    [MeasurableSpace Y'] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) (e : Y ≃ᵐ Y') :
    maximalLeakageRV U (e ∘ V) P = maximalLeakageRV U V P :=
  maximalLeakageRV_comp_equiv_right U V P e.toEquiv

/-- Conditionally independent left side-variable invariance for `maximalLeakageRVSum`. -/
theorem maximalLeakageRVSum_prod_left_eq_of_cond_factor [Fintype Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} {γ : Y → Z → ℝ} (hγ₀ : ∀ y z, 0 ≤ γ y z)
    (hγ₁ : ∀ y, ∑ z, γ y z = 1) (hcond : ∀ x y z,
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {z})) = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) * γ y z) :
    maximalLeakageRVSum U (fun ω ↦ (W ω, V ω)) P = maximalLeakageRVSum U V P := by
  have hswap : (fun ω ↦ (W ω, V ω)) = (Equiv.prodComm Y Z) ∘ (fun ω ↦ (V ω, W ω)) := rfl
  rw [hswap, maximalLeakageRVSum_comp_equiv_right,
    maximalLeakageRVSum_prod_right_eq_of_cond_factor hγ₀ hγ₁ hcond]

/-- Conditionally independent left side-variable invariance for `maximalLeakageRV`. -/
theorem maximalLeakageRV_prod_left_eq_of_cond_factor [Fintype Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} {γ : Y → Z → ℝ} (hγ₀ : ∀ y z, 0 ≤ γ y z)
    (hγ₁ : ∀ y, ∑ z, γ y z = 1) (hcond : ∀ x y z,
      P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {z})) = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) * γ y z) :
    maximalLeakageRV U (fun ω ↦ (W ω, V ω)) P = maximalLeakageRV U V P := by
  rw [maximalLeakageRV_def, maximalLeakageRV_def,
    maximalLeakageRVSum_prod_left_eq_of_cond_factor hγ₀ hγ₁ hcond]

section MeasurableRV
variable [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- On a probability space, measurable discrete random variables satisfy
`1 ≤ maximalLeakageRVSum U V P`. -/
theorem one_le_maximalLeakageRVSum {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V) :
    1 ≤ maximalLeakageRVSum U V P := by
  obtain ⟨x₀, hx₀⟩ := exists_measureReal_preimage_singleton_pos P hU
  have hsum : ∑ y : Y, P.real (U ⁻¹' {x₀} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x₀}) = 1 := by
    rw [← Finset.sum_div,
      sum_measureReal_inter_preimage_eq P hV (hU (measurableSet_singleton x₀)),
      div_self hx₀.ne']
  rw [maximalLeakageRVSum_def, ← hsum]; refine Finset.sum_le_sum fun y _ ↦ ?_
  have hmem := (Finset.le_fold_max (s := Finset.univ) (b := 0)
    (f := fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
      else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x}))
    (P.real (U ⁻¹' {x₀} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x₀}))).2
      (.inr ⟨x₀, Finset.mem_univ _, by simp [hx₀.ne']⟩)
  exact hmem

/-- `maximalLeakageRVSum U V P` is strictly positive for measurable `U, V` on a probability
space. -/
theorem maximalLeakageRVSum_pos {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) : 0 < maximalLeakageRVSum U V P :=
  zero_lt_one.trans_le (one_le_maximalLeakageRVSum hU hV)

/-- Random-variable maximal leakage `maximalLeakageRV U V P` is nonnegative on a probability
space. -/
theorem maximalLeakageRV_nonneg {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) : 0 ≤ maximalLeakageRV U V P :=
  Real.log_nonneg (one_le_maximalLeakageRVSum hU hV)

/-- Exponential reconstruction `exp (maximalLeakageRV U V P) = maximalLeakageRVSum U V P`. -/
theorem exp_maximalLeakageRV {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) :
    Real.exp (maximalLeakageRV U V P) = maximalLeakageRVSum U V P :=
  Real.exp_log (maximalLeakageRVSum_pos hU hV)

/-- If `U` and `V` are independent under `P`, then `maximalLeakageRVSum U V P = 1`. -/
theorem maximalLeakageRVSum_eq_one_of_indepFun {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V)
    (hind : ProbabilityTheory.IndepFun U V P) : maximalLeakageRVSum U V P = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_measureReal_preimage_singleton_pos P hU
  have hfold : ∀ y : Y,
      (Finset.univ.fold max 0 fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
        else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x})) = P.real (V ⁻¹' {y}) := by
    intro y
    have hmul : ∀ x : X,
        P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y}) := fun x ↦ by
      rw [Measure.real, Measure.real, Measure.real,
        hind.measure_inter_preimage_eq_mul {x} {y}
          (measurableSet_singleton x) (measurableSet_singleton y), ENNReal.toReal_mul]
    refine le_antisymm ((Finset.fold_max_le _).2 ⟨measureReal_nonneg, fun x _ ↦ ?_⟩) ?_
    · split_ifs with hx <;> [exact measureReal_nonneg; rw [hmul x, mul_div_cancel_left₀ _ hx]]
    · exact (Finset.le_fold_max (s := Finset.univ) (b := 0)
        (f := fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
          else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x}))
        (P.real (V ⁻¹' {y}))).2 (.inr ⟨x₀, Finset.mem_univ _, by simp [hx₀.ne', hmul x₀]⟩)
  rw [maximalLeakageRVSum_def, Finset.sum_congr rfl fun y _ ↦ hfold y]
  simpa using sum_measureReal_inter_preimage_eq P hV MeasurableSet.univ

/-- Independent discrete random variables have zero maximal leakage. -/
theorem maximalLeakageRV_eq_zero_of_indepFun {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V)
    (hind : ProbabilityTheory.IndepFun U V P) : maximalLeakageRV U V P = 0 := by
  rw [maximalLeakageRV_def, maximalLeakageRVSum_eq_one_of_indepFun hU hV hind, Real.log_one]

omit [Fintype X] in
private lemma measureReal_inter_comp_preimage_eq_sum [DecidableEq Z] {U : Ω → X} {V : Ω → Y}
    (P : Measure Ω) [IsFiniteMeasure P] (hU : Measurable U) (hV : Measurable V) (f : Y → Z)
    (x : X) (z : Z) : P.real (U ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {z}) =
      ∑ y ∈ Finset.univ.filter (fun y : Y ↦ f y = z), P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := by
  have hdisj : ((Finset.univ.filter fun y : Y ↦ f y = z : Finset Y) : Set Y).PairwiseDisjoint
      fun y ↦ U ⁻¹' {x} ∩ V ⁻¹' {y} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Eq.symm h₁.2 |>.trans h₂.2)
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj
    fun y _ ↦ (hU (measurableSet_singleton x)).inter (hV (measurableSet_singleton y))]
  congr 1; ext ω; simp

/-- Deterministic post-processing of `V` contracts `maximalLeakageRVSum`. -/
theorem maximalLeakageRVSum_comp_right_le [Fintype Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : Measurable U) (hV : Measurable V) (f : Y → Z) :
    maximalLeakageRVSum U (f ∘ V) P ≤ maximalLeakageRVSum U V P := by
  classical
  rw [maximalLeakageRVSum_def, maximalLeakageRVSum_def]
  let M : Y → ℝ := fun y ↦ Finset.univ.fold max 0 fun x : X ↦
    if P.real (U ⁻¹' {x}) = 0 then 0 else P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x})
  have hM : ∀ y : Y, 0 ≤ M y := fun _ ↦ (Finset.le_fold_max _).2 (.inl le_rfl)
  calc (∑ z : Z, Finset.univ.fold max 0 fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
          else P.real (U ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {z}) / P.real (U ⁻¹' {x}))
      ≤ ∑ z : Z, ∑ y ∈ Finset.univ.filter (fun y : Y ↦ f y = z), M y := by
        refine Finset.sum_le_sum fun z _ ↦ (Finset.fold_max_le _).2
          ⟨Finset.sum_nonneg fun y _ ↦ hM y, fun x _ ↦ ?_⟩
        split_ifs with hx
        · exact Finset.sum_nonneg fun y _ ↦ hM y
        · rw [measureReal_inter_comp_preimage_eq_sum P hU hV f x z, Finset.sum_div]
          refine Finset.sum_le_sum fun y _ ↦ (Finset.le_fold_max (s := Finset.univ) (b := 0)
            (f := fun x' : X ↦ if P.real (U ⁻¹' {x'}) = 0 then 0
              else P.real (U ⁻¹' {x'} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x'}))
            (P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) / P.real (U ⁻¹' {x}))).2
              (.inr ⟨x, Finset.mem_univ _, by simp [hx]⟩)
    _ = ∑ y : Y, M y := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) M

/-- Data processing inequality for random-variable maximal leakage under post-processing `f`. -/
theorem maximalLeakageRV_comp_right_le [Fintype Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V) (f : Y → Z) :
    maximalLeakageRV U (f ∘ V) P ≤ maximalLeakageRV U V P := by
  classical
  have hone : 1 ≤ maximalLeakageRVSum U (f ∘ V) P := by
    obtain ⟨x₀, hx₀⟩ := exists_measureReal_preimage_singleton_pos P hU
    have hsum : ∑ z : Z, P.real (U ⁻¹' {x₀} ∩ (f ∘ V) ⁻¹' {z}) / P.real (U ⁻¹' {x₀}) = 1 := by
      have hfib : (∑ z : Z, ∑ y ∈ Finset.univ.filter (fun y : Y ↦ f y = z),
          P.real (U ⁻¹' {x₀} ∩ V ⁻¹' {y})) = ∑ y : Y, P.real (U ⁻¹' {x₀} ∩ V ⁻¹' {y}) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      rw [← Finset.sum_div]; simp_rw [measureReal_inter_comp_preimage_eq_sum P hU hV f x₀]
      rw [hfib, sum_measureReal_inter_preimage_eq P hV (hU (measurableSet_singleton x₀)),
        div_self hx₀.ne']
    rw [maximalLeakageRVSum_def, ← hsum]; refine Finset.sum_le_sum fun z _ ↦ ?_
    exact (Finset.le_fold_max (s := Finset.univ) (b := 0)
      (f := fun x : X ↦ if P.real (U ⁻¹' {x}) = 0 then 0
        else P.real (U ⁻¹' {x} ∩ (f ∘ V) ⁻¹' {z}) / P.real (U ⁻¹' {x}))
      (P.real (U ⁻¹' {x₀} ∩ (f ∘ V) ⁻¹' {z}) / P.real (U ⁻¹' {x₀}))).2
      (.inr ⟨x₀, Finset.mem_univ _, by simp [hx₀.ne']⟩)
  exact Real.log_le_log (zero_lt_one.trans_le hone) (maximalLeakageRVSum_comp_right_le hU hV f)
end MeasurableRV
end RandomVariables

section Benchmarks
variable {X : Type*}

/-- The noiseless identity channel `PMF.pure : X → PMF X` attains `pmfMaximalLeakageSum = |X|`. -/
@[simp] theorem pmfMaximalLeakageSum_pure [Fintype X] [Nonempty X] :
    pmfMaximalLeakageSum (PMF.pure : X → PMF X) = Fintype.card X := by
  classical
  rw [pmfMaximalLeakageSum_def]
  have hmax : ∀ y : X,
      (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (PMF.pure x y).toReal) = 1 := fun y ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ pmf_toReal_le_one (PMF.pure x) y) ?_
    have h := Finset.le_sup' (fun x : X ↦ (PMF.pure x y).toReal) (Finset.mem_univ y)
    rwa [PMF.pure_apply_self, ENNReal.toReal_one] at h
  rw [Finset.sum_congr rfl fun y _ ↦ hmax y]; simp

/-- The noiseless identity channel `PMF.pure : X → PMF X` attains the upper bound `log |X|`. -/
@[simp] theorem pmfMaximalLeakage_pure [Fintype X] [Nonempty X] :
    pmfMaximalLeakage (PMF.pure : X → PMF X) = Real.log (Fintype.card X) := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakageSum_pure]

/-- On `Bool`, the noiseless identity channel `PMF.pure` has maximal leakage `Real.log 2`. -/
theorem pmfMaximalLeakage_pure_bool :
    pmfMaximalLeakage (PMF.pure : Bool → PMF Bool) = Real.log 2 := by simp

/-- On `Bool`, `pmfMaximalLeakage PMF.pure` is strictly positive. -/
theorem pmfMaximalLeakage_pure_bool_pos :
    0 < pmfMaximalLeakage (PMF.pure : Bool → PMF Bool) := by
  rw [pmfMaximalLeakage_pure_bool]; exact Real.log_pos one_lt_two

/-- Closed form for `pmfMaximalLeakageSum` of `binarySymmetricChannel δ hδ0 hδ1`. -/
theorem pmfMaximalLeakageSum_binarySymmetricChannel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    pmfMaximalLeakageSum (binarySymmetricChannel δ hδ0 hδ1) = 2 * max (1 - δ) δ := by
  rw [pmfMaximalLeakageSum_def, Fintype.sum_bool]
  have hrow : ∀ y : Bool,
      (Finset.univ.sup' Finset.univ_nonempty fun x : Bool ↦
        (binarySymmetricChannel δ hδ0 hδ1 x y).toReal) = max (1 - δ) δ := fun y ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) (max_le ?_ ?_)
    · rw [toReal_binarySymmetricChannel_apply]
      split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    · have h := Finset.le_sup'
        (fun x : Bool ↦ (binarySymmetricChannel δ hδ0 hδ1 x y).toReal) (Finset.mem_univ y)
      rwa [toReal_binarySymmetricChannel_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h
    · have h := Finset.le_sup'
        (fun x : Bool ↦ (binarySymmetricChannel δ hδ0 hδ1 x y).toReal) (Finset.mem_univ (!y))
      rwa [toReal_binarySymmetricChannel_apply,
        ite_eq_right_iff.mpr fun hy ↦ by cases y <;> cases hy] at h
  rw [hrow true, hrow false, two_mul]

/-- For `δ ∈ [0, 1/2]`, `binarySymmetricChannel` has partition sum `2 * (1 - δ)`. -/
theorem pmfMaximalLeakageSum_binarySymmetricChannel_of_le_half {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    pmfMaximalLeakageSum (binarySymmetricChannel δ hδ0 (by linarith)) = 2 * (1 - δ) := by
  rw [pmfMaximalLeakageSum_binarySymmetricChannel, max_eq_left (by linarith)]

/-- For `δ ∈ [0, 1/2]`, `binarySymmetricChannel` has maximal leakage `Real.log (2 * (1 - δ))`. -/
theorem pmfMaximalLeakage_binarySymmetricChannel_of_le_half {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    pmfMaximalLeakage (binarySymmetricChannel δ hδ0 (by linarith)) = Real.log (2 * (1 - δ)) := by
  rw [pmfMaximalLeakage_def, pmfMaximalLeakageSum_binarySymmetricChannel_of_le_half hδ0 hδ]

/-- For `δ ∈ (0, 1/2)`, `binarySymmetricChannel` has maximal leakage in `(0, Real.log 2)`. -/
theorem pmfMaximalLeakage_binarySymmetricChannel_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) :
    0 < pmfMaximalLeakage (binarySymmetricChannel δ hδ0.le (by linarith)) ∧
      pmfMaximalLeakage (binarySymmetricChannel δ hδ0.le (by linarith)) < Real.log 2 := by
  rw [pmfMaximalLeakage_binarySymmetricChannel_of_le_half hδ0.le hδ.le]
  exact ⟨Real.log_pos (by linarith), Real.log_lt_log (by linarith) (by linarith)⟩
end Benchmarks

end PaperLib.InformationTheory
