module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.IntervalMap.PiecewiseMonotone
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# General Branch Entropy, Rokhlin's Formula, KL Free-Energy Identity, and Branch Pinsker Inequality

Generalizes the one-sided symbolic branch-entropy, Rokhlin–Ruelle KL free-energy, variational
nonpositivity, and single-step branch Pinsker machinery to an arbitrary measurable dynamical system
`(X, T)` equipped with a finitely indexed measurable partition `P : ι → Set X`
(`Dynamics.IsMeasurablePartition P`) and measurable inverse-branch family `(D, ψ)`
(`Dynamics.HasMeasurableInverseBranches T P D ψ`), and instantiates the full package for
topologically exact piecewise strictly monotone interval maps on `Set.Ico (0 : ℝ) 1`.

## Main declarations
- Partition and generator bridge: `Dynamics.indexedFinpartition`,
  `Dynamics.mem_parts_indexedFinpartition_iff`, `Dynamics.measurableSet_of_mem_indexedFinpartition`,
  `Dynamics.generateFrom_indexedFinpartition_eq_dynamicalSigmaAlgebra`,
  `Dynamics.isOneSidedGenerator_indexedFinpartition_of_dynamicalSigmaAlgebra_eq`,
  `Dynamics.isOneSidedGenerator_indexedFinpartition_of_isGeneratingPartition`,
  `Dynamics.kolmogorovSinaiEntropy_eq_dynamical_of_isGeneratingPartition`,
  `Dynamics.kolmogorovSinaiEntropy_lt_top_of_isGeneratingPartition`,
  `Dynamics.kolmogorovSinaiEntropy_eq_dynamical_of_dynamicalSigmaAlgebra_eq`,
  `Dynamics.kolmogorovSinaiEntropy_lt_top_of_dynamicalSigmaAlgebra_eq`.
- Branch weights, transfer operator, and Radon–Nikodym conditional probabilities:
  `Dynamics.branchWeightOf`, `Dynamics.branchTransferOpOf`, `Dynamics.branchCondProbOf`,
  `Dynamics.setIntegral_branchCondProbOf`, `Dynamics.integral_branchCondProbOf_mul`,
  `Dynamics.branchCondProbOf_ae_le_one`, `Dynamics.integrable_branchCondProbOf`,
  `Dynamics.branchCondProbOf_ae_eq_zero_of_notMem_domain`,
  `Dynamics.sum_branchCondProbOf_ae_eq_one`.
- General Rokhlin entropy formula:
  `Dynamics.kolmogorovSinaiEntropy_toReal_eq_sum_integral_negMulLog`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog_of_sigma_eq`.
- Discrete KL divergence, $L^1$/$L^2$ Pinsker, variational principle, and branch Pinsker:
  `Dynamics.klTerm`, `Dynamics.sq_sum_abs_sub_le_two_mul_sum_klTerm`,
  `Dynamics.sum_sq_sub_le_two_mul_sum_klTerm`, `Dynamics.branchKLDivOf`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff`,
  `Dynamics.abs_integral_sub_branchTransferOpOf_le`.
- Piecewise monotone exact interval-map instantiations on `Set.Ico (0 : ℝ) 1`:
  `Dynamics.IsPiecewiseMonotoneWith.isOneSidedGenerator_refinedAtom_of_isTopologicallyExactOn`,
  `Dynamics.IsPiecewiseMonotoneWith.kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog`,
  `Dynamics.IsPiecewiseMonotoneWith.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral`,
  `Dynamics.IsPiecewiseMonotoneWith.kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos`,
  `Dynamics.IsPiecewiseMonotoneWith.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff`,
  `Dynamics.IsPiecewiseMonotoneWith.abs_integral_sub_branchTransferOpOf_le`.
- Witnesses: `Dynamics.exists_isOneSidedGenerator_indexedFinpartition_betaMap`,
  `Dynamics.not_isOneSidedGenerator_indexedFinpartition_id_univ_Ico`,
  `Dynamics.exists_klTerm_pos_and_pinsker_witness`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Indexed `Finpartition` and Kolmogorov–Sinai Generator Bridge -/

section IndexedFinpartitionBridge
variable {X ι : Type*} [mX : MeasurableSpace X]

private lemma isOneSidedGenerator_trim_aux {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    {π : Finpartition (Set.univ : Set X)} {m : MeasurableSpace X} (hm : m ≤ mX)
    (hm_gen : m = MeasurableSpace.generateFrom
      (⋃ j : ℕ, ((π.preimage (T^[j])).parts : Set (Set X))))
    (href_m : ∀ n B, B ∈ (π.dynamicalRefinement T n).parts → MeasurableSet[m] B)
    (happrox : ∀ B, MeasurableSet[mX] B → ∃ C, MeasurableSet[m] C ∧ μ (symmDiff B C) = 0) :
    @MeasureTheory.IsOneSidedGenerator X mX T μ π := by
  have hfin : @IsFiniteMeasure X m (μ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ X m)]; exact measure_lt_top μ Set.univ⟩
  have hgen_m : @MeasureTheory.IsOneSidedGenerator X m T (μ.trim hm) π :=
    @MeasureTheory.IsOneSidedGenerator.of_generateFrom_eq X m (μ.trim hm) T π hfin hm_gen
  intro B hB ε hε
  obtain ⟨C, hC_m, hBC⟩ := happrox B hB; obtain ⟨k, hk1, A, hA_k, hCA_ν⟩ := hgen_m hC_m hε
  have hA_m : MeasurableSet[m] A := (MeasurableSpace.generateFrom_le fun _ ↦ href_m k _) A hA_k
  have hCA_eq : μ (symmDiff C A) = (μ.trim hm) (symmDiff C A) :=
    (trim_measurableSet_eq hm (@MeasurableSet.symmDiff X m C A hC_m hA_m)).symm
  have htri : symmDiff B A ⊆ symmDiff B C ∪ symmDiff C A := fun x hx ↦ by
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢; tauto
  refine ⟨k, hk1, A, hA_k, (measure_mono htri).trans_lt ?_⟩
  exact (measure_union_le _ _).trans_lt (by rwa [hBC, zero_add, hCA_eq])

section FintypePartition
variable [Fintype ι]
/-- Finite partition of `Set.univ : Set X` formed by the nonempty atoms of `P : ι → Set X`. -/
noncomputable def indexedFinpartition (P : ι → Set X) (hP : IsMeasurablePartition P) :
    Finpartition (Set.univ : Set X) := by
  classical
  exact Finpartition.ofErase (Finset.univ.image P)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hs ht
      obtain ⟨i, rfl⟩ := hs; obtain ⟨j, rfl⟩ := ht
      exact hP.pairwise_disjoint fun hij ↦ hst (congrArg P hij))
    (by
      rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.sUnion_range]
      exact hP.iUnion_eq_univ)

lemma indexedFinpartition_def (P : ι → Set X) (hP : IsMeasurablePartition P) :
    (indexedFinpartition P hP).parts = (by classical exact (Finset.univ.image P).erase ∅) := by
  classical rfl

@[simp, grind =] lemma mem_parts_indexedFinpartition_iff {P : ι → Set X}
    {hP : IsMeasurablePartition P} {A : Set X} :
    A ∈ (indexedFinpartition P hP).parts ↔ A ≠ ∅ ∧ ∃ i : ι, P i = A := by
  classical simp [indexedFinpartition_def]

/-- Every part of `Dynamics.indexedFinpartition P hP` is measurable. -/
theorem measurableSet_of_mem_indexedFinpartition {P : ι → Set X} (hP : IsMeasurablePartition P)
    {A : Set X} (hA : A ∈ (indexedFinpartition P hP).parts) : MeasurableSet A := by
  obtain ⟨_, i, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hA; exact hP.measurableSet i

/-- The σ-algebra generated by the iterated preimages of `Dynamics.indexedFinpartition P hP`
coincides with `Dynamics.dynamicalSigmaAlgebra T P`. -/
theorem generateFrom_indexedFinpartition_eq_dynamicalSigmaAlgebra (T : X → X) {P : ι → Set X}
    (hP : IsMeasurablePartition P) :
    MeasurableSpace.generateFrom (⋃ j : ℕ,
      (((indexedFinpartition P hP).preimage (T^[j])).parts : Set (Set X))) =
      dynamicalSigmaAlgebra T P := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun B hB ↦ ?_) ?_
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
    rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff] at hj
    obtain ⟨_, A, hA, rfl⟩ := hj; obtain ⟨_, i, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hA
    exact measurableSet_preimage_iterate_dynamicalSigmaAlgebra T P j i
  · rw [dynamicalSigmaAlgebra_def]; refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨k, i, rfl⟩
    by_cases hne : (T^[k]) ⁻¹' P i = ∅
    · exact hne ▸ @MeasurableSet.empty X (MeasurableSpace.generateFrom (⋃ j : ℕ,
        (((indexedFinpartition P hP).preimage (T^[j])).parts : Set (Set X))))
    · refine MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff]
      exact ⟨hne, P i, mem_parts_indexedFinpartition_iff.mpr ⟨fun hPi ↦ hne (by simp [hPi]),
        i, rfl⟩, rfl⟩

/-- If `Dynamics.dynamicalSigmaAlgebra T P = mX` on a finite measure space, then
`Dynamics.indexedFinpartition P hP` is a one-sided measurable generator. -/
theorem isOneSidedGenerator_indexedFinpartition_of_dynamicalSigmaAlgebra_eq {T : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] {P : ι → Set X} (hP : IsMeasurablePartition P)
    (hσ : dynamicalSigmaAlgebra T P = mX) :
    MeasureTheory.IsOneSidedGenerator T μ (indexedFinpartition P hP) :=
  MeasureTheory.IsOneSidedGenerator.of_generateFrom_eq
    (hσ.symm.trans (generateFrom_indexedFinpartition_eq_dynamicalSigmaAlgebra T hP).symm)

private lemma measurableSet_dynamicalRefinement_dynamicalSigmaAlgebra (T : X → X) {P : ι → Set X}
    (hP : IsMeasurablePartition P) (n : ℕ) {B : Set X}
    (hB : B ∈ ((indexedFinpartition P hP).dynamicalRefinement T n).parts) :
    MeasurableSet[dynamicalSigmaAlgebra T P] B := by
  induction n generalizing B with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero] at hB
    exact Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB) ▸
      @MeasurableSet.univ X (dynamicalSigmaAlgebra T P)
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
      Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hB
    obtain ⟨_, ⟨A, C⟩, hAC, rfl⟩ := hB; rw [Finset.mem_product] at hAC
    refine @MeasurableSet.inter X (dynamicalSigmaAlgebra T P) _ _ (ih hAC.1) ?_
    rw [← generateFrom_indexedFinpartition_eq_dynamicalSigmaAlgebra T hP]
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨k, hAC.2⟩)

/-- Every finitely indexed `Dynamics.IsGeneratingPartition T μ P` for measurable `T` on a finite
measure space induces a `MeasureTheory.IsOneSidedGenerator`. -/
theorem isOneSidedGenerator_indexedFinpartition_of_isGeneratingPartition {T : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] {P : ι → Set X} (hT : Measurable T)
    (hgen : IsGeneratingPartition T μ P) :
    MeasureTheory.IsOneSidedGenerator T μ (indexedFinpartition P hgen.isMeasurablePartition) :=
  isOneSidedGenerator_trim_aux
    (dynamicalSigmaAlgebra_le hT hgen.isMeasurablePartition.measurableSet)
    (generateFrom_indexedFinpartition_eq_dynamicalSigmaAlgebra T hgen.isMeasurablePartition).symm
    (fun n _ ↦ measurableSet_dynamicalRefinement_dynamicalSigmaAlgebra T
      hgen.isMeasurablePartition n)
    hgen.2

/-- Under `Dynamics.IsGeneratingPartition T μ P`, KS entropy equals the dynamical partition entropy
of `indexedFinpartition P`. -/
theorem kolmogorovSinaiEntropy_eq_dynamical_of_isGeneratingPartition {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] {P : ι → Set X} (hμ : MeasurePreserving T μ μ)
    (hgen : IsGeneratingPartition T μ P) :
    MeasureTheory.kolmogorovSinaiEntropy T μ =
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy T μ
        (indexedFinpartition P hgen.isMeasurablePartition)) :=
  hμ.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition hgen.isMeasurablePartition)
    (isOneSidedGenerator_indexedFinpartition_of_isGeneratingPartition hμ.measurable hgen)

/-- Under `dynamicalSigmaAlgebra T P = mX`, KS entropy equals the dynamical partition entropy of
`indexedFinpartition P hP`. -/
theorem kolmogorovSinaiEntropy_eq_dynamical_of_dynamicalSigmaAlgebra_eq {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] {P : ι → Set X} (hμ : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition P) (hσ : dynamicalSigmaAlgebra T P = mX) :
    MeasureTheory.kolmogorovSinaiEntropy T μ =
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy T μ (indexedFinpartition P hP)) :=
  kolmogorovSinaiEntropy_eq_dynamical_of_isGeneratingPartition hμ
    (isGeneratingPartition_of_dynamicalSigmaAlgebra_eq hP hσ)
end FintypePartition

/-- Every invariant probability measure with a finitely indexed generating partition has finite
Kolmogorov–Sinai entropy. -/
theorem kolmogorovSinaiEntropy_lt_top_of_isGeneratingPartition [Finite ι] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] {P : ι → Set X} (hμ : MeasurePreserving T μ μ)
    (hgen : IsGeneratingPartition T μ P) : MeasureTheory.kolmogorovSinaiEntropy T μ < ⊤ := by
  have _ := Fintype.ofFinite ι
  exact kolmogorovSinaiEntropy_eq_dynamical_of_isGeneratingPartition hμ hgen ▸ ENNReal.ofReal_lt_top

/-- Under `dynamicalSigmaAlgebra T P = mX` for a finitely indexed measurable partition,
Kolmogorov–Sinai entropy is finite. -/
theorem kolmogorovSinaiEntropy_lt_top_of_dynamicalSigmaAlgebra_eq [Finite ι] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] {P : ι → Set X} (hμ : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition P) (hσ : dynamicalSigmaAlgebra T P = mX) :
    MeasureTheory.kolmogorovSinaiEntropy T μ < ⊤ :=
  kolmogorovSinaiEntropy_lt_top_of_isGeneratingPartition hμ
    (isGeneratingPartition_of_dynamicalSigmaAlgebra_eq hP hσ)
end IndexedFinpartitionBridge

/-! ### Branch Weights, Branch Transfer Operator, and Branch Conditional Probabilities -/

section BranchWeightsAndTransferOp
variable {X ι : Type*}
/-- Branch weight `1_{D a}(x) · g(ψ a x)` attached to `(D, ψ)` and `g : X → ℝ`. -/
noncomputable def branchWeightOf (D : ι → Set X) (ψ : ι → X → X) (g : X → ℝ) (a : ι) (x : X) :
    ℝ := (D a).indicator (fun z ↦ g (ψ a z)) x

lemma branchWeightOf_def (D : ι → Set X) (ψ : ι → X → X) (g : X → ℝ) (a : ι) (x : X) :
    branchWeightOf D ψ g a x = (D a).indicator (fun z ↦ g (ψ a z)) x := rfl

@[simp, grind =] lemma branchWeightOf_of_mem {D : ι → Set X} {ψ : ι → X → X} {g : X → ℝ} {a : ι}
    {x : X} (hx : x ∈ D a) : branchWeightOf D ψ g a x = g (ψ a x) := Set.indicator_of_mem hx _

@[simp, grind =] lemma branchWeightOf_of_notMem {D : ι → Set X} {ψ : ι → X → X} {g : X → ℝ}
    {a : ι} {x : X} (hx : x ∉ D a) : branchWeightOf D ψ g a x = 0 := Set.indicator_of_notMem hx _

/-- Nonnegativity of `Dynamics.branchWeightOf` for a nonnegative weight `g`. -/
theorem branchWeightOf_nonneg {D : ι → Set X} {ψ : ι → X → X} {g : X → ℝ}
    (hg : ∀ y, 0 ≤ g y) (a : ι) (x : X) : 0 ≤ branchWeightOf D ψ g a x :=
  Set.indicator_nonneg (fun _ _ ↦ hg _) x

/-- Measurability of `Dynamics.branchWeightOf D ψ g a` for measurable `D a`, `ψ a`, and `g`. -/
theorem measurable_branchWeightOf [MeasurableSpace X] {D : ι → Set X} {ψ : ι → X → X}
    {g : X → ℝ} {a : ι} (hD : MeasurableSet (D a)) (hψ : Measurable (ψ a)) (hg : Measurable g) :
    Measurable (branchWeightOf D ψ g a) := (hg.comp hψ).indicator hD

/-- Finite-branch Ruelle transfer operator `∑ a, branchWeightOf D ψ g a x * f (ψ a x)`. -/
noncomputable def branchTransferOpOf [Fintype ι] (D : ι → Set X) (ψ : ι → X → X)
    (g f : X → ℝ) (x : X) : ℝ := ∑ a : ι, branchWeightOf D ψ g a x * f (ψ a x)

lemma branchTransferOpOf_def [Fintype ι] (D : ι → Set X) (ψ : ι → X → X) (g f : X → ℝ) (x : X) :
    branchTransferOpOf D ψ g f x = ∑ a : ι, branchWeightOf D ψ g a x * f (ψ a x) := rfl

@[simp, grind =] lemma branchTransferOpOf_zero [Fintype ι] (D : ι → Set X) (ψ : ι → X → X)
    (g : X → ℝ) (x : X) : branchTransferOpOf D ψ g 0 x = 0 := by simp [branchTransferOpOf_def]

/-- Additivity of `Dynamics.branchTransferOpOf` in the observable `f`. -/
theorem branchTransferOpOf_add [Fintype ι] (D : ι → Set X) (ψ : ι → X → X) (g f₁ f₂ : X → ℝ)
    (x : X) : branchTransferOpOf D ψ g (f₁ + f₂) x =
      branchTransferOpOf D ψ g f₁ x + branchTransferOpOf D ψ g f₂ x := by
  simp [branchTransferOpOf_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Dynamics.branchTransferOpOf` in the observable `f`. -/
theorem branchTransferOpOf_smul [Fintype ι] (D : ι → Set X) (ψ : ι → X → X) (g : X → ℝ) (c : ℝ)
    (f : X → ℝ) (x : X) :
    branchTransferOpOf D ψ g (c • f) x = c * branchTransferOpOf D ψ g f x := by
  simp only [branchTransferOpOf_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Pointwise monotonicity of `Dynamics.branchTransferOpOf` for nonnegative weight `g`. -/
theorem branchTransferOpOf_mono [Fintype ι] {D : ι → Set X} {ψ : ι → X → X} {g f₁ f₂ : X → ℝ}
    (hg : ∀ y, 0 ≤ g y) (hf : ∀ y, f₁ y ≤ f₂ y) (x : X) :
    branchTransferOpOf D ψ g f₁ x ≤ branchTransferOpOf D ψ g f₂ x :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf _) (branchWeightOf_nonneg hg a x)

/-- Measurability of `Dynamics.branchTransferOpOf D ψ g f` for measurable data and observables. -/
theorem measurable_branchTransferOpOf [MeasurableSpace X] [Fintype ι] {D : ι → Set X}
    {ψ : ι → X → X} {g f : X → ℝ} (hD : ∀ a, MeasurableSet (D a)) (hψ : ∀ a, Measurable (ψ a))
    (hg : Measurable g) (hf : Measurable f) : Measurable (branchTransferOpOf D ψ g f) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    (measurable_branchWeightOf (hD a) (hψ a) hg).mul (hf.comp (hψ a))
end BranchWeightsAndTransferOp

section BranchCondProbAPI
variable {X ι : Type*} [MeasurableSpace X]
/-- Radon–Nikodym branch conditional probability `q_a(x) = d((μ|_{P a}) ∘ T⁻¹) / dμ (x)`. -/
noncomputable def branchCondProbOf (T : X → X) (P : ι → Set X) (μ : Measure X) (a : ι) (x : X) :
    ℝ := (((μ.restrict (P a)).map T).rnDeriv μ x).toReal

lemma branchCondProbOf_def (T : X → X) (P : ι → Set X) (μ : Measure X) (a : ι) (x : X) :
    branchCondProbOf T P μ a x = (((μ.restrict (P a)).map T).rnDeriv μ x).toReal := rfl

/-- Measurability of `Dynamics.branchCondProbOf T P μ a`. -/
theorem measurable_branchCondProbOf (T : X → X) (P : ι → Set X) (μ : Measure X) (a : ι) :
    Measurable (branchCondProbOf T P μ a) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Nonnegativity of `Dynamics.branchCondProbOf T P μ a`. -/
theorem branchCondProbOf_nonneg (T : X → X) (P : ι → Set X) (μ : Measure X) (a : ι) (x : X) :
    0 ≤ branchCondProbOf T P μ a x := ENNReal.toReal_nonneg

variable {T : X → X} {P : ι → Set X} {μ : Measure X}
private lemma map_restrict_atom_le (hμ : MeasurePreserving T μ μ) (a : ι) :
    (μ.restrict (P a)).map T ≤ μ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply hμ.measurable hs, Measure.restrict_apply (hμ.measurable hs)]
    exact (measure_mono Set.inter_subset_left).trans_eq (hμ.measure_preimage hs.nullMeasurableSet)

private lemma sum_measureReal_atom_inter [Fintype ι] [IsFiniteMeasure μ]
    (hP : IsMeasurablePartition P) {E : Set X} (hE : MeasurableSet E) :
    ∑ a : ι, μ.real (P a ∩ E) = μ.real E := by
  rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun a ↦ P a ∩ E)
      (fun _ _ _ _ hne ↦ (hP.pairwise_disjoint hne).mono Set.inter_subset_left
        Set.inter_subset_left)
      (fun a _ ↦ (hP.measurableSet a).inter hE),
    show (⋃ a ∈ (Finset.univ : Finset ι), P a ∩ E) = E by
      ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
      exact ⟨fun ⟨_, _, hxE⟩ ↦ hxE, fun hxE ↦ let ⟨a, ha⟩ := hP.exists_mem x; ⟨a, ha, hxE⟩⟩]

private lemma integral_eq_sum_atom [Fintype ι] (hP : IsMeasurablePartition P) {f : X → ℝ}
    (hf : Integrable f μ) : ∫ y, f y ∂μ = ∑ a : ι, ∫ y in P a, f y ∂μ := by
  rw [← setIntegral_univ, ← show (⋃ a ∈ (Finset.univ : Finset ι), P a) = Set.univ by
      simpa using hP.iUnion_eq_univ,
    MeasureTheory.integral_biUnion_finset Finset.univ (fun a _ ↦ hP.measurableSet a)
      (fun _ _ _ _ hne ↦ hP.pairwise_disjoint hne) (fun _ _ ↦ hf.integrableOn)]

variable [IsFiniteMeasure μ]
/-- Set-integral identity `∫ x in s, branchCondProbOf T P μ a x ∂μ = μ.real (P a ∩ T ⁻¹' s)`. -/
theorem setIntegral_branchCondProbOf (hμ : MeasurePreserving T μ μ) (a : ι) {s : Set X}
    (hs : MeasurableSet s) :
    ∫ x in s, branchCondProbOf T P μ a x ∂μ = μ.real (P a ∩ T ⁻¹' s) := by
  have hle := map_restrict_atom_le (P := P) hμ a; have _ := isFiniteMeasure_of_le μ hle
  rw [show ∫ x in s, branchCondProbOf T P μ a x ∂μ =
      ∫ x in s, (((μ.restrict (P a)).map T).rnDeriv μ x).toReal * (1 : ℝ) ∂μ by
        simp [branchCondProbOf_def],
    setIntegral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hle) hs, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, Measure.map_apply hμ.measurable hs,
    Measure.restrict_apply (hμ.measurable hs), Set.inter_comm]; rfl

/-- Change-of-variables `∫ x, branchCondProbOf T P μ a x * f x ∂μ = ∫ y in P a, f (T y) ∂μ`. -/
theorem integral_branchCondProbOf_mul (hμ : MeasurePreserving T μ μ) (a : ι) {f : X → ℝ}
    (hf : Measurable f) :
    ∫ x, branchCondProbOf T P μ a x * f x ∂μ = ∫ y in P a, f (T y) ∂μ := by
  have hle := map_restrict_atom_le (P := P) hμ a; have _ := isFiniteMeasure_of_le μ hle
  exact (integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hle)).trans
    (integral_map hμ.measurable.aemeasurable hf.aestronglyMeasurable)

private lemma integrable_branchCondProbOf_mul_iff (hμ : MeasurePreserving T μ μ) (a : ι)
    {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x ↦ branchCondProbOf T P μ a x * f x) μ ↔
      Integrable (fun y ↦ f (T y)) (μ.restrict (P a)) := by
  have hle := map_restrict_atom_le (P := P) hμ a; have _ := isFiniteMeasure_of_le μ hle
  exact (integrable_toReal_rnDeriv_mul_iff (Measure.absolutelyContinuous_of_le hle)).trans
    (integrable_map_measure hf.aestronglyMeasurable hμ.measurable.aemeasurable)

/-- Almost-everywhere upper bound `branchCondProbOf T P μ a x ≤ 1`. -/
theorem branchCondProbOf_ae_le_one (hμ : MeasurePreserving T μ μ) (a : ι) :
    ∀ᵐ x ∂μ, branchCondProbOf T P μ a x ≤ 1 := by
  have hle := map_restrict_atom_le (P := P) hμ a; have _ := isFiniteMeasure_of_le μ hle
  exact (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun s hs _ ↦ by
      rw [← withDensity_apply _ hs,
        Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)]
      simpa using hle s).mono fun _ hx ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one

/-- Every branch conditional probability `Dynamics.branchCondProbOf T P μ a` is `μ`-integrable. -/
theorem integrable_branchCondProbOf (hμ : MeasurePreserving T μ μ) (a : ι) :
    Integrable (branchCondProbOf T P μ a) μ :=
  Integrable.of_bound (measurable_branchCondProbOf T P μ a).aestronglyMeasurable 1 <|
    (branchCondProbOf_ae_le_one hμ a).mono fun x hx ↦ by
      rwa [Real.norm_eq_abs, abs_of_nonneg (branchCondProbOf_nonneg T P μ a x)]

/-- `Dynamics.branchCondProbOf T P μ a` vanishes `μ`-a.e. outside the branch target domain `D a`. -/
theorem branchCondProbOf_ae_eq_zero_of_notMem_domain {D : ι → Set X} {ψ : ι → X → X}
    (hμ : MeasurePreserving T μ μ) (hbr : HasMeasurableInverseBranches T P D ψ) (a : ι) :
    ∀ᵐ x ∂μ, x ∉ D a → branchCondProbOf T P μ a x = 0 := by
  have hs : MeasurableSet (D a)ᶜ := (hbr.measurableSet_domain a).compl
  exact (ae_restrict_iff' hs).mp <| (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ branchCondProbOf_nonneg T P μ a x)
    (integrable_branchCondProbOf hμ a).integrableOn).mp <| by
      rw [setIntegral_branchCondProbOf hμ a hs, show P a ∩ T ⁻¹' (D a)ᶜ = ∅ by
          ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          exact fun hy ↦ hbr.apply_mem_domain a hy, measureReal_empty]

/-- The branch conditional probabilities sum to `1` almost everywhere. -/
theorem sum_branchCondProbOf_ae_eq_one [Fintype ι] (hμ : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition P) : ∀ᵐ x ∂μ, ∑ a : ι, branchCondProbOf T P μ a x = 1 := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ)
    (fun _ _ _ ↦ (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_branchCondProbOf hμ a).integrableOn)
    (fun _ _ _ ↦ (integrable_const 1).integrableOn) fun s hs _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ (integrable_branchCondProbOf hμ a).integrableOn]
  simp_rw [setIntegral_branchCondProbOf hμ _ hs]
  rw [sum_measureReal_atom_inter hP (hμ.measurable hs), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.real, hμ.measure_preimage hs.nullMeasurableSet]
end BranchCondProbAPI

/-! ### General Rokhlin Entropy Formula -/

section RokhlinHelpers
variable {X : Type*}
private lemma abs_negMulLog_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.negMulLog t| ≤ 1 := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg ht0 ht1)]; linarith [Real.negMulLog_le_one_sub_self ht0]

private noncomputable def avgPartition [MeasurableSpace X] (μ : Measure X)
    (Q : Finpartition (Set.univ : Set X)) (f : X → ℝ) (x : X) : ℝ :=
  ∑ B ∈ Q.parts, B.indicator (fun _ ↦ (∫ z in B, f z ∂μ) / μ.real B) x

private lemma avgPartition_eq_on [MeasurableSpace X] (μ : Measure X)
    (Q : Finpartition (Set.univ : Set X)) (f : X → ℝ) {B : Set X} (hB : B ∈ Q.parts) {x : X}
    (hx : x ∈ B) : avgPartition μ Q f x = (∫ z in B, f z ∂μ) / μ.real B := by
  rw [avgPartition]
  exact (Finset.sum_eq_single B (fun C hC hCB ↦ Set.indicator_of_notMem
    (Set.disjoint_right.mp (Q.disjoint hC hB hCB) hx) _) (fun h ↦ absurd hB h)).trans
    (Set.indicator_of_mem hx _)

private lemma eq_biUnion_filter_subset {Q : Finpartition (Set.univ : Set X)} {s : Set X}
    [DecidablePred (· ⊆ s)] (hs : ∀ B ∈ Q.parts, B ⊆ s ∨ Disjoint B s) :
    s = ⋃ B ∈ Q.parts.filter (· ⊆ s), B := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
  refine ⟨fun hxs ↦ ?_, fun ⟨_, ⟨_, hBs⟩, hxB⟩ ↦ hBs hxB⟩
  obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp
    ((by simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts : (⋃ B ∈ Q.parts, B) = Set.univ) ▸
      Set.mem_univ x)
  exact ⟨B, ⟨hB, (hs B hB).resolve_right fun h ↦ Set.disjoint_left.mp h hxB hxs⟩, hxB⟩

private lemma subset_or_disjoint_of_measurableSet_generateFrom {P : Finpartition (Set.univ : Set X)}
    {A : Set X} (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    ∀ C ∈ P.parts, C ⊆ A ∨ Disjoint C A := by
  induction hA with
  | basic D hD =>
    exact fun C hC ↦ if h : C = D then Or.inl (h ▸ subset_rfl) else Or.inr (P.disjoint hC hD h)
  | empty => exact fun C _ ↦ Or.inr (Set.disjoint_empty C)
  | compl _ _ ih =>
    exact fun C hC ↦ (ih C hC).elim (fun h ↦ Or.inr (Set.disjoint_compl_right_iff_subset.mpr h))
      (fun h ↦ Or.inl (Set.disjoint_left.mp h))
  | iUnion f _ ih =>
    intro C hC; by_cases hex : ∃ i, C ⊆ f i
    · obtain ⟨i, hi⟩ := hex; exact Or.inl (hi.trans (Set.subset_iUnion f i))
    · push Not at hex
      exact Or.inr (Set.disjoint_iUnion_right.mpr fun i ↦ (ih i C hC).resolve_left (hex i))

private lemma generateFrom_parts_mono_of_le {P Q : Finpartition (Set.univ : Set X)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) := by
  classical
  refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  rw [eq_biUnion_filter_subset (Q := Q) (s := A) fun B hB ↦ by
    obtain ⟨C, hCP, hBC⟩ := hQP hB
    exact if h : C = A then Or.inl (h ▸ hBC) else Or.inr ((P.disjoint hCP hA h).mono_left hBC)]
  exact @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom (Q.parts : Set (Set X))) _ _
    (Q.parts.filter (· ⊆ A)).countable_toSet fun B hB ↦
      MeasurableSpace.measurableSet_generateFrom (Finset.mem_filter.mp hB).1

private lemma stronglyMeasurable_sum_indicator_generateFrom (S : Finset (Set X)) (c : Set X → ℝ) :
    StronglyMeasurable[MeasurableSpace.generateFrom (S : Set (Set X))]
      fun x ↦ ∑ B ∈ S, B.indicator (fun _ ↦ c B) x := by
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom (S : Set (Set X))
  exact (Finset.measurable_sum S fun B hB ↦
    measurable_const.indicator (MeasurableSpace.measurableSet_generateFrom hB)).stronglyMeasurable

private lemma avgPartition_ae_eq_condExp [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B) {f : X → ℝ}
    (hf : Integrable f μ) :
    avgPartition μ Q f =ᵐ[μ] μ[f | MeasurableSpace.generateFrom (Q.parts : Set (Set X))] := by
  classical
  have havg_int : Integrable (avgPartition μ Q f) μ :=
    integrable_finsetSum Q.parts fun B hB ↦ (integrable_const _).indicator (hQ B hB)
  refine ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.generateFrom_le hQ) hf
    (fun _ _ _ ↦ havg_int.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_sum_indicator_generateFrom Q.parts _).aestronglyMeasurable
  have hdisj : (↑(Q.parts.filter (· ⊆ s)) : Set (Set X)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦ Q.disjoint (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
  rw [eq_biUnion_filter_subset (subset_or_disjoint_of_measurableSet_generateFrom hs),
    MeasureTheory.integral_biUnion_finset _ (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1) hdisj
      (fun _ _ ↦ havg_int.integrableOn),
    MeasureTheory.integral_biUnion_finset _ (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1) hdisj
      (fun _ _ ↦ hf.integrableOn)]
  refine Finset.sum_congr rfl fun B hB ↦ ?_; have hBp := (Finset.mem_filter.mp hB).1
  rw [setIntegral_congr_fun (hQ B hBp) fun x hx ↦ avgPartition_eq_on μ Q f hBp hx,
    setIntegral_const, smul_eq_mul]
  by_cases hB0 : μ.real B = 0
  · rw [hB0, zero_mul, setIntegral_measure_zero _
      (((ENNReal.toReal_eq_zero_iff _).mp hB0).resolve_right (measure_ne_top μ B))]
  · exact mul_div_cancel₀ _ hB0

private lemma dynamicalRefinement_le_preimage_iterate_local (P : Finpartition (Set.univ : Set X))
    (f : X → X) (j : ℕ) : P.dynamicalRefinement f (j + 1) ≤ P.preimage (f^[j]) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_succ, Function.iterate_succ, Finpartition.preimage_comp]
    exact inf_le_right.trans (Finpartition.preimage_mono ih f)

private lemma condExp_dynamicalSigmaAlgebra_ae_eq {ι : Type*} [mX : MeasurableSpace X]
    {T : X → X} {P : ι → Set X} {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hT : Measurable T) (hgen : IsGeneratingPartition T μ P) (hf : Integrable f μ) :
    μ[f | dynamicalSigmaAlgebra T P] =ᵐ[μ] f := by
  have hm_le := dynamicalSigmaAlgebra_le hT hgen.isMeasurablePartition.measurableSet
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun _ _ _ ↦ hf.integrableOn) fun A hA _ ↦ ?_
  obtain ⟨B, hB_dyn, hAB⟩ := hgen.2 A hA
  have hae : (A : Set X) =ᵐ[μ] B := MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ hx ↦ Or.inl hx) hAB, measure_mono_null (fun _ hx ↦ Or.inr hx) hAB⟩
  rw [setIntegral_congr_set hae, setIntegral_condExp hm_le hf hB_dyn,
    setIntegral_congr_set hae.symm]
end RokhlinHelpers

section GeneralRokhlinFormula
variable {X ι : Type*} [mX : MeasurableSpace X] [Fintype ι] {T : X → X} {P : ι → Set X}
  {μ : Measure X} [IsProbabilityMeasure μ]

private lemma measurableSet_of_mem_indexedRefinement (hP : IsMeasurablePartition P)
    (hT : Measurable T) (n : ℕ) {B : Set X}
    (hB : B ∈ ((indexedFinpartition P hP).dynamicalRefinement T n).parts) : MeasurableSet B :=
  (indexedFinpartition P hP).measurableSet_of_mem_dynamicalRefinement
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition hP) hT n hB

private lemma avgPartition_branchCondProbOf_mem_Icc (hμ : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition P) (n : ℕ) (a : ι) (x : X) :
    avgPartition μ ((indexedFinpartition P hP).dynamicalRefinement T n)
      (branchCondProbOf T P μ a) x ∈ Set.Icc (0 : ℝ) 1 := by
  set Qn := (indexedFinpartition P hP).dynamicalRefinement T n
  obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp
    ((by simpa [Finset.sup_id_set_eq_sUnion] using Qn.sup_parts : (⋃ B ∈ Qn.parts, B) = Set.univ) ▸
      Set.mem_univ x)
  have hBm := measurableSet_of_mem_indexedRefinement hP hμ.measurable n hB
  rw [avgPartition_eq_on μ Qn _ hB hxB, setIntegral_branchCondProbOf hμ a hBm]
  exact ⟨div_nonneg measureReal_nonneg measureReal_nonneg, div_le_one_of_le₀
    ((measureReal_mono Set.inter_subset_right).trans_eq
      (by rw [Measure.real, Measure.real, hμ.measure_preimage hBm.nullMeasurableSet]))
    measureReal_nonneg⟩

private lemma partitionEntropy_indexedRefinement_succ_sub (hμ : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition P) (n : ℕ) :
    partitionEntropy μ ((indexedFinpartition P hP).dynamicalRefinement T (n + 1)) -
      partitionEntropy μ ((indexedFinpartition P hP).dynamicalRefinement T n) =
      ∑ a : ι, ∫ x, Real.negMulLog (avgPartition μ
        ((indexedFinpartition P hP).dynamicalRefinement T n) (branchCondProbOf T P μ a) x) ∂μ := by
  classical
  set π := indexedFinpartition P hP; set Qn := π.dynamicalRefinement T n
  have hQn_m : ∀ B ∈ Qn.parts, MeasurableSet B := fun _ ↦
    measurableSet_of_mem_indexedRefinement hP hμ.measurable n
  have hsum_Qn1 : partitionEntropy μ (π.dynamicalRefinement T (n + 1)) =
      ∑ B ∈ Qn.parts, ∑ a : ι, Real.negMulLog (μ.real (P a ∩ T ⁻¹' B)) := by
    rw [Finpartition.dynamicalRefinement_succ, partitionEntropy_def, Finpartition.parts_inf,
      Set.bot_eq_empty]
    let φ : ι × Set X → Set X := fun p ↦ P p.1 ∩ T ⁻¹' p.2
    have hparts_eq : ((π.parts ×ˢ (Qn.preimage T).parts).image (fun p ↦ p.1 ∩ p.2)).erase ∅ =
        ((Finset.univ ×ˢ Qn.parts).filter (fun p ↦ φ p ≠ ∅)).image φ := by
      ext A
      simp only [mem_erase, Finset.mem_image, mem_product, mem_filter, Finset.mem_univ, true_and,
        Prod.exists, mem_parts_indexedFinpartition_iff, Finpartition.mem_parts_preimage_iff, φ, π]
      refine ⟨?_, ?_⟩
      · rintro ⟨hA, _, _, ⟨⟨_, a, rfl⟩, ⟨_, B, hB, rfl⟩⟩, h⟩; exact ⟨a, B, ⟨hB, h ▸ hA⟩, h⟩
      · rintro ⟨a, B, ⟨hB, hne⟩, rfl⟩; obtain ⟨x, hxA, hxB⟩ := Set.ne_empty_iff_nonempty.mp hne
        exact ⟨hne, P a, T ⁻¹' B, ⟨⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hxA⟩, a, rfl⟩,
          ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hxB⟩, B, hB, rfl⟩⟩, rfl⟩
    have hinj : Set.InjOn φ ↑((Finset.univ ×ˢ Qn.parts).filter fun p ↦ φ p ≠ ∅) := by
      rintro ⟨a₁, B₁⟩ h₁ ⟨a₂, B₂⟩ h₂ h12
      simp only [mem_coe, mem_filter, mem_product, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨x, hx₁⟩ := Set.ne_empty_iff_nonempty.mp h₁.2; have hx₂ : x ∈ φ (a₂, B₂) := h12 ▸ hx₁
      exact Prod.ext (hP.eq_of_mem hx₁.1 hx₂.1) (by_contra fun hne ↦
        Set.disjoint_left.mp (Qn.disjoint h₁.1 h₂.1 hne) hx₁.2 hx₂.2)
    have htot : ∑ p ∈ Finset.univ ×ˢ Qn.parts, Real.negMulLog (μ.real (φ p)) =
        ∑ p ∈ (Finset.univ ×ˢ Qn.parts).filter fun p ↦ φ p ≠ ∅,
          Real.negMulLog (μ.real (φ p)) := by
      rw [← sum_filter_add_sum_filter_not (Finset.univ ×ˢ Qn.parts) (fun p ↦ φ p ≠ ∅),
        sum_eq_zero (s := (Finset.univ ×ˢ Qn.parts).filter fun p ↦ ¬φ p ≠ ∅) fun p hp ↦ by
          rw [Classical.not_not.mp (mem_filter.mp hp).2, measureReal_empty, Real.negMulLog_zero],
        add_zero]
    rw [hparts_eq, sum_image hinj, ← htot, sum_product_right]
  have hterm (B : Set X) (hB : B ∈ Qn.parts) :
      ∑ a : ι, Real.negMulLog (μ.real (P a ∩ T ⁻¹' B)) = Real.negMulLog (μ.real B) +
        ∑ a : ι, μ.real B * Real.negMulLog (μ.real (P a ∩ T ⁻¹' B) / μ.real B) := by
    have hpre : μ.real (T ⁻¹' B) = μ.real B := by
      rw [Measure.real, Measure.real, hμ.measure_preimage (hQn_m B hB).nullMeasurableSet]
    by_cases hB0 : μ.real B = 0
    · have h0 (a : ι) : μ.real (P a ∩ T ⁻¹' B) = 0 := le_antisymm
        ((measureReal_mono Set.inter_subset_right).trans_eq (hpre.trans hB0)) measureReal_nonneg
      simp [hB0, h0]
    · have hsum_a := (sum_measureReal_atom_inter (μ := μ) hP
        (hμ.measurable (hQn_m B hB))).trans hpre
      have hexp (a : ι) : Real.negMulLog (μ.real (P a ∩ T ⁻¹' B)) =
          (μ.real (P a ∩ T ⁻¹' B) / μ.real B) * Real.negMulLog (μ.real B) +
          μ.real B * Real.negMulLog (μ.real (P a ∩ T ⁻¹' B) / μ.real B) := by
        conv_lhs => rw [← mul_div_cancel₀ (μ.real (P a ∩ T ⁻¹' B)) hB0]
        exact Real.negMulLog_mul _ _
      rw [sum_congr rfl fun a _ ↦ hexp a, sum_add_distrib, ← sum_mul, ← sum_div, hsum_a,
        div_self hB0, one_mul]
  rw [hsum_Qn1, sum_congr rfl hterm, sum_add_distrib, ← partitionEntropy_def, add_sub_cancel_left,
    sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  have hint : Integrable (fun x ↦ Real.negMulLog
      (avgPartition μ Qn (branchCondProbOf T P μ a) x)) μ :=
    Integrable.of_bound (Real.continuous_negMulLog.measurable.comp (measurable_sum Qn.parts
      fun B hB ↦ measurable_const.indicator (hQn_m B hB))).aestronglyMeasurable 1 <|
      Eventually.of_forall fun x ↦ by
        have hx := avgPartition_branchCondProbOf_mem_Icc hμ hP n a x
        exact Real.norm_eq_abs _ ▸ abs_negMulLog_le_one hx.1 hx.2
  conv_rhs => rw [← setIntegral_univ, ← (by simpa [sup_id_set_eq_sUnion] using Qn.sup_parts :
      (⋃ B ∈ Qn.parts, B) = Set.univ)]
  rw [integral_biUnion_finset Qn.parts hQn_m (fun _ h₁ _ h₂ hne ↦ Qn.disjoint h₁ h₂ hne)
      (fun _ _ ↦ hint.integrableOn)]
  exact sum_congr rfl fun B hB ↦ by
    rw [setIntegral_congr_fun (hQn_m B hB) fun x hx ↦ by
        rw [avgPartition_eq_on μ Qn _ hB hx, setIntegral_branchCondProbOf hμ a (hQn_m B hB)],
      setIntegral_const, smul_eq_mul]

/-- **General Rokhlin entropy formula** (sum-of-integrals form): for an invariant probability
measure `μ` of a measurable map `T` with a finitely indexed one-sided generating partition `P`,
`(kolmogorovSinaiEntropy T μ).toReal = ∑ a, ∫ x, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_sum_integral_negMulLog (hμ : MeasurePreserving T μ μ)
    (hgen : IsGeneratingPartition T μ P) :
    (MeasureTheory.kolmogorovSinaiEntropy T μ).toReal =
      ∑ a : ι, ∫ x, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ := by
  have hP := hgen.isMeasurablePartition; set π := indexedFinpartition P hP
  set Q := fun n ↦ π.dynamicalRefinement T n
  let ℱ : Filtration ℕ mX :=
    { seq := fun n ↦ MeasurableSpace.generateFrom ((Q n).parts : Set (Set X))
      mono' := fun _ _ hnm ↦ generateFrom_parts_mono_of_le (antitone_nat_of_succ_le (fun k ↦ by
        dsimp only [Q]; rw [π.dynamicalRefinement_add T k 1, π.dynamicalRefinement_one]
        exact inf_le_left) hnm)
      le' := fun n ↦ MeasurableSpace.generateFrom_le
        (fun _ ↦ measurableSet_of_mem_indexedRefinement hP hμ.measurable n) }
  have hsup : ⨆ n, ℱ n = dynamicalSigmaAlgebra T P := by
    refine le_antisymm (iSup_le fun n ↦ MeasurableSpace.generateFrom_le fun _ ↦
      measurableSet_dynamicalRefinement_dynamicalSigmaAlgebra T hP n) ?_
    rw [← generateFrom_indexedFinpartition_eq_dynamicalSigmaAlgebra T hP]
    refine MeasurableSpace.generateFrom_le fun B hB ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
    exact le_iSup ℱ (j + 1) B <| generateFrom_parts_mono_of_le
      (dynamicalRefinement_le_preimage_iterate_local π T j) B
      (MeasurableSpace.measurableSet_generateFrom hj)
  let d (n : ℕ) : ℝ := partitionEntropy μ (Q (n + 1)) - partitionEntropy μ (Q n)
  have hd_tend :
      Tendsto d atTop (𝓝 (∑ a : ι, ∫ x, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ)) := by
    rw [show d = fun n ↦ ∑ a : ι, ∫ x, Real.negMulLog
      (avgPartition μ (Q n) (branchCondProbOf T P μ a) x) ∂μ from
      funext fun n ↦ partitionEntropy_indexedRefinement_succ_sub hμ hP n]
    refine tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Real.continuous_negMulLog.measurable.comp (measurable_sum (Q n).parts
          fun B hB ↦ measurable_const.indicator
            (measurableSet_of_mem_indexedRefinement hP hμ.measurable n hB))).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun x ↦ by
          have hx := avgPartition_branchCondProbOf_mem_Icc hμ hP n a x
          exact Real.norm_eq_abs _ ▸ abs_negMulLog_le_one hx.1 hx.2) ?_
    have hce_eq : μ[branchCondProbOf T P μ a | ⨆ n, ℱ n] =ᵐ[μ] branchCondProbOf T P μ a := by
      rw [hsup]
      exact condExp_dynamicalSigmaAlgebra_ae_eq hμ.measurable hgen
        (integrable_branchCondProbOf hμ a)
    filter_upwards [ae_all_iff.mpr fun n ↦ avgPartition_ae_eq_condExp
        (fun _ ↦ measurableSet_of_mem_indexedRefinement hP hμ.measurable n)
        (integrable_branchCondProbOf hμ a),
      MeasureTheory.tendsto_ae_condExp (ℱ := ℱ) (branchCondProbOf T P μ a), hce_eq]
      with x hxeq hxt hxlim
    rw [hxlim] at hxt
    exact (Real.continuous_negMulLog.continuousAt.tendsto.comp hxt).congr fun n ↦
      congrArg Real.negMulLog (hxeq n).symm
  have htel (n : ℕ) : (∑ k ∈ range n, d k) = partitionEntropy μ (Q n) := by
    induction n with | zero => simp [Q] | succ n ih => rw [sum_range_succ, ih]; simp [d]
  rw [kolmogorovSinaiEntropy_eq_dynamical_of_isGeneratingPartition hμ hgen,
    ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)]
  exact tendsto_nhds_unique (hμ.tendsto_partitionEntropy_div
      fun _ ↦ measurableSet_of_mem_indexedFinpartition hP)
    (by simpa only [div_eq_inv_mul, htel] using hd_tend.cesaro)

/-- **General Rokhlin entropy formula**: for an invariant probability measure `μ` of a measurable
map `T` with a finitely indexed one-sided generating partition `P`,
`(kolmogorovSinaiEntropy T μ).toReal = ∫ x, ∑ a, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog (hμ : MeasurePreserving T μ μ)
    (hgen : IsGeneratingPartition T μ P) :
    (MeasureTheory.kolmogorovSinaiEntropy T μ).toReal =
      ∫ x, ∑ a : ι, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ := by
  rw [kolmogorovSinaiEntropy_toReal_eq_sum_integral_negMulLog hμ hgen,
    ← integral_finsetSum Finset.univ
      (f := fun a x ↦ Real.negMulLog (branchCondProbOf T P μ a x)) fun a _ ↦
        Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
          (measurable_branchCondProbOf T P μ a)).aestronglyMeasurable 1 <|
        (branchCondProbOf_ae_le_one hμ a).mono fun x hx ↦
          Real.norm_eq_abs _ ▸ abs_negMulLog_le_one (branchCondProbOf_nonneg T P μ a x) hx]

/-- General Rokhlin entropy formula when `Dynamics.dynamicalSigmaAlgebra T P = mX`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog_of_sigma_eq
    (hμ : MeasurePreserving T μ μ) (hP : IsMeasurablePartition P)
    (hσ : dynamicalSigmaAlgebra T P = mX) :
    (MeasureTheory.kolmogorovSinaiEntropy T μ).toReal =
      ∫ x, ∑ a : ι, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ :=
  kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog hμ
    (isGeneratingPartition_of_dynamicalSigmaAlgebra_eq hP hσ)
end GeneralRokhlinFormula

/-! ### Discrete KL Divergence, $L^1$/$L^2$ Pinsker, Variational Principle, and Branch Pinsker -/

section DiscreteKLAndPinsker
/-- Single-term Kullback–Leibler summand `q * log (q / p)` with convention `0 * log (0 / p) = 0`. -/
noncomputable def klTerm (q p : ℝ) : ℝ := if q = 0 then 0 else q * Real.log (q / p)

lemma klTerm_def (q p : ℝ) : klTerm q p = if q = 0 then 0 else q * Real.log (q / p) := rfl

@[simp, grind =] lemma klTerm_zero_left (p : ℝ) : klTerm 0 p = 0 := ite_eq_left rfl

lemma klTerm_of_ne_zero {q p : ℝ} (hq : q ≠ 0) : klTerm q p = q * Real.log (q / p) :=
  ite_eq_right hq

@[simp, grind =] lemma klTerm_self (q : ℝ) : klTerm q q = 0 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [klTerm_of_ne_zero hq, div_self hq, Real.log_one, mul_zero]

private lemma klTerm_ge_and_eq_iff {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hac : p = 0 → q = 0) :
    q - p ≤ klTerm q p ∧ (klTerm q p = q - p ↔ q = p) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [klTerm_zero_left]
    exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hpp : 0 < p := lt_of_le_of_ne hp fun h ↦ hq0 (hac h.symm)
    rw [klTerm_of_ne_zero hq0, Real.log_div hqp.ne' hpp.ne']
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpp hqp)) hqp.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0, Real.log_div hpp.ne' hqp.ne'] at hlog
    refine ⟨by linarith, ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; simp⟩⟩
    have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hpp hqp)
      fun h ↦ hne ((div_eq_one_iff_eq hq0).mp h).symm) hqp
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0, Real.log_div hpp.ne' hqp.ne'] at hlt; linarith

/-- Elementary lower bound `q - p ≤ klTerm q p` under `0 ≤ q`, `0 ≤ p`, and `p = 0 → q = 0`. -/
theorem sub_le_klTerm {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hac : p = 0 → q = 0) :
    q - p ≤ klTerm q p := (klTerm_ge_and_eq_iff hq hp hac).1

/-- Equality characterization `klTerm q p = q - p ↔ q = p` for `0 ≤ q`, `0 ≤ p`, `p = 0 → q = 0`. -/
theorem klTerm_eq_sub_iff {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hac : p = 0 → q = 0) :
    klTerm q p = q - p ↔ q = p := (klTerm_ge_and_eq_iff hq hp hac).2

section FiniteVectors
variable {ι : Type*} [Fintype ι] {q p : ι → ℝ}
private lemma sum_klTerm_nonneg_and_eq_zero_iff (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a)
    (hq1 : ∑ a, q a = 1) (hp1 : ∑ a, p a = 1) (hac : ∀ a, p a = 0 → q a = 0) :
    0 ≤ ∑ a, klTerm (q a) (p a) ∧ (∑ a, klTerm (q a) (p a) = 0 ↔ ∀ a, q a = p a) := by
  have hge (a : ι) : 0 ≤ klTerm (q a) (p a) - (q a - p a) :=
    sub_nonneg.mpr (sub_le_klTerm (hq a) (hp a) (hac a))
  have hsum : ∑ a, klTerm (q a) (p a) = ∑ a, (klTerm (q a) (p a) - (q a - p a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq1, hp1, sub_self, sub_zero]
  refine ⟨hsum ▸ Finset.sum_nonneg fun a _ ↦ hge a, ?_⟩
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hge a]
  simpa [sub_eq_zero] using forall_congr' fun a ↦ klTerm_eq_sub_iff (hq a) (hp a) (hac a)

/-- Gibbs's inequality: finite discrete KL divergence is nonnegative for `q ≪ p`. -/
theorem sum_klTerm_nonneg (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) (hq1 : ∑ a, q a = 1)
    (hp1 : ∑ a, p a = 1) (hac : ∀ a, p a = 0 → q a = 0) : 0 ≤ ∑ a, klTerm (q a) (p a) :=
  (sum_klTerm_nonneg_and_eq_zero_iff hq hp hq1 hp1 hac).1

/-- Equality characterization for finite KL divergence: `∑ a, klTerm (q a) (p a) = 0 ↔ q = p`. -/
theorem sum_klTerm_eq_zero_iff (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) (hq1 : ∑ a, q a = 1)
    (hp1 : ∑ a, p a = 1) (hac : ∀ a, p a = 0 → q a = 0) :
    ∑ a, klTerm (q a) (p a) = 0 ↔ ∀ a, q a = p a :=
  (sum_klTerm_nonneg_and_eq_zero_iff hq hp hq1 hp1 hac).2

/-- **Discrete $L^1$ Pinsker inequality**: for finite probability vectors `q, p : ι → ℝ` with
`q ≪ p`, `(∑ a, |q a - p a|) ^ 2 ≤ 2 * ∑ a, klTerm (q a) (p a)`. -/
theorem sq_sum_abs_sub_le_two_mul_sum_klTerm (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a)
    (hq1 : ∑ a, q a = 1) (hp1 : ∑ a, p a = 1) (hac : ∀ a, p a = 0 → q a = 0) :
    (∑ a : ι, |q a - p a|) ^ 2 ≤ 2 * ∑ a : ι, klTerm (q a) (p a) := by
  classical
  let _ : MeasurableSpace ι := ⊤; have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let mkM (f : ι → ℝ) : Measure ι :=
    Measure.sum fun a : ι ↦ ENNReal.ofReal (f a) • Measure.dirac a
  have hsing (f : ι → ℝ) (a : ι) : mkM f {a} = ENNReal.ofReal (f a) := by
    rw [Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype,
      Finset.sum_eq_single a (fun _ _ h ↦ by simp [Measure.dirac_apply', h.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
  have hreal (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) (a : ι) : (mkM f).real {a} = f a := by
    rw [Measure.real, hsing, ENNReal.toReal_ofReal (hf a)]
  have hprob (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) :
      IsProbabilityMeasure (mkM f) :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        simp [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hf a, hf1]⟩
  have _ := hprob q hq hq1; have _ := hprob p hp hp1
  have hμ_ac : mkM q ≪ mkM p := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [hsing, hac a (by rw [← hreal p hp a, Measure.real, measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ha)) hs]; simp),
      ENNReal.ofReal_zero]
  have hkl : InformationTheory.klDiv (mkM q) (mkM p) =
      ENNReal.ofReal (∑ a : ι, klTerm (q a) (p a)) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hμ_ac Integrable.of_finite,
      integral_fintype (f := MeasureTheory.llr (mkM q) (mkM p)) (μ := mkM q) Integrable.of_finite,
      probReal_univ, probReal_univ, add_sub_cancel_right]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hreal q hq a, smul_eq_mul]
    by_cases hpa : p a = 0
    · simp [hac a hpa]
    · have hne : mkM p {a} ≠ 0 := fun h ↦ hpa (by rw [← hreal p hp a, Measure.real, h]; simp)
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton (mkM q) (mkM p) a hne
        (measure_ne_top (mkM p) _), hreal q hq a, hreal p hp a]
      by_cases hqa : q a = 0 <;> simp [hqa, klTerm_def]
  let S : Set ι := {a | p a ≤ q a}
  have hsub : (mkM q).real S - (mkM p).real S =
      ∑ a ∈ Finset.univ.filter (fun a ↦ p a ≤ q a), (q a - p a) := by
    rw [← show (Finset.univ.filter (fun a ↦ p a ≤ q a) : Set ι) = S by ext a; simp [S],
      ← sum_measureReal_singleton, ← sum_measureReal_singleton, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hreal q hq a, hreal p hp a]
  have htv : ∑ a : ι, |q a - p a| = 2 * ((mkM q).real S - (mkM p).real S) := by
    have h0 : ∑ a : ι, (q a - p a) = 0 := by rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ p a ≤ q a)] at h0 ⊢
    rw [Finset.sum_congr rfl fun _ ha ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2),
      Finset.sum_congr rfl fun _ ha ↦
        abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp ha).2)),
      Finset.sum_neg_distrib, hsub]; linarith
  have hle := (ENNReal.ofReal_le_ofReal_iff (sum_klTerm_nonneg hq hp hq1 hp1 hac)).mp <|
    hkl ▸ TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := mkM q) (ν := mkM p)
      (by trivial : MeasurableSet S)
  rw [htv]; linarith

/-- **Discrete $L^2$ Pinsker inequality**: for finite probability vectors `q, p : ι → ℝ` with
`q ≪ p`, `∑ a, (q a - p a) ^ 2 ≤ 2 * ∑ a, klTerm (q a) (p a)`. -/
theorem sum_sq_sub_le_two_mul_sum_klTerm (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a)
    (hq1 : ∑ a, q a = 1) (hp1 : ∑ a, p a = 1) (hac : ∀ a, p a = 0 → q a = 0) :
    ∑ a : ι, (q a - p a) ^ 2 ≤ 2 * ∑ a : ι, klTerm (q a) (p a) := by
  have hl2 : ∑ a : ι, (q a - p a) ^ 2 ≤ (∑ a : ι, |q a - p a|) ^ 2 := by
    calc ∑ a : ι, (q a - p a) ^ 2
        = ∑ a : ι, |q a - p a| * |q a - p a| :=
          Finset.sum_congr rfl fun a _ ↦ by rw [← sq_abs, sq]
      _ ≤ ∑ a : ι, |q a - p a| * ∑ b : ι, |q b - p b| :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun b _ ↦ abs_nonneg (q b - p b)) (Finset.mem_univ a))
            (abs_nonneg _)
      _ = (∑ a : ι, |q a - p a|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact hl2.trans (sq_sum_abs_sub_le_two_mul_sum_klTerm hq hp hq1 hp1 hac)
end FiniteVectors
end DiscreteKLAndPinsker

section BranchKLHelpers
variable {X ι : Type*} [MeasurableSpace X] {T : X → X} {P D : ι → Set X} {ψ : ι → X → X}
  {μ : Measure X} {g : X → ℝ} [IsProbabilityMeasure μ]

private lemma branchCondProbOf_ae_ac_branchWeightOf [Countable ι] (hμ : MeasurePreserving T μ μ)
    (hbr : HasMeasurableInverseBranches T P D ψ) (hg_pos : ∀ y, 0 < g y) :
    ∀ᵐ x ∂μ, ∀ a : ι, branchWeightOf D ψ g a x = 0 → branchCondProbOf T P μ a x = 0 := by
  filter_upwards [ae_all_iff.mpr fun a ↦ branchCondProbOf_ae_eq_zero_of_notMem_domain hμ hbr a]
    with x hdom a hp0
  exact hdom a fun hx ↦ (hg_pos _).ne' (by rwa [branchWeightOf_of_mem hx] at hp0)

private lemma integrable_branchKLTermOf (hμ : MeasurePreserving T μ μ)
    (hP : IsMeasurablePartition P) (hbr : HasMeasurableInverseBranches T P D ψ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ) (a : ι) :
    Integrable (fun x ↦ klTerm (branchCondProbOf T P μ a x) (branchWeightOf D ψ g a x)) μ ∧
      ∫ x, klTerm (branchCondProbOf T P μ a x) (branchWeightOf D ψ g a x) ∂μ =
        -(∫ x, Real.negMulLog (branchCondProbOf T P μ a x) ∂μ) -
        ∫ y in P a, Real.log (g y) ∂μ := by
  have hlog_inv : Measurable (fun x ↦ Real.log (g (ψ a x))) :=
    Real.measurable_log.comp (hg_meas.comp (hbr.measurable_inv a))
  have hqlog := (integrable_branchCondProbOf_mul_iff hμ a hlog_inv).mpr <|
    hlog_int.integrableOn.congr <| (ae_restrict_mem (hP.measurableSet a)).mono
      fun y hy ↦ by dsimp only; rw [hbr.left_inv a hy]
  have hneg : Integrable (fun x ↦ -Real.negMulLog (branchCondProbOf T P μ a x)) μ :=
    (Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
      (measurable_branchCondProbOf T P μ a)).aestronglyMeasurable 1 <|
      (branchCondProbOf_ae_le_one hμ a).mono fun x hx ↦
        Real.norm_eq_abs _ ▸ abs_negMulLog_le_one (branchCondProbOf_nonneg T P μ a x) hx).neg
  have hae : (fun x ↦ klTerm (branchCondProbOf T P μ a x) (branchWeightOf D ψ g a x)) =ᵐ[μ]
      fun x ↦ -Real.negMulLog (branchCondProbOf T P μ a x) -
        branchCondProbOf T P μ a x * Real.log (g (ψ a x)) := by
    filter_upwards [branchCondProbOf_ae_eq_zero_of_notMem_domain hμ hbr a] with x hdom
    by_cases hq0 : branchCondProbOf T P μ a x = 0
    · simp [hq0]
    · rw [klTerm_of_ne_zero hq0, branchWeightOf_of_mem (by_contra fun h ↦ hq0 (hdom h)),
        Real.log_div hq0 (hg_pos _).ne', Real.negMulLog]; ring
  refine ⟨(hneg.sub hqlog).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hneg hqlog, integral_neg,
    integral_branchCondProbOf_mul hμ a hlog_inv]
  congr 1; exact setIntegral_congr_fun (hP.measurableSet a) fun y hy ↦ by rw [hbr.left_inv a hy]
end BranchKLHelpers

section BranchKLAndPinsker
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
/-- Pointwise branch KL divergence `∑ a, klTerm (branchCondProbOf ...) (branchWeightOf ...)`. -/
noncomputable def branchKLDivOf (T : X → X) (P D : ι → Set X) (ψ : ι → X → X) (μ : Measure X)
    (g : X → ℝ) (x : X) : ℝ :=
  ∑ a : ι, klTerm (branchCondProbOf T P μ a x) (branchWeightOf D ψ g a x)

lemma branchKLDivOf_def (T : X → X) (P D : ι → Set X) (ψ : ι → X → X) (μ : Measure X)
    (g : X → ℝ) (x : X) : branchKLDivOf T P D ψ μ g x =
      ∑ a : ι, klTerm (branchCondProbOf T P μ a x) (branchWeightOf D ψ g a x) := rfl

/-- Measurability of `Dynamics.branchKLDivOf T P D ψ μ g`. -/
theorem measurable_branchKLDivOf {T : X → X} {P D : ι → Set X} {ψ : ι → X → X} {μ : Measure X}
    {g : X → ℝ} (hD : ∀ a, MeasurableSet (D a)) (hψ : ∀ a, Measurable (ψ a)) (hg : Measurable g) :
    Measurable (branchKLDivOf T P D ψ μ g) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_branchCondProbOf T P μ a) measurable_const)
      measurable_const ((measurable_branchCondProbOf T P μ a).mul
        (Real.measurable_log.comp ((measurable_branchCondProbOf T P μ a).div
          (measurable_branchWeightOf (hD a) (hψ a) hg))))

variable {T : X → X} {P D : ι → Set X} {ψ : ι → X → X} {μ : Measure X} {g f : X → ℝ}
  [IsProbabilityMeasure μ]
/-- Under normalized positive branch weights, `Dynamics.branchKLDivOf` is `μ`-a.e. nonnegative. -/
theorem branchKLDivOf_ae_nonneg (hμ : MeasurePreserving T μ μ) (hP : IsMeasurablePartition P)
    (hbr : HasMeasurableInverseBranches T P D ψ) (hg_pos : ∀ y, 0 < g y)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeightOf D ψ g a x = 1) :
    ∀ᵐ x ∂μ, 0 ≤ branchKLDivOf T P D ψ μ g x := by
  filter_upwards [sum_branchCondProbOf_ae_eq_one hμ hP, hsum_w,
    branchCondProbOf_ae_ac_branchWeightOf hμ hbr hg_pos] with x hq1 hp1 hac
  exact sum_klTerm_nonneg (fun a ↦ branchCondProbOf_nonneg T P μ a x)
    (fun a ↦ branchWeightOf_nonneg (fun y ↦ (hg_pos y).le) a x) hq1 hp1 hac

/-- Integrability of `Dynamics.branchKLDivOf T P D ψ μ g` when `log ∘ g` is `μ`-integrable. -/
theorem integrable_branchKLDivOf (hμ : MeasurePreserving T μ μ) (hP : IsMeasurablePartition P)
    (hbr : HasMeasurableInverseBranches T P D ψ) (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ) :
    Integrable (branchKLDivOf T P D ψ μ g) μ :=
  integrable_finsetSum Finset.univ fun a _ ↦
    (integrable_branchKLTermOf hμ hP hbr hg_meas hg_pos hlog_int a).1

/-- **Rokhlin–Ruelle KL free-energy identity**:
`(kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ = -∫ x, branchKLDivOf ... ∂μ`. -/
theorem kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral
    (hμ : MeasurePreserving T μ μ) (hgen : IsGeneratingPartition T μ P)
    (hbr : HasMeasurableInverseBranches T P D ψ) (hg_meas : Measurable g)
    (hg_pos : ∀ y, 0 < g y) (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ) :
    (MeasureTheory.kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ =
      -∫ x, branchKLDivOf T P D ψ μ g x ∂μ := by
  have hP := hgen.isMeasurablePartition; simp_rw [branchKLDivOf_def]
  rw [kolmogorovSinaiEntropy_toReal_eq_sum_integral_negMulLog hμ hgen,
    integral_finsetSum Finset.univ fun a _ ↦
      (integrable_branchKLTermOf hμ hP hbr hg_meas hg_pos hlog_int a).1,
    Finset.sum_congr rfl fun a _ ↦
      (integrable_branchKLTermOf hμ hP hbr hg_meas hg_pos hlog_int a).2,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← integral_eq_sum_atom hP hlog_int]; ring

/-- **Variational nonpositivity**: under normalized positive branch weights,
`(kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ ≤ 0`. -/
theorem kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos
    (hμ : MeasurePreserving T μ μ) (hgen : IsGeneratingPartition T μ P)
    (hbr : HasMeasurableInverseBranches T P D ψ) (hg_meas : Measurable g)
    (hg_pos : ∀ y, 0 < g y) (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeightOf D ψ g a x = 1) :
    (MeasureTheory.kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ ≤ 0 := by
  rw [kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral hμ hgen hbr hg_meas hg_pos
    hlog_int, neg_nonpos]
  exact integral_nonneg_of_ae
    (branchKLDivOf_ae_nonneg hμ hgen.isMeasurablePartition hbr hg_pos hsum_w)

/-- **Variational equality characterization**: under normalized positive branch weights,
`(kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ = 0` iff
`branchCondProbOf T P μ a =ᵐ[μ] branchWeightOf D ψ g a` for every branch `a : ι`. -/
theorem kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff
    (hμ : MeasurePreserving T μ μ) (hgen : IsGeneratingPartition T μ P)
    (hbr : HasMeasurableInverseBranches T P D ψ) (hg_meas : Measurable g)
    (hg_pos : ∀ y, 0 < g y) (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeightOf D ψ g a x = 1) :
    (MeasureTheory.kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ = 0 ↔
      ∀ a : ι, branchCondProbOf T P μ a =ᵐ[μ] branchWeightOf D ψ g a := by
  have hP := hgen.isMeasurablePartition
  rw [kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral hμ hgen hbr hg_meas hg_pos
      hlog_int,
    neg_eq_zero, integral_eq_zero_iff_of_nonneg_ae (branchKLDivOf_ae_nonneg hμ hP hbr hg_pos hsum_w)
      (integrable_branchKLDivOf hμ hP hbr hg_meas hg_pos hlog_int)]
  simp only [Filter.EventuallyEq, Pi.zero_apply]; rw [← ae_all_iff]
  have hiff : ∀ᵐ x ∂μ, branchKLDivOf T P D ψ μ g x = 0 ↔
      ∀ a : ι, branchCondProbOf T P μ a x = branchWeightOf D ψ g a x := by
    filter_upwards [sum_branchCondProbOf_ae_eq_one hμ hP, hsum_w,
      branchCondProbOf_ae_ac_branchWeightOf hμ hbr hg_pos] with x hq1 hp1 hac
    exact sum_klTerm_eq_zero_iff (fun a ↦ branchCondProbOf_nonneg T P μ a x)
      (fun a ↦ branchWeightOf_nonneg (fun y ↦ (hg_pos y).le) a x) hq1 hp1 hac
  exact ⟨fun h0 ↦ h0.and hiff |>.mono fun _ h ↦ h.2.mp h.1,
    fun heq ↦ heq.and hiff |>.mono fun _ h ↦ h.2.mpr h.1⟩

/-- **Single-step branch Pinsker inequality**: for normalized positive measurable branch weights
`g` and bounded measurable `f` with `∀ x, |f x| ≤ B` (`0 ≤ B`),
`|∫ x, f x ∂μ - ∫ x, branchTransferOpOf D ψ g f x ∂μ| ≤ B * √(2 * (-(h_μ(T) + ∫ log g dμ)))`. -/
theorem abs_integral_sub_branchTransferOpOf_le (hμ : MeasurePreserving T μ μ)
    (hgen : IsGeneratingPartition T μ P) (hbr : HasMeasurableInverseBranches T P D ψ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeightOf D ψ g a x = 1)
    (hf_meas : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hf_bdd : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ - ∫ x, branchTransferOpOf D ψ g f x ∂μ| ≤
      B * Real.sqrt (2 * (-((MeasureTheory.kolmogorovSinaiEntropy T μ).toReal +
        ∫ y, Real.log (g y) ∂μ))) := by
  have hP := hgen.isMeasurablePartition; set q := branchCondProbOf T P μ
  set p := branchWeightOf D ψ g
  have hqnn (a : ι) (x : X) : 0 ≤ q a x := branchCondProbOf_nonneg T P μ a x
  have hpnn (a : ι) (x : X) : 0 ≤ p a x := branchWeightOf_nonneg (fun y ↦ (hg_pos y).le) a x
  have hqf_int (a : ι) : Integrable (fun x ↦ q a x * f (ψ a x)) μ :=
    Integrable.of_bound ((measurable_branchCondProbOf T P μ a).mul
      (hf_meas.comp (hbr.measurable_inv a))).aestronglyMeasurable B <|
      (branchCondProbOf_ae_le_one hμ a).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqnn a x)]
        exact (mul_le_mul hx (hf_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hLf_int : Integrable (branchTransferOpOf D ψ g f) μ :=
    Integrable.of_bound (measurable_branchTransferOpOf hbr.measurableSet_domain hbr.measurable_inv
      hg_meas hf_meas).aestronglyMeasurable B <|
      hsum_w.mono fun x hx ↦ Real.norm_eq_abs _ ▸ (abs_sum_le_sum_abs _ _).trans <|
        (sum_le_sum (g := fun a ↦ p a x * B) fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg (hpnn a x)]
          exact mul_le_mul_of_nonneg_left (hf_bdd _) (hpnn a x)).trans_eq
          (by rw [← sum_mul, hx, one_mul])
  have hf_eq : ∫ x, f x ∂μ = ∫ x, (∑ a : ι, q a x * f (ψ a x)) ∂μ := by
    rw [integral_finsetSum Finset.univ fun a _ ↦ hqf_int a, integral_eq_sum_atom hP <|
      Integrable.of_bound hf_meas.aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hf_bdd x)]
    exact sum_congr rfl fun a _ ↦ by
      rw [integral_branchCondProbOf_mul hμ a (f := fun x ↦ f (ψ a x))
        (hf_meas.comp (hbr.measurable_inv a))]
      exact setIntegral_congr_fun (hP.measurableSet a) fun y hy ↦
        congrArg f (hbr.left_inv a hy).symm
  let Δ (x : X) : ℝ := ∑ a : ι, |q a x - p a x|
  have hΔ_m : Measurable Δ := measurable_sum Finset.univ fun a _ ↦
    continuous_abs.measurable.comp ((measurable_branchCondProbOf T P μ a).sub
      (measurable_branchWeightOf (hbr.measurableSet_domain a) (hbr.measurable_inv a) hg_meas))
  have hΔ_nn (x : X) : 0 ≤ Δ x := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΔ_le2 : ∀ᵐ x ∂μ, Δ x ≤ 2 := by
    filter_upwards [sum_branchCondProbOf_ae_eq_one hμ hP, hsum_w] with x hq1 hp1
    exact (sum_le_sum fun a _ ↦ (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hqnn a x), abs_of_nonneg (hpnn a x)])).trans_eq
      (by rw [sum_add_distrib, hq1, hp1]; norm_num)
  have hΔ_int : Integrable Δ μ := Integrable.of_bound hΔ_m.aestronglyMeasurable 2 <|
    hΔ_le2.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (hΔ_nn x)]
  have hΔ2_int : Integrable (fun x ↦ Δ x ^ 2) μ :=
    Integrable.of_bound (hΔ_m.pow_const 2).aestronglyMeasurable 4 <| hΔ_le2.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hΔ_nn x]
  have hstep1 : |∫ x, f x ∂μ - ∫ x, branchTransferOpOf D ψ g f x ∂μ| ≤ B * ∫ x, Δ x ∂μ := by
    rw [hf_eq, ← integral_sub (integrable_finsetSum _ fun a _ ↦ hqf_int a) hLf_int]
    exact abs_integral_le_integral_abs.trans <|
      (integral_mono ((integrable_finsetSum _ fun a _ ↦ hqf_int a).sub hLf_int).abs
        (hΔ_int.const_mul B) fun x ↦ by
          dsimp only [Pi.sub_apply]; rw [branchTransferOpOf_def, ← sum_sub_distrib, mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ by
            rw [← sub_mul, abs_mul, mul_comm B]
            exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))).trans_eq
        (integral_const_mul B Δ)
  have hvar : (∫ x, Δ x ∂μ) ^ 2 ≤ ∫ x, Δ x ^ 2 ∂μ := by
    set m := ∫ x, Δ x ∂μ
    have hnn : 0 ≤ ∫ x, (Δ x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ Δ x ^ 2 - 2 * m * Δ x) μ := hΔ2_int.sub (hΔ_int.const_mul _)
    rw [show (fun x ↦ (Δ x - m) ^ 2) = fun x ↦ (Δ x ^ 2 - 2 * m * Δ x) + m ^ 2 from
        funext fun _ ↦ by ring,
      integral_add h1 (integrable_const _), integral_sub hΔ2_int (hΔ_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    dsimp only [m] at hnn ⊢; nlinarith
  have hsq_le : (∫ x, Δ x ∂μ) ^ 2 ≤
      2 * (-((MeasureTheory.kolmogorovSinaiEntropy T μ).toReal + ∫ y, Real.log (g y) ∂μ)) := by
    rw [kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral hμ hgen hbr hg_meas hg_pos
      hlog_int, neg_neg]
    exact hvar.trans ((integral_mono_ae hΔ2_int
      ((integrable_branchKLDivOf hμ hP hbr hg_meas hg_pos hlog_int).const_mul 2) <| by
        filter_upwards [sum_branchCondProbOf_ae_eq_one hμ hP, hsum_w,
          branchCondProbOf_ae_ac_branchWeightOf hμ hbr hg_pos] with x hq1 hp1 hac
        exact sq_sum_abs_sub_le_two_mul_sum_klTerm (fun a ↦ hqnn a x) (fun a ↦ hpnn a x)
          hq1 hp1 hac).trans_eq (integral_const_mul 2 _))
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_sq (integral_nonneg hΔ_nn)).symm ▸ Real.sqrt_le_sqrt hsq_le) hB)
end BranchKLAndPinsker

/-! ### Piecewise Monotone Exact Interval-Map Instantiation on `Set.Ico (0 : ℝ) 1` -/

namespace IsPiecewiseMonotoneWith
variable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} {ν : Measure (Set.Ico (0 : ℝ) 1)}
/-- For an exact piecewise monotone map on `[0, 1)`, `indexedFinpartition (refinedAtom b)` is a
one-sided Kolmogorov–Sinai generator for every finite Borel measure `ν`. -/
theorem isOneSidedGenerator_refinedAtom_of_isTopologicallyExactOn [IsFiniteMeasure ν]
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Set.Ico 0 1)) :
    MeasureTheory.IsOneSidedGenerator (restrictIcoMap T) ν
      (indexedFinpartition (refinedAtom b) hd.isMeasurablePartition_refinedAtom) :=
  isOneSidedGenerator_indexedFinpartition_of_dynamicalSigmaAlgebra_eq
    hd.isMeasurablePartition_refinedAtom
    (hd.dynamicalSigmaAlgebra_refinedAtom_eq_of_isTopologicallyExactOn hex)

variable [IsProbabilityMeasure ν]
/-- **Rokhlin entropy formula for exact piecewise monotone interval maps** on `[0, 1)`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico 0 1)) (hν : MeasurePreserving (restrictIcoMap T) ν ν) :
    (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) ν).toReal =
      ∫ x, ∑ a : Fin N ⊕ Fin N,
        Real.negMulLog (branchCondProbOf (restrictIcoMap T) (refinedAtom b) ν a x) ∂ν :=
  Dynamics.kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog hν
    (hd.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn hex ν)

/-- **Rokhlin–Ruelle KL free-energy identity for exact piecewise monotone interval maps**. -/
theorem kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Set.Ico 0 1))
    (hν : MeasurePreserving (restrictIcoMap T) ν ν) {g : Set.Ico (0 : ℝ) 1 → ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) ν) :
    (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) ν).toReal + ∫ y, Real.log (g y) ∂ν =
      -∫ x, branchKLDivOf (restrictIcoMap T) (refinedAtom b) (refinedDomain T b)
        (refinedInv T b) ν g x ∂ν :=
  Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_neg_integral hν
    (hd.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn hex ν)
    hd.hasMeasurableInverseBranches_refinedAtom hg_meas hg_pos hlog_int

/-- **Variational nonpositivity for exact piecewise monotone interval maps**. -/
theorem kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico 0 1)) (hν : MeasurePreserving (restrictIcoMap T) ν ν)
    {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) ν)
    (hsum_w : ∀ᵐ x ∂ν,
      ∑ a : Fin N ⊕ Fin N, branchWeightOf (refinedDomain T b) (refinedInv T b) g a x = 1) :
    (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) ν).toReal +
        ∫ y, Real.log (g y) ∂ν ≤ 0 :=
  Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos hν
    (hd.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn hex ν)
    hd.hasMeasurableInverseBranches_refinedAtom hg_meas hg_pos hlog_int hsum_w

/-- **Variational equality characterization for exact piecewise monotone interval maps**. -/
theorem kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Set.Ico 0 1))
    (hν : MeasurePreserving (restrictIcoMap T) ν ν) {g : Set.Ico (0 : ℝ) 1 → ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) ν)
    (hsum_w : ∀ᵐ x ∂ν,
      ∑ a : Fin N ⊕ Fin N, branchWeightOf (refinedDomain T b) (refinedInv T b) g a x = 1) :
    (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) ν).toReal + ∫ y, Real.log (g y) ∂ν =
        0 ↔ ∀ a : Fin N ⊕ Fin N, branchCondProbOf (restrictIcoMap T) (refinedAtom b) ν a =ᵐ[ν]
          branchWeightOf (refinedDomain T b) (refinedInv T b) g a :=
  Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff hν
    (hd.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn hex ν)
    hd.hasMeasurableInverseBranches_refinedAtom hg_meas hg_pos hlog_int hsum_w

/-- **Single-step branch Pinsker inequality for exact piecewise monotone interval maps**. -/
theorem abs_integral_sub_branchTransferOpOf_le (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico 0 1)) (hν : MeasurePreserving (restrictIcoMap T) ν ν)
    {g f : Set.Ico (0 : ℝ) 1 → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) ν)
    (hsum_w : ∀ᵐ x ∂ν,
      ∑ a : Fin N ⊕ Fin N, branchWeightOf (refinedDomain T b) (refinedInv T b) g a x = 1)
    (hf_meas : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hf_bdd : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂ν - ∫ x, branchTransferOpOf (refinedDomain T b) (refinedInv T b) g f x ∂ν| ≤
      B * Real.sqrt (2 * (-((MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap T) ν).toReal +
        ∫ y, Real.log (g y) ∂ν))) :=
  Dynamics.abs_integral_sub_branchTransferOpOf_le hν
    (hd.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn hex ν)
    hd.hasMeasurableInverseBranches_refinedAtom hg_meas hg_pos hlog_int hsum_w hf_meas hB hf_bdd
end IsPiecewiseMonotoneWith

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses
/-- Positive witness on `Set.Ico (0 : ℝ) 1`: `betaMap 2` with `restrictIcoMeasure (parryMeasure 2)`
admits `indexedFinpartition (refinedAtom (betaBreakpoint 2))` as a one-sided generator with finite
Kolmogorov–Sinai entropy satisfying Rokhlin's formula. -/
theorem exists_isOneSidedGenerator_indexedFinpartition_betaMap :
    ∃ (ν : Measure (Set.Ico (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      MeasurePreserving (restrictIcoMap (betaMap 2)) ν ν ∧
      MeasureTheory.IsOneSidedGenerator (restrictIcoMap (betaMap 2)) ν
        (indexedFinpartition (refinedAtom (betaBreakpoint 2))
          (isPiecewiseMonotoneWith_betaMap zero_lt_two).isMeasurablePartition_refinedAtom) ∧
      MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap (betaMap 2)) ν < ⊤ ∧
      (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap (betaMap 2)) ν).toReal =
        ∫ x, ∑ a : Fin (Nat.ceil (2 : ℝ)) ⊕ Fin (Nat.ceil (2 : ℝ)),
          Real.negMulLog (branchCondProbOf (restrictIcoMap (betaMap 2))
            (refinedAtom (betaBreakpoint 2)) ν a x) ∂ν := by
  have hd := isPiecewiseMonotoneWith_betaMap zero_lt_two
  have hex := isTopologicallyExactOn_betaMap one_lt_two
  have _ : IsProbabilityMeasure (parryMeasure 2) := isProbabilityMeasure_parryMeasure one_lt_two
  have hmp_amb := measurePreserving_betaMap_parryMeasure one_lt_two
  have hsupp : parryMeasure 2 (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
    compl_Ico_measure_eq_zero_of_measurePreserving (measurable_betaMap 2)
      (betaMap_mem_Ico 2) hmp_amb
  let ν : Measure (Set.Ico (0 : ℝ) 1) := restrictIcoMeasure (parryMeasure 2)
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIcoMeasure hsupp
  have hmp : MeasurePreserving (restrictIcoMap (betaMap 2)) ν ν :=
    measurePreserving_restrictIcoMeasure (measurable_betaMap 2) (mapsTo_betaMap_Ico 2) hsupp hmp_amb
  exact ⟨ν, hprob, hmp, hd.isOneSidedGenerator_refinedAtom_of_isTopologicallyExactOn hex,
    kolmogorovSinaiEntropy_lt_top_of_isGeneratingPartition hmp
      (hd.isGeneratingPartition_refinedAtom_of_isTopologicallyExactOn hex ν),
    hd.kolmogorovSinaiEntropy_toReal_eq_integral_sum_negMulLog hex hmp⟩

/-- Negative witness on `Set.Ico (0 : ℝ) 1`: for `id` and restricted Lebesgue measure,
`indexedFinpartition` of `fun _ : Unit ↦ Set.univ` fails `MeasureTheory.IsOneSidedGenerator`. -/
theorem not_isOneSidedGenerator_indexedFinpartition_id_univ_Ico :
    ¬ MeasureTheory.IsOneSidedGenerator (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
      (restrictIcoMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)))
      (indexedFinpartition (fun _ : Unit ↦ (Set.univ : Set (Set.Ico (0 : ℝ) 1)))
        isMeasurablePartition_univ_Ico) := by
  intro hgen
  let ν : Measure (Set.Ico (0 : ℝ) 1) := restrictIcoMeasure (volume.restrict (Set.Ico (0 : ℝ) 1))
  let π := indexedFinpartition (fun _ : Unit ↦ (Set.univ : Set (Set.Ico (0 : ℝ) 1)))
    isMeasurablePartition_univ_Ico
  have hmeas_ico (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      ν (Subtype.val ⁻¹' Set.Ico a b) = ENNReal.ofReal (b - a) := by
    have hsub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 := Set.Ico_subset_Ico ha hb
    rw [restrictIcoMeasure_apply _ (measurableSet_Ico.preimage measurable_subtypeVal),
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub, Real.volume_Ico]
  let B : Set (Set.Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ico (0 : ℝ) (1 / 2)
  have hB : MeasurableSet B := measurableSet_Ico.preimage measurable_subtypeVal
  obtain ⟨m, _, A, hAm, hlt⟩ := hgen hB (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4))
  have hbot : MeasurableSpace.generateFrom ((π.dynamicalRefinement id m).parts :
      Set (Set (Set.Ico (0 : ℝ) 1))) = ⊥ := by
    refine le_bot_iff.mp (MeasurableSpace.generateFrom_le fun D hD ↦ ?_)
    have hD_dyn := measurableSet_dynamicalRefinement_dynamicalSigmaAlgebra
      (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) isMeasurablePartition_univ_Ico m hD
    have hdyn_bot : dynamicalSigmaAlgebra (id : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
        (fun _ : Unit ↦ Set.univ) = ⊥ := le_bot_iff.mp (MeasurableSpace.generateFrom_le fun _ h ↦ by
      rcases h with ⟨_, _, rfl⟩
      simpa only [Function.iterate_id, Set.preimage_univ] using
        (@MeasurableSet.univ (Set.Ico (0 : ℝ) 1) ⊥))
    rwa [hdyn_bot] at hD_dyn
  rw [hbot] at hAm
  rcases MeasurableSpace.measurableSet_bot_iff.mp hAm with rfl | rfl
  · rw [show symmDiff B ∅ = B from symmDiff_bot B,
      hmeas_ico 0 (1 / 2) (by norm_num) (by norm_num)] at hlt
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt) (by norm_num)
  · rw [show symmDiff B Set.univ = Bᶜ from symmDiff_top B] at hlt
    let C : Set (Set.Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ico (1 / 2 : ℝ) 1
    have hC_sub : C ⊆ Bᶜ := fun x hx hxB ↦ not_lt_of_ge hx.1 hxB.2
    have hC_lt : ν C < ENNReal.ofReal (1 / 4) := (measure_mono hC_sub).trans_lt hlt
    rw [hmeas_ico (1 / 2) 1 (by norm_num) (by norm_num)] at hC_lt
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hC_lt) (by norm_num)

/-- Positive and equality witness for `Dynamics.klTerm` and discrete $L^1$/$L^2$ Pinsker
inequalities on `Fin 2`. -/
theorem exists_klTerm_pos_and_pinsker_witness :
    (∃ q p : Fin 2 → ℝ, (∀ a, 0 ≤ q a) ∧ (∀ a, 0 ≤ p a) ∧ ∑ a, q a = 1 ∧ ∑ a, p a = 1 ∧
      0 < ∑ a, klTerm (q a) (p a) ∧ ∑ a, (q a - p a) ^ 2 ≤ (∑ a, |q a - p a|) ^ 2 ∧
      (∑ a, |q a - p a|) ^ 2 ≤ 2 * ∑ a, klTerm (q a) (p a)) ∧
    (∃ q : Fin 2 → ℝ, (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1 ∧ ∑ a, klTerm (q a) (q a) = 0) := by
  let q : Fin 2 → ℝ := ![1, 0]; let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hq : ∀ a, 0 ≤ q a := fun a ↦ by fin_cases a <;> norm_num [q]
  have hp : ∀ a, 0 ≤ p a := fun a ↦ by fin_cases a <;> norm_num [p]
  have hq1 : ∑ a, q a = 1 := by norm_num [Fin.sum_univ_two, q]
  have hp1 : ∑ a, p a = 1 := by norm_num [Fin.sum_univ_two, p]
  have hac : ∀ a, p a = 0 → q a = 0 := fun a hpa ↦ by fin_cases a <;> norm_num [p] at hpa
  have hkl_pos : 0 < ∑ a, klTerm (q a) (p a) := by
    refine lt_of_le_of_ne (sum_klTerm_nonneg hq hp hq1 hp1 hac) fun heq ↦ ?_
    have h0 := (sum_klTerm_eq_zero_iff hq hp hq1 hp1 hac).mp heq.symm 0; norm_num [q, p] at h0
  refine ⟨⟨q, p, hq, hp, hq1, hp1, hkl_pos, ?_,
      sq_sum_abs_sub_le_two_mul_sum_klTerm hq hp hq1 hp1 hac⟩,
    ⟨p, hp, hp1, by simp [klTerm_self]⟩⟩
  norm_num [Fin.sum_univ_two, q, p]
end Witnesses

end Dynamics
