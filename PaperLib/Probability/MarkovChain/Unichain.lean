module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.Kernel.ClosedClass.Invariance
public import TauCeti.Probability.MarkovChain.ClosedClass
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Occupation

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Finite Unichain Markov Chains (Kernel and Matrix Theory)

This module develops finite-state unichain Markov chain theory for both measurable Markov kernels
`ProbabilityTheory.Kernel` and finite-state stochastic matrices `Matrix`:

1. **Kernel unichains (`ProbabilityTheory.Kernel.IsUnichain`)**: a Markov kernel is unichain if it
   possesses a unique closed communicating class. On finite measurable spaces with measurable
   singletons, `tfae_isUnichain_of_finite` proves the three-way `List.TFAE` equivalence between
   unichain, existence of a globally reachable state, and uniqueness of the invariant probability
   measure `IsUnichain.stationary`. We derive almost-sure and expected Cesàro visit-frequency
   ergodic theorems (`IsUnichain.ae_tendsto_visitCount_div_markovChainLaw`,
   `IsUnichain.tendsto_integral_visitCount_div_markovChainLaw`,
   `IsUnichain.tendsto_cesaro_pow_comp_real_singleton`) and total-variation mixing when the
   restriction to the unique closed class is aperiodic
   (`IsUnichain.tendsto_tvDist_pow_comp_of_isAperiodic_subtype`).
2. **Matrix unichains (`Matrix.IsUnichain`)**: row-stochastic matrices with a unique closed
   communicating class, bridged via `IsStochasticMatrix.toRowStochastic` to `Kernel.IsUnichain`.
   We establish the three-way `List.TFAE` characterization `Matrix.tfae_isUnichain`, entrywise and
   vector Cesàro convergence (`Matrix.IsUnichain.tendsto_cesaro_pow`,
   `Matrix.IsUnichain.tendsto_cesaro_vecMul_pow`), and ordinary/TV convergence under closed-class or
   global aperiodicity (`Matrix.IsUnichain.tendsto_pow_of_isAperiodic`).
3. **Sharpness and separation witnesses**: `[Nontrivial]` positive and negative witnesses on `Fin 2`
   for `Kernel.IsUnichain` and `Matrix.IsUnichain`, a non-irreducible absorbing unichain separating
   unichains from irreducible chains, and the periodic `swapMatrixFinTwo` witness separating
   Cesàro unichain theory from aperiodicity.

## Main declarations

* `ProbabilityTheory.Kernel.IsUnichain`, `ProbabilityTheory.Kernel.IsUnichain.uniqueClosedClass`,
  `ProbabilityTheory.Kernel.tfae_isUnichain_of_finite`,
  `ProbabilityTheory.Kernel.isUnichain_of_isIrreducible`,
  `ProbabilityTheory.Kernel.IsUnichain.stationary`,
  `ProbabilityTheory.Kernel.IsUnichain.ae_tendsto_visitCount_div_markovChainLaw`,
  `ProbabilityTheory.Kernel.IsUnichain.tendsto_cesaro_pow_comp_real_singleton`,
  `ProbabilityTheory.Kernel.IsUnichain.tendsto_tvDist_pow_comp_of_isAperiodic_subtype`.
* `ProbabilityTheory.IsStochasticMatrix.toRowStochastic`, `Matrix.IsUnichain`,
  `Matrix.isUnichain_iff_isUnichain_toKernel`, `Matrix.tfae_isUnichain`,
  `Matrix.IsIrreducible.isUnichain`, `Matrix.IsUnichain.stationary`,
  `Matrix.IsUnichain.stationaryMatrix`, `Matrix.IsUnichain.tendsto_cesaro_pow`,
  `Matrix.IsUnichain.tendsto_cesaro_vecMul_pow`,
  `Matrix.IsUnichain.tendsto_pow_of_isAperiodic`.
* `ProbabilityTheory.Kernel.not_isUnichain_id_fin_two`, `Matrix.not_isUnichain_one_fin_two`,
  `Matrix.absorbentUnichainFinTwo`, `Matrix.isUnichain_absorbentUnichainFinTwo`,
  `Matrix.not_isIrreducible_absorbentUnichainFinTwo`, `Matrix.isUnichain_swapMatrixFinTwo`.

## References

* Li Xia, Shuai Ma, *Global Algorithms for Mean-Variance Optimization in Markov Decision
  Processes*, arXiv:2302.13710 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Part 1: Kernel Unichain Theory -/

namespace ProbabilityTheory.Kernel

section KernelDef

variable {S : Type*} [MeasurableSpace S]

/-- A transition kernel `κ : Kernel S S` is **unichain** if it possesses a unique closed
communicating class. -/
def IsUnichain (κ : Kernel S S) : Prop :=
  ∃! C : Set S, (∃ y : S, C = κ.communicatingClass y) ∧ κ.IsClosedSet C

/-- Definitional equality for `ProbabilityTheory.Kernel.IsUnichain`. -/
theorem isUnichain_def (κ : Kernel S S) :
    κ.IsUnichain =
      ∃! C : Set S, (∃ y : S, C = κ.communicatingClass y) ∧ κ.IsClosedSet C :=
  rfl

/-- Unfolding equivalence for `ProbabilityTheory.Kernel.IsUnichain`. -/
@[simp, grind =]
theorem isUnichain_iff (κ : Kernel S S) :
    κ.IsUnichain ↔
      ∃! C : Set S, (∃ y : S, C = κ.communicatingClass y) ∧ κ.IsClosedSet C :=
  Iff.rfl

/-- A unichain kernel lives on a nonempty state space. -/
theorem IsUnichain.nonempty {κ : Kernel S S} (hκ : κ.IsUnichain) : Nonempty S := by
  obtain ⟨_, ⟨⟨y, _⟩, _⟩, _⟩ := hκ
  exact ⟨y⟩

/-- The unique closed communicating class of a unichain kernel. -/
noncomputable def IsUnichain.uniqueClosedClass {κ : Kernel S S} (hκ : κ.IsUnichain) : Set S :=
  hκ.choose

/-- Definitional equality for `IsUnichain.uniqueClosedClass`. -/
theorem IsUnichain.uniqueClosedClass_def {κ : Kernel S S} (hκ : κ.IsUnichain) :
    hκ.uniqueClosedClass = hκ.choose :=
  rfl

/-- Specification of `IsUnichain.uniqueClosedClass`. -/
theorem IsUnichain.uniqueClosedClass_spec {κ : Kernel S S} (hκ : κ.IsUnichain) :
    (∃ y : S, hκ.uniqueClosedClass = κ.communicatingClass y) ∧
      κ.IsClosedSet hκ.uniqueClosedClass :=
  hκ.choose_spec.1

/-- `IsUnichain.uniqueClosedClass` is closed under `κ`. -/
theorem IsUnichain.uniqueClosedClass_isClosedSet {κ : Kernel S S} (hκ : κ.IsUnichain) :
    κ.IsClosedSet hκ.uniqueClosedClass :=
  hκ.uniqueClosedClass_spec.2

/-- `IsUnichain.uniqueClosedClass` equals `κ.communicatingClass y` for some `y : S`. -/
theorem IsUnichain.exists_uniqueClosedClass_eq_communicatingClass {κ : Kernel S S}
    (hκ : κ.IsUnichain) : ∃ y : S, hκ.uniqueClosedClass = κ.communicatingClass y :=
  hκ.uniqueClosedClass_spec.1

/-- Uniqueness of the closed communicating class of a unichain kernel. -/
theorem IsUnichain.uniqueClosedClass_eq {κ : Kernel S S} (hκ : κ.IsUnichain) {C : Set S}
    (hC : (∃ y : S, C = κ.communicatingClass y) ∧ κ.IsClosedSet C) :
    C = hκ.uniqueClosedClass :=
  hκ.choose_spec.2 C hC

/-- Every closed communicating class of a unichain kernel equals `hκ.uniqueClosedClass`. -/
theorem IsUnichain.communicatingClass_eq_uniqueClosedClass {κ : Kernel S S} (hκ : κ.IsUnichain)
    {y : S} (hy : κ.IsClosedSet (κ.communicatingClass y)) :
    κ.communicatingClass y = hκ.uniqueClosedClass :=
  hκ.uniqueClosedClass_eq ⟨⟨y, rfl⟩, hy⟩

/-- Every element of `hκ.uniqueClosedClass` has `κ.communicatingClass y = hκ.uniqueClosedClass`. -/
theorem IsUnichain.communicatingClass_eq_of_mem {κ : Kernel S S} (hκ : κ.IsUnichain) {y : S}
    (hy : y ∈ hκ.uniqueClosedClass) : κ.communicatingClass y = hκ.uniqueClosedClass := by
  obtain ⟨z, hz⟩ := hκ.exists_uniqueClosedClass_eq_communicatingClass
  rw [hz] at hy ⊢
  ext w
  simp only [mem_communicatingClass_iff] at hy ⊢
  exact ⟨fun h ↦ hy.trans h, fun h ↦ hy.symm.trans h⟩

/-- On a countable measurable space with measurable singletons, `hκ.uniqueClosedClass` is
measurable. -/
theorem IsUnichain.measurableSet_uniqueClosedClass [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} (hκ : κ.IsUnichain) : MeasurableSet hκ.uniqueClosedClass := by
  obtain ⟨y, hy⟩ := hκ.exists_uniqueClosedClass_eq_communicatingClass
  rw [hy]
  exact κ.measurableSet_communicatingClass y

/-- `hκ.uniqueClosedClass` is nonempty. -/
theorem IsUnichain.nonempty_uniqueClosedClass {κ : Kernel S S} (hκ : κ.IsUnichain) :
    Nonempty hκ.uniqueClosedClass := by
  obtain ⟨y, hy⟩ := hκ.exists_uniqueClosedClass_eq_communicatingClass
  exact ⟨⟨y, by rw [hy, mem_communicatingClass_iff]; exact Communicates.refl y⟩⟩

/-- Restriction of a unichain Markov kernel to its unique closed communicating class is Markov. -/
theorem IsUnichain.isMarkovKernel_subtype_uniqueClosedClass [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] (hκ : κ.IsUnichain) :
    IsMarkovKernel (κ.subtype hκ.measurableSet_uniqueClosedClass) :=
  (isMarkovKernel_subtype_iff_isClosedSet hκ.measurableSet_uniqueClosedClass).mpr
    hκ.uniqueClosedClass_isClosedSet

/-- Restriction of a unichain kernel to its unique closed communicating class is irreducible. -/
theorem IsUnichain.isIrreducible_subtype_uniqueClosedClass [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} (hκ : κ.IsUnichain) :
    IsIrreducible Measure.count (κ.subtype hκ.measurableSet_uniqueClosedClass) := by
  rw [isIrreducible_subtype_iff hκ.measurableSet_uniqueClosedClass
    hκ.uniqueClosedClass_isClosedSet]
  obtain ⟨z, hz⟩ := hκ.exists_uniqueClosedClass_eq_communicatingClass
  intro a ha b hb
  rw [hz, mem_communicatingClass_iff] at ha hb
  exact ha.symm.trans hb

/-- Any irreducible kernel on a nonempty state space is unichain, with unique closed communicating
class `Set.univ`. -/
theorem isUnichain_of_isIrreducible [Nonempty S] (κ : Kernel S S) [IsIrreducible Measure.count κ] :
    κ.IsUnichain := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  have hall : ∀ y : S, κ.communicatingClass y = Set.univ := fun y ↦ by
    ext z
    simpa [mem_communicatingClass_iff] using
      isIrreducible_count_iff_forall_communicates.mp ‹_› y z
  have huniv : κ.IsClosedSet Set.univ := by rw [isClosedSet_def]; intro x _; simp
  refine ⟨Set.univ, ⟨⟨y₀, (hall y₀).symm⟩, huniv⟩, fun C ⟨⟨y, hy⟩, _⟩ ↦ ?_⟩
  rw [hy, hall y]

end KernelDef

section KernelTFAE

variable {S : Type*} [MeasurableSpace S]

private lemma communicatingClass_eq_or_disjoint (κ : Kernel S S) (z₁ z₂ : S) :
    κ.communicatingClass z₁ = κ.communicatingClass z₂ ∨
      Disjoint (κ.communicatingClass z₁) (κ.communicatingClass z₂) := by
  by_cases h : (κ.communicatingClass z₁ ∩ κ.communicatingClass z₂).Nonempty
  · left; obtain ⟨w, hw1, hw2⟩ := h
    simp only [mem_communicatingClass_iff] at hw1 hw2
    ext u; simp only [mem_communicatingClass_iff]
    exact ⟨fun h1 ↦ hw2.trans (hw1.symm.trans h1), fun h2 ↦ hw1.trans (hw2.symm.trans h2)⟩
  · right; rw [Set.disjoint_iff_inter_eq_empty, Set.not_nonempty_iff_eq_empty] at *; exact h

private lemma exists_unique_invariant_on_closedClass [Finite S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {w : S}
    (hw_closed : κ.IsClosedSet (κ.communicatingClass w)) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧ π (κ.communicatingClass w)ᶜ = 0 := by
  have hw_meas := κ.measurableSet_communicatingClass w
  have : Nonempty (κ.communicatingClass w) :=
    ⟨⟨w, (mem_communicatingClass_iff w w).mpr (Communicates.refl w)⟩⟩
  have : IsMarkovKernel (κ.subtype hw_meas) :=
    (isMarkovKernel_subtype_iff_isClosedSet hw_meas).mpr hw_closed
  have : IsIrreducible Measure.count (κ.subtype hw_meas) :=
    κ.isIrreducible_subtype_communicatingClass w
  obtain ⟨πw, ⟨hπw_prob, hπw_inv⟩, _⟩ :=
    (κ.subtype hw_meas).existsUnique_invariant_probability
  exact (exists_invariant_probability_subtype_iff κ hw_meas hw_closed).mp ⟨πw, hπw_prob, hπw_inv⟩

/-- **Three-way characterization of finite unichains.** On a finite measurable space with
measurable singletons, a Markov kernel is unichain if and only if there exists a state reachable
from every state, if and only if there exists a unique invariant probability measure. -/
theorem tfae_isUnichain_of_finite [Finite S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] :
    List.TFAE [
      κ.IsUnichain,
      ∃ y : S, ∀ x : S, κ.Reaches x y,
      ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π
    ] := by
  tfae_have 1 → 2 := by
    intro hκ
    obtain ⟨y, hy⟩ := hκ.exists_uniqueClosedClass_eq_communicatingClass
    refine ⟨y, fun x ↦ ?_⟩
    obtain ⟨z, hxz, hz_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
    have hzy : κ.communicatingClass z = κ.communicatingClass y := by
      rw [← hy]; exact hκ.communicatingClass_eq_uniqueClosedClass hz_closed
    have hyz : y ∈ κ.communicatingClass z := by
      rw [hzy, mem_communicatingClass_iff]; exact Communicates.refl y
    exact hxz.trans ((communicates_def z y).mp ((mem_communicatingClass_iff z y).mp hyz)).1
  tfae_have 2 → 3 := by
    rintro ⟨y₀, hy₀⟩
    obtain ⟨z, hyz, hz_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass y₀
    have hreach_z : ∀ x : S, κ.Reaches x z := fun x ↦ (hy₀ x).trans hyz
    let C : Set S := κ.communicatingClass z
    have hC_meas : MeasurableSet C := κ.measurableSet_communicatingClass z
    have : Nonempty C := ⟨⟨z, (mem_communicatingClass_iff z z).mpr (Communicates.refl z)⟩⟩
    have : IsMarkovKernel (κ.subtype hC_meas) :=
      (isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hz_closed
    have : IsIrreducible Measure.count (κ.subtype hC_meas) :=
      κ.isIrreducible_subtype_communicatingClass z
    obtain ⟨_, ⟨_, _⟩, hπC_uniq⟩ := (κ.subtype hC_meas).existsUnique_invariant_probability
    obtain ⟨π, hπ_prob, hπ_inv, hπ_compl⟩ := exists_unique_invariant_on_closedClass κ hz_closed
    refine ⟨π, ⟨hπ_prob, hπ_inv⟩, fun π' ⟨hπ'_prob, hπ'_inv⟩ ↦ ?_⟩
    have hπ'_compl : π' Cᶜ = 0 := by
      rw [measure_null_iff_singleton (Set.to_countable Cᶜ)]
      intro x hx
      by_contra hx0
      have hrec : κ.IsRecurrent x := hπ'_inv.isRecurrent_of_apply_singleton_ne_zero hx0
      have hx_closed : κ.IsClosedSet (κ.communicatingClass x) :=
        hrec.isClosedSet_communicatingClass
      have hz_mem : z ∈ κ.communicatingClass x :=
        hx_closed.mem_of_reaches (κ.measurableSet_communicatingClass x) (by simp) (hreach_z x)
      exact hx ((mem_communicatingClass_iff z x).mpr
        ((mem_communicatingClass_iff x z).mp hz_mem).symm)
    have h_emb := MeasurableEmbedding.subtypeVal hC_meas
    have hae : ∀ᵐ x ∂π, x ∈ Set.range (Subtype.val : C → S) := by
      simpa only [Subtype.range_coe] using (ae_iff.mpr hπ_compl : ∀ᵐ x ∂π, x ∈ C)
    have hae' : ∀ᵐ x ∂π', x ∈ Set.range (Subtype.val : C → S) := by
      simpa only [Subtype.range_coe] using (ae_iff.mpr hπ'_compl : ∀ᵐ x ∂π', x ∈ C)
    have : IsProbabilityMeasure (π.comap (Subtype.val : C → S)) :=
      h_emb.isProbabilityMeasure_comap hae
    have : IsProbabilityMeasure (π'.comap (Subtype.val : C → S)) :=
      h_emb.isProbabilityMeasure_comap hae'
    have hcomap_inv : (κ.subtype hC_meas).Invariant (π.comap (Subtype.val : C → S)) :=
      (invariant_comap_subtype_iff κ hC_meas hz_closed π hπ_compl).2 hπ_inv
    have hcomap'_inv : (κ.subtype hC_meas).Invariant (π'.comap (Subtype.val : C → S)) :=
      (invariant_comap_subtype_iff κ hC_meas hz_closed π' hπ'_compl).2 hπ'_inv
    have heq_comap : π'.comap (Subtype.val : C → S) = π.comap (Subtype.val : C → S) :=
      (hπC_uniq _ ⟨‹_›, hcomap'_inv⟩).trans (hπC_uniq _ ⟨‹_›, hcomap_inv⟩).symm
    have hmap := congrArg (Measure.map (Subtype.val : C → S)) heq_comap
    rw [h_emb.map_comap, h_emb.map_comap,
      Measure.restrict_eq_self_of_ae_mem hae', Measure.restrict_eq_self_of_ae_mem hae] at hmap
    exact hmap
  tfae_have 3 → 1 := by
    rintro ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩
    have : Nonempty S := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h1 : π Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set S), measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨y₀, hy₀_closed⟩ := κ.exists_isClosedSet_communicatingClass
    refine ⟨κ.communicatingClass y₀, ⟨⟨y₀, rfl⟩, hy₀_closed⟩, fun C ⟨⟨z, hz⟩, hC_closed⟩ ↦ ?_⟩
    subst hz
    have h_compl_zero (w : S) (hw_closed : κ.IsClosedSet (κ.communicatingClass w)) :
        π (κ.communicatingClass w)ᶜ = 0 := by
      obtain ⟨π', hπ'_prob, hπ'_inv, hπ'_compl⟩ :=
        exists_unique_invariant_on_closedClass κ hw_closed
      rwa [← hπ_uniq π' ⟨hπ'_prob, hπ'_inv⟩]
    rcases communicatingClass_eq_or_disjoint κ z y₀ with heq | hdisj
    · exact heq
    · have huniv : (κ.communicatingClass z)ᶜ ∪ (κ.communicatingClass y₀)ᶜ = Set.univ := by
        rw [← Set.compl_inter, hdisj.inter_eq, Set.compl_empty]
      have hle : π Set.univ ≤ π (κ.communicatingClass z)ᶜ + π (κ.communicatingClass y₀)ᶜ :=
        huniv ▸ measure_union_le _ _
      rw [measure_univ, h_compl_zero z hC_closed, h_compl_zero y₀ hy₀_closed, add_zero] at hle
      exact absurd (le_antisymm hle zero_le) one_ne_zero
  tfae_finish

/-- A finite Markov kernel is unichain if and only if some state is reachable from every state. -/
theorem isUnichain_iff_exists_forall_reaches [Finite S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] :
    κ.IsUnichain ↔ ∃ y : S, ∀ x : S, κ.Reaches x y :=
  (tfae_isUnichain_of_finite κ).out 1 2

/-- A finite Markov kernel is unichain if and only if it admits a unique invariant probability
measure. -/
theorem isUnichain_iff_existsUnique_invariant_probabilityMeasure [Finite S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    κ.IsUnichain ↔ ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π :=
  (tfae_isUnichain_of_finite κ).out 1 3

end KernelTFAE

section KernelStationaryAndLimits

variable {S : Type*} [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

/-- The unique invariant probability measure of a finite unichain Markov kernel. -/
noncomputable def IsUnichain.stationary (hκ : κ.IsUnichain) : Measure S :=
  ((isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ).choose

/-- Definitional equality for `IsUnichain.stationary`. -/
theorem IsUnichain.stationary_def (hκ : κ.IsUnichain) :
    hκ.stationary =
      ((isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ).choose :=
  rfl

/-- `IsUnichain.stationary` is a probability measure. -/
theorem IsUnichain.isProbabilityMeasure_stationary (hκ : κ.IsUnichain) :
    IsProbabilityMeasure hκ.stationary :=
  ((isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ).choose_spec.1.1

/-- `IsUnichain.stationary` is invariant for `κ`. -/
theorem IsUnichain.invariant_stationary (hκ : κ.IsUnichain) : κ.Invariant hκ.stationary :=
  ((isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ).choose_spec.1.2

/-- Every `κ`-invariant probability measure on a finite unichain equals `hκ.stationary`. -/
theorem IsUnichain.eq_stationary (hκ : κ.IsUnichain) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) : π = hκ.stationary :=
  ((isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ).choose_spec.2 π ⟨‹_›, hπ⟩

/-- Every state reaches every state in `hκ.uniqueClosedClass`. -/
theorem IsUnichain.forall_reaches_of_mem_uniqueClosedClass (hκ : κ.IsUnichain) (x : S) {y : S}
    (hy : y ∈ hκ.uniqueClosedClass) : κ.Reaches x y := by
  obtain ⟨z, hz_reach⟩ := (isUnichain_iff_exists_forall_reaches κ).mp hκ
  obtain ⟨w, hzw, hw_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass z
  have hCw : κ.communicatingClass w = hκ.uniqueClosedClass :=
    hκ.communicatingClass_eq_uniqueClosedClass hw_closed
  rw [← hCw, mem_communicatingClass_iff] at hy
  exact ((hz_reach x).trans hzw).trans ((communicates_def w y).mp hy).1

/-- `hκ.stationary` assigns zero mass to the complement of `hκ.uniqueClosedClass`. -/
theorem IsUnichain.stationary_apply_compl_uniqueClosedClass (hκ : κ.IsUnichain) :
    hκ.stationary hκ.uniqueClosedClassᶜ = 0 := by
  have hC_meas := hκ.measurableSet_uniqueClosedClass
  have hC_closed := hκ.uniqueClosedClass_isClosedSet
  have : Nonempty hκ.uniqueClosedClass := hκ.nonempty_uniqueClosedClass
  have : IsMarkovKernel (κ.subtype hC_meas) := hκ.isMarkovKernel_subtype_uniqueClosedClass
  have : IsIrreducible Measure.count (κ.subtype hC_meas) :=
    hκ.isIrreducible_subtype_uniqueClosedClass
  obtain ⟨πC, ⟨hπC_prob, hπC_inv⟩, _⟩ :=
    (κ.subtype hC_meas).existsUnique_invariant_probability
  obtain ⟨π, hπ_prob, hπ_inv, hπ_compl⟩ :=
    (exists_invariant_probability_subtype_iff κ hC_meas hC_closed).mp ⟨πC, hπC_prob, hπC_inv⟩
  rwa [← hκ.eq_stationary hπ_inv]

private lemma comap_stationary_props (hκ : κ.IsUnichain) :
    IsProbabilityMeasure (hκ.stationary.comap (Subtype.val : hκ.uniqueClosedClass → S)) ∧
      (κ.subtype hκ.measurableSet_uniqueClosedClass).Invariant
        (hκ.stationary.comap (Subtype.val : hκ.uniqueClosedClass → S)) := by
  have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  have hC_meas := hκ.measurableSet_uniqueClosedClass
  have hC_closed := hκ.uniqueClosedClass_isClosedSet
  have h_emb := MeasurableEmbedding.subtypeVal hC_meas
  have hae : ∀ᵐ x ∂hκ.stationary, x ∈ Set.range (Subtype.val : hκ.uniqueClosedClass → S) := by
    simpa only [Subtype.range_coe] using ae_iff.mpr hκ.stationary_apply_compl_uniqueClosedClass
  exact ⟨h_emb.isProbabilityMeasure_comap hae,
    (invariant_comap_subtype_iff κ hC_meas hC_closed hκ.stationary
      hκ.stationary_apply_compl_uniqueClosedClass).2 hκ.invariant_stationary⟩

/-- A state has positive `hκ.stationary`-mass if and only if it belongs to
`hκ.uniqueClosedClass`. -/
theorem IsUnichain.stationary_apply_singleton_pos_iff (hκ : κ.IsUnichain) (y : S) :
    0 < hκ.stationary {y} ↔ y ∈ hκ.uniqueClosedClass := by
  have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  refine ⟨fun hpos ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hnot
    have h0 : hκ.stationary {y} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hnot)).trans_eq
        hκ.stationary_apply_compl_uniqueClosedClass) bot_le
    exact hpos.ne' h0
  · have hC_meas := hκ.measurableSet_uniqueClosedClass
    have : IsMarkovKernel (κ.subtype hC_meas) := hκ.isMarkovKernel_subtype_uniqueClosedClass
    have : IsIrreducible Measure.count (κ.subtype hC_meas) :=
      hκ.isIrreducible_subtype_uniqueClosedClass
    obtain ⟨hπC_prob, hπC_inv⟩ := comap_stationary_props hκ
    have hpos_C := hπC_inv.apply_singleton_pos ⟨y, hy⟩
    rwa [(MeasurableEmbedding.subtypeVal hC_meas).comap_apply, Set.image_singleton] at hpos_C

/-- Every state outside `hκ.uniqueClosedClass` is transient. -/
theorem IsUnichain.isTransient_of_notMem_uniqueClosedClass (hκ : κ.IsUnichain) {y : S}
    (hy : y ∉ hκ.uniqueClosedClass) : κ.IsTransient y := by
  rw [isTransient_iff]
  intro hrec
  obtain ⟨⟨z, hz⟩⟩ := hκ.nonempty_uniqueClosedClass
  have hyz : κ.Reaches y z := hκ.forall_reaches_of_mem_uniqueClosedClass y hz
  exact hy (hκ.uniqueClosedClass_isClosedSet.mem_of_reaches hκ.measurableSet_uniqueClosedClass hz
    (hrec.reaches_of_reaches hyz))

/-- Every state in `hκ.uniqueClosedClass` is recurrent. -/
theorem IsUnichain.isRecurrent_of_mem_uniqueClosedClass (hκ : κ.IsUnichain) {y : S}
    (hy : y ∈ hκ.uniqueClosedClass) : κ.IsRecurrent y := by
  have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  exact hκ.invariant_stationary.isRecurrent_of_apply_singleton_ne_zero
    ((hκ.stationary_apply_singleton_pos_iff y).mpr hy).ne'

/-- **Kac's identity for finite unichains:** for every `y ∈ hκ.uniqueClosedClass`,
`κ.meanReturnTime y = (hκ.stationary {y})⁻¹`. -/
theorem IsUnichain.meanReturnTime_eq_inv_stationary (hκ : κ.IsUnichain) {y : S}
    (hy : y ∈ hκ.uniqueClosedClass) : κ.meanReturnTime y = (hκ.stationary {y})⁻¹ := by
  have hC_meas := hκ.measurableSet_uniqueClosedClass
  have hC_closed := hκ.uniqueClosedClass_isClosedSet
  have : IsMarkovKernel (κ.subtype hC_meas) := hκ.isMarkovKernel_subtype_uniqueClosedClass
  have : IsIrreducible Measure.count (κ.subtype hC_meas) :=
    hκ.isIrreducible_subtype_uniqueClosedClass
  obtain ⟨hπC_prob, hπC_inv⟩ := comap_stationary_props hκ
  have hkac := hπC_inv.meanReturnTime_eq_inv_apply_singleton ⟨y, hy⟩
  have hπC_y : hκ.stationary.comap (Subtype.val : hκ.uniqueClosedClass → S) {⟨y, hy⟩} =
      hκ.stationary {y} := by
    rw [(MeasurableEmbedding.subtypeVal hC_meas).comap_apply, Set.image_singleton]
  have hmean_eq : (κ.subtype hC_meas).meanReturnTime ⟨y, hy⟩ = κ.meanReturnTime y :=
    meanReturnTime_subtype κ hC_meas ⟨y, hy⟩
  rw [← hmean_eq, hkac, hπC_y]

/-- For every state `y : S` of a finite unichain, `(κ.meanReturnTime y)⁻¹.toReal` equals
`hκ.stationary.real {y}`. -/
theorem IsUnichain.inv_meanReturnTime_toReal_eq_stationary (hκ : κ.IsUnichain) (y : S) :
    (κ.meanReturnTime y)⁻¹.toReal = hκ.stationary.real {y} := by
  by_cases hy : y ∈ hκ.uniqueClosedClass
  · rw [hκ.meanReturnTime_eq_inv_stationary hy, inv_inv, Measure.real_def]
  · have h0 : hκ.stationary {y} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq
        hκ.stationary_apply_compl_uniqueClosedClass) bot_le
    rw [(hκ.isTransient_of_notMem_uniqueClosedClass hy).meanReturnTime_eq_top, ENNReal.inv_top,
      ENNReal.toReal_zero, Measure.real_def, h0, ENNReal.toReal_zero]

private lemma stationary_real_zero_of_notMem (hκ : κ.IsUnichain) {y : S}
    (hy : y ∉ hκ.uniqueClosedClass) :
    (κ.meanReturnTime y)⁻¹.toReal = 0 ∧ hκ.stationary.real {y} = 0 := by
  have hs0 : hκ.stationary {y} = 0 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq
      hκ.stationary_apply_compl_uniqueClosedClass) bot_le
  have hs_real : hκ.stationary.real {y} = 0 := by simp [Measure.real_def, hs0]
  exact ⟨by rw [hκ.inv_meanReturnTime_toReal_eq_stationary y, hs_real], hs_real⟩

/-- **Almost-sure visit frequency convergence for finite unichains.** -/
theorem IsUnichain.ae_tendsto_visitCount_div_markovChainLaw (hκ : κ.IsUnichain) (ν : Measure S)
    (y : S) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / n)
        atTop (𝓝 (hκ.stationary.real {y})) := by
  have hae := Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y
  by_cases hy : y ∈ hκ.uniqueClosedClass
  · have hhit : ∀ᵐ ω ∂markovChainLaw ν κ, Function.hittingAfter ω {y} 0 ≠ ⊤ :=
      κ.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton y)
        (fun x ↦ (reaches_def x y).mp (hκ.forall_reaches_of_mem_uniqueClosedClass x hy)) ν
    filter_upwards [hae, hhit] with ω hω hne
    simpa [hne, hκ.inv_meanReturnTime_toReal_eq_stationary y] using hω
  · obtain ⟨h0, hs_real⟩ := stationary_real_zero_of_notMem hκ hy
    filter_upwards [hae] with ω hω
    simpa [h0, hs_real] using hω

/-- **Expected visit frequency convergence for finite unichains.** -/
theorem IsUnichain.tendsto_integral_visitCount_div_markovChainLaw (hκ : κ.IsUnichain)
    (ν : Measure S) [IsProbabilityMeasure ν] (y : S) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / n ∂markovChainLaw ν κ)
      atTop (𝓝 (hκ.stationary.real {y})) := by
  have hlim := Measure.tendsto_integral_visitCount_div_markovChainLaw ν κ y
  by_cases hy : y ∈ hκ.uniqueClosedClass
  · have hhit : ∀ᵐ ω ∂markovChainLaw ν κ, Function.hittingAfter ω {y} 0 ≠ ⊤ :=
      κ.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton y)
        (fun x ↦ (reaches_def x y).mp (hκ.forall_reaches_of_mem_uniqueClosedClass x hy)) ν
    have hE : MeasurableSet {ω : ℕ → S | Function.hittingAfter ω {y} 0 ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton y) 0
    have hfull : (markovChainLaw ν κ).real {ω | Function.hittingAfter ω {y} 0 ≠ ⊤} = 1 := by
      rw [Measure.real_def, (prob_compl_eq_zero_iff hE).mp (ae_iff.mp hhit), ENNReal.toReal_one]
    simpa [hfull, hκ.inv_meanReturnTime_toReal_eq_stationary y] using hlim
  · obtain ⟨h0, hs_real⟩ := stationary_real_zero_of_notMem hκ hy
    simpa [h0, hs_real] using hlim

/-- **Cesàro convergence of singleton probabilities for finite unichains.** -/
theorem IsUnichain.tendsto_cesaro_pow_comp_real_singleton (hκ : κ.IsUnichain)
    (ν : Measure S) [IsProbabilityMeasure ν] (y : S) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ((κ ^ t) ∘ₘ ν).real {y})
      atTop (𝓝 (hκ.stationary.real {y})) := by
  have hint := hκ.tendsto_integral_visitCount_div_markovChainLaw ν y
  have hid (n : ℕ) :
      ∫ ω, (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / n ∂markovChainLaw ν κ =
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ((κ ^ (t + 1)) ∘ₘ ν).real {y} := by
    rw [integral_div,
      TauCeti.Probability.integral_visitCount (fun i (ω : ℕ → S) ↦ ω (i + 1))
        (fun i ↦ measurable_pi_apply (i + 1)) y n,
      div_eq_inv_mul, one_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Measure.real_def, Measure.markovChainLaw_setOf_apply_eq_comp]; rfl
  simp_rw [hid] at hint
  have hdiff : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ((κ ^ t) ∘ₘ ν).real {y} -
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ((κ ^ (t + 1)) ∘ₘ ν).real {y})
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    by_cases hn : n = 0
    · simp [hn]
    · have hsum : ∑ t ∈ Finset.range n, ((κ ^ t) ∘ₘ ν).real {y} -
          ∑ t ∈ Finset.range n, ((κ ^ (t + 1)) ∘ₘ ν).real {y} =
          ν.real {y} - ((κ ^ n) ∘ₘ ν).real {y} := by
        have h1 := Finset.sum_range_succ (fun t ↦ ((κ ^ t) ∘ₘ ν).real {y}) n
        have h2 := Finset.sum_range_succ' (fun t ↦ ((κ ^ t) ∘ₘ ν).real {y}) n
        simp only [pow_zero, one_def, Measure.id_comp] at h2
        linarith
      rw [← mul_sub, hsum, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), one_div,
        ← div_eq_inv_mul, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have hν_le : ν.real {y} ≤ 1 := by
        simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν))
      have hκ_le : ((κ ^ n) ∘ₘ ν).real {y} ≤ 1 := by
        simpa [Measure.real_def] using
          ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (κ ^ n) ∘ₘ ν))
      rw [abs_sub_le_iff]
      constructor <;> linarith [measureReal_nonneg (μ := ν) (s := {y}),
        measureReal_nonneg (μ := (κ ^ n) ∘ₘ ν) (s := {y})]
  simpa using hdiff.add hint

private lemma tendsto_pow_comp_compl_uniqueClosedClass_zero (hκ : κ.IsUnichain)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ ((κ ^ n) ∘ₘ ν).real hκ.uniqueClosedClassᶜ) atTop (𝓝 0) := by
  let C := hκ.uniqueClosedClass
  have hC_meas := hκ.measurableSet_uniqueClosedClass
  have hC_closed := hκ.uniqueClosedClass_isClosedSet
  let A : ℕ → Set (ℕ → S) := fun n ↦ {ω | ∀ k ≤ n, ω k ∉ C}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    have : A n = ⋂ k ∈ Finset.range (n + 1), (fun ω : ℕ → S ↦ ω k) ⁻¹' Cᶜ := by
      ext ω; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      hC_meas.compl.preimage (measurable_pi_apply k)
  have hA_anti : Antitone A := fun m n hmn ω hω k hk ↦ hω k (hk.trans hmn)
  have hreach_C : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x C := fun x ↦ by
    obtain ⟨⟨y, hy_mem⟩⟩ := hκ.nonempty_uniqueClosedClass
    obtain ⟨n, hn⟩ := (reaches_def x y).mp (hκ.forall_reaches_of_mem_uniqueClosedClass x hy_mem)
    exact ⟨n, lt_of_lt_of_le hn (measure_mono (Set.singleton_subset_iff.mpr hy_mem))⟩
  have hhit : ∀ᵐ ω ∂markovChainLaw ν κ, Function.hittingAfter ω C 0 ≠ ⊤ :=
    κ.ae_hittingAfter_ne_top_of_finite hC_meas hreach_C ν
  have hInter_null : markovChainLaw ν κ (⋂ n : ℕ, A n) = 0 := by
    have heq : (⋂ n : ℕ, A n) = {ω | Function.hittingAfter ω C 0 = ⊤} := by
      ext ω
      simp only [Set.mem_iInter, A, Set.mem_ofPred_eq, Function.hittingAfter_eq_top_iff, zero_le,
        forall_const]
      exact ⟨fun h j ↦ h j j le_rfl, fun h i k _ ↦ h k⟩
    rw [heq]
    simpa only [ne_eq, not_not] using ae_iff.mp hhit
  have hA_lim : Tendsto (fun n : ℕ ↦ (markovChainLaw ν κ).real (A n)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := markovChainLaw ν κ)
      (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti ⟨0, measure_ne_top _ _⟩
    rw [hInter_null] at hlim
    change Tendsto (fun n : ℕ ↦ (markovChainLaw ν κ (A n)).toReal) atTop (𝓝 0)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hA_lim
  rw [Measure.real_def, Measure.real_def, ← Measure.markovChainLaw_map_eval ν κ n,
    Measure.map_apply (measurable_pi_apply n) hC_meas.compl]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [κ.ae_forall_reaches ν] with ω hreach hωn k hk hkC
  exact hωn (hC_closed.mem_of_reaches hC_meas hkC (hreach k n hk))

private lemma tendsto_pow_comp_real_singleton_of_isAperiodic_subtype (hκ : κ.IsUnichain)
    (hAp : (κ.subtype hκ.measurableSet_uniqueClosedClass).IsAperiodic)
    (ν : Measure S) [IsProbabilityMeasure ν] (y : S) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n) ∘ₘ ν).real {y}) atTop (𝓝 (hκ.stationary.real {y})) := by
  let C := hκ.uniqueClosedClass
  have hC_meas := hκ.measurableSet_uniqueClosedClass
  have hC_closed := hκ.uniqueClosedClass_isClosedSet
  have hcompl := tendsto_pow_comp_compl_uniqueClosedClass_zero hκ ν
  by_cases hy : y ∈ C
  · have : IsMarkovKernel (κ.subtype hC_meas) := hκ.isMarkovKernel_subtype_uniqueClosedClass
    have : IsIrreducible Measure.count (κ.subtype hC_meas) :=
      hκ.isIrreducible_subtype_uniqueClosedClass
    have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
    have h_emb := MeasurableEmbedding.subtypeVal hC_meas
    obtain ⟨hπC_prob, hπC_inv⟩ := comap_stationary_props hκ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hcompl (min (ε / 3) (1 / 2))
      (lt_min hε3 (by norm_num))
    have hm_le := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hm_le
    let μm := (κ ^ m) ∘ₘ ν
    have hm_tot : μm.real C + μm.real Cᶜ = 1 := by
      rw [Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hC_meas, measure_univ, ENNReal.toReal_one]
    have hm_compl_lt : μm.real Cᶜ < ε / 3 := hm_le.trans_le (min_le_left _ _)
    have hm_C_pos_real : 0 < μm.real C := by linarith [hm_le.trans_le (min_le_right _ _)]
    have hm_C_pos : 0 < μm C := (ENNReal.toReal_pos_iff.mp hm_C_pos_real).1
    let ρ : Measure S := (μm C)⁻¹ • μm.restrict C
    have hρ_prob : IsProbabilityMeasure ρ := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hm_C_pos.ne' (measure_ne_top _ _)⟩
    have hρ_compl : ρ Cᶜ = 0 := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    let νC : Measure C := ρ.comap (Subtype.val : C → S)
    have hae_ρ : ∀ᵐ x ∂ρ, x ∈ Set.range (Subtype.val : C → S) := by
      simpa only [Subtype.range_coe] using (ae_iff.mpr hρ_compl : ∀ᵐ x ∂ρ, x ∈ C)
    have : IsProbabilityMeasure νC := h_emb.isProbabilityMeasure_comap hae_ρ
    have htv := hπC_inv.tendsto_tvDist_pow_comp hAp νC
    have hsing_C : Tendsto (fun k : ℕ ↦ (((κ.subtype hC_meas) ^ k) ∘ₘ νC).real {⟨y, hy⟩})
        atTop (𝓝 ((hκ.stationary.comap (Subtype.val : C → S)).real {⟨y, hy⟩})) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) htv)
      rw [Real.norm_eq_abs]
      exact abs_measureReal_sub_le_tvDist (measurableSet_singleton (⟨y, hy⟩ : C))
    have hC_push (k : ℕ) : (((κ.subtype hC_meas) ^ k) ∘ₘ νC).real {⟨y, hy⟩} =
        (μm.real C)⁻¹ * ((κ ^ k) ∘ₘ (μm.restrict C)).real {y} := by
      have hmap_νC : νC.map (Subtype.val : C → S) = ρ := by
        rw [show νC = ρ.comap (Subtype.val : C → S) from rfl, h_emb.map_comap,
          Measure.restrict_eq_self_of_ae_mem hae_ρ]
      have hbind1 : (((κ.subtype hC_meas) ^ k) ∘ₘ νC) {⟨y, hy⟩} = ((κ ^ k) ∘ₘ ρ) {y} := by
        rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
          Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _)]
        simp_rw [subtype_pow_apply κ hC_meas hC_closed k, Set.image_singleton]
        rw [← hmap_νC, MeasureTheory.lintegral_map
          ((κ ^ k).measurable_coe (measurableSet_singleton y)) measurable_subtypeVal]
      have hbind2 : ((κ ^ k) ∘ₘ ρ) {y} = (μm C)⁻¹ * ((κ ^ k) ∘ₘ (μm.restrict C)) {y} := by
        rw [show ρ = (μm C)⁻¹ • μm.restrict C from rfl, Measure.comp_smul, smul_apply, smul_eq_mul]
      rw [Measure.real_def, hbind1, hbind2, ENNReal.toReal_mul, Measure.real_def,
        ENNReal.toReal_inv, Measure.real_def]
    have hπC_y : (hκ.stationary.comap (Subtype.val : C → S)).real {⟨y, hy⟩} =
        hκ.stationary.real {y} := by
      rw [Measure.real_def, Measure.real_def, h_emb.comap_apply, Set.image_singleton]
    have hlim_rest : Tendsto (fun k : ℕ ↦ ((κ ^ k) ∘ₘ (μm.restrict C)).real {y})
        atTop (𝓝 (μm.real C * hκ.stationary.real {y})) := by
      have hmul := (tendsto_const_nhds (x := μm.real C)).mul hsing_C
      rw [hπC_y] at hmul
      refine hmul.congr fun k ↦ ?_
      rw [hC_push k, mul_inv_cancel_left₀ hm_C_pos_real.ne']
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim_rest (ε / 3) hε3
    refine ⟨m + K, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    set k := K + d
    have hsplit : ((κ ^ (m + K + d)) ∘ₘ ν).real {y} =
        ((κ ^ k) ∘ₘ (μm.restrict C)).real {y} + ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y} := by
      have hcomp_add : (κ ^ (m + K + d)) ∘ₘ ν =
          ((κ ^ k) ∘ₘ (μm.restrict C)) + ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)) := by
        rw [show m + K + d = k + m by omega, pow_add, ← Measure.comp_assoc,
          show ((κ ^ m) ∘ₘ ν) = μm from rfl, ← Measure.comp_add,
          Measure.restrict_add_restrict_compl hC_meas]
      rw [hcomp_add, Measure.real_def, add_apply, ENNReal.toReal_add
        (measure_ne_top _ _) (measure_ne_top _ _), Measure.real_def, Measure.real_def]
    have h1 : |((κ ^ k) ∘ₘ (μm.restrict C)).real {y} - μm.real C * hκ.stationary.real {y}| <
        ε / 3 := by simpa [Real.dist_eq] using hK k (by omega)
    have h2 : ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y} < ε / 3 := by
      have hle : ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y} ≤ μm.real Cᶜ := by
        rw [Measure.real_def, Measure.real_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        calc ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)) {y}
            ≤ ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)) Set.univ := measure_mono (Set.subset_univ _)
          _ = (μm.restrict Cᶜ) Set.univ := by
              rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp
          _ = μm Cᶜ := Measure.restrict_apply_univ _
      exact hle.trans_lt hm_compl_lt
    have h3 : |μm.real C * hκ.stationary.real {y} - hκ.stationary.real {y}| < ε / 3 := by
      have hdiff : μm.real C * hκ.stationary.real {y} - hκ.stationary.real {y} =
          -(μm.real Cᶜ * hκ.stationary.real {y}) := by
        rw [show μm.real C = 1 - μm.real Cᶜ by linarith]; ring
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      have hstat_le : hκ.stationary.real {y} ≤ 1 := by
        simpa [Measure.real_def] using
          ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := hκ.stationary))
      exact (mul_le_mul_of_nonneg_left hstat_le measureReal_nonneg).trans_lt (by linarith)
    have htri : |((κ ^ (m + K + d)) ∘ₘ ν).real {y} - hκ.stationary.real {y}| ≤
        |((κ ^ k) ∘ₘ (μm.restrict C)).real {y} - μm.real C * hκ.stationary.real {y}| +
        ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y} +
        |μm.real C * hκ.stationary.real {y} - hκ.stationary.real {y}| := by
      rw [hsplit]
      have h12 := abs_add_le
        (((κ ^ k) ∘ₘ (μm.restrict C)).real {y} - μm.real C * hκ.stationary.real {y})
        (((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y})
      have h123 := abs_add_le
        ((((κ ^ k) ∘ₘ (μm.restrict C)).real {y} - μm.real C * hκ.stationary.real {y}) +
          ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y})
        (μm.real C * hκ.stationary.real {y} - hκ.stationary.real {y})
      rw [show (((κ ^ k) ∘ₘ (μm.restrict C)).real {y} - μm.real C * hκ.stationary.real {y}) +
          ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y} +
          (μm.real C * hκ.stationary.real {y} - hκ.stationary.real {y}) =
          ((κ ^ k) ∘ₘ (μm.restrict C)).real {y} + ((κ ^ k) ∘ₘ (μm.restrict Cᶜ)).real {y} -
          hκ.stationary.real {y} by ring] at h123
      linarith [abs_of_nonneg (measureReal_nonneg (μ := (κ ^ k) ∘ₘ (μm.restrict Cᶜ)) (s := {y}))]
    rw [Real.dist_eq]
    linarith
  · have hstat0 : hκ.stationary.real {y} = 0 := by
      rw [Measure.real_def]
      have h0 : hκ.stationary {y} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq
          hκ.stationary_apply_compl_uniqueClosedClass) bot_le
      simp [h0]
    rw [hstat0]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hcompl
    exact measureReal_mono (Set.singleton_subset_iff.mpr hy)

/-- **Total-variation mixing for finite unichains (aperiodic closed class).** If the restriction
of a finite unichain Markov kernel `κ` to its unique closed communicating class is aperiodic, then
`tvDist ((κ ^ n) ∘ₘ ν) hκ.stationary → 0` for every initial probability measure `ν`. -/
theorem IsUnichain.tendsto_tvDist_pow_comp_of_isAperiodic_subtype (hκ : κ.IsUnichain)
    (hAp : (κ.subtype hκ.measurableSet_uniqueClosedClass).IsAperiodic)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel S S) ∘ₘ ν) hκ.stationary) atTop (𝓝 0) := by
  have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  have := Fintype.ofFinite S
  have hlim : Tendsto (fun n : ℕ ↦
      ∑ y : S, |((κ ^ n : Kernel S S) ∘ₘ ν).real {y} - hκ.stationary.real {y}|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      fun y _ ↦ ((tendsto_pow_comp_real_singleton_of_isAperiodic_subtype hκ hAp ν y).sub
        (tendsto_const_nhds (x := hκ.stationary.real {y}))).abs
  refine hlim.congr fun n ↦ ?_
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]

/-- **Total-variation mixing for globally aperiodic finite unichains.** -/
theorem IsUnichain.tendsto_tvDist_pow_comp_of_isAperiodic (hκ : κ.IsUnichain)
    (hAp : κ.IsAperiodic) (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel S S) ∘ₘ ν) hκ.stationary) atTop (𝓝 0) :=
  hκ.tendsto_tvDist_pow_comp_of_isAperiodic_subtype
    (isAperiodic_iff.mpr fun x ↦ (period_subtype hκ.measurableSet_uniqueClosedClass
      hκ.uniqueClosedClass_isClosedSet x).trans ((isAperiodic_iff.mp hAp) x.val)) ν

end KernelStationaryAndLimits

end ProbabilityTheory.Kernel

/-! ### Part 2: Matrix Unichain Theory and Kernel Bridge -/

namespace ProbabilityTheory

section StochasticBridge

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise nonnegativity and unit row sums place `Real.toNNReal ∘ P` in `Matrix.rowStochastic`.
-/
theorem mem_rowStochastic_toRowStochastic {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    (Matrix.of fun i j ↦ Real.toNNReal (P i j)) ∈ Matrix.rowStochastic ℝ≥0 S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective ?_⟩
  rw [NNReal.coe_sum, NNReal.coe_one, Finset.sum_congr rfl fun j _ ↦ ?_]
  · exact hP.row_sum i
  · exact Real.coe_toNNReal _ (hP.nonneg i j)

/-- Canonical coercion from a real-valued `IsStochasticMatrix` to `Matrix.rowStochastic ℝ≥0 S`. -/
noncomputable def IsStochasticMatrix.toRowStochastic {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j), mem_rowStochastic_toRowStochastic hP⟩

/-- Definitional equality for `IsStochasticMatrix.toRowStochastic`. -/
theorem IsStochasticMatrix.toRowStochastic_def {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsStochasticMatrix.toRowStochastic hP =
      ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j), mem_rowStochastic_toRowStochastic hP⟩ :=
  rfl

/-- Entrywise coercion of `IsStochasticMatrix.toRowStochastic hP` to `ℝ` recovers `P`. -/
@[simp, grind =]
theorem IsStochasticMatrix.coe_toRowStochastic_apply {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (i j : S) :
    ((IsStochasticMatrix.toRowStochastic hP).val i j : ℝ) = P i j :=
  Real.coe_toNNReal _ (hP.nonneg i j)

/-- Power entries of `IsStochasticMatrix.toRowStochastic hP` coerced to `ℝ` equal entries of
`P ^ n`. -/
@[simp, grind =]
theorem IsStochasticMatrix.coe_toRowStochastic_pow_apply {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (n : ℕ) (i j : S) :
    ((((IsStochasticMatrix.toRowStochastic hP).val ^ n) i j : ℝ≥0) : ℝ) = (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [NNReal.coe_mul, ih i k, IsStochasticMatrix.coe_toRowStochastic_apply hP k j]

end StochasticBridge

end ProbabilityTheory

namespace Matrix

section MatrixUnichainDef

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A matrix `P : Matrix S S ℝ` is **unichain** if it is row-stochastic and possesses a unique
closed communicating class. -/
def IsUnichain (P : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix P ∧
    ∃! C : Set S,
      (∃ y : S, C = {z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)}) ∧
      ∀ x ∈ C, ∀ z ∉ C, P x z = 0

/-- Definitional equality for `Matrix.IsUnichain`. -/
theorem isUnichain_def (P : Matrix S S ℝ) :
    P.IsUnichain =
      (IsStochasticMatrix P ∧
        ∃! C : Set S,
          (∃ y : S, C = {z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)}) ∧
          ∀ x ∈ C, ∀ z ∉ C, P x z = 0) :=
  rfl

/-- Unfolding equivalence for `Matrix.IsUnichain`. -/
@[simp, grind =]
theorem isUnichain_iff (P : Matrix S S ℝ) :
    P.IsUnichain ↔
      (IsStochasticMatrix P ∧
        ∃! C : Set S,
          (∃ y : S, C = {z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)}) ∧
          ∀ x ∈ C, ∀ z ∉ C, P x z = 0) :=
  Iff.rfl

/-- A unichain matrix is row-stochastic. -/
theorem IsUnichain.isStochasticMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsStochasticMatrix P :=
  hP.1

/-- A unichain matrix acts on a nonempty finite state space. -/
theorem IsUnichain.nonempty {P : Matrix S S ℝ} (hP : P.IsUnichain) : Nonempty S := by
  obtain ⟨_, _, ⟨⟨y, _⟩, _⟩, _⟩ := hP
  exact ⟨y⟩

/-- The unique closed communicating class of a unichain matrix. -/
noncomputable def IsUnichain.uniqueClosedClass {P : Matrix S S ℝ} (hP : P.IsUnichain) : Set S :=
  hP.2.choose

/-- Definitional equality for `Matrix.IsUnichain.uniqueClosedClass`. -/
theorem IsUnichain.uniqueClosedClass_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.uniqueClosedClass = hP.2.choose :=
  rfl

/-- Specification of `Matrix.IsUnichain.uniqueClosedClass`. -/
theorem IsUnichain.uniqueClosedClass_spec {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (∃ y : S, hP.uniqueClosedClass =
        {z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)}) ∧
      ∀ x ∈ hP.uniqueClosedClass, ∀ z ∉ hP.uniqueClosedClass, P x z = 0 :=
  hP.2.choose_spec.1

/-- Closedness of `Matrix.IsUnichain.uniqueClosedClass`. -/
theorem IsUnichain.eq_zero_of_mem_of_notMem {P : Matrix S S ℝ} (hP : P.IsUnichain) {x z : S}
    (hx : x ∈ hP.uniqueClosedClass) (hz : z ∉ hP.uniqueClosedClass) : P x z = 0 :=
  hP.uniqueClosedClass_spec.2 x hx z hz

/-- Uniqueness of the closed communicating class of a unichain matrix. -/
theorem IsUnichain.uniqueClosedClass_eq {P : Matrix S S ℝ} (hP : P.IsUnichain) {C : Set S}
    (hC : (∃ y : S, C = {z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)}) ∧
      ∀ x ∈ C, ∀ z ∉ C, P x z = 0) :
    C = hP.uniqueClosedClass :=
  hP.2.choose_spec.2 C hC

private lemma toKernel_pow_pos_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (x y : S) :
    0 < ((rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) ^ n) x {y} ↔
      0 < (P ^ n) x y := by
  rw [← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]

private lemma toKernel_communicatingClass_eq [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (y : S) :
    (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).communicatingClass y =
      {z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)} := by
  ext z
  simp [Kernel.mem_communicatingClass_iff, Kernel.communicates_def, Kernel.reaches_def,
    toKernel_pow_pos_iff hP]

private lemma toKernel_isClosedSet_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (C : Set S) :
    (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).IsClosedSet C ↔
      ∀ x ∈ C, ∀ z ∉ C, P x z = 0 := by
  rw [Kernel.isClosedSet_def]
  refine forall₂_congr fun x _ ↦ ?_
  rw [measure_null_iff_singleton (Set.to_countable Cᶜ)]
  refine forall₂_congr fun z _ ↦ ?_
  rw [rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
    IsStochasticMatrix.coe_toRowStochastic_apply hP]

/-- Bridge between `Matrix.IsUnichain` and `ProbabilityTheory.Kernel.IsUnichain` for a
row-stochastic matrix `P`. -/
theorem isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P.IsUnichain ↔
      (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).IsUnichain := by
  rw [isUnichain_iff, Kernel.isUnichain_iff]
  simp only [hP, true_and]
  refine existsUnique_congr fun C ↦ and_congr ?_ (toKernel_isClosedSet_iff hP C).symm
  exact exists_congr fun y ↦ by rw [toKernel_communicatingClass_eq hP y]

/-- Bridge between `Matrix.IsUnichain` and `ProbabilityTheory.Kernel.IsUnichain` for any
`M : rowStochastic ℝ≥0 S`. -/
theorem isUnichain_iff_isUnichain_toKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : rowStochastic ℝ≥0 S) :
    (M.val.map NNReal.toReal).IsUnichain ↔ (rowStochastic.toKernel M).IsUnichain := by
  have hStoch : IsStochasticMatrix (M.val.map NNReal.toReal) :=
    ⟨fun i j ↦ by simp, fun i ↦ by
      simp only [Matrix.map_apply, ← NNReal.coe_sum, sum_row_of_mem_rowStochastic M.property,
        NNReal.coe_one]⟩
  have hM : IsStochasticMatrix.toRowStochastic hStoch = M := by
    apply Subtype.ext
    ext i j
    simp [IsStochasticMatrix.toRowStochastic, Real.toNNReal_coe]
  rw [isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch, hM]

private lemma measure_invariant_to_probDist [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (μ : Measure S) [IsProbabilityMeasure μ]
    (hinv : (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).Invariant μ) :
    IsProbDist (fun a ↦ μ.real {a}) ∧ IsStationaryMeasure P (fun a ↦ μ.real {a}) := by
  refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩, ?_⟩
  · simp_rw [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top μ {a}),
      ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a)]
    simp [Set.iUnion_of_singleton]
  · rw [isStationaryMeasure_iff]
    have hv := (rowStochastic.invariant_toKernel_iff_vecMul
      (IsStochasticMatrix.toRowStochastic hP) μ).mp hinv
    ext j
    have hj := congrArg (fun f : S → ℝ≥0 ↦ (f j : ℝ)) hv
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul,
      IsStochasticMatrix.coe_toRowStochastic_apply hP] at hj
    have hcoe (x : S) : (((μ {x}).toNNReal : ℝ≥0) : ℝ) = μ.real {x} := by
      rw [Measure.real_def, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top μ {x})]
    simp_rw [hcoe] at hj
    exact hj

private lemma probDist_stationary_to_measure [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) :
    (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).Invariant
      hπ_prob.toPMF.toMeasure := by
  rw [rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  simp only [Matrix.vecMul, dotProduct, IsProbDist.toPMF_apply,
    IsStochasticMatrix.coe_toRowStochastic_apply hP, NNReal.coe_sum, NNReal.coe_mul]
  have hof (x : S) : (((ENNReal.ofReal (π x)).toNNReal : ℝ≥0) : ℝ) = π x := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
  simp_rw [hof]
  exact congrFun hπ_stat j

/-- **Three-way characterization of finite matrix unichains.** -/
theorem tfae_isUnichain (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) :
    List.TFAE [
      P.IsUnichain,
      ∃ y : S, ∀ x : S, ∃ n : ℕ, 0 < (P ^ n) x y,
      ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π
    ] := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  have h12 : P.IsUnichain ↔ ∃ y : S, ∀ x : S, ∃ n : ℕ, 0 < (P ^ n) x y := by
    rw [isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP,
      Kernel.isUnichain_iff_exists_forall_reaches]
    simp_rw [Kernel.reaches_def, toKernel_pow_pos_iff hP]
  have h13 : P.IsUnichain ↔ ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
    rw [isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP,
      Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure]
    constructor
    · rintro ⟨μ, ⟨hμ_prob, hμ_inv⟩, hμ_uniq⟩
      refine ⟨fun a ↦ μ.real {a}, measure_invariant_to_probDist hP μ hμ_inv,
        fun π' ⟨hπ'_prob, hπ'_stat⟩ ↦ ?_⟩
      have heq := hμ_uniq hπ'_prob.toPMF.toMeasure
        ⟨inferInstance, probDist_stationary_to_measure hP hπ'_prob hπ'_stat⟩
      ext a
      simpa [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        hπ'_prob.toReal_toPMF_apply, ENNReal.toReal_ofReal (hπ'_prob.nonneg a)] using
        congrArg (fun ν : Measure S ↦ ν.real {a}) heq
    · rintro ⟨π, ⟨hπ_prob, hπ_stat⟩, hπ_uniq⟩
      refine ⟨hπ_prob.toPMF.toMeasure,
        ⟨inferInstance, probDist_stationary_to_measure hP hπ_prob hπ_stat⟩,
        fun μ' ⟨hμ'_prob, hμ'_inv⟩ ↦ ?_⟩
      have heq := hπ_uniq (fun a ↦ μ'.real {a}) (measure_invariant_to_probDist hP μ' hμ'_inv)
      refine Measure.ext_iff_singleton.mpr fun a ↦ ?_
      have ha := congrFun heq a
      rw [show π a = (hπ_prob.toPMF.toMeasure {a}).toReal by
        simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
          IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ_prob.nonneg a)]] at ha
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ' {a})
        (measure_ne_top hπ_prob.toPMF.toMeasure {a})).mp ha
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- A row-stochastic matrix is unichain iff some state is accessible from every state. -/
theorem isUnichain_iff_exists_forall_pow_pos {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P.IsUnichain ↔ ∃ y : S, ∀ x : S, ∃ n : ℕ, 0 < (P ^ n) x y :=
  (tfae_isUnichain P hP).out 1 2

/-- A row-stochastic matrix is unichain iff it has a unique stationary probability distribution. -/
theorem isUnichain_iff_existsUnique_stationary {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P.IsUnichain ↔ ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π :=
  (tfae_isUnichain P hP).out 1 3

/-- Every irreducible row-stochastic matrix on a nonempty finite space is unichain. -/
theorem IsIrreducible.isUnichain [Nonempty S] {P : Matrix S S ℝ} (hIrr : P.IsIrreducible)
    (hStoch : IsStochasticMatrix P) : P.IsUnichain := by
  obtain ⟨y⟩ := ‹Nonempty S›
  refine (isUnichain_iff_exists_forall_pow_pos hStoch).mpr ⟨y, fun x ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := hIrr.hasAccess x y
  exact ⟨n, hn⟩

/-- For an irreducible row-stochastic matrix, the unique closed communicating class is
`Set.univ`. -/
theorem IsIrreducible.uniqueClosedClass_eq_univ [Nonempty S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hP : P.IsUnichain) : hP.uniqueClosedClass = Set.univ := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  have hall : {z : S | (∃ m : ℕ, 0 < (P ^ m) y₀ z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y₀)} =
      Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨m, _, hm⟩ := hIrr.hasAccess y₀ z
    obtain ⟨n, _, hn⟩ := hIrr.hasAccess z y₀
    exact ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  symm
  exact hP.uniqueClosedClass_eq ⟨⟨y₀, hall.symm⟩, fun _ _ _ hz ↦ (hz trivial).elim⟩

end MatrixUnichainDef

section MatrixStationaryAndConvergence

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The unique stationary probability distribution of a finite matrix unichain. -/
noncomputable def IsUnichain.stationary {P : Matrix S S ℝ} (hP : P.IsUnichain) : S → ℝ :=
  ((isUnichain_iff_existsUnique_stationary hP.isStochasticMatrix).mp hP).choose

/-- Definitional equality for `Matrix.IsUnichain.stationary`. -/
theorem IsUnichain.stationary_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationary =
      ((isUnichain_iff_existsUnique_stationary hP.isStochasticMatrix).mp hP).choose :=
  rfl

/-- `Matrix.IsUnichain.stationary` is a probability distribution. -/
theorem IsUnichain.isProbDist_stationary {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsProbDist hP.stationary :=
  ((isUnichain_iff_existsUnique_stationary hP.isStochasticMatrix).mp hP).choose_spec.1.1

/-- `Matrix.IsUnichain.stationary` is stationary for `P`. -/
theorem IsUnichain.isStationaryMeasure_stationary {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsStationaryMeasure P hP.stationary :=
  ((isUnichain_iff_existsUnique_stationary hP.isStochasticMatrix).mp hP).choose_spec.1.2

/-- Any stationary probability distribution for a unichain `P` equals `hP.stationary`. -/
theorem IsUnichain.eq_stationary {P : Matrix S S ℝ} (hP : P.IsUnichain) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) : π = hP.stationary :=
  ((isUnichain_iff_existsUnique_stationary hP.isStochasticMatrix).mp hP).choose_spec.2 π
    ⟨hπ_prob, hπ_stat⟩

/-- Bridge identifying `Matrix.IsUnichain.stationary` with `Kernel.IsUnichain.stationary`. -/
theorem IsUnichain.stationary_eq_toKernel_stationary [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain) (j : S) :
    hP.stationary j =
      ((isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp
        hP).stationary.real {j} := by
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  have hμ_eq : hP.isProbDist_stationary.toPMF.toMeasure = hκ.stationary :=
    hκ.eq_stationary (probDist_stationary_to_measure hP.isStochasticMatrix
      hP.isProbDist_stationary hP.isStationaryMeasure_stationary)
  rw [← hμ_eq, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
    hP.isProbDist_stationary.toReal_toPMF_apply]

/-- Bridge identifying `Matrix.IsUnichain.uniqueClosedClass` with
`Kernel.IsUnichain.uniqueClosedClass`. -/
theorem IsUnichain.uniqueClosedClass_eq_toKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.uniqueClosedClass =
      ((isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp
        hP).uniqueClosedClass := by
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  obtain ⟨y, hy⟩ := hP.uniqueClosedClass_spec.1
  have hy_closed : κ.IsClosedSet (κ.communicatingClass y) := by
    rw [toKernel_isClosedSet_iff hP.isStochasticMatrix,
      toKernel_communicatingClass_eq hP.isStochasticMatrix, ← hy]
    exact hP.uniqueClosedClass_spec.2
  rw [hy, ← toKernel_communicatingClass_eq hP.isStochasticMatrix y]
  exact hκ.communicatingClass_eq_uniqueClosedClass hy_closed

/-- `0 < hP.stationary j` if and only if `j ∈ hP.uniqueClosedClass`. -/
theorem IsUnichain.stationary_pos_iff_mem_uniqueClosedClass {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (j : S) : 0 < hP.stationary j ↔ j ∈ hP.uniqueClosedClass := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  rw [hP.stationary_eq_toKernel_stationary j, hP.uniqueClosedClass_eq_toKernel,
    ← hκ.stationary_apply_singleton_pos_iff j, Measure.real_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top _ _⟩⟩

/-- `hP.stationary` vanishes outside `hP.uniqueClosedClass`. -/
theorem IsUnichain.stationary_eq_zero_of_notMem_uniqueClosedClass {P : Matrix S S ℝ}
    (hP : P.IsUnichain) {j : S} (hj : j ∉ hP.uniqueClosedClass) : hP.stationary j = 0 :=
  le_antisymm (not_lt.mp ((hP.stationary_pos_iff_mem_uniqueClosedClass j).not.mpr hj))
    (hP.isProbDist_stationary.nonneg j)

/-- Every state accesses every state in `hP.uniqueClosedClass` in finite time. -/
theorem IsUnichain.forall_pow_pos_of_mem_uniqueClosedClass {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (x : S) {j : S} (hj : j ∈ hP.uniqueClosedClass) : ∃ n : ℕ, 0 < (P ^ n) x j := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  rw [hP.uniqueClosedClass_eq_toKernel] at hj
  simpa only [Kernel.reaches_def, toKernel_pow_pos_iff hP.isStochasticMatrix] using
    hκ.forall_reaches_of_mem_uniqueClosedClass x hj

/-- The rank-one stationary limit matrix `Π` with every row equal to `hP.stationary`. -/
noncomputable def IsUnichain.stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    Matrix S S ℝ :=
  Matrix.of fun _ j ↦ hP.stationary j

/-- Definitional equality for `Matrix.IsUnichain.stationaryMatrix`. -/
theorem IsUnichain.stationaryMatrix_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix = Matrix.of fun _ j ↦ hP.stationary j :=
  rfl

/-- Entrywise evaluation of `Matrix.IsUnichain.stationaryMatrix`. -/
@[simp, grind =]
theorem IsUnichain.stationaryMatrix_apply {P : Matrix S S ℝ} (hP : P.IsUnichain) (i j : S) :
    hP.stationaryMatrix i j = hP.stationary j :=
  rfl

/-- `hP.stationaryMatrix` is row-stochastic. -/
theorem IsUnichain.isStochasticMatrix_stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsStochasticMatrix hP.stationaryMatrix :=
  ⟨fun _ j ↦ hP.isProbDist_stationary.nonneg j, fun _ ↦ hP.isProbDist_stationary.sum_eq_one⟩

/-- `P * Π = Π`. -/
@[simp]
theorem IsUnichain.mul_stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    P * hP.stationaryMatrix = hP.stationaryMatrix := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [stationaryMatrix_apply, ← Finset.sum_mul, hP.isStochasticMatrix.row_sum i, one_mul]

/-- `Π * P = Π`. -/
@[simp]
theorem IsUnichain.stationaryMatrix_mul {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix * P = hP.stationaryMatrix := by
  ext i j
  rw [Matrix.mul_apply]
  simpa [Matrix.vecMul, dotProduct] using congrFun hP.isStationaryMeasure_stationary j

/-- `Π * Π = Π`. -/
@[simp]
theorem IsUnichain.stationaryMatrix_mul_self {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix * hP.stationaryMatrix = hP.stationaryMatrix := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [stationaryMatrix_apply, ← Finset.sum_mul, hP.isProbDist_stationary.sum_eq_one, one_mul]

/-- `(P ^ t) * Π = Π` for every `t : ℕ`. -/
@[simp]
theorem IsUnichain.pow_mul_stationaryMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) (t : ℕ) :
    (P ^ t) * hP.stationaryMatrix = hP.stationaryMatrix := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Matrix.mul_assoc, hP.mul_stationaryMatrix, ih]

/-- `Π * (P ^ t) = Π` for every `t : ℕ`. -/
@[simp]
theorem IsUnichain.stationaryMatrix_mul_pow {P : Matrix S S ℝ} (hP : P.IsUnichain) (t : ℕ) :
    hP.stationaryMatrix * (P ^ t) = hP.stationaryMatrix := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← Matrix.mul_assoc, hP.stationaryMatrix_mul, ih]

/-- `Π *ᵥ 1 = 1`. -/
theorem IsUnichain.stationaryMatrix_mulVec_one {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix *ᵥ 1 = 1 := by
  ext i; simp [Matrix.mulVec, dotProduct, hP.isProbDist_stationary.sum_eq_one]

/-- **Entrywise Cesàro convergence for finite matrix unichains.** -/
theorem IsUnichain.tendsto_cesaro_pow {P : Matrix S S ℝ} (hP : P.IsUnichain) (i j : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (P ^ t) i j)
      atTop (𝓝 (hP.stationary j)) := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  have hlim := hκ.tendsto_cesaro_pow_comp_real_singleton (Measure.dirac i) j
  rw [← hP.stationary_eq_toKernel_stationary j] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hbind (t : ℕ) : ((κ ^ t) ∘ₘ Measure.dirac i) {j} = (κ ^ t) i {j} := by
    rw [Measure.bind_apply (measurableSet_singleton j) (κ ^ t).aemeasurable]; simp
  rw [Measure.real_def, hbind t, ← rowStochastic.toKernel_pow,
    rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP.isStochasticMatrix]

/-- **Matrix Cesàro convergence for finite matrix unichains.** -/
theorem IsUnichain.tendsto_cesaro_pow_matrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.range N, P ^ t)
      atTop (𝓝 hP.stationaryMatrix) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hP.tendsto_cesaro_pow i j

/-- **Vector-matrix Cesàro convergence for arbitrary initial vectors.** -/
theorem IsUnichain.tendsto_cesaro_vecMul_pow {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (ν : S → ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.range N, ν ᵥ* P ^ t)
      atTop (𝓝 ((∑ i : S, ν i) • hP.stationary)) := by
  rw [tendsto_pi_nhds]; intro j
  have hid (N : ℕ) :
      ((1 / (N : ℝ)) • ∑ t ∈ Finset.range N, ν ᵥ* P ^ t) j =
        ∑ i : S, ν i * ((1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (P ^ t) i j) := by
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hid]
  have hlim := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (tendsto_const_nhds (x := ν i)).mul (hP.tendsto_cesaro_pow i j)
  simpa [Finset.sum_mul, smul_eq_mul] using hlim

/-- **Vector-matrix Cesàro convergence for probability distributions.** -/
theorem IsUnichain.tendsto_cesaro_vecMul_pow_of_isProbDist {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.range N, ν ᵥ* P ^ t)
      atTop (𝓝 hP.stationary) := by
  simpa [hν.sum_eq_one] using hP.tendsto_cesaro_vecMul_pow ν

/-- **Entrywise convergence under aperiodicity on the unique closed class.** -/
theorem IsUnichain.tendsto_pow_of_isAperiodic_on_closedClass {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x)
    (i j : S) :
    Tendsto (fun n : ℕ ↦ (P ^ n) i j) atTop (𝓝 (hP.stationary j)) := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)
  let hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  have hAp_sub : (κ.subtype hκ.measurableSet_uniqueClosedClass).IsAperiodic := by
    rw [Kernel.isAperiodic_iff]
    rintro ⟨x, hx⟩
    have hxP : x ∈ hP.uniqueClosedClass := by rw [hP.uniqueClosedClass_eq_toKernel]; exact hx
    obtain ⟨N, hN⟩ := hAp x hxP
    set k := max N 1
    have hmem {m : ℕ} (hm0 : 0 < m) (hm_pos : 0 < (P ^ m) x x) :
        m ∈ (κ.subtype hκ.measurableSet_uniqueClosedClass).returnLengths ⟨x, hx⟩ := by
      rw [Kernel.mem_returnLengths, Kernel.subtype_pow_apply _ _ hκ.uniqueClosedClass_isClosedSet,
        Set.image_singleton, toKernel_pow_pos_iff hP.isStochasticMatrix]
      exact ⟨hm0, hm_pos⟩
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (Kernel.period_dvd_of_mem_returnLengths
      (hmem (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (hN k (le_max_left N 1))))).mp
      (Kernel.period_dvd_of_mem_returnLengths (hmem (Nat.succ_pos k) (hN (k + 1) (by omega)))))
  have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  have htv := hκ.tendsto_tvDist_pow_comp_of_isAperiodic_subtype hAp_sub (Measure.dirac i)
  have hsing : Tendsto (fun n : ℕ ↦ ((κ ^ n) ∘ₘ Measure.dirac i).real {j})
      atTop (𝓝 (hκ.stationary.real {j})) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) htv)
    rw [Real.norm_eq_abs]
    exact abs_measureReal_sub_le_tvDist (measurableSet_singleton j)
  rw [← hP.stationary_eq_toKernel_stationary j] at hsing
  refine hsing.congr fun n ↦ ?_
  have hbind : ((κ ^ n) ∘ₘ Measure.dirac i) {j} = (κ ^ n) i {j} := by
    rw [Measure.bind_apply (measurableSet_singleton j) (κ ^ n).aemeasurable]; simp
  rw [Measure.real_def, hbind, ← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP.isStochasticMatrix]

/-- **Matrix convergence under aperiodicity on the unique closed class.** -/
theorem IsUnichain.tendsto_pow_matrix_of_isAperiodic_on_closedClass {P : Matrix S S ℝ}
    (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 hP.stationaryMatrix) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    hP.tendsto_pow_of_isAperiodic_on_closedClass hAp i j

/-- **Total-variation convergence under aperiodicity on the unique closed class.** -/
theorem IsUnichain.tendsto_tvDistVec_vecMul_pow_of_isAperiodic_on_closedClass
    {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun n : ℕ ↦ tvDistVec (ν ᵥ* P ^ n) hP.stationary) atTop (𝓝 0) := by
  have hvec (j : S) : Tendsto (fun n : ℕ ↦ (ν ᵥ* P ^ n) j) atTop (𝓝 (hP.stationary j)) := by
    have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      (tendsto_const_nhds (x := ν i)).mul (hP.tendsto_pow_of_isAperiodic_on_closedClass hAp i j)
    simpa [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hν.sum_eq_one] using hsum
  have htv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ j : S, |(ν ᵥ* P ^ n) j - hP.stationary j|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_finsetSum Finset.univ fun j _ ↦
        ((hvec j).sub (tendsto_const_nhds (x := hP.stationary j))).abs)
  simpa [tvDistVec_apply] using htv

/-- **Entrywise convergence for globally aperiodic finite unichains.** -/
theorem IsUnichain.tendsto_pow_of_isAperiodic {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : P.IsAperiodic) (i j : S) :
    Tendsto (fun n : ℕ ↦ (P ^ n) i j) atTop (𝓝 (hP.stationary j)) :=
  hP.tendsto_pow_of_isAperiodic_on_closedClass (fun x _ ↦ (isAperiodic_iff P).mp hAp x) i j

/-- **Matrix convergence for globally aperiodic finite unichains.** -/
theorem IsUnichain.tendsto_pow_matrix_of_isAperiodic {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : P.IsAperiodic) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 hP.stationaryMatrix) :=
  hP.tendsto_pow_matrix_of_isAperiodic_on_closedClass (fun x _ ↦ (isAperiodic_iff P).mp hAp x)

/-- **Total-variation convergence for globally aperiodic finite unichains.** -/
theorem IsUnichain.tendsto_tvDistVec_vecMul_pow_of_isAperiodic {P : Matrix S S ℝ}
    (hP : P.IsUnichain) (hAp : P.IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun n : ℕ ↦ tvDistVec (ν ᵥ* P ^ n) hP.stationary) atTop (𝓝 0) :=
  hP.tendsto_tvDistVec_vecMul_pow_of_isAperiodic_on_closedClass
    (fun x _ ↦ (isAperiodic_iff P).mp hAp x) hν

end MatrixStationaryAndConvergence

end Matrix

/-! ### Part 3: Concrete `[Nontrivial]` Positive and Negative Witnesses -/

namespace ProbabilityTheory.Kernel

/-- Negative witness on `Nontrivial` `Fin 2`: the identity kernel `Kernel.id` is not unichain
because `{0}` and `{1}` are distinct closed communicating classes. -/
theorem not_isUnichain_id_fin_two :
    Nontrivial (Fin 2) ∧ ¬ (Kernel.id : Kernel (Fin 2) (Fin 2)).IsUnichain := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  rw [isUnichain_iff_exists_forall_reaches] at h
  obtain ⟨y, hy⟩ := h
  have hreach (x : Fin 2) : x = y := by
    obtain ⟨n, hn⟩ := (reaches_def x y).mp (hy x)
    have h1 : ((Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n) = Kernel.id := by
      rw [← Kernel.one_def, one_pow]
    rw [h1, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)] at hn
    by_contra hne
    simp [hne] at hn
  exact absurd ((hreach 0).trans (hreach 1).symm) (by decide)

end ProbabilityTheory.Kernel

namespace Matrix

/-- Negative witness on `Nontrivial` `Fin 2`: the identity matrix `1` is not unichain. -/
theorem not_isUnichain_one_fin_two :
    Nontrivial (Fin 2) ∧ ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnichain := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := (isUnichain_iff_exists_forall_pow_pos h.isStochasticMatrix).mp h
  have hreach (x : Fin 2) : x = y := by
    obtain ⟨n, hn⟩ := hy x
    rw [one_pow, Matrix.one_apply] at hn
    by_contra hne
    simp [hne] at hn
  exact absurd ((hreach 0).trans (hreach 1).symm) (by decide)

/-- Absorbing unichain on `Fin 2`: state `0` is transient (`P 0 = (1/2, 1/2)`) and state `1` is
absorbing (`P 1 = (0, 1)`). -/
noncomputable def absorbentUnichainFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 / 2 else if j = 1 then 1 else 0

/-- Definitional equality for `Matrix.absorbentUnichainFinTwo`. -/
theorem absorbentUnichainFinTwo_def :
    absorbentUnichainFinTwo =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 / 2 else if j = 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.absorbentUnichainFinTwo`. -/
@[simp, grind =]
theorem absorbentUnichainFinTwo_apply (i j : Fin 2) :
    absorbentUnichainFinTwo i j = if i = 0 then 1 / 2 else if j = 1 then 1 else 0 :=
  rfl

/-- `Matrix.absorbentUnichainFinTwo` is row-stochastic. -/
theorem isStochasticMatrix_absorbentUnichainFinTwo :
    IsStochasticMatrix absorbentUnichainFinTwo := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `Matrix.absorbentUnichainFinTwo` is unichain on `Fin 2`. -/
theorem isUnichain_absorbentUnichainFinTwo : absorbentUnichainFinTwo.IsUnichain := by
  rw [isUnichain_iff_exists_forall_pow_pos isStochasticMatrix_absorbentUnichainFinTwo]
  refine ⟨1, fun x ↦ ⟨1, ?_⟩⟩
  fin_cases x <;> norm_num

private lemma absorbentUnichainFinTwo_pow_one_zero (k : ℕ) :
    (absorbentUnichainFinTwo ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]; simp [ih]

/-- `Matrix.absorbentUnichainFinTwo` is NOT irreducible (state `1` cannot access state `0`),
strictly separating unichains from irreducible Markov chains. -/
theorem not_isIrreducible_absorbentUnichainFinTwo : ¬ absorbentUnichainFinTwo.IsIrreducible := by
  intro hIrr
  obtain ⟨n, _, hn⟩ := hIrr.hasAccess 1 0
  linarith [absorbentUnichainFinTwo_pow_one_zero n]

/-- The unique closed communicating class of `Matrix.absorbentUnichainFinTwo` is `{1}`. -/
theorem uniqueClosedClass_absorbentUnichainFinTwo :
    isUnichain_absorbentUnichainFinTwo.uniqueClosedClass = ({1} : Set (Fin 2)) := by
  symm
  refine isUnichain_absorbentUnichainFinTwo.uniqueClosedClass_eq ⟨⟨1, ?_⟩, fun x hx z hz ↦ ?_⟩
  · ext z
    fin_cases z
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ absurd h (by decide), fun ⟨⟨m, hm⟩, _⟩ ↦ ?_⟩
      change 0 < (absorbentUnichainFinTwo ^ m) 1 0 at hm
      linarith [absorbentUnichainFinTwo_pow_one_zero m]
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, fun _ ↦ rfl⟩
  · fin_cases x <;> fin_cases z <;> simp_all

/-- The unique stationary distribution of `Matrix.absorbentUnichainFinTwo` is `(0, 1)`. -/
theorem stationary_absorbentUnichainFinTwo :
    isUnichain_absorbentUnichainFinTwo.stationary = fun j : Fin 2 ↦ if j = 1 then 1 else 0 := by
  symm
  refine isUnichain_absorbentUnichainFinTwo.eq_stationary ?_ ?_
  · rw [isProbDist_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  · ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Positive kernel unichain witness on `Fin 2`. -/
theorem isUnichain_toKernel_absorbentUnichainFinTwo :
    Nontrivial (Fin 2) ∧
      (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic
        isStochasticMatrix_absorbentUnichainFinTwo)).IsUnichain :=
  ⟨inferInstance,
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
      isStochasticMatrix_absorbentUnichainFinTwo).mp isUnichain_absorbentUnichainFinTwo⟩

/-- Positive periodic unichain witness: `ProbabilityTheory.swapMatrixFinTwo` is unichain (though
not aperiodic) with stationary distribution `(1/2, 1/2)`. -/
theorem isUnichain_swapMatrixFinTwo : swapMatrixFinTwo.IsUnichain :=
  isIrreducible_swapMatrixFinTwo.isUnichain isStochasticMatrix_swapMatrixFinTwo

/-- The unique stationary distribution of `ProbabilityTheory.swapMatrixFinTwo` is `(1/2, 1/2)`. -/
theorem stationary_swapMatrixFinTwo :
    isUnichain_swapMatrixFinTwo.stationary = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  symm
  refine isUnichain_swapMatrixFinTwo.eq_stationary ?_ isStationaryMeasure_swapMatrixFinTwo
  rw [isProbDist_iff]
  exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

end Matrix
