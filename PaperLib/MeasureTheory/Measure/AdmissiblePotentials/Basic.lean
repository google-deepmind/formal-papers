/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Admissible Dual Potentials and Entropic Wasserstein Barycenter Foundations

Core definitions, operators, and equational API for full-support probability measures,
multi-marginal coupling feasibility, fixed-reference entropy-regularized Wasserstein barycenter
objectives, admissible dual potential families `𝒜_C`, entropic `(c, ε)`-transforms, section
continuity moduli, and Gibbs potential densities on topological measurable spaces.

## Main definitions

- **Full support and couplings**: `MeasureTheory.ProbabilityMeasure.IsFullSupport`,
  `MeasureTheory.couplingSet`, `MeasureTheory.IsFeasibleBarycenterPlan`.
- **Fixed-reference entropic barycenter primal problem**: `MeasureTheory.entropicPrimalTerm`,
  `MeasureTheory.entropicBarycenterObj`, `MeasureTheory.entropicBarycenterValue`,
  `MeasureTheory.IsOptimalBarycenterPlan`, `MeasureTheory.IsEntropicBarycenter`.
- **Admissible potential families and dual operators**: `MeasureTheory.AdmissiblePotentials`,
  `MeasureTheory.AdmissiblePotentials.zero`, `MeasureTheory.AdmissiblePotentials.gaugeShift`,
  `MeasureTheory.entropicBarycenterDual`, `MeasureTheory.IsContinuousEntropicDualMaximizer`,
  `MeasureTheory.entropicSoftMax`, `MeasureTheory.entropicSourceTransform`,
  `MeasureTheory.entropicReverseTransform`, `MeasureTheory.entropicTargetTransform`.
- **Section continuity moduli and Gibbs densities**: `MeasureTheory.sectionModulusFst`,
  `MeasureTheory.sectionModulusSnd`, `MeasureTheory.gibbsExponent`, `MeasureTheory.gibbsDensity`,
  `MeasureTheory.entropicGibbsMeasure`, `MeasureTheory.targetMarginalIntegral`.

## Main results

- **Full support and coupling feasibility**:
  `MeasureTheory.ProbabilityMeasure.isFullSupport_iff_isOpenPosMeasure`,
  `MeasureTheory.ProbabilityMeasure.isFullSupport_prod`,
  `MeasureTheory.prod_mem_couplingSet`, `MeasureTheory.IsFeasibleBarycenterPlan.fst_eq`,
  `MeasureTheory.IsFeasibleBarycenterPlan.snd_eq_snd`,
  `MeasureTheory.prod_isFeasibleBarycenterPlan`.
- **Primal value, dual transforms, and section moduli**:
  `MeasureTheory.entropicBarycenterValue_le_obj`,
  `MeasureTheory.sum_mul_entropicTargetTransform_eq_zero`,
  `MeasureTheory.abs_sub_le_sectionModulusFst`, `MeasureTheory.abs_sub_le_sectionModulusSnd`.
- **Concrete examples**: `MeasureTheory.ProbabilityMeasure.exists_isFullSupport_bool`,
  `MeasureTheory.exists_nontrivial_feasibleBarycenterPlan_bool`,
  `MeasureTheory.AdmissiblePotentials.exists_nontrivial_fin_two`.

## References

* M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*, SIAM J. Math. Anal. **43**
  (2011), no. 2, 904–924, doi:10.1137/100805741, MR2801182.
* J.-D. Benamou, G. Carlier, M. Cuturi, L. Nenna, and G. Peyré, *Iterative Bregman projections
  for regularized transportation problems*, SIAM J. Sci. Comput. **37** (2015), no. 2,
  A1111–A1138, doi:10.1137/141000439.
* G. Carlier, *On the linear convergence of the multimarginal Sinkhorn algorithm*, SIAM J. Optim.
  **32** (2022), no. 2, 786–794, doi:10.1137/21m1410634.
* G. Peyré and M. Cuturi, *Computational optimal transport with applications to data sciences*,
  Found. Trends Mach. Learn. **11** (2019), no. 5–6, 355–607, doi:10.1561/2200000073.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Birkhäuser, 2015, doi:10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.
* C. Villani, *Optimal Transport: Old and New*, Springer-Verlag, Berlin, 2009,
  doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.

## Tags

optimal transport, Wasserstein barycenter, entropic regularization, admissible potentials,
Sinkhorn transform, Gibbs measure
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Full-Support Probability Measures -/

section FullSupport

namespace ProbabilityMeasure

/-- A probability measure has full support when its topological support is the whole space. -/
@[expose] def IsFullSupport {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : ProbabilityMeasure Z) : Prop :=
  (μ : Measure Z).support = univ

/-- Definitional unfolding of `MeasureTheory.ProbabilityMeasure.IsFullSupport`. -/
theorem isFullSupport_def {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : ProbabilityMeasure Z) :
    μ.IsFullSupport = ((μ : Measure Z).support = univ) :=
  rfl

/-- Characterization of full support for a probability measure. -/
@[simp]
theorem isFullSupport_iff {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Z} :
    μ.IsFullSupport ↔ (μ : Measure Z).support = univ :=
  Iff.rfl

/-- A full-support probability measure assigns positive mass to every nonempty open set. -/
theorem isOpenPosMeasure_of_isFullSupport {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Z} (hμ : μ.IsFullSupport) :
    (μ : Measure Z).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hxU⟩ := hne
    have hsupp : (μ : Measure Z).support = univ := hμ
    have hx : x ∈ (μ : Measure Z).support := hsupp.symm ▸ mem_univ x
    exact ((Measure.mem_support_iff_forall x).mp hx U (hU.mem_nhds hxU)).ne'

/-- A probability measure has full topological support if and only if its underlying measure is an
`IsOpenPosMeasure`. -/
theorem isFullSupport_iff_isOpenPosMeasure {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Z} :
    μ.IsFullSupport ↔ (μ : Measure Z).IsOpenPosMeasure :=
  ⟨isOpenPosMeasure_of_isFullSupport, fun _ ↦ Measure.support_eq_univ⟩

/-- The product of two full-support probability measures has full support. -/
theorem isFullSupport_prod {A B : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [TopologicalSpace B] [MeasurableSpace B]
    {μ : ProbabilityMeasure A} {η : ProbabilityMeasure B}
    (hμ : μ.IsFullSupport) (hη : η.IsFullSupport) :
    (μ.prod η).IsFullSupport := by
  rw [isFullSupport_iff_isOpenPosMeasure]
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := isOpen_prod_iff.mp hU x y hxy
  have hμ_open : (μ : Measure A).IsOpenPosMeasure := isOpenPosMeasure_of_isFullSupport hμ
  have hη_open : (η : Measure B).IsOpenPosMeasure := isOpenPosMeasure_of_isFullSupport hη
  have hV_ne : (μ : Measure A) V ≠ 0 := hV.measure_ne_zero (μ : Measure A) ⟨x, hxV⟩
  have hW_ne : (η : Measure B) W ≠ 0 := hW.measure_ne_zero (η : Measure B) ⟨y, hyW⟩
  have hprod_ne : ((μ.prod η : ProbabilityMeasure (A × B)) : Measure (A × B)) (V ×ˢ W) ≠ 0 := by
    rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
    exact mul_ne_zero hV_ne hW_ne
  exact fun hU0 ↦ hprod_ne (measure_mono_null hVW hU0)

end ProbabilityMeasure

end FullSupport

/-! ### 2. Transport Coupling Sets and Multi-Marginal Barycenter Feasibility -/

section MultiMarginalCouplings

/-- The set `Π(μ, ν)` of probability transport plans with first marginal `μ` and second marginal
`ν`. -/
@[expose] def couplingSet {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) : Set (ProbabilityMeasure (A × B)) :=
  {γ | TauCeti.IsCoupling (γ : Measure (A × B)) (μ : Measure A) (ν : Measure B)}

/-- Definitional unfolding of `MeasureTheory.couplingSet`. -/
theorem couplingSet_def {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    couplingSet μ ν =
      {γ : ProbabilityMeasure (A × B) |
        TauCeti.IsCoupling (γ : Measure (A × B)) (μ : Measure A) (ν : Measure B)} :=
  rfl

/-- Membership characterization for `MeasureTheory.couplingSet`. -/
@[simp]
theorem mem_couplingSet_iff {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure B} {γ : ProbabilityMeasure (A × B)} :
    γ ∈ couplingSet μ ν ↔
      TauCeti.IsCoupling (γ : Measure (A × B)) (μ : Measure A) (ν : Measure B) :=
  Iff.rfl

/-- The product probability measure `μ.prod ν` belongs to `couplingSet μ ν`. -/
theorem prod_mem_couplingSet {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    μ.prod ν ∈ couplingSet μ ν := by
  rw [mem_couplingSet_iff, ProbabilityMeasure.toMeasure_prod]
  exact TauCeti.isCoupling_prod (μ : Measure A) (ν : Measure B)

/-- A family of plans `(γᵢ)_{i ∈ ι}` is barycenter-feasible for marginals `(νᵢ)_{i ∈ ι}` when each
`γᵢ` has first marginal `νᵢ` and all `γᵢ` share a common second marginal `μ ∈ 𝒫(Y)`. -/
@[expose] def IsFeasibleBarycenterPlan {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) (γ : ∀ i, ProbabilityMeasure (X i × Y)) : Prop :=
  ∃ μ : ProbabilityMeasure Y, ∀ i, γ i ∈ couplingSet (ν i) μ

/-- Definitional unfolding of `MeasureTheory.IsFeasibleBarycenterPlan`. -/
theorem isFeasibleBarycenterPlan_def {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) (γ : ∀ i, ProbabilityMeasure (X i × Y)) :
    IsFeasibleBarycenterPlan ν γ = ∃ μ : ProbabilityMeasure Y, ∀ i, γ i ∈ couplingSet (ν i) μ :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsFeasibleBarycenterPlan`. -/
theorem isFeasibleBarycenterPlan_iff {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {ν : ∀ i, ProbabilityMeasure (X i)} {γ : ∀ i, ProbabilityMeasure (X i × Y)} :
    IsFeasibleBarycenterPlan ν γ ↔ ∃ μ : ProbabilityMeasure Y, ∀ i, γ i ∈ couplingSet (ν i) μ :=
  Iff.rfl

/-- Each coordinate plan of a feasible tuple has first marginal `νᵢ`. -/
theorem IsFeasibleBarycenterPlan.fst_eq {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {ν : ∀ i, ProbabilityMeasure (X i)} {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hγ : IsFeasibleBarycenterPlan ν γ) (i : ι) :
    (γ i : Measure (X i × Y)).fst = (ν i : Measure (X i)) := by
  obtain ⟨μ, hμ⟩ := hγ
  exact (hμ i).fst_eq

/-- All coordinate plans of a feasible tuple share the same second marginal. -/
theorem IsFeasibleBarycenterPlan.snd_eq_snd {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {ν : ∀ i, ProbabilityMeasure (X i)} {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hγ : IsFeasibleBarycenterPlan ν γ) (i j : ι) :
    (γ i : Measure (X i × Y)).snd = (γ j : Measure (X j × Y)).snd := by
  obtain ⟨μ, hμ⟩ := hγ
  rw [(hμ i).snd_eq, (hμ j).snd_eq]

/-- The product tuple `(νᵢ.prod η)_{i ∈ ι}` is barycenter-feasible with common second marginal
`η`. -/
theorem prod_isFeasibleBarycenterPlan {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    IsFeasibleBarycenterPlan ν (fun i ↦ (ν i).prod η) :=
  ⟨η, fun i ↦ prod_mem_couplingSet (ν i) η⟩

end MultiMarginalCouplings

/-! ### 3. Fixed-Reference Entropic Barycenter Primal Problem -/

section EntropicBarycenterPrimal

/-- Single-marginal regularized transport cost `∫ c dγ + ε KL(γ | ξ)` in `EReal`. Intended for
spaces and plans where `c` is `γ`-integrable (e.g., compact spaces with Borel measures). -/
@[expose] def entropicPrimalTerm {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) (ε : ℝ) (ξ γ : ProbabilityMeasure (A × B)) : EReal :=
  ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
    (ε : EReal) * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal)

/-- Definitional unfolding of `MeasureTheory.entropicPrimalTerm`. -/
theorem entropicPrimalTerm_def {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) (ε : ℝ) (ξ γ : ProbabilityMeasure (A × B)) :
    entropicPrimalTerm c ε ξ γ =
      ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
        (ε : EReal) *
          (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
  rfl

/-- The fixed-reference entropy-regularized Wasserstein barycenter primal objective `ℱ_ε(γ)`. -/
@[expose] def entropicBarycenterObj {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) : EReal :=
  ∑ i, (lam i : EReal) * entropicPrimalTerm (c i) ε ((ν i).prod η) (γ i)

/-- Definitional unfolding of `MeasureTheory.entropicBarycenterObj`. -/
theorem entropicBarycenterObj_def {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) :
    entropicBarycenterObj c lam ε ν η γ =
      ∑ i, (lam i : EReal) * entropicPrimalTerm (c i) ε ((ν i).prod η) (γ i) :=
  rfl

/-- Fixed-reference entropy-regularized Wasserstein barycenter infimum value
`EBC_{ε, η}(ν)`. -/
@[expose] def entropicBarycenterValue {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) : EReal :=
  sInf (entropicBarycenterObj c lam ε ν η '' {γ | IsFeasibleBarycenterPlan ν γ})

/-- Definitional unfolding of `MeasureTheory.entropicBarycenterValue`. -/
theorem entropicBarycenterValue_def {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    entropicBarycenterValue c lam ε ν η =
      sInf (entropicBarycenterObj c lam ε ν η '' {γ | IsFeasibleBarycenterPlan ν γ}) :=
  rfl

/-- The infimal barycenter value is bounded above by the objective of any feasible plan tuple. -/
theorem entropicBarycenterValue_le_obj {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    {γ : ∀ i, ProbabilityMeasure (X i × Y)} (hγ : IsFeasibleBarycenterPlan ν γ) :
    entropicBarycenterValue c lam ε ν η ≤ entropicBarycenterObj c lam ε ν η γ :=
  sInf_le ⟨γ, hγ, rfl⟩

/-- A feasible tuple of plans is primal optimal when its objective equals
`entropicBarycenterValue`. -/
@[expose] def IsOptimalBarycenterPlan {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) : Prop :=
  IsFeasibleBarycenterPlan ν γ ∧
    entropicBarycenterObj c lam ε ν η γ = entropicBarycenterValue c lam ε ν η

/-- Definitional unfolding of `MeasureTheory.IsOptimalBarycenterPlan`. -/
theorem isOptimalBarycenterPlan_def {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) :
    IsOptimalBarycenterPlan c lam ε ν η γ =
      (IsFeasibleBarycenterPlan ν γ ∧
        entropicBarycenterObj c lam ε ν η γ = entropicBarycenterValue c lam ε ν η) :=
  rfl

/-- A probability measure `μ ∈ 𝒫(Y)` is a fixed-reference entropy-regularized Wasserstein
barycenter when it is the common second marginal of an optimal tuple of transport plans. -/
@[expose] def IsEntropicBarycenter {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (μ : ProbabilityMeasure Y) : Prop :=
  ∃ γ, IsOptimalBarycenterPlan c lam ε ν η γ ∧ ∀ i, γ i ∈ couplingSet (ν i) μ

/-- Definitional unfolding of `MeasureTheory.IsEntropicBarycenter`. -/
theorem isEntropicBarycenter_def {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (μ : ProbabilityMeasure Y) :
    IsEntropicBarycenter c lam ε ν η μ =
      ∃ γ, IsOptimalBarycenterPlan c lam ε ν η γ ∧ ∀ i, γ i ∈ couplingSet (ν i) μ :=
  rfl

end EntropicBarycenterPrimal

/-! ### 4. Admissible Dual Potential Families -/

section AdmissiblePotentialsSection

/-- The class `𝒜_C` of admissible continuous potential families `(φ, ψ)` satisfying the
weighted zero-sum condition `∑ i, lam i * ψ i y = 0` for all `y ∈ Y`. -/
@[ext]
structure AdmissiblePotentials {ι : Type*} [Fintype ι] (X : ι → Type*) (Y : Type*)
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] (lam : ι → ℝ) where
  /-- Source continuous potentials `φᵢ ∈ C(Xᵢ, ℝ)`. -/
  phi : (i : ι) → C(X i, ℝ)
  /-- Target continuous potentials `ψᵢ ∈ C(Y, ℝ)`. -/
  psi : (i : ι) → C(Y, ℝ)
  /-- Weighted zero-sum constraint on the target potentials. -/
  sum_mul_psi : ∀ y, ∑ i, lam i * psi i y = 0

namespace AdmissiblePotentials

/-- The zero admissible potential family `(0, 0) ∈ 𝒜_C`. -/
@[expose] def zero {ι : Type*} [Fintype ι] (X : ι → Type*) (Y : Type*)
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] (lam : ι → ℝ) :
    AdmissiblePotentials X Y lam where
  phi _ := 0
  psi _ := 0
  sum_mul_psi _ := by simp

@[simp]
theorem zero_phi {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : ι → ℝ} (i : ι) :
    (zero X Y lam).phi i = 0 :=
  rfl

@[simp]
theorem zero_psi {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : ι → ℝ} (i : ι) :
    (zero X Y lam).psi i = 0 :=
  rfl

/-- Additive gauge shift `φᵢ ↦ φᵢ - aᵢ`, `ψᵢ ↦ ψᵢ + aᵢ` on admissible potentials when
`∑ i, lam i * a i = 0`. -/
@[expose] def gaugeShift {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : ι → ℝ}
    (pot : AdmissiblePotentials X Y lam) (a : ι → ℝ) (ha : ∑ i, lam i * a i = 0) :
    AdmissiblePotentials X Y lam where
  phi i := pot.phi i - ContinuousMap.const (X i) (a i)
  psi i := pot.psi i + ContinuousMap.const Y (a i)
  sum_mul_psi y := by
    simp only [add_apply, ContinuousMap.const_apply, mul_add,
      Finset.sum_add_distrib, pot.sum_mul_psi, ha, add_zero]

@[simp]
theorem gaugeShift_phi_apply {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : ι → ℝ}
    (pot : AdmissiblePotentials X Y lam) (a : ι → ℝ) (ha : ∑ i, lam i * a i = 0)
    (i : ι) (x : X i) :
    (pot.gaugeShift a ha).phi i x = pot.phi i x - a i :=
  rfl

@[simp]
theorem gaugeShift_psi_apply {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : ι → ℝ}
    (pot : AdmissiblePotentials X Y lam) (a : ι → ℝ) (ha : ∑ i, lam i * a i = 0)
    (i : ι) (y : Y) :
    (pot.gaugeShift a ha).psi i y = pot.psi i y + a i :=
  rfl

end AdmissiblePotentials

end AdmissiblePotentialsSection

/-! ### 5. Dual Functional, Entropic Transforms, Moduli, and Gibbs Densities -/

section DualAndTransforms

/-- The continuous dual functional `J_ε(φ, ψ)` on `AdmissiblePotentials X Y lam`. Intended for
compact Borel spaces (or integrable continuous potentials and Gibbs densities). -/
@[expose] def entropicBarycenterDual {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) : ℝ :=
  ∑ i, lam i *
    ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
      ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
        ∂((ν i).prod η : Measure (X i × Y)))

/-- Definitional unfolding of `MeasureTheory.entropicBarycenterDual`. -/
theorem entropicBarycenterDual_def {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) :
    entropicBarycenterDual c lam ε ν η pot =
      ∑ i, lam i *
        ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
          ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
            ∂((ν i).prod η : Measure (X i × Y))) :=
  rfl

/-- An admissible potential family `(φ*, ψ*) ∈ 𝒜_C` is a continuous dual maximizer when it
maximizes `entropicBarycenterDual` over `AdmissiblePotentials X Y lam` (intended for compact
Borel spaces where all continuous potentials and Gibbs densities are integrable). -/
@[expose] def IsContinuousEntropicDualMaximizer {ι : Type*} [Fintype ι]
    {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) : Prop :=
  ∀ pot' : AdmissiblePotentials X Y lam,
    entropicBarycenterDual c lam ε ν η pot' ≤ entropicBarycenterDual c lam ε ν η pot

/-- Definitional unfolding of `MeasureTheory.IsContinuousEntropicDualMaximizer`. -/
theorem isContinuousEntropicDualMaximizer_def {ι : Type*} [Fintype ι]
    {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) :
    IsContinuousEntropicDualMaximizer c lam ε ν η pot =
      ∀ pot' : AdmissiblePotentials X Y lam,
        entropicBarycenterDual c lam ε ν η pot' ≤ entropicBarycenterDual c lam ε ν η pot :=
  rfl

/-- Continuous log-sum-exp normalization `σ_ε(ψ) := ε log ∫_Y exp(ψ / ε) dη`. Intended for
compact Borel spaces (or measures for which `exp (ψ / ε)` is integrable). -/
@[expose] def entropicSoftMax {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) : ℝ :=
  ε * Real.log (∫ y, Real.exp (ψ y / ε) ∂(η : Measure Y))

/-- Definitional unfolding of `MeasureTheory.entropicSoftMax`. -/
theorem entropicSoftMax_def {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) :
    entropicSoftMax ε η ψ = ε * Real.log (∫ y, Real.exp (ψ y / ε) ∂(η : Measure Y)) :=
  rfl

private theorem continuous_integral_prod_of_compact {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B]
    (μ : ProbabilityMeasure B) {K : A × B → ℝ} (hK : Continuous K) :
    Continuous fun x : A ↦ ∫ y : B, K (x, y) ∂(μ : Measure B) := by
  have hprob : IsProbabilityMeasure (μ : Measure B) := μ.property
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hsub : {x₀} ×ˢ (univ : Set B) ⊆ {p : A × B | |K p - K (x₀, p.2)| < δ / 2} := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    simp only [mem_singleton_iff] at hx
    subst hx
    simp [half_pos hδ]
  have hopen : IsOpen {p : A × B | |K p - K (x₀, p.2)| < δ / 2} :=
    isOpen_lt (hK.sub (hK.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  obtain ⟨U, V, hU, _, hx₀U, hunivV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  filter_upwards [hU.mem_nhds (hx₀U rfl)] with x hx
  have hbd : ∀ y : B, ‖K (x, y) - K (x₀, y)‖ ≤ δ / 2 := fun y ↦ by
    have hmem : (x, y) ∈ U ×ˢ V := ⟨hx, hunivV (mem_univ y)⟩
    exact le_of_lt (hUV hmem)
  let cDiff : C(B, ℝ) :=
    ⟨fun y ↦ K (x, y) - K (x₀, y),
      (hK.comp (continuous_const.prodMk continuous_id)).sub
        (hK.comp (continuous_const.prodMk continuous_id))⟩
  let g : B →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact B ℝ cDiff
  have hg_norm : ‖g‖ ≤ δ / 2 := (BoundedContinuousFunction.norm_le (by positivity)).2 hbd
  have hint (z : A) : Integrable (fun y ↦ K (z, y)) (μ : Measure B) :=
    (ContinuousMap.equivBoundedOfCompact B ℝ
      ⟨fun y ↦ K (z, y), hK.comp (continuous_const.prodMk continuous_id)⟩).integrable
        (μ := (μ : Measure B))
  calc
    dist (∫ y, K (x, y) ∂(μ : Measure B)) (∫ y, K (x₀, y) ∂(μ : Measure B))
      = ‖∫ y, (K (x, y) - K (x₀, y)) ∂(μ : Measure B)‖ := by
          rw [Real.dist_eq, integral_sub (hint x) (hint x₀), Real.norm_eq_abs]
    _ = ‖∫ y, g y ∂(μ : Measure B)‖ := rfl
    _ ≤ ‖g‖ := g.norm_integral_le_norm (μ := (μ : Measure B))
    _ ≤ δ / 2 := hg_norm
    _ < δ := half_lt_self hδ

private theorem integral_exp_pos_of_compact {B : Type*}
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (μ : ProbabilityMeasure B) {f : B → ℝ} (hf : Continuous f) :
    0 < ∫ y : B, Real.exp (f y) ∂(μ : Measure B) :=
  let g : B →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact B ℝ ⟨fun y ↦ Real.exp (f y), hf.rexp⟩
  integral_exp_pos (g.integrable (μ := (μ : Measure B)))

/-- Source entropic `(c, ε)`-transform
`(𝒯 ψ)(x) := -ε log ∫_Y exp((ψ(y) - c(x, y)) / ε) dη(y)`. -/
def entropicSourceTransform {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) : C(A, ℝ) where
  toFun x := -ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y))
  continuous_toFun := by
    have hK : Continuous fun p : A × Y ↦ Real.exp ((ψ p.2 - c p) / ε) :=
      (((ψ.continuous.comp continuous_snd).sub c.continuous).div_const ε).rexp
    have hint : Continuous fun x : A ↦ ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) :=
      continuous_integral_prod_of_compact η hK
    refine continuous_const.mul (hint.log fun x ↦ ?_)
    have hslice : Continuous fun y : Y ↦ (ψ y - c (x, y)) / ε :=
      (ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε
    exact (integral_exp_pos_of_compact η hslice).ne'

/-- Pointwise evaluation of `MeasureTheory.entropicSourceTransform`. -/
@[simp]
theorem entropicSourceTransform_apply {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) (x : A) :
    entropicSourceTransform c ε η ψ x =
      -ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) := by
  rfl

/-- Reverse entropic `(c, ε)`-transform
`(𝒮 φ)(y) := -ε log ∫_A exp((φ(x) - c(x, y)) / ε) dν(x)`. -/
def entropicReverseTransform {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) : C(Y, ℝ) where
  toFun y := -ε * Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A))
  continuous_toFun := by
    have hK : Continuous fun p : Y × A ↦ Real.exp ((φ p.2 - c (p.2, p.1)) / ε) :=
      (((φ.continuous.comp continuous_snd).sub
        (c.continuous.comp (continuous_snd.prodMk continuous_fst))).div_const ε).rexp
    have hint : Continuous fun y : Y ↦ ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A) :=
      continuous_integral_prod_of_compact ν hK
    refine continuous_const.mul (hint.log fun y ↦ ?_)
    have hslice : Continuous fun x : A ↦ (φ x - c (x, y)) / ε :=
      (φ.continuous.sub (c.continuous.comp (continuous_id.prodMk continuous_const))).div_const ε
    exact (integral_exp_pos_of_compact ν hslice).ne'

/-- Pointwise evaluation of `MeasureTheory.entropicReverseTransform`. -/
@[simp]
theorem entropicReverseTransform_apply {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) :
    entropicReverseTransform c ε ν φ y =
      -ε * Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A)) := by
  rfl

/-- Barycentric target transform `ℬᵢ(φ) := 𝒮ᵢ φᵢ - ∑ j, lam j • 𝒮ⱼ φⱼ`. -/
@[expose] def entropicTargetTransform {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ)) (i : ι) : C(Y, ℝ) :=
  entropicReverseTransform (c i) ε (ν i) (φ i) -
    ∑ j, lam j • entropicReverseTransform (c j) ε (ν j) (φ j)

/-- Pointwise evaluation of `MeasureTheory.entropicTargetTransform`. -/
@[simp]
theorem entropicTargetTransform_apply {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ)) (i : ι) (y : Y) :
    entropicTargetTransform c lam ε ν φ i y =
      entropicReverseTransform (c i) ε (ν i) (φ i) y -
        ∑ j, lam j * entropicReverseTransform (c j) ε (ν j) (φ j) y := by
  simp [entropicTargetTransform]

/-- The barycentric target transform automatically satisfies the weighted zero-sum admissibility
condition whenever `∑ i, lam i = 1`. -/
theorem sum_mul_entropicTargetTransform_eq_zero {ι : Type*} [Fintype ι]
    {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : ι → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ))
    (hsum : ∑ i, lam i = 1) (y : Y) :
    ∑ i, lam i * entropicTargetTransform c lam ε ν φ i y = 0 := by
  simp only [entropicTargetTransform_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hsum, one_mul, sub_self]

/-- First-coordinate section continuity modulus `ω^A(x, x') := sup_{y ∈ Y} |c(x, y) - c(x', y)|`
of a continuous bivariate function `c : C(A × Y, ℝ)`. -/
@[expose] def sectionModulusFst {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (x x' : A) : ℝ :=
  sSup (range fun y : Y ↦ |c (x, y) - c (x', y)|)

/-- Definitional unfolding of `MeasureTheory.sectionModulusFst`. -/
theorem sectionModulusFst_def {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (x x' : A) :
    sectionModulusFst c x x' = sSup (range fun y : Y ↦ |c (x, y) - c (x', y)|) :=
  rfl

/-- Pointwise oscillation bound by `MeasureTheory.sectionModulusFst` when `Y` is compact. -/
theorem abs_sub_le_sectionModulusFst {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    (c : C(A × Y, ℝ)) (x x' : A) (y : Y) :
    |c (x, y) - c (x', y)| ≤ sectionModulusFst c x x' := by
  have hcont : Continuous fun z : Y ↦ |c (x, z) - c (x', z)| :=
    ((c.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (c.continuous.comp (continuous_const.prodMk continuous_id))).abs
  exact le_csSup (isCompact_range hcont).bddAbove (mem_range_self y)

/-- Second-coordinate section continuity modulus `ω^Y(y, y') := sup_{x ∈ A} |c(x, y) - c(x, y')|`
of a continuous bivariate function `c : C(A × Y, ℝ)`. -/
@[expose] def sectionModulusSnd {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y y' : Y) : ℝ :=
  sSup (range fun x : A ↦ |c (x, y) - c (x, y')|)

/-- Definitional unfolding of `MeasureTheory.sectionModulusSnd`. -/
theorem sectionModulusSnd_def {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y y' : Y) :
    sectionModulusSnd c y y' = sSup (range fun x : A ↦ |c (x, y) - c (x, y')|) :=
  rfl

/-- Pointwise oscillation bound by `MeasureTheory.sectionModulusSnd` when `A` is compact. -/
theorem abs_sub_le_sectionModulusSnd {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y y' : Y) (x : A) :
    |c (x, y) - c (x, y')| ≤ sectionModulusSnd c y y' := by
  have hcont : Continuous fun z : A ↦ |c (z, y) - c (z, y')| :=
    ((c.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (c.continuous.comp (continuous_id.prodMk continuous_const))).abs
  exact le_csSup (isCompact_range hcont).bddAbove (mem_range_self x)

/-- Gibbs exponent `(φ(x) + ψ(y) - c(x, y)) / ε`. -/
@[expose] def gibbsExponent {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) : ℝ :=
  (φ z.1 + ψ z.2 - c z) / ε

/-- Pointwise evaluation of `MeasureTheory.gibbsExponent`. -/
@[simp]
theorem gibbsExponent_apply {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) :
    gibbsExponent c ε φ ψ z = (φ z.1 + ψ z.2 - c z) / ε :=
  rfl

/-- Gibbs density `exp((φ(x) + ψ(y) - c(x, y)) / ε)`. -/
@[expose] def gibbsDensity {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) : ℝ :=
  Real.exp (gibbsExponent c ε φ ψ z)

/-- Pointwise evaluation of `MeasureTheory.gibbsDensity`. -/
@[simp]
theorem gibbsDensity_apply {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) :
    gibbsDensity c ε φ ψ z = Real.exp ((φ z.1 + ψ z.2 - c z) / ε) :=
  rfl

/-- Unnormalized measure with Gibbs density `exp((φ(x) + ψ(y) - c(x, y)) / ε)` relative to
`ξ`. -/
@[expose] def entropicGibbsMeasure {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A] [MeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ξ : ProbabilityMeasure (A × Y))
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) : Measure (A × Y) :=
  (ξ : Measure (A × Y)).withDensity fun z ↦ ENNReal.ofReal (gibbsDensity c ε φ ψ z)

/-- Definitional unfolding of `MeasureTheory.entropicGibbsMeasure`. -/
theorem entropicGibbsMeasure_def {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A] [MeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ξ : ProbabilityMeasure (A × Y))
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) :
    entropicGibbsMeasure c ε ξ φ ψ =
      (ξ : Measure (A × Y)).withDensity fun z ↦ ENNReal.ofReal (gibbsDensity c ε φ ψ z) :=
  rfl

/-- Target marginal integral `∫_A exp((φ(x) - c(x, y)) / ε) dν(x)`. -/
@[expose] def targetMarginalIntegral {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) : ℝ :=
  ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A)

/-- Definitional unfolding of `MeasureTheory.targetMarginalIntegral`. -/
theorem targetMarginalIntegral_def {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) :
    targetMarginalIntegral c ε ν φ y =
      ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A) :=
  rfl

end DualAndTransforms

/-! ### 6. Concrete Examples -/

section Examples

private def boolBinaryMeasure (p q : ℝ≥0) (hpq : p + q = 1) : ProbabilityMeasure Bool :=
  ⟨p • Measure.dirac true + q • Measure.dirac false, ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add, hpq, ENNReal.coe_one]⟩⟩

/-- Existence of a non-uniform full-support Borel probability measure on `Bool`. -/
theorem ProbabilityMeasure.exists_isFullSupport_bool :
    ∃ μ : ProbabilityMeasure Bool,
      μ.IsFullSupport ∧ (μ : Measure Bool) {true} ≠ (μ : Measure Bool) {false} := by
  let μ : ProbabilityMeasure Bool := boolBinaryMeasure (1 / 3) (2 / 3) (by norm_num)
  refine ⟨μ, ?_, ?_⟩
  · rw [ProbabilityMeasure.isFullSupport_iff, eq_univ_iff_forall]
    intro b
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hbU : b ∈ U := mem_of_mem_nhds hU
    have hb_ne : (μ : Measure Bool) {b} ≠ 0 := by
      cases b <;> simp [μ, boolBinaryMeasure, ENNReal.smul_def]
    exact pos_iff_ne_zero.mpr fun hU0 ↦
      hb_ne (measure_mono_null (singleton_subset_iff.mpr hbU) hU0)
  · have ht : (μ : Measure Bool) {true} = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      simp [μ, boolBinaryMeasure, ENNReal.smul_def]
    have hf : (μ : Measure Bool) {false} = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      simp [μ, boolBinaryMeasure, ENNReal.smul_def]
    rw [ht, hf]
    intro h
    have h' := congrArg ENNReal.toReal h
    norm_num at h'

/-- Existence of a non-product feasible barycenter plan tuple on `Bool` for a positive-mass
probability measure. -/
theorem exists_nontrivial_feasibleBarycenterPlan_bool :
    ∃ (ν : Fin 2 → ProbabilityMeasure Bool) (γ : Fin 2 → ProbabilityMeasure (Bool × Bool)),
      IsFeasibleBarycenterPlan ν γ ∧
      ∀ η : ProbabilityMeasure Bool, γ 0 ≠ (ν 0).prod η := by
  let μ : ProbabilityMeasure Bool := boolBinaryMeasure (1 / 2) (1 / 2) (by norm_num)
  let γ0 : ProbabilityMeasure (Bool × Bool) := ⟨(μ : Measure Bool).diagonalCoupling, inferInstance⟩
  refine ⟨fun _ ↦ μ, fun _ ↦ γ0, ⟨μ, fun _ ↦ Measure.isCoupling_diagonalCoupling _⟩, fun η h ↦ ?_⟩
  have hη : (η : Measure Bool) = (μ : Measure Bool) := by
    have hsnd := congrArg (fun p : ProbabilityMeasure (Bool × Bool) ↦
      (p : Measure (Bool × Bool)).snd) h
    have h1 : (γ0 : Measure (Bool × Bool)).snd = (μ : Measure Bool) :=
      (Measure.isCoupling_diagonalCoupling (μ : Measure Bool)).snd_eq
    have h2 : ((μ.prod η : ProbabilityMeasure (Bool × Bool)) : Measure (Bool × Bool)).snd =
        (η : Measure Bool) := by
      rw [ProbabilityMeasure.toMeasure_prod]
      exact (TauCeti.isCoupling_prod (μ : Measure Bool) (η : Measure Bool)).snd_eq
    rw [h1, h2] at hsnd
    exact hsnd.symm
  have hmem := congrArg (fun p : ProbabilityMeasure (Bool × Bool) ↦ (p : Measure (Bool × Bool))
    {(true, false)}) h
  have hdiag : (γ0 : Measure (Bool × Bool)) {(true, false)} = 0 := by
    change (μ : Measure Bool).diagonalCoupling {(true, false)} = 0
    rw [Measure.diagonalCoupling_apply _ (MeasurableSet.singleton _)]
    simp
  have hprod : ((μ.prod η : ProbabilityMeasure (Bool × Bool)) : Measure (Bool × Bool))
      {(true, false)} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ProbabilityMeasure.toMeasure_prod, hη, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [μ, boolBinaryMeasure, ENNReal.smul_def]
  rw [hdiag, hprod] at hmem
  have h' := congrArg ENNReal.toReal hmem
  norm_num at h'

/-- Existence of a nontrivial `AdmissiblePotentials` family on `Fin 2` with distinct positive
weights and a nontrivial additive `gaugeShift`. -/
theorem AdmissiblePotentials.exists_nontrivial_fin_two :
    ∃ (lam : Fin 2 → ℝ) (pot : AdmissiblePotentials (fun _ : Fin 2 ↦ Bool) Bool lam)
      (a : Fin 2 → ℝ) (ha : ∑ i, lam i * a i = 0),
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ lam 0 ≠ lam 1 ∧
      pot ≠ zero _ _ lam ∧ pot.gaugeShift a ha ≠ pot := by
  let lam : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let phi : Fin 2 → C(Bool, ℝ) := ![⟨fun b ↦ cond b 1 0, continuous_of_discreteTopology⟩,
    ⟨fun b ↦ cond b 0 2, continuous_of_discreteTopology⟩]
  let psi : Fin 2 → C(Bool, ℝ) := ![⟨fun b ↦ cond b 2 0, continuous_of_discreteTopology⟩,
    ⟨fun b ↦ cond b (-1) 0, continuous_of_discreteTopology⟩]
  have hsum_psi : ∀ y : Bool, ∑ i : Fin 2, lam i * psi i y = 0 := by
    intro y
    cases y <;> simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, ContinuousMap.coe_mk, Bool.cond_false, Bool.cond_true, lam, psi] <;>
      norm_num
  let pot : AdmissiblePotentials (fun _ : Fin 2 ↦ Bool) Bool lam := ⟨phi, psi, hsum_psi⟩
  let a : Fin 2 → ℝ := ![2, -1]
  have ha : ∑ i : Fin 2, lam i * a i = 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, lam, a]
    norm_num
  refine ⟨lam, pot, a, ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [lam]
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, lam]
    norm_num
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, lam]
    norm_num
  · intro h
    have h0 := congrArg (fun q : AdmissiblePotentials (fun _ : Fin 2 ↦ Bool) Bool lam ↦
      q.phi 0 true) h
    simp [pot, phi] at h0
  · intro h
    have h0 := congrArg (fun q : AdmissiblePotentials (fun _ : Fin 2 ↦ Bool) Bool lam ↦
      q.psi 0 false) h
    simp [pot, psi, a] at h0

end Examples

end MeasureTheory
