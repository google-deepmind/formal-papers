/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Instances.Rat

/-!
# Topological Spread, Topological Independence, and Separated Sequences

This module defines the topological *spread* $s(X)$
(`PaperLib.TopologicalSpace.topologicalSpread`), the topological *independence* $\mathrm{ind}(X)$
(`PaperLib.TopologicalSpace.topologicalIndependence`), *right-separated* topological spaces
(`PaperLib.TopologicalSpace.IsRightSeparatedSpace`), and *left-* and *right-separated* indexed
sequences (`PaperLib.TopologicalSpace.IsLeftSeparatedSeq`,
`PaperLib.TopologicalSpace.IsRightSeparatedSeq`).

For spread and topological independence, it provides explicit `BddAbove` and `Nonempty` guards on
the defining cardinal sets, threshold characterizations, empty-space characterizations, monotonicity
under topological embeddings and continuous surjections, homeomorphism invariance, the cellularity
inequality $c(X) \le s(X)$, the infinite Hausdorff lower bound $\aleph_0 \le s(X)$, and the
independence inequality $\mathrm{ind}(X) \le s(X)$ for arbitrary topological spaces. Right-separated
spaces are formulated over arbitrary ordinals $\alpha$ in universe `u` (equivalently, well-orderings
with open initial segments), covering all discrete spaces, well-ordered LOTS such as $\omega + 1$,
and excluding spaces without isolated points such as $\mathbb{Q}$. Left- and right-separated
sequences are developed over general binary relations, preorders, and linear orders together with
domain-authentic positive and negative witnesses on $\mathbb{N}$.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.TopologicalSpace.topologicalSpread`,
  `PaperLib.TopologicalSpace.topologicalSpread_le_iff`,
  `PaperLib.Topology.IsEmbedding.topologicalSpread_le`,
  `PaperLib.Homeomorph.topologicalSpread_eq`,
  `PaperLib.TopologicalSpace.cellularity_le_topologicalSpread`,
  `PaperLib.TopologicalSpace.aleph0_le_topologicalSpread`: the spread $s(X)$ of a topological
  space $X$ and its threshold, embedding, homeomorphism, cellularity, and infinite Hausdorff
  bounds.
- `PaperLib.TopologicalSpace.topologicalIndependence`,
  `PaperLib.TopologicalSpace.topologicalIndependence_le_iff`,
  `PaperLib.TopologicalSpace.topologicalIndependence_le_of_continuous_surjective`,
  `PaperLib.Homeomorph.topologicalIndependence_eq`,
  `PaperLib.TopologicalSpace.topologicalIndependence_le_topologicalSpread`: the topological
  independence $\mathrm{ind}(X)$ via continuous surjections onto Tychonoff cubes $[0, 1]^\kappa$
  and the general inequality $\mathrm{ind}(X) \le s(X)$.
- `PaperLib.TopologicalSpace.IsRightSeparatedSpace`,
  `PaperLib.Homeomorph.isRightSeparatedSpace_iff`,
  `PaperLib.TopologicalSpace.isRightSeparatedSpace_iff_exists_isRightSeparatedSeq`,
  `PaperLib.TopologicalSpace.IsRightSeparatedSpace.exists_isOpen_singleton`,
  `PaperLib.TopologicalSpace.IsRightSeparatedSpace.of_discreteTopology`,
  `PaperLib.TopologicalSpace.IsRightSeparatedSpace.of_wellFoundedLT_orderTopology`,
  `PaperLib.TopologicalSpace.isRightSeparatedSpace_omega_add_one`,
  `PaperLib.TopologicalSpace.isRightSeparatedSpace_bool`,
  `PaperLib.TopologicalSpace.isRightSeparatedSpace_nat`,
  `PaperLib.TopologicalSpace.not_isRightSeparatedSpace_rat`: right-separated spaces over arbitrary
  ordinals, isolated-point obstruction, homeomorphism invariance, discrete and well-ordered LOTS
  criteria, and witnesses on `Bool`, $\mathbb{N}$, $\omega + 1$, and $\mathbb{Q}$.
- `PaperLib.TopologicalSpace.IsLeftSeparatedSeq`, `PaperLib.TopologicalSpace.IsRightSeparatedSeq`,
  `PaperLib.TopologicalSpace.isLeftSeparatedSeq_iff_notMem_closure_Iio`,
  `PaperLib.TopologicalSpace.isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual`,
  `PaperLib.TopologicalSpace.IsLeftSeparatedSeq.injective`,
  `PaperLib.TopologicalSpace.IsRightSeparatedSeq.injective`,
  `PaperLib.Topology.IsInducing.isLeftSeparatedSeq_comp_iff`,
  `PaperLib.Topology.IsInducing.isRightSeparatedSeq_comp_iff`: left- and right-separated indexed
  sequences, closure and order-dual characterizations, injectivity on linear orders, pullback along
  strictly monotone and inducing maps, and witnesses on $\mathbb{N}$.
-/

public section

open Cardinal Ordinal Set Topology

namespace PaperLib

namespace TopologicalSpace

section Spread

universe u

/-- The *spread* $s(X)$ of a topological space $X$ is the supremum of the cardinalities of discrete
subspaces of $X$. -/
@[expose]
noncomputable def topologicalSpread (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {#Y | (Y : Set X) (_ : DiscreteTopology ↥Y)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.topologicalSpread`. -/
lemma topologicalSpread_def (X : Type u) [TopologicalSpace X] :
    topologicalSpread X = sSup {#Y | (Y : Set X) (_ : DiscreteTopology ↥Y)} :=
  rfl

/-- For any topological space $X$, the defining set of cardinalities of discrete subspaces for
`PaperLib.TopologicalSpace.topologicalSpread` is bounded above by $\#X$. -/
theorem bddAbove_topologicalSpread_set (X : Type u) [TopologicalSpace X] :
    BddAbove {#S | (S : Set X) (_ : DiscreteTopology ↥S)} := by
  refine ⟨#X, ?_⟩
  rintro κ ⟨S, -, rfl⟩
  exact mk_set_le S

/-- For any topological space $X$, the defining set of cardinalities of discrete subspaces for
`PaperLib.TopologicalSpace.topologicalSpread` is nonempty (witnessed by $\emptyset$). -/
theorem nonempty_topologicalSpread_set (X : Type u) [TopologicalSpace X] :
    {#S | (S : Set X) (_ : DiscreteTopology ↥S)}.Nonempty :=
  ⟨#(∅ : Set X), ∅, inferInstance, rfl⟩

/-- In a topological space $X$, every discrete subspace $S \subseteq X$ satisfies $\#S \le s(X)$. -/
theorem card_le_topologicalSpread_of_discreteTopology {X : Type u} [TopologicalSpace X]
    {S : Set X} (hS : DiscreteTopology ↥S) : #S ≤ topologicalSpread X :=
  le_csSup (bddAbove_topologicalSpread_set X) ⟨S, hS, rfl⟩

/-- Threshold characterization of `PaperLib.TopologicalSpace.topologicalSpread`: for a topological
space $X$ and cardinal $\kappa$, $s(X) \le \kappa$ if and only if every discrete subspace
$S \subseteq X$ has cardinality at most $\kappa$. -/
theorem topologicalSpread_le_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    topologicalSpread X ≤ κ ↔ ∀ S : Set X, DiscreteTopology ↥S → #S ≤ κ := by
  rw [topologicalSpread_def, csSup_le_iff (bddAbove_topologicalSpread_set X)
    (nonempty_topologicalSpread_set X)]
  exact ⟨fun h S hS ↦ h #S ⟨S, hS, rfl⟩, by rintro h c ⟨S, hS, rfl⟩; exact h S hS⟩

/-- In an empty topological space $X$, the spread $s(X)$ is $0$. -/
@[simp, grind =]
theorem topologicalSpread_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    topologicalSpread X = 0 := by
  refine nonpos_iff_eq_zero.mp (topologicalSpread_le_iff.mpr ?_)
  rintro S -
  rw [Set.eq_empty_of_isEmpty S]
  simp

/-- For a topological space $X$, the spread $s(X)$ equals $0$ if and only if $X$ is empty. -/
@[simp, grind =]
theorem topologicalSpread_eq_zero_iff (X : Type u) [TopologicalSpace X] :
    topologicalSpread X = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun hE ↦ @topologicalSpread_of_isEmpty X _ hE⟩
  have h1 : (1 : Cardinal.{u}) ≤ 0 := by
    simpa using (card_le_topologicalSpread_of_discreteTopology (S := ({x} : Set X))
      inferInstance).trans_eq h
  exact not_le_of_gt zero_lt_one h1

/-- A subspace $S$ of a topological space $Z$ carries the discrete topology if and only if every
point $x \in S$ admits an open neighborhood $U$ in $Z$ satisfying $U \cap S \subseteq \{x\}$. -/
theorem discreteTopology_subtype_iff_exists_isOpen {Z : Type*} [TopologicalSpace Z] {S : Set Z} :
    DiscreteTopology ↥S ↔ ∀ x : ↥S, ∃ U : Set Z, IsOpen U ∧ x.val ∈ U ∧ U ∩ S ⊆ {x.val} := by
  rw [discreteTopology_iff_isOpen_singleton]
  refine forall_congr' fun x ↦ ?_
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨U, hUo, hUeq⟩
    have hxU : x.val ∈ U := by
      have hx : x ∈ (Subtype.val ⁻¹' U : Set ↥S) := hUeq ▸ Set.mem_singleton x
      exact hx
    refine ⟨U, hUo, hxU, fun y ⟨hyU, hyS⟩ ↦ ?_⟩
    have hy : (⟨y, hyS⟩ : ↥S) ∈ ({x} : Set ↥S) := hUeq ▸ hyU
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hy)
  · rintro ⟨U, hUo, hxU, hUS⟩
    refine ⟨U, hUo, Set.Subset.antisymm (fun y hyU ↦ ?_) ?_⟩
    · exact Subtype.ext (Set.mem_singleton_iff.mp (hUS ⟨hyU, y.property⟩))
    · rintro y hy
      rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hxU

end Spread

end TopologicalSpace

namespace Topology.IsEmbedding

universe u

/-- Monotonicity of `PaperLib.TopologicalSpace.topologicalSpread` under topological embeddings: if
$f : X \to Y$ is a topological embedding between spaces in the same universe, $s(X) \le s(Y)$. -/
theorem topologicalSpread_le {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : _root_.Topology.IsEmbedding f) :
    TopologicalSpace.topologicalSpread X ≤ TopologicalSpace.topologicalSpread Y := by
  rw [TopologicalSpace.topologicalSpread_le_iff]
  intro S hS
  have hemb : _root_.Topology.IsEmbedding (fun x : ↥S ↦ f x.val) :=
    hf.comp _root_.Topology.IsEmbedding.subtypeVal
  have hrange : Set.range (fun x : ↥S ↦ f x.val) = f '' S := by ext y; simp
  let hhomeo : ↥S ≃ₜ ↥(f '' S) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hdisc : DiscreteTopology ↥(f '' S) := hhomeo.discreteTopology_iff.mp hS
  rw [Cardinal.mk_congr hhomeo.toEquiv]
  exact TopologicalSpace.card_le_topologicalSpread_of_discreteTopology hdisc

end Topology.IsEmbedding

namespace Homeomorph

universe u

/-- Homeomorphic topological spaces in the same universe have equal topological spread. -/
theorem topologicalSpread_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    TopologicalSpace.topologicalSpread X = TopologicalSpace.topologicalSpread Y :=
  le_antisymm (Topology.IsEmbedding.topologicalSpread_le e.isEmbedding)
    (Topology.IsEmbedding.topologicalSpread_le e.symm.isEmbedding)

end Homeomorph

namespace TopologicalSpace

section SpreadCont

universe u

/-- Subspace monotonicity of spread: for any subset $S \subseteq X$, $s(S) \le s(X)$. -/
theorem topologicalSpread_subtype_le (X : Type u) [TopologicalSpace X] (S : Set X) :
    topologicalSpread ↥S ≤ topologicalSpread X :=
  PaperLib.Topology.IsEmbedding.topologicalSpread_le _root_.Topology.IsEmbedding.subtypeVal

/-- The spread of a discrete topological space $X$ equals its cardinality $\#X$. -/
theorem topologicalSpread_eq_card_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : topologicalSpread X = #X := by
  refine le_antisymm (topologicalSpread_le_iff.mpr fun S _ ↦ mk_set_le S) ?_
  simpa using card_le_topologicalSpread_of_discreteTopology (S := (Set.univ : Set X)) inferInstance

/-- For any topological space $X$, the cellularity is at most the spread: $c(X) \le s(X)$. -/
theorem cellularity_le_topologicalSpread (X : Type u) [TopologicalSpace X] :
    _root_.TopologicalSpace.cellularity X ≤ topologicalSpread X := by
  rw [_root_.TopologicalSpace.cellularity_def X]
  refine csSup_le (_root_.TopologicalSpace.nonempty_cellularity_set X) ?_
  rintro κ ⟨C, hC, rfl⟩
  choose f hf using fun U : ↥C ↦ hC.nonempty U.property
  have hfinj : Function.Injective f := fun U₁ U₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp
      (hC.pairwiseDisjoint U₁.property U₂.property (Subtype.coe_ne_coe.mpr hne)) (hf U₁)
          (heq ▸ hf U₂)
  have hdisc : DiscreteTopology ↥(Set.range f) := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨x, U, rfl⟩
    refine ⟨U.val, hC.isOpen U.property, hf U, ?_⟩
    rintro y ⟨hyU, V, rfl⟩
    by_cases hUV : V = U
    · subst hUV; rfl
    · exact False.elim (Set.disjoint_left.mp
        (hC.pairwiseDisjoint U.property V.property (Subtype.coe_ne_coe.mpr (Ne.symm hUV))) hyU
            (hf V))
  rw [← Cardinal.mk_range_eq f hfinj]
  exact card_le_topologicalSpread_of_discreteTopology hdisc

/-- Every infinite Hausdorff space $X$ has infinite spread: $\aleph_0 \le s(X)$. -/
theorem aleph0_le_topologicalSpread (X : Type u) [TopologicalSpace X] [T2Space X] [Infinite X] :
    Cardinal.aleph0 ≤ topologicalSpread X := by
  refine Cardinal.aleph0_le.mpr fun n ↦ ?_
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X n
  have hfin : Finite ↥(s : Set X) := s.finite_toSet.to_subtype
  have hdisc : DiscreteTopology ↥(s : Set X) := @Finite.instDiscreteTopology _ _ _ hfin
  have hcard : #(s : Set X) = (n : Cardinal.{u}) :=
    Cardinal.mk_set_eq_nat_iff_finset.mpr ⟨s, rfl, hs⟩
  exact hcard ▸ card_le_topologicalSpread_of_discreteTopology hdisc

end SpreadCont

section Independence

universe u

/-- The *topological independence* $\mathrm{ind}(X)$ of a topological space $X$ in universe $u$ is
the supremum of cardinalities $\#\kappa$ over all types $\kappa$ in universe $u$ admitting a
continuous surjection $\varphi : X \to (\kappa \to [0, 1])$. -/
@[expose]
noncomputable def topologicalIndependence (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {#κ | (κ : Type u) (_ : ∃ φ : X → (κ → Set.Icc (0 : ℝ) 1),
    Continuous φ ∧ Function.Surjective φ)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.topologicalIndependence`. -/
lemma topologicalIndependence_def (X : Type u) [TopologicalSpace X] :
    topologicalIndependence X =
      sSup {#κ | (κ : Type u) (_ : ∃ φ : X → (κ → Set.Icc (0 : ℝ) 1),
        Continuous φ ∧ Function.Surjective φ)} :=
  rfl

private lemma exists_injective_discreteTopology_range_of_surjective {X κ : Type u}
    [TopologicalSpace X] {φ : X → (κ → Set.Icc (0 : ℝ) 1)} (hcont : Continuous φ)
    (hsurj : Function.Surjective φ) :
    ∃ g : κ → X, Function.Injective g ∧ DiscreteTopology ↥(Set.range g) := by
  classical
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let e : κ → (κ → Set.Icc (0 : ℝ) 1) := fun i j ↦ if j = i then z1 else z0
  choose g hg using fun i : κ ↦ hsurj (e i)
  have hginj : Function.Injective g := by
    intro i₁ i₂ heq
    by_contra hne
    have h1 := congrFun (hg i₁) i₁
    have h2 := congrFun (heq ▸ hg i₂) i₁
    rw [h1] at h2
    simp only [e, ↓reduceIte, hne, z0, z1] at h2
    exact one_ne_zero (congrArg Subtype.val h2)
  have hdisc : DiscreteTopology ↥(Set.range g) := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨x, i, rfl⟩
    let U : Set X := {y : X | (1 / 2 : ℝ) < ((φ y i) : ℝ)}
    have hUo : IsOpen U :=
      isOpen_lt continuous_const (continuous_subtypeVal.comp ((continuous_apply i).comp hcont))
    have hgiU : g i ∈ U := by
      simp only [U, Set.mem_ofPred_eq, hg i, e, ↓reduceIte, z1]
      norm_num
    refine ⟨U, hUo, hgiU, ?_⟩
    rintro y ⟨hyU, j, rfl⟩
    by_cases hji : j = i
    · subst hji; rfl
    · have hne : i ≠ j := Ne.symm hji
      simp only [U, Set.mem_ofPred_eq, hg j, e, hne, ↓reduceIte, z0] at hyU
      norm_num at hyU
  exact ⟨g, hginj, hdisc⟩

/-- For any topological space $X$, the defining set of cardinalities for
`PaperLib.TopologicalSpace.topologicalIndependence` is bounded above by $\#X$. -/
theorem bddAbove_topologicalIndependence_set (X : Type u) [TopologicalSpace X] :
    BddAbove {#κ | (κ : Type u) (_ : ∃ φ : X → (κ → Set.Icc (0 : ℝ) 1),
      Continuous φ ∧ Function.Surjective φ)} := by
  refine ⟨#X, ?_⟩
  rintro c ⟨κ, ⟨φ, hcont, hsurj⟩, rfl⟩
  obtain ⟨g, hginj, -⟩ := exists_injective_discreteTopology_range_of_surjective hcont hsurj
  exact Cardinal.mk_le_of_injective hginj

/-- For any nonempty topological space $X$, the defining set of cardinalities for
`PaperLib.TopologicalSpace.topologicalIndependence` is nonempty (witnessed by
$\kappa = \mathrm{PEmpty}$). -/
theorem nonempty_topologicalIndependence_set (X : Type u) [TopologicalSpace X] [Nonempty X] :
    {#κ | (κ : Type u) (_ : ∃ φ : X → (κ → Set.Icc (0 : ℝ) 1),
      Continuous φ ∧ Function.Surjective φ)}.Nonempty := by
  refine ⟨#PEmpty.{u + 1}, PEmpty.{u + 1}, ⟨fun _ i ↦ PEmpty.elim i,
    continuous_pi fun i ↦ PEmpty.elim i, fun f ↦ ?_⟩, rfl⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨x₀, funext fun i ↦ PEmpty.elim i⟩

/-- If $\varphi : X \to (\kappa \to [0, 1])$ is a continuous surjection from a topological space
$X$, then $\#\kappa \le \mathrm{ind}(X)$. -/
theorem card_le_topologicalIndependence_of_surjective {X κ : Type u} [TopologicalSpace X]
    {φ : X → (κ → Set.Icc (0 : ℝ) 1)} (hcont : Continuous φ) (hsurj : Function.Surjective φ) :
    #κ ≤ topologicalIndependence X :=
  le_csSup (bddAbove_topologicalIndependence_set X) ⟨κ, ⟨φ, hcont, hsurj⟩, rfl⟩

/-- In an empty topological space $X$, the topological independence $\mathrm{ind}(X)$ is $0$. -/
@[simp, grind =]
theorem topologicalIndependence_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    topologicalIndependence X = 0 := by
  have hemp : {#κ | (κ : Type u) (_ : ∃ φ : X → (κ → Set.Icc (0 : ℝ) 1),
      Continuous φ ∧ Function.Surjective φ)} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro κ ⟨φ, -, hsurj⟩ -
    obtain ⟨x, -⟩ := hsurj (fun _ ↦ ⟨0, le_rfl, zero_le_one⟩)
    exact isEmptyElim x
  rw [topologicalIndependence_def, hemp]
  simp

/-- Threshold characterization of `PaperLib.TopologicalSpace.topologicalIndependence`: for a
topological space $X$ and cardinal $\mu$, $\mathrm{ind}(X) \le \mu$ if and only if every
continuous surjection $\varphi : X \to (\kappa \to [0, 1])$ satisfies $\#\kappa \le \mu$. -/
theorem topologicalIndependence_le_iff {X : Type u} [TopologicalSpace X] {μ : Cardinal.{u}} :
    topologicalIndependence X ≤ μ ↔
      ∀ (κ : Type u) (φ : X → (κ → Set.Icc (0 : ℝ) 1)),
        Continuous φ → Function.Surjective φ → #κ ≤ μ := by
  constructor
  · intro h κ φ hcont hsurj
    exact (card_le_topologicalIndependence_of_surjective hcont hsurj).trans h
  · intro h
    by_cases hne : Nonempty X
    · rw [topologicalIndependence_def, csSup_le_iff (bddAbove_topologicalIndependence_set X)
        (@nonempty_topologicalIndependence_set X _ hne)]
      rintro c ⟨κ, ⟨φ, hcont, hsurj⟩, rfl⟩
      exact h κ φ hcont hsurj
    · have hE : IsEmpty X := not_nonempty_iff.mp hne
      rw [@topologicalIndependence_of_isEmpty X _ hE]
      exact zero_le

/-- Monotonicity of `PaperLib.TopologicalSpace.topologicalIndependence` under continuous
surjections: if $f : X \to Y$ is a continuous surjection between spaces in the same universe,
$\mathrm{ind}(Y) \le \mathrm{ind}(X)$. -/
theorem topologicalIndependence_le_of_continuous_surjective {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hcont : Continuous f) (hsurj : Function.Surjective f) :
    topologicalIndependence Y ≤ topologicalIndependence X := by
  rw [topologicalIndependence_le_iff]
  intro κ φ hφc hφs
  exact card_le_topologicalIndependence_of_surjective (hφc.comp hcont) (hφs.comp hsurj)

/-- For any topological space $X$, the topological independence is at most the spread:
$\mathrm{ind}(X) \le s(X)$. -/
theorem topologicalIndependence_le_topologicalSpread (X : Type u) [TopologicalSpace X] :
    topologicalIndependence X ≤ topologicalSpread X := by
  rw [topologicalIndependence_le_iff]
  intro κ φ hcont hsurj
  obtain ⟨g, hginj, hdisc⟩ := exists_injective_discreteTopology_range_of_surjective hcont hsurj
  rw [← Cardinal.mk_range_eq g hginj]
  exact card_le_topologicalSpread_of_discreteTopology hdisc

end Independence

end TopologicalSpace

namespace Homeomorph

universe u

/-- Homeomorphic topological spaces in the same universe have equal topological independence. -/
theorem topologicalIndependence_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    TopologicalSpace.topologicalIndependence X = TopologicalSpace.topologicalIndependence Y :=
  le_antisymm
    (TopologicalSpace.topologicalIndependence_le_of_continuous_surjective
      e.symm.continuous e.symm.surjective)
    (TopologicalSpace.topologicalIndependence_le_of_continuous_surjective
      e.continuous e.surjective)

end Homeomorph

namespace TopologicalSpace

section SeparatedSequences

/-- An indexed family $x : \iota \to X$ in a topological space $X$ over a type $\iota$ equipped with
$<$ is a *left-separated sequence* if there exist open neighborhoods $U_i$ of $x_i$ in $X$ such that
$x_i \notin U_j$ whenever $i < j$. -/
@[expose]
def IsLeftSeparatedSeq {ι X : Type*} [LT ι] [TopologicalSpace X] (x : ι → X) : Prop :=
  ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ ∀ ⦃i j⦄, i < j → x i ∉ U j

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsLeftSeparatedSeq`. -/
lemma isLeftSeparatedSeq_iff {ι X : Type*} [LT ι] [TopologicalSpace X] {x : ι → X} :
    IsLeftSeparatedSeq x ↔
      ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ ∀ ⦃i j⦄, i < j → x i ∉ U j :=
  Iff.rfl

/-- An indexed family $x : \iota \to X$ in a topological space $X$ over a type $\iota$ equipped with
$<$ is a *right-separated sequence* if there exist open neighborhoods $U_i$ of $x_i$ in $X$ such
that $x_j \notin U_i$ whenever $i < j$. -/
@[expose]
def IsRightSeparatedSeq {ι X : Type*} [LT ι] [TopologicalSpace X] (x : ι → X) : Prop :=
  ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ ∀ ⦃i j⦄, i < j → x j ∉ U i

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsRightSeparatedSeq`. -/
lemma isRightSeparatedSeq_iff {ι X : Type*} [LT ι] [TopologicalSpace X] {x : ι → X} :
    IsRightSeparatedSeq x ↔
      ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ ∀ ⦃i j⦄, i < j → x j ∉ U i :=
  Iff.rfl

/-- Closure characterization of `PaperLib.TopologicalSpace.IsLeftSeparatedSeq` over a preorder
$\iota$: a family $x : \iota \to X$ in a topological space $X$ is left-separated if and only if
$x_j \notin \overline{\{x_i \mid i < j\}}$ for every $j \in \iota$. -/
theorem isLeftSeparatedSeq_iff_notMem_closure_Iio {ι X : Type*} [Preorder ι] [TopologicalSpace X]
    {x : ι → X} : IsLeftSeparatedSeq x ↔ ∀ j : ι, x j ∉ closure (x '' Set.Iio j) := by
  constructor
  · rintro ⟨U, hU, hsep⟩ j hmem
    obtain ⟨y, hyU, hyIio⟩ := mem_closure_iff.mp hmem (U j) (hU j).1 (hU j).2
    rcases hyIio with ⟨i, hij, rfl⟩
    exact hsep hij hyU
  · intro h
    refine ⟨fun j ↦ (closure (x '' Set.Iio j))ᶜ,
      fun j ↦ ⟨isClosed_closure.isOpen_compl, h j⟩, fun i j hij hmem ↦ ?_⟩
    exact hmem (subset_closure ⟨i, hij, rfl⟩)

/-- Every left-separated sequence in a topological space $X$ indexed by a linear order $\iota$ is
injective. -/
theorem IsLeftSeparatedSeq.injective {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {x : ι → X} (hx : IsLeftSeparatedSeq x) : Function.Injective x := by
  obtain ⟨U, hU, hsep⟩ := hx
  intro i j heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hsep hlt (heq ▸ (hU j).2))
  · rfl
  · exact False.elim (hsep hgt (heq.symm ▸ (hU i).2))

/-- Order-dual symmetry between right-separated and left-separated sequences: an indexed family
$x : \iota \to X$ is right-separated if and only if
$x \circ \mathrm{OrderDual.ofDual} : \iota^{\mathrm{od}} \to X$ is left-separated. -/
theorem isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual {ι X : Type*} [LT ι]
    [TopologicalSpace X] {x : ι → X} :
    IsRightSeparatedSeq x ↔ IsLeftSeparatedSeq (x ∘ OrderDual.ofDual) := by
  constructor
  · rintro ⟨U, hU, hsep⟩
    exact ⟨fun i ↦ U (OrderDual.ofDual i), fun i ↦ hU (OrderDual.ofDual i),
      fun i j hij ↦ hsep hij⟩
  · rintro ⟨U, hU, hsep⟩
    exact ⟨fun i ↦ U (OrderDual.toDual i), fun i ↦ hU (OrderDual.toDual i),
      fun i j hij ↦ hsep (OrderDual.toDual_lt_toDual.mpr hij)⟩

/-- Every right-separated sequence in a topological space $X$ indexed by a linear order $\iota$ is
injective. -/
theorem IsRightSeparatedSeq.injective {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {x : ι → X} (hx : IsRightSeparatedSeq x) : Function.Injective x := fun _ _ heq ↦
  OrderDual.toDual.injective
    ((isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual.mp hx).injective heq)

/-- Pulling back a left-separated sequence along a strictly monotone map between preorders yields
a left-separated sequence. -/
theorem IsLeftSeparatedSeq.comp_strictMono {κ ι X : Type*} [Preorder κ] [Preorder ι]
    [TopologicalSpace X] {x : ι → X} {g : κ → ι} (hx : IsLeftSeparatedSeq x)
    (hg : StrictMono g) : IsLeftSeparatedSeq (x ∘ g) := by
  obtain ⟨U, hU, hsep⟩ := hx
  exact ⟨fun a ↦ U (g a), fun a ↦ hU (g a), fun a b hab ↦ hsep (hg hab)⟩

/-- Pulling back a right-separated sequence along a strictly monotone map between preorders yields
a right-separated sequence. -/
theorem IsRightSeparatedSeq.comp_strictMono {κ ι X : Type*} [Preorder κ] [Preorder ι]
    [TopologicalSpace X] {x : ι → X} {g : κ → ι} (hx : IsRightSeparatedSeq x)
    (hg : StrictMono g) : IsRightSeparatedSeq (x ∘ g) :=
  isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual.mpr
    ((isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual.mp hx).comp_strictMono hg.dual)

end SeparatedSequences

end TopologicalSpace

namespace Topology.IsInducing

/-- `PaperLib.TopologicalSpace.IsLeftSeparatedSeq` is preserved in both directions under
composition with a topological inducing map $f : X \to Y$. -/
theorem isLeftSeparatedSeq_comp_iff {ι X Y : Type*} [LT ι] [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {x : ι → X} (hf : _root_.Topology.IsInducing f) :
    TopologicalSpace.IsLeftSeparatedSeq (f ∘ x) ↔ TopologicalSpace.IsLeftSeparatedSeq x := by
  constructor
  · rintro ⟨V, hV, hsep⟩
    exact ⟨fun i ↦ f ⁻¹' V i, fun i ↦ ⟨(hV i).1.preimage hf.continuous, (hV i).2⟩,
      fun i j hij ↦ hsep hij⟩
  · rintro ⟨U, hU, hsep⟩
    choose V hVo hpre using fun i ↦ hf.isOpen_iff.mp (hU i).1
    refine ⟨V, fun i ↦ ⟨hVo i, ?_⟩, fun i j hij hmem ↦ ?_⟩
    · have hxU : x i ∈ f ⁻¹' V i := (hpre i).symm ▸ (hU i).2
      exact hxU
    · have hxU : x i ∈ U j := hpre j ▸ hmem
      exact hsep hij hxU

/-- `PaperLib.TopologicalSpace.IsRightSeparatedSeq` is preserved in both directions under
composition with a topological inducing map $f : X \to Y$. -/
theorem isRightSeparatedSeq_comp_iff {ι X Y : Type*} [LT ι] [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {x : ι → X} (hf : _root_.Topology.IsInducing f) :
    TopologicalSpace.IsRightSeparatedSeq (f ∘ x) ↔ TopologicalSpace.IsRightSeparatedSeq x := by
  rw [TopologicalSpace.isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual,
    TopologicalSpace.isRightSeparatedSeq_iff_isLeftSeparatedSeq_ofDual, Function.comp_assoc]
  exact isLeftSeparatedSeq_comp_iff hf

end Topology.IsInducing

namespace TopologicalSpace

section SeparatedSequencesCont

/-- If $x : \iota \to X$ is left-separated and $f : X \to Y$ is a topological inducing map, then
$f \circ x$ is left-separated in $Y$. -/
theorem IsLeftSeparatedSeq.of_isInducing {ι X Y : Type*} [LT ι] [TopologicalSpace X]
    [TopologicalSpace Y] {x : ι → X} {f : X → Y} (hx : IsLeftSeparatedSeq x)
    (hf : _root_.Topology.IsInducing f) : IsLeftSeparatedSeq (f ∘ x) :=
  (PaperLib.Topology.IsInducing.isLeftSeparatedSeq_comp_iff hf).mpr hx

/-- Pushing a left-separated sequence in a subspace $S \subseteq X$ forward along `Subtype.val`
yields a left-separated sequence in $X$. -/
theorem IsLeftSeparatedSeq.comp_subtypeVal {ι X : Type*} [LT ι] [TopologicalSpace X] {S : Set X}
    {x : ι → ↥S} (hx : IsLeftSeparatedSeq x) : IsLeftSeparatedSeq (Subtype.val ∘ x) :=
  hx.of_isInducing _root_.Topology.IsInducing.subtypeVal

/-- If $x : \iota \to X$ is right-separated and $f : X \to Y$ is a topological inducing map, then
$f \circ x$ is right-separated in $Y$. -/
theorem IsRightSeparatedSeq.of_isInducing {ι X Y : Type*} [LT ι] [TopologicalSpace X]
    [TopologicalSpace Y] {x : ι → X} {f : X → Y} (hx : IsRightSeparatedSeq x)
    (hf : _root_.Topology.IsInducing f) : IsRightSeparatedSeq (f ∘ x) :=
  (PaperLib.Topology.IsInducing.isRightSeparatedSeq_comp_iff hf).mpr hx

/-- Pushing a right-separated sequence in a subspace $S \subseteq X$ forward along `Subtype.val`
yields a right-separated sequence in $X$. -/
theorem IsRightSeparatedSeq.comp_subtypeVal {ι X : Type*} [LT ι] [TopologicalSpace X] {S : Set X}
    {x : ι → ↥S} (hx : IsRightSeparatedSeq x) : IsRightSeparatedSeq (Subtype.val ∘ x) :=
  hx.of_isInducing _root_.Topology.IsInducing.subtypeVal

/-- Non-vacuity witness for `PaperLib.TopologicalSpace.IsLeftSeparatedSeq`: the identity sequence
on $\mathbb{N}$ (with the discrete topology) is left-separated. -/
theorem isLeftSeparatedSeq_nat_id : IsLeftSeparatedSeq (id : ℕ → ℕ) :=
  ⟨fun n ↦ {n}, fun _ ↦ ⟨isOpen_discrete _, rfl⟩, fun _ _ hlt hmem ↦ hlt.ne hmem⟩

/-- Non-tautology witness for `PaperLib.TopologicalSpace.IsLeftSeparatedSeq`: a constant sequence
in $\mathbb{N}$ indexed by $\mathbb{N}$ is not left-separated. -/
theorem not_isLeftSeparatedSeq_const_nat : ¬ IsLeftSeparatedSeq (fun _ : ℕ ↦ (0 : ℕ)) :=
  fun h ↦ absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Non-vacuity witness for `PaperLib.TopologicalSpace.IsRightSeparatedSeq`: the identity
sequence on $\mathbb{N}$ (with the discrete topology) is right-separated. -/
theorem isRightSeparatedSeq_nat_id : IsRightSeparatedSeq (id : ℕ → ℕ) :=
  ⟨fun n ↦ {n}, fun _ ↦ ⟨isOpen_discrete _, rfl⟩, fun _ _ hlt hmem ↦ hlt.ne' hmem⟩

/-- Non-tautology witness for `PaperLib.TopologicalSpace.IsRightSeparatedSeq`: a constant sequence
in $\mathbb{N}$ indexed by $\mathbb{N}$ is not right-separated. -/
theorem not_isRightSeparatedSeq_const_nat : ¬ IsRightSeparatedSeq (fun _ : ℕ ↦ (0 : ℕ)) :=
  fun h ↦ absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

end SeparatedSequencesCont

section RightSeparatedSpaces

universe u

/-- A topological space $X$ in universe $u$ is *right-separated* if there exist an ordinal
$\alpha$ and a bijection $e : \alpha.\mathrm{ToType} \simeq X$ such that every closed initial
segment $e([0, b])$ is open in $X$ (equivalently, every tail $e((b, \alpha))$ is closed in
$X$). -/
@[expose]
def IsRightSeparatedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (α : Ordinal.{u}) (e : α.ToType ≃ X), ∀ b : α.ToType, IsOpen (e '' Set.Iic b)

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsRightSeparatedSpace`. -/
lemma isRightSeparatedSpace_def (X : Type u) [TopologicalSpace X] :
    IsRightSeparatedSpace X =
      (∃ (α : Ordinal.{u}) (e : α.ToType ≃ X), ∀ b : α.ToType, IsOpen (e '' Set.Iic b)) :=
  rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsRightSeparatedSpace`. -/
lemma isRightSeparatedSpace_iff {X : Type u} [TopologicalSpace X] :
    IsRightSeparatedSpace X ↔
      ∃ (α : Ordinal.{u}) (e : α.ToType ≃ X), ∀ b : α.ToType, IsOpen (e '' Set.Iic b) :=
  Iff.rfl

/-- Exact bridge between `PaperLib.TopologicalSpace.IsRightSeparatedSpace` and
`PaperLib.TopologicalSpace.IsRightSeparatedSeq`: a space $X$ is right-separated if and only if
there exist an ordinal $\alpha$ and a right-separated bijection
$e : \alpha.\mathrm{ToType} \simeq X$. -/
theorem isRightSeparatedSpace_iff_exists_isRightSeparatedSeq {X : Type u}
    [TopologicalSpace X] :
    IsRightSeparatedSpace X ↔
      ∃ (α : Ordinal.{u}) (e : α.ToType ≃ X), IsRightSeparatedSeq (e : α.ToType → X) := by
  refine ⟨fun ⟨α, e, ho⟩ ↦ ⟨α, e, ?_⟩, fun ⟨α, e, hseq⟩ ↦ ⟨α, e, ?_⟩⟩
  · exact ⟨fun b ↦ e '' Set.Iic b, fun b ↦ ⟨ho b, ⟨b, Set.mem_Iic.mpr le_rfl, rfl⟩⟩,
      fun _ _ hab ⟨_, hca, heq⟩ ↦ not_lt_of_ge hca (e.injective heq ▸ hab)⟩
  · obtain ⟨U, hU, hsep⟩ := hseq
    intro b
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨a, hab, rfl⟩
    refine ⟨U a, fun y hyU ↦ ?_, (hU a).1, (hU a).2⟩
    refine ⟨e.symm y, Set.mem_Iic.mpr (le_of_not_gt fun hbc ↦ ?_), e.apply_symm_apply y⟩
    exact hsep (lt_of_le_of_lt hab hbc) (by simpa using hyU)

/-- Every nonempty right-separated topological space has at least one isolated point. -/
theorem IsRightSeparatedSpace.exists_isOpen_singleton {X : Type u} [TopologicalSpace X]
    [Nonempty X] (h : IsRightSeparatedSpace X) : ∃ x : X, IsOpen ({x} : Set X) := by
  obtain ⟨α, e, ho⟩ := h
  have : Nonempty α.ToType := ⟨e.symm (Classical.arbitrary X)⟩
  let b₀ : α.ToType := WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty
  have hIic : Set.Iic b₀ = {b₀} := by
    ext c
    refine ⟨fun hc ↦ ?_, fun hc ↦ Set.mem_Iic.mpr (hc ▸ le_rfl)⟩
    exact le_antisymm hc (not_lt.mp fun hlt ↦
      WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ c) hlt)
  refine ⟨e b₀, ?_⟩
  simpa [hIic] using ho b₀

/-- A nonempty topological space with no isolated points is not right-separated. -/
theorem not_isRightSeparatedSpace_of_forall_not_isOpen_singleton {X : Type u}
    [TopologicalSpace X] [Nonempty X] (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ¬ IsRightSeparatedSpace X := fun hR ↦
  let ⟨x, hx⟩ := hR.exists_isOpen_singleton
  h x hx

/-- Every discrete topological space is right-separated. -/
theorem IsRightSeparatedSpace.of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : IsRightSeparatedSpace X := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (#X))
  exact ⟨(#X).ord, e, fun _ ↦ isOpen_discrete _⟩

/-- Every well-ordered linearly ordered topological space (with its order topology) is
right-separated. -/
theorem IsRightSeparatedSpace.of_wellFoundedLT_orderTopology (X : Type u) [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [WellFoundedLT X] : IsRightSeparatedSpace X := by
  let e : (Ordinal.type ((· < ·) : X → X → Prop)).ToType ≃o X :=
    Ordinal.ToType.mk.symm.trans (OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : X → X → Prop)))
  refine ⟨Ordinal.type ((· < ·) : X → X → Prop), e.toEquiv, fun b ↦ ?_⟩
  have hIic : (e.toEquiv : _ → X) '' Set.Iic b = Set.Iic (e b) := by
    ext x
    constructor
    · rintro ⟨a, hab, rfl⟩
      exact e.monotone hab
    · intro hx
      exact ⟨e.symm x, Set.mem_Iic.mpr (e.symm_apply_le.mpr hx), e.apply_symm_apply x⟩
  rw [hIic]
  by_cases htop : ∃ c : X, e b < c
  · let c₀ : X := WellFounded.min wellFounded_lt {c : X | e b < c} htop
    have hc₀_gt : e b < c₀ := WellFounded.min_mem wellFounded_lt {c : X | e b < c} htop
    have hIio : Set.Iic (e b) = Set.Iio c₀ := by
      ext x
      refine ⟨fun hx ↦ lt_of_le_of_lt hx hc₀_gt, fun hx ↦ not_lt.mp fun hgt ↦ ?_⟩
      exact WellFounded.not_lt_min wellFounded_lt {c : X | e b < c} hgt hx
    rw [hIio]
    exact isOpen_Iio
  · push Not at htop
    have huniv : Set.Iic (e b) = Set.univ := Set.eq_univ_iff_forall.mpr htop
    rw [huniv]
    exact isOpen_univ

/-- Every ordinal $\alpha.\mathrm{ToType}$ equipped with its order topology is right-separated. -/
theorem isRightSeparatedSpace_ordinal_toType (α : Ordinal.{u}) :
    @IsRightSeparatedSpace α.ToType (Preorder.topology α.ToType) := by
  let _ : TopologicalSpace α.ToType := Preorder.topology α.ToType
  have _ : OrderTopology α.ToType := ⟨rfl⟩
  exact IsRightSeparatedSpace.of_wellFoundedLT_orderTopology α.ToType

/-- Positive witness: the ordinal $\omega + 1$ with its order topology is right-separated. -/
theorem isRightSeparatedSpace_omega_add_one :
    @IsRightSeparatedSpace (Ordinal.omega0 + 1).ToType
      (Preorder.topology (Ordinal.omega0 + 1).ToType) :=
  isRightSeparatedSpace_ordinal_toType (Ordinal.omega0 + 1)

/-- Positive witness: `Bool` with its discrete topology is right-separated. -/
theorem isRightSeparatedSpace_bool : IsRightSeparatedSpace Bool :=
  IsRightSeparatedSpace.of_discreteTopology Bool

/-- Positive witness: $\mathbb{N}$ with the discrete topology is right-separated. -/
theorem isRightSeparatedSpace_nat : IsRightSeparatedSpace ℕ :=
  IsRightSeparatedSpace.of_discreteTopology ℕ

/-- Negative witness: $\mathbb{Q}$ in its order topology has no isolated points and is therefore
not right-separated. -/
theorem not_isRightSeparatedSpace_rat : ¬ IsRightSeparatedSpace ℚ := by
  refine not_isRightSeparatedSpace_of_forall_not_isOpen_singleton fun q hq ↦ ?_
  obtain ⟨a, b, hq_mem, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hq.mem_nhds rfl)
  obtain ⟨r, har, hrq⟩ := exists_between hq_mem.1
  have hr_ne : r ≠ q := hrq.ne
  exact hr_ne (hab ⟨har, hrq.trans hq_mem.2⟩)

end RightSeparatedSpaces

end TopologicalSpace

namespace Homeomorph

universe u

/-- Transfer of `PaperLib.TopologicalSpace.IsRightSeparatedSpace` along a homeomorphism. -/
lemma isRightSeparatedSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) :
    TopologicalSpace.IsRightSeparatedSpace X → TopologicalSpace.IsRightSeparatedSpace Y :=
  fun ⟨α, e, ho⟩ ↦ ⟨α, e.trans h.toEquiv, fun b ↦ by
    rw [Equiv.coe_trans, Set.image_comp]
    exact h.isOpen_image.mpr (ho b)⟩

/-- Homeomorphic spaces in the same universe satisfy
`PaperLib.TopologicalSpace.IsRightSeparatedSpace` simultaneously. -/
theorem isRightSeparatedSpace_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) :
    TopologicalSpace.IsRightSeparatedSpace X ↔ TopologicalSpace.IsRightSeparatedSpace Y :=
  ⟨isRightSeparatedSpace h, isRightSeparatedSpace h.symm⟩

end Homeomorph

end PaperLib
