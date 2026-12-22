module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Correspondence-Level Regularity, Pointwise Collapse, and General Semicontinuity

This module develops Luc–Sarabi–Soubeyran correspondence regularity notions (intersectionally
closed-valued, transfer closed-valued, unionly open-valued, and transfer open-valued
correspondences), their implications and complement dualities, the vacuous collapse of literal
pointwise single-set formulations over fixed nonempty or nontrivial domains, correspondence-level
generally lower and upper semicontinuous functions, and concrete separation witnesses on
$\mathbb{R}$ and $[0, 1]$. All results are proved from standard Lean axioms.

## Main definitions

- `PaperLib.Topology.IntersectionallyClosedValued`, `PaperLib.Topology.TransferClosedValued`,
  `PaperLib.Topology.UnionlyOpenValued`, `PaperLib.Topology.TransferOpenValued`:
  correspondence-level closedness and openness regularity predicates.
- `PaperLib.Topology.IsPointwiseIntersectionallyClosed`,
  `PaperLib.Topology.IsPointwiseTransferClosed`, `PaperLib.Topology.IsPointwiseUnionlyOpen`,
  `PaperLib.Topology.IsPointwiseTransferOpen`: fixed-domain pointwise single-set regularity
  predicates.
- `PaperLib.Topology.IsGenLowerSemicontinuous`, `PaperLib.Topology.IsGenUpperSemicontinuous`:
  correspondence-level generally lower and upper semicontinuous families of extended real-valued
  functions.

## Main results

- `PaperLib.Topology.TransferClosedValued.intersectionallyClosedValued`,
  `PaperLib.Topology.TransferOpenValued.unionlyOpenValued`,
  `PaperLib.Topology.intersectionallyClosedValued_compl_iff`,
  `PaperLib.Topology.unionlyOpenValued_compl_iff`,
  `PaperLib.Topology.transferClosedValued_compl_iff`,
  `PaperLib.Topology.transferOpenValued_compl_iff`: transfer implications and complement dualities.
- `PaperLib.Topology.isPointwiseIntersectionallyClosed_of_nonempty`,
  `PaperLib.Topology.isPointwiseUnionlyOpen_of_nonempty`,
  `PaperLib.Topology.isPointwiseTransferClosed_of_nontrivial`,
  `PaperLib.Topology.isPointwiseTransferOpen_of_nontrivial`,
  `PaperLib.Topology.isPointwiseTransferClosed_iff_isClosed_of_subsingleton`,
  `PaperLib.Topology.isPointwiseTransferOpen_iff_isOpen_of_subsingleton`: vacuous collapse of
  pointwise single-set regularity for `[Nonempty D]` / `[Nontrivial D]` and singleton-domain
  equivalence with ordinary closedness/openness.
- `PaperLib.Topology.isGenUpperSemicontinuous_iff_isGenLowerSemicontinuous_neg`,
  `PaperLib.Topology.isGenLowerSemicontinuous_coe_iff`,
  `PaperLib.Topology.isGenUpperSemicontinuous_coe_iff`,
  `PaperLib.Topology.isGenLowerSemicontinuous_of_lowerSemicontinuous`,
  `PaperLib.Topology.isGenUpperSemicontinuous_of_upperSemicontinuous`: negation duality, real-valued
  characterizations, and bridges from classical semicontinuity.
- `PaperLib.Topology.intersectionallyClosedValued_real_Ico_and_not_transferClosedValued`,
  `PaperLib.Topology.unionlyOpenValued_compl_real_Ico_and_not_transferOpenValued`,
  `PaperLib.Topology.intersectionallyClosedValued_Icc_Ioc_and_not_transferClosedValued`,
  `PaperLib.Topology.unionlyOpenValued_compl_Icc_Ioc_and_not_transferOpenValued`,
  `PaperLib.Topology.not_intersectionallyClosedValued_Icc_zero_one`,
  `PaperLib.Topology.not_isGenLowerSemicontinuous_Icc_zero_one`: concrete separation and negative
  witnesses on $\mathbb{R}$ and $[0, 1]$.

## References

- D. T. Luc, E. Sarabi, A. Soubeyran, *Existence of solutions in variational relation problems
  without convexity*, J. Math. Anal. Appl. 364 (2010), 544–555,
  doi:10.1016/j.jmaa.2009.10.040.
- S. Park, *The KKM principle in abstract convex spaces: Equivalent formulations and applications*,
  Nonlinear Anal. 73 (2010), 1028–1042, doi:10.1016/j.na.2010.04.029.
- A. Granas, J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
- I. Singer, *Abstract Convex Analysis*, Canadian Mathematical Society Series of Monographs and
  Advanced Texts, Wiley, New York, 1997.
* Monica Patriche, *Existence of equilibrium for multiobjective games in abstract convex
  spaces*, arXiv:1304.0338 (2013) (source licensed under CC BY 3.0).

## Tags

intersectionally closed, transfer closed, unionly open, transfer open, general semicontinuity,
correspondence regularity, abstract convex space
-/

public section

namespace PaperLib.Topology

open Set

/-! ### Correspondence-Level Regularity and Pointwise Collapse -/

section CorrespondenceRegularity

variable {X D : Type*}

/-- A correspondence $F : D \to 2^X$ is *intersectionally closed-valued* if
$\bigcap_{z \in D} \overline{F(z)} = \overline{\bigcap_{z \in D} F(z)}$. -/
def IntersectionallyClosedValued [TopologicalSpace X] (F : D → Set X) : Prop :=
  (⋂ z, closure (F z)) = closure (⋂ z, F z)

/-- Definitional unfolding of `IntersectionallyClosedValued`. -/
lemma intersectionallyClosedValued_def [TopologicalSpace X] (F : D → Set X) :
    IntersectionallyClosedValued F = ((⋂ z, closure (F z)) = closure (⋂ z, F z)) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IntersectionallyClosedValued`. -/
@[simp, grind =]
lemma intersectionallyClosedValued_iff [TopologicalSpace X] {F : D → Set X} :
    IntersectionallyClosedValued F ↔ (⋂ z, closure (F z)) = closure (⋂ z, F z) := Iff.rfl

/-- Inclusion characterization of `IntersectionallyClosedValued`. -/
lemma intersectionallyClosedValued_iff_subset [TopologicalSpace X] {F : D → Set X} :
    IntersectionallyClosedValued F ↔ (⋂ z, closure (F z)) ⊆ closure (⋂ z, F z) := by
  refine ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h ?_⟩
  exact Set.subset_iInter fun z ↦ closure_mono (Set.iInter_subset F z)

/-- A correspondence $F : D \to 2^X$ is *transfer closed-valued* if
$\bigcap_{z \in D} \overline{F(z)} = \bigcap_{z \in D} F(z)$. -/
def TransferClosedValued [TopologicalSpace X] (F : D → Set X) : Prop :=
  (⋂ z, closure (F z)) = ⋂ z, F z

/-- Definitional unfolding of `TransferClosedValued`. -/
lemma transferClosedValued_def [TopologicalSpace X] (F : D → Set X) :
    TransferClosedValued F = ((⋂ z, closure (F z)) = ⋂ z, F z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `TransferClosedValued`. -/
@[simp, grind =]
lemma transferClosedValued_iff [TopologicalSpace X] {F : D → Set X} :
    TransferClosedValued F ↔ (⋂ z, closure (F z)) = ⋂ z, F z := Iff.rfl

/-- Inclusion characterization of `TransferClosedValued`. -/
lemma transferClosedValued_iff_subset [TopologicalSpace X] {F : D → Set X} :
    TransferClosedValued F ↔ (⋂ z, closure (F z)) ⊆ ⋂ z, F z := by
  refine ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h ?_⟩
  exact Set.iInter_mono fun z ↦ subset_closure

/-- Pointwise characterization of `TransferClosedValued`: every $x \notin F(z)$ fails to lie in
$\overline{F(z')}$ for some $z' \in D$. -/
lemma transferClosedValued_iff_forall [TopologicalSpace X] {F : D → Set X} :
    TransferClosedValued F ↔ ∀ x z, x ∉ F z → ∃ z', x ∉ closure (F z') := by
  rw [transferClosedValued_iff_subset, Set.subset_def]
  simp only [Set.mem_iInter]
  refine ⟨fun h x z hxz ↦ ?_, fun h x hx z ↦ ?_⟩
  · by_contra hx'
    push Not at hx'
    exact hxz (h x hx' z)
  · by_contra hxz
    rcases h x z hxz with ⟨z', hz'⟩
    exact hz' (hx z')

/-- A correspondence $F : D \to 2^X$ is *unionly open-valued* if
$\mathrm{int}\bigl(\bigcup_{z \in D} F(z)\bigr) = \bigcup_{z \in D} \mathrm{int}(F(z))$. -/
def UnionlyOpenValued [TopologicalSpace X] (F : D → Set X) : Prop :=
  interior (⋃ z, F z) = ⋃ z, interior (F z)

/-- Definitional unfolding of `UnionlyOpenValued`. -/
lemma unionlyOpenValued_def [TopologicalSpace X] (F : D → Set X) :
    UnionlyOpenValued F = (interior (⋃ z, F z) = ⋃ z, interior (F z)) :=
  propext Iff.rfl

/-- Unfolding equivalence for `UnionlyOpenValued`. -/
@[simp, grind =]
lemma unionlyOpenValued_iff [TopologicalSpace X] {F : D → Set X} :
    UnionlyOpenValued F ↔ interior (⋃ z, F z) = ⋃ z, interior (F z) := Iff.rfl

/-- Inclusion characterization of `UnionlyOpenValued`. -/
lemma unionlyOpenValued_iff_subset [TopologicalSpace X] {F : D → Set X} :
    UnionlyOpenValued F ↔ interior (⋃ z, F z) ⊆ ⋃ z, interior (F z) := by
  refine ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h ?_⟩
  exact Set.iUnion_subset fun z ↦ interior_mono (Set.subset_iUnion F z)

/-- A correspondence $F : D \to 2^X$ is *transfer open-valued* if
$\bigcup_{z \in D} F(z) = \bigcup_{z \in D} \mathrm{int}(F(z))$. -/
def TransferOpenValued [TopologicalSpace X] (F : D → Set X) : Prop :=
  (⋃ z, F z) = ⋃ z, interior (F z)

/-- Definitional unfolding of `TransferOpenValued`. -/
lemma transferOpenValued_def [TopologicalSpace X] (F : D → Set X) :
    TransferOpenValued F = ((⋃ z, F z) = ⋃ z, interior (F z)) :=
  propext Iff.rfl

/-- Unfolding equivalence for `TransferOpenValued`. -/
@[simp, grind =]
lemma transferOpenValued_iff [TopologicalSpace X] {F : D → Set X} :
    TransferOpenValued F ↔ (⋃ z, F z) = ⋃ z, interior (F z) := Iff.rfl

/-- Inclusion characterization of `TransferOpenValued`. -/
lemma transferOpenValued_iff_subset [TopologicalSpace X] {F : D → Set X} :
    TransferOpenValued F ↔ (⋃ z, F z) ⊆ ⋃ z, interior (F z) := by
  refine ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h ?_⟩
  exact Set.iUnion_mono fun z ↦ interior_subset

/-- Pointwise characterization of `TransferOpenValued`: every $x \in F(z)$ lies in
$\mathrm{int}(F(z'))$ for some $z' \in D$. -/
lemma transferOpenValued_iff_forall [TopologicalSpace X] {F : D → Set X} :
    TransferOpenValued F ↔ ∀ x z, x ∈ F z → ∃ z', x ∈ interior (F z') := by
  rw [transferOpenValued_iff_subset, Set.subset_def]
  simp only [Set.mem_iUnion]
  exact ⟨fun h x z hxz ↦ h x ⟨z, hxz⟩, fun h x ⟨z, hxz⟩ ↦ h x z hxz⟩

/-- Every transfer closed-valued correspondence is intersectionally closed-valued. -/
theorem TransferClosedValued.intersectionallyClosedValued [TopologicalSpace X] {F : D → Set X}
    (hF : TransferClosedValued F) : IntersectionallyClosedValued F := by
  rw [intersectionallyClosedValued_iff]
  have hclosed : IsClosed (⋂ z, F z) := by
    rw [← hF]
    exact isClosed_iInter fun z ↦ isClosed_closure
  rw [hclosed.closure_eq, hF]

/-- Every transfer open-valued correspondence is unionly open-valued. -/
theorem TransferOpenValued.unionlyOpenValued [TopologicalSpace X] {F : D → Set X}
    (hF : TransferOpenValued F) : UnionlyOpenValued F := by
  rw [unionlyOpenValued_iff]
  have hopen : IsOpen (⋃ z, F z) := by
    rw [hF]
    exact isOpen_iUnion fun z ↦ isOpen_interior
  rw [hopen.interior_eq, hF]

/-- Any closed-valued correspondence is transfer closed-valued. -/
lemma transferClosedValued_of_isClosed [TopologicalSpace X] {F : D → Set X}
    (hF : ∀ z, IsClosed (F z)) : TransferClosedValued F := by
  rw [transferClosedValued_iff]
  refine Set.iInter_congr fun z ↦ (hF z).closure_eq

/-- Any closed-valued correspondence is intersectionally closed-valued. -/
lemma intersectionallyClosedValued_of_isClosed [TopologicalSpace X] {F : D → Set X}
    (hF : ∀ z, IsClosed (F z)) : IntersectionallyClosedValued F :=
  (transferClosedValued_of_isClosed hF).intersectionallyClosedValued

/-- Any open-valued correspondence is transfer open-valued. -/
lemma transferOpenValued_of_isOpen [TopologicalSpace X] {F : D → Set X}
    (hF : ∀ z, IsOpen (F z)) : TransferOpenValued F := by
  rw [transferOpenValued_iff]
  refine Set.iUnion_congr fun z ↦ (hF z).interior_eq.symm

/-- Any open-valued correspondence is unionly open-valued. -/
lemma unionlyOpenValued_of_isOpen [TopologicalSpace X] {F : D → Set X}
    (hF : ∀ z, IsOpen (F z)) : UnionlyOpenValued F :=
  (transferOpenValued_of_isOpen hF).unionlyOpenValued

/-- Complement duality: $F^c$ is intersectionally closed-valued iff $F$ is unionly
open-valued. -/
theorem intersectionallyClosedValued_compl_iff [TopologicalSpace X] {F : D → Set X} :
    IntersectionallyClosedValued (fun z ↦ (F z)ᶜ) ↔ UnionlyOpenValued F := by
  rw [intersectionallyClosedValued_iff, unionlyOpenValued_iff]
  have h1 : (⋂ z, closure (F z)ᶜ) = (⋃ z, interior (F z))ᶜ := by
    simp only [closure_compl, ← Set.compl_iUnion]
  have h2 : closure (⋂ z, (F z)ᶜ) = (interior (⋃ z, F z))ᶜ := by
    rw [← Set.compl_iUnion, closure_compl]
  rw [h1, h2, compl_inj_iff, eq_comm]

/-- Complement duality: $F^c$ is unionly open-valued iff $F$ is intersectionally
closed-valued. -/
theorem unionlyOpenValued_compl_iff [TopologicalSpace X] {F : D → Set X} :
    UnionlyOpenValued (fun z ↦ (F z)ᶜ) ↔ IntersectionallyClosedValued F := by
  simpa using (intersectionallyClosedValued_compl_iff (F := fun z ↦ (F z)ᶜ)).symm

/-- Complement duality: $F^c$ is transfer closed-valued iff $F$ is transfer open-valued. -/
theorem transferClosedValued_compl_iff [TopologicalSpace X] {F : D → Set X} :
    TransferClosedValued (fun z ↦ (F z)ᶜ) ↔ TransferOpenValued F := by
  rw [transferClosedValued_iff, transferOpenValued_iff]
  have h1 : (⋂ z, closure (F z)ᶜ) = (⋃ z, interior (F z))ᶜ := by
    simp only [closure_compl, ← Set.compl_iUnion]
  have h2 : (⋂ z, (F z)ᶜ) = (⋃ z, F z)ᶜ := (Set.compl_iUnion F).symm
  rw [h1, h2, compl_inj_iff, eq_comm]

/-- Complement duality: $F^c$ is transfer open-valued iff $F$ is transfer closed-valued. -/
theorem transferOpenValued_compl_iff [TopologicalSpace X] {F : D → Set X} :
    TransferOpenValued (fun z ↦ (F z)ᶜ) ↔ TransferClosedValued F := by
  simpa using (transferClosedValued_compl_iff (F := fun z ↦ (F z)ᶜ)).symm

/-- Pointwise single-set intersectional closedness relative to a fixed domain `D`: $Y \subseteq X$
appears as a value $G(z)$ of some intersectionally closed-valued correspondence $G : D \to 2^X$. -/
def IsPointwiseIntersectionallyClosed [TopologicalSpace X] (D : Type*) (Y : Set X) : Prop :=
  ∃ (G : D → Set X) (z : D), IntersectionallyClosedValued G ∧ Y = G z

/-- Definitional unfolding of `IsPointwiseIntersectionallyClosed`. -/
lemma isPointwiseIntersectionallyClosed_def [TopologicalSpace X] (D : Type*) (Y : Set X) :
    IsPointwiseIntersectionallyClosed D Y =
      (∃ (G : D → Set X) (z : D), IntersectionallyClosedValued G ∧ Y = G z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsPointwiseIntersectionallyClosed`. -/
@[grind =]
lemma isPointwiseIntersectionallyClosed_iff [TopologicalSpace X] {D : Type*} {Y : Set X} :
    IsPointwiseIntersectionallyClosed D Y ↔
      ∃ (G : D → Set X) (z : D), IntersectionallyClosedValued G ∧ Y = G z := Iff.rfl

/-- Pointwise single-set transfer closedness relative to a fixed domain `D`: $Y \subseteq X$
appears as a value $G(z)$ of some transfer closed-valued correspondence $G : D \to 2^X$. -/
def IsPointwiseTransferClosed [TopologicalSpace X] (D : Type*) (Y : Set X) : Prop :=
  ∃ (G : D → Set X) (z : D), TransferClosedValued G ∧ Y = G z

/-- Definitional unfolding of `IsPointwiseTransferClosed`. -/
lemma isPointwiseTransferClosed_def [TopologicalSpace X] (D : Type*) (Y : Set X) :
    IsPointwiseTransferClosed D Y =
      (∃ (G : D → Set X) (z : D), TransferClosedValued G ∧ Y = G z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsPointwiseTransferClosed`. -/
@[grind =]
lemma isPointwiseTransferClosed_iff [TopologicalSpace X] {D : Type*} {Y : Set X} :
    IsPointwiseTransferClosed D Y ↔
      ∃ (G : D → Set X) (z : D), TransferClosedValued G ∧ Y = G z := Iff.rfl

/-- Pointwise single-set union openness relative to a fixed domain `D`: $Y \subseteq X$ appears as
a value $G(z)$ of some unionly open-valued correspondence $G : D \to 2^X$. -/
def IsPointwiseUnionlyOpen [TopologicalSpace X] (D : Type*) (Y : Set X) : Prop :=
  ∃ (G : D → Set X) (z : D), UnionlyOpenValued G ∧ Y = G z

/-- Definitional unfolding of `IsPointwiseUnionlyOpen`. -/
lemma isPointwiseUnionlyOpen_def [TopologicalSpace X] (D : Type*) (Y : Set X) :
    IsPointwiseUnionlyOpen D Y =
      (∃ (G : D → Set X) (z : D), UnionlyOpenValued G ∧ Y = G z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsPointwiseUnionlyOpen`. -/
@[grind =]
lemma isPointwiseUnionlyOpen_iff [TopologicalSpace X] {D : Type*} {Y : Set X} :
    IsPointwiseUnionlyOpen D Y ↔
      ∃ (G : D → Set X) (z : D), UnionlyOpenValued G ∧ Y = G z := Iff.rfl

/-- Pointwise single-set transfer openness relative to a fixed domain `D`: $Y \subseteq X$ appears
as a value $G(z)$ of some transfer open-valued correspondence $G : D \to 2^X$. -/
def IsPointwiseTransferOpen [TopologicalSpace X] (D : Type*) (Y : Set X) : Prop :=
  ∃ (G : D → Set X) (z : D), TransferOpenValued G ∧ Y = G z

/-- Definitional unfolding of `IsPointwiseTransferOpen`. -/
lemma isPointwiseTransferOpen_def [TopologicalSpace X] (D : Type*) (Y : Set X) :
    IsPointwiseTransferOpen D Y =
      (∃ (G : D → Set X) (z : D), TransferOpenValued G ∧ Y = G z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsPointwiseTransferOpen`. -/
@[grind =]
lemma isPointwiseTransferOpen_iff [TopologicalSpace X] {D : Type*} {Y : Set X} :
    IsPointwiseTransferOpen D Y ↔
      ∃ (G : D → Set X) (z : D), TransferOpenValued G ∧ Y = G z := Iff.rfl

/-- Vacuous collapse of the pointwise single-set intersectional closedness predicate over any
fixed nonempty domain `D` via the constant correspondence $G(z) \equiv Y$. -/
theorem isPointwiseIntersectionallyClosed_of_nonempty [TopologicalSpace X] (D : Type*)
    [Nonempty D] (Y : Set X) : IsPointwiseIntersectionallyClosed D Y := by
  refine ⟨fun _ ↦ Y, Classical.arbitrary D, ?_, rfl⟩
  rw [intersectionallyClosedValued_iff, Set.iInter_const, Set.iInter_const]

/-- Vacuous collapse of the pointwise single-set union openness predicate over any fixed nonempty
domain `D` via the constant correspondence $G(z) \equiv Y$. -/
theorem isPointwiseUnionlyOpen_of_nonempty [TopologicalSpace X] (D : Type*)
    [Nonempty D] (Y : Set X) : IsPointwiseUnionlyOpen D Y := by
  refine ⟨fun _ ↦ Y, Classical.arbitrary D, ?_, rfl⟩
  rw [unionlyOpenValued_iff, Set.iUnion_const, Set.iUnion_const]

/-- Vacuous collapse of the pointwise single-set transfer closedness predicate over any fixed
nontrivial domain `D` via an $\emptyset$-fiber at a second index $z_1 \neq z_0$. -/
theorem isPointwiseTransferClosed_of_nontrivial [TopologicalSpace X] (D : Type*)
    [Nontrivial D] (Y : Set X) : IsPointwiseTransferClosed D Y := by
  classical
  obtain ⟨z₀⟩ := (inferInstance : Nonempty D)
  obtain ⟨z₁, hz₁⟩ := exists_ne z₀
  refine ⟨fun z ↦ if z = z₀ then Y else ∅, z₀, ?_, by simp⟩
  rw [transferClosedValued_iff]
  have h1 : (⋂ z : D, closure (if z = z₀ then Y else ∅)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hz := Set.mem_iInter.mp hx z₁
    simp [hz₁] at hz
  have h2 : (⋂ z : D, if z = z₀ then Y else (∅ : Set X)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hz := Set.mem_iInter.mp hx z₁
    simp [hz₁] at hz
  rw [h1, h2]

/-- Vacuous collapse of the pointwise single-set transfer openness predicate over any fixed
nontrivial domain `D` via a `Set.univ`-fiber at a second index $z_1 \neq z_0$. -/
theorem isPointwiseTransferOpen_of_nontrivial [TopologicalSpace X] (D : Type*)
    [Nontrivial D] (Y : Set X) : IsPointwiseTransferOpen D Y := by
  classical
  obtain ⟨z₀⟩ := (inferInstance : Nonempty D)
  obtain ⟨z₁, hz₁⟩ := exists_ne z₀
  refine ⟨fun z ↦ if z = z₀ then Y else Set.univ, z₀, ?_, by simp⟩
  rw [transferOpenValued_iff]
  have h1 : (⋃ z : D, if z = z₀ then Y else (Set.univ : Set X)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨z₁, by simp [hz₁]⟩
  have h2 : (⋃ z : D, interior (if z = z₀ then Y else Set.univ)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨z₁, by simp [hz₁]⟩
  rw [h1, h2]

/-- Over a singleton domain (`[Nonempty D] [Subsingleton D]`), `IsPointwiseTransferClosed D Y`
coincides with ordinary closedness `IsClosed Y`. -/
theorem isPointwiseTransferClosed_iff_isClosed_of_subsingleton [TopologicalSpace X]
    {D : Type*} [Nonempty D] [Subsingleton D] {Y : Set X} :
    IsPointwiseTransferClosed D Y ↔ IsClosed Y := by
  refine ⟨fun ⟨G, z, hG, hYG⟩ ↦ ?_, fun hY ↦
    ⟨fun _ ↦ Y, Classical.arbitrary D, transferClosedValued_of_isClosed fun _ ↦ hY, rfl⟩⟩
  have h1 : (⋂ w : D, closure (G w)) = closure (G z) := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h ↦ h z, fun h w ↦ Subsingleton.elim w z ▸ h⟩
  have h2 : (⋂ w : D, G w) = G z := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h ↦ h z, fun h w ↦ Subsingleton.elim w z ▸ h⟩
  rw [transferClosedValued_iff, h1, h2, ← hYG] at hG
  exact closure_eq_iff_isClosed.mp hG

/-- Over a singleton domain (`[Nonempty D] [Subsingleton D]`), `IsPointwiseTransferOpen D Y`
coincides with ordinary openness `IsOpen Y`. -/
theorem isPointwiseTransferOpen_iff_isOpen_of_subsingleton [TopologicalSpace X]
    {D : Type*} [Nonempty D] [Subsingleton D] {Y : Set X} :
    IsPointwiseTransferOpen D Y ↔ IsOpen Y := by
  refine ⟨fun ⟨G, z, hG, hYG⟩ ↦ ?_, fun hY ↦
    ⟨fun _ ↦ Y, Classical.arbitrary D, transferOpenValued_of_isOpen fun _ ↦ hY, rfl⟩⟩
  have h1 : (⋃ w : D, G w) = G z := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨w, hw⟩ ↦ Subsingleton.elim w z ▸ hw, fun h ↦ ⟨z, h⟩⟩
  have h2 : (⋃ w : D, interior (G w)) = interior (G z) := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨w, hw⟩ ↦ Subsingleton.elim w z ▸ hw, fun h ↦ ⟨z, h⟩⟩
  rw [transferOpenValued_iff, h1, h2, ← hYG] at hG
  exact interior_eq_iff_isOpen.mp hG.symm

end CorrespondenceRegularity

/-! ### Correspondence-Level Generally Semicontinuous Functions -/

section GeneralSemicontinuity

variable {X D : Type*}

/-- A family of extended real-valued functions $f : D \to X \to \overline{\mathbb{R}}$ is
*generally lower semicontinuous* if for every $r \in \overline{\mathbb{R}}$, the sublevel
correspondence $z \mapsto \{x \in X \mid f(z, x) \le r\}$ is intersectionally closed-valued. -/
def IsGenLowerSemicontinuous [TopologicalSpace X] (f : D → X → EReal) : Prop :=
  ∀ r : EReal, IntersectionallyClosedValued fun z ↦ {x | f z x ≤ r}

/-- Definitional unfolding of `IsGenLowerSemicontinuous`. -/
lemma isGenLowerSemicontinuous_def [TopologicalSpace X] (f : D → X → EReal) :
    IsGenLowerSemicontinuous f =
      (∀ r : EReal, IntersectionallyClosedValued fun z ↦ {x | f z x ≤ r}) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsGenLowerSemicontinuous`. -/
@[grind =]
lemma isGenLowerSemicontinuous_iff [TopologicalSpace X] {f : D → X → EReal} :
    IsGenLowerSemicontinuous f ↔
      ∀ r : EReal, IntersectionallyClosedValued fun z ↦ {x | f z x ≤ r} := Iff.rfl

/-- A family of extended real-valued functions $f : D \to X \to \overline{\mathbb{R}}$ is
*generally upper semicontinuous* if for every $r \in \overline{\mathbb{R}}$, the superlevel
correspondence $z \mapsto \{x \in X \mid r \le f(z, x)\}$ is intersectionally closed-valued. -/
def IsGenUpperSemicontinuous [TopologicalSpace X] (f : D → X → EReal) : Prop :=
  ∀ r : EReal, IntersectionallyClosedValued fun z ↦ {x | r ≤ f z x}

/-- Definitional unfolding of `IsGenUpperSemicontinuous`. -/
lemma isGenUpperSemicontinuous_def [TopologicalSpace X] (f : D → X → EReal) :
    IsGenUpperSemicontinuous f =
      (∀ r : EReal, IntersectionallyClosedValued fun z ↦ {x | r ≤ f z x}) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsGenUpperSemicontinuous`. -/
@[grind =]
lemma isGenUpperSemicontinuous_iff [TopologicalSpace X] {f : D → X → EReal} :
    IsGenUpperSemicontinuous f ↔
      ∀ r : EReal, IntersectionallyClosedValued fun z ↦ {x | r ≤ f z x} := Iff.rfl

/-- A family $f : D \to X \to \overline{\mathbb{R}}$ is generally upper semicontinuous iff $-f$
is generally lower semicontinuous. -/
lemma isGenUpperSemicontinuous_iff_isGenLowerSemicontinuous_neg [TopologicalSpace X]
    {f : D → X → EReal} :
    IsGenUpperSemicontinuous f ↔ IsGenLowerSemicontinuous (fun z x ↦ -f z x) := by
  simp only [isGenUpperSemicontinuous_iff, isGenLowerSemicontinuous_iff]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have heq : (fun z ↦ {x | -f z x ≤ r}) = fun z ↦ {x | -r ≤ f z x} := by
      ext z x
      simp only [Set.mem_ofPred_eq]
      exact EReal.neg_le
    rw [heq]
    exact h (-r)
  · have heq : (fun z ↦ {x | r ≤ f z x}) = fun z ↦ {x | -f z x ≤ -r} := by
      ext z x
      simp only [Set.mem_ofPred_eq]
      exact EReal.neg_le_neg_iff.symm
    rw [heq]
    exact h (-r)

/-- A family of real-valued functions $f : D \to X \to \mathbb{R}$ is generally lower
semicontinuous iff its real sublevel correspondences $z \mapsto \{x \in X \mid f(z, x) \le r\}$
($r \in \mathbb{R}$) are intersectionally closed-valued. -/
lemma isGenLowerSemicontinuous_coe_iff [TopologicalSpace X] {f : D → X → ℝ} :
    IsGenLowerSemicontinuous (fun z x ↦ (f z x : EReal)) ↔
      ∀ r : ℝ, IntersectionallyClosedValued fun z ↦ {x | f z x ≤ r} := by
  rw [isGenLowerSemicontinuous_iff]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have heq : (fun z ↦ {x | f z x ≤ r}) = fun z ↦ {x | (f z x : EReal) ≤ (r : EReal)} := by
      ext z x
      simp [EReal.coe_le_coe_iff]
    rw [heq]
    exact h (r : EReal)
  · induction r using EReal.rec with
    | bot =>
      have heq : (fun _ : D ↦ (∅ : Set X)) = fun z ↦ {x | (f z x : EReal) ≤ ⊥} := by
        ext z x
        simp [EReal.bot_lt_coe, not_le_of_gt]
      rw [← heq]
      exact intersectionallyClosedValued_of_isClosed fun _ ↦ isClosed_empty
    | coe r₀ =>
      have heq : (fun z ↦ {x | (f z x : EReal) ≤ (r₀ : EReal)}) = fun z ↦ {x | f z x ≤ r₀} := by
        ext z x
        simp [EReal.coe_le_coe_iff]
      rw [heq]
      exact h r₀
    | top =>
      have heq : (fun _ : D ↦ (Set.univ : Set X)) = fun z ↦ {x | (f z x : EReal) ≤ ⊤} := by
        ext z x
        simp [le_top]
      rw [← heq]
      exact intersectionallyClosedValued_of_isClosed fun _ ↦ isClosed_univ

/-- A family of real-valued functions $f : D \to X \to \mathbb{R}$ is generally upper
semicontinuous iff its real superlevel correspondences $z \mapsto \{x \in X \mid r \le f(z, x)\}$
($r \in \mathbb{R}$) are intersectionally closed-valued. -/
lemma isGenUpperSemicontinuous_coe_iff [TopologicalSpace X] {f : D → X → ℝ} :
    IsGenUpperSemicontinuous (fun z x ↦ (f z x : EReal)) ↔
      ∀ r : ℝ, IntersectionallyClosedValued fun z ↦ {x | r ≤ f z x} := by
  rw [isGenUpperSemicontinuous_iff_isGenLowerSemicontinuous_neg]
  have hneg : (fun z x ↦ -(f z x : EReal)) = fun z x ↦ ((-f z x : ℝ) : EReal) := by
    ext z x
    simp
  rw [hneg, isGenLowerSemicontinuous_coe_iff]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have heq : (fun z ↦ {x | r ≤ f z x}) = fun z ↦ {x | -f z x ≤ -r} := by
      ext z x
      simp only [Set.mem_ofPred_eq]
      exact neg_le_neg_iff.symm
    rw [heq]
    exact h (-r)
  · have heq : (fun z ↦ {x | -f z x ≤ r}) = fun z ↦ {x | -r ≤ f z x} := by
      ext z x
      simp only [Set.mem_ofPred_eq]
      exact neg_le
    rw [heq]
    exact h (-r)

/-- Ordinary lower semicontinuity in the second variable implies general lower semicontinuity. -/
theorem isGenLowerSemicontinuous_of_lowerSemicontinuous [TopologicalSpace X] {f : D → X → ℝ}
    (hf : ∀ z, LowerSemicontinuous (f z)) :
    IsGenLowerSemicontinuous (fun z x ↦ (f z x : EReal)) := by
  rw [isGenLowerSemicontinuous_coe_iff]
  intro r
  exact intersectionallyClosedValued_of_isClosed fun z ↦ (hf z).isClosed_preimage r

/-- Ordinary upper semicontinuity in the second variable implies general upper semicontinuity. -/
theorem isGenUpperSemicontinuous_of_upperSemicontinuous [TopologicalSpace X] {f : D → X → ℝ}
    (hf : ∀ z, UpperSemicontinuous (f z)) :
    IsGenUpperSemicontinuous (fun z x ↦ (f z x : EReal)) := by
  rw [isGenUpperSemicontinuous_coe_iff]
  intro r
  exact intersectionallyClosedValued_of_isClosed fun z ↦ (hf z).isClosed_preimage r

end GeneralSemicontinuity

/-! ### Concrete Regularity Separation Witnesses -/

section RegularityWitnesses

private lemma zero_mem_closure_Icc_Ioc {c : ℝ} (hc : 0 < c) :
    (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈
      closure {x : Set.Icc (0 : ℝ) 1 | 0 < x.val ∧ x.val ≤ c} := by
  rw [mem_closure_iff]
  intro U hUopen h0U
  rw [isOpen_induced_iff] at hUopen
  rcases hUopen with ⟨V, hVopen, rfl⟩
  rcases Metric.isOpen_iff.mp hVopen 0 h0U with ⟨δ, hδ, hball⟩
  let t : ℝ := min c (min (δ / 2) 1)
  have ht_pos : 0 < t := lt_min hc (lt_min (half_pos hδ) zero_lt_one)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have ht_le_c : t ≤ c := min_le_left _ _
  have ht_lt_δ : t < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have ht_mem_V : t ∈ V := hball (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ)
  exact ⟨⟨t, ht_pos.le, ht_le_one⟩, ht_mem_V, ht_pos, ht_le_c⟩

/-- Separation witness on $\mathbb{R}$: the correspondence $y \mapsto [0, 1)$ ($y \le 0$),
$y \mapsto [0, 1]$ ($y > 0$) is intersectionally closed-valued without being transfer
closed-valued. -/
theorem intersectionallyClosedValued_real_Ico_and_not_transferClosedValued :
    IntersectionallyClosedValued (fun y : ℝ ↦ if y ≤ 0 then Set.Ico (0 : ℝ) 1 else Set.Icc 0 1) ∧
      ¬ TransferClosedValued (fun y : ℝ ↦ if y ≤ 0 then Set.Ico (0 : ℝ) 1 else Set.Icc 0 1) := by
  let F : ℝ → Set ℝ := fun y ↦ if y ≤ 0 then Set.Ico (0 : ℝ) 1 else Set.Icc 0 1
  have hcl : ∀ y, closure (F y) = Set.Icc (0 : ℝ) 1 := fun y ↦ by
    by_cases hy : y ≤ 0
    · simp only [F, hy, ↓reduceIte, closure_Ico zero_ne_one]
    · simp only [F, hy, ↓reduceIte, isClosed_Icc.closure_eq]
  have hinter : (⋂ y, F y) = Set.Ico (0 : ℝ) 1 := by
    refine Set.Subset.antisymm (Set.iInter_subset_of_subset 0 (by simp [F])) ?_
    refine Set.subset_iInter fun y ↦ ?_
    by_cases hy : y ≤ 0
    · simp [F, hy]
    · simp [F, hy, Set.Ico_subset_Icc_self]
  constructor
  · rw [intersectionallyClosedValued_iff, hinter, closure_Ico zero_ne_one,
      Set.iInter_congr hcl, Set.iInter_const]
  · intro htr
    have h1 : (1 : ℝ) ∈ ⋂ y, closure (F y) := Set.mem_iInter.mpr fun y ↦ by
      rw [hcl y]
      exact ⟨zero_le_one, le_rfl⟩
    rw [htr, hinter] at h1
    exact (lt_irrefl (1 : ℝ)) h1.2

/-- Complement dual separation witness on $\mathbb{R}$: the complement correspondence of
`intersectionallyClosedValued_real_Ico_and_not_transferClosedValued` is unionly open-valued
without being transfer open-valued. -/
theorem unionlyOpenValued_compl_real_Ico_and_not_transferOpenValued :
    UnionlyOpenValued (fun y : ℝ ↦ (if y ≤ 0 then Set.Ico (0 : ℝ) 1 else Set.Icc 0 1)ᶜ) ∧
      ¬ TransferOpenValued (fun y : ℝ ↦ (if y ≤ 0 then Set.Ico (0 : ℝ) 1 else Set.Icc 0 1)ᶜ) := by
  rcases intersectionallyClosedValued_real_Ico_and_not_transferClosedValued with ⟨h1, h2⟩
  exact ⟨unionlyOpenValued_compl_iff.mpr h1, fun h ↦ h2 (transferOpenValued_compl_iff.mp h)⟩

/-- Separation witness on $[0, 1]$: $F_1(0) = (0, 1/2]$, $F_1(y) = (0, 1]$ ($y > 0$) is
intersectionally closed-valued without being transfer closed-valued. -/
theorem intersectionallyClosedValued_Icc_Ioc_and_not_transferClosedValued :
    let F₁ : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) :=
      fun y ↦ if y.val = 0 then {x | 0 < x.val ∧ x.val ≤ 1 / 2} else {x | 0 < x.val}
    IntersectionallyClosedValued F₁ ∧ ¬ TransferClosedValued F₁ := by
  intro F₁
  let zeroPt : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let S₀ : Set (Set.Icc (0 : ℝ) 1) := {x | 0 < x.val ∧ x.val ≤ 1 / 2}
  have hinter : (⋂ y, F₁ y) = S₀ := by
    refine Set.Subset.antisymm (Set.iInter_subset_of_subset zeroPt ?_) ?_
    · simp only [F₁, zeroPt, ↓reduceIte, S₀, Subset.rfl]
    refine Set.subset_iInter fun y x hx ↦ ?_
    by_cases hy : y.val = 0
    · simpa only [F₁, hy, ↓reduceIte] using hx
    · simpa only [F₁, hy, ↓reduceIte, Set.mem_ofPred_eq] using hx.1
  have hcl_inter : (⋂ y, closure (F₁ y)) = closure S₀ := by
    refine Set.Subset.antisymm (Set.iInter_subset_of_subset zeroPt ?_) ?_
    · simp only [F₁, zeroPt, ↓reduceIte, S₀, Subset.rfl]
    exact Set.subset_iInter fun y ↦ closure_mono (by rw [← hinter]; exact Set.iInter_subset F₁ y)
  constructor
  · rw [intersectionallyClosedValued_iff, hinter, hcl_inter]
  · intro htr
    have h0_mem : zeroPt ∈ closure S₀ := zero_mem_closure_Icc_Ioc (by norm_num)
    rw [← hcl_inter, htr, hinter] at h0_mem
    exact (lt_irrefl (0 : ℝ)) h0_mem.1

/-- Complement dual separation witness on $[0, 1]$: the complement of $F_1$ is unionly
open-valued without being transfer open-valued. -/
theorem unionlyOpenValued_compl_Icc_Ioc_and_not_transferOpenValued :
    let F₁ : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) :=
      fun y ↦ if y.val = 0 then {x | 0 < x.val ∧ x.val ≤ 1 / 2} else {x | 0 < x.val}
    UnionlyOpenValued (fun y ↦ (F₁ y)ᶜ) ∧ ¬ TransferOpenValued (fun y ↦ (F₁ y)ᶜ) := by
  intro F₁
  rcases intersectionallyClosedValued_Icc_Ioc_and_not_transferClosedValued with ⟨h1, h2⟩
  exact ⟨unionlyOpenValued_compl_iff.mpr h1, fun h ↦ h2 (transferOpenValued_compl_iff.mp h)⟩

/-- Negative witness on $[0, 1]$: the correspondence $G(0) = \{0\}$, $G(y) = (0, y]$ ($y > 0$) is
not intersectionally closed-valued. -/
theorem not_intersectionallyClosedValued_Icc_zero_one :
    ¬ IntersectionallyClosedValued
      (fun y : Set.Icc (0 : ℝ) 1 ↦
        if y.val = 0 then {x : Set.Icc (0 : ℝ) 1 | x.val = 0} else {x | 0 < x.val ∧
          x.val ≤ y.val}) := by
  intro h
  let G : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) :=
    fun y ↦ if y.val = 0 then {x | x.val = 0} else {x | 0 < x.val ∧ x.val ≤ y.val}
  let zeroPt : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let onePt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hinter_empty : (⋂ y, G y) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have h0 := Set.mem_iInter.mp hx zeroPt
    have h1 := Set.mem_iInter.mp hx onePt
    simp only [G, zeroPt, ↓reduceIte, Set.mem_ofPred_eq] at h0
    simp only [G, onePt, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at h1
    linarith [h0, h1.1]
  have h0_in_inter : zeroPt ∈ ⋂ y, closure (G y) := by
    refine Set.mem_iInter.mpr fun y ↦ ?_
    by_cases hy : y.val = 0
    · refine subset_closure ?_
      simp only [G, hy, ↓reduceIte, Set.mem_ofPred_eq]
      rfl
    · have hy_pos : 0 < y.val := lt_of_le_of_ne y.property.1 (Ne.symm hy)
      have hG_eq : G y = {x : Set.Icc (0 : ℝ) 1 | 0 < x.val ∧ x.val ≤ y.val} := by
        simp only [G, hy, ↓reduceIte]
      rw [hG_eq]
      exact zero_mem_closure_Icc_Ioc hy_pos
  rw [intersectionallyClosedValued_iff, hinter_empty, closure_empty] at h
  rw [h] at h0_in_inter
  exact h0_in_inter

/-- Negative general lower semicontinuity witness on $[0, 1]$ corresponding to
`not_intersectionallyClosedValued_Icc_zero_one`. -/
theorem not_isGenLowerSemicontinuous_Icc_zero_one :
    ¬ IsGenLowerSemicontinuous
      (fun y x : Set.Icc (0 : ℝ) 1 ↦
        if (x.val = 0 ∧ 0 < y.val) ∨ y.val < x.val then (1 : EReal) else 0) := by
  intro h
  have h0 := h 0
  have heq :
      (fun y : Set.Icc (0 : ℝ) 1 ↦
        {x : Set.Icc (0 : ℝ) 1 |
          (if (x.val = 0 ∧ 0 < y.val) ∨ y.val < x.val then (1 : EReal) else 0) ≤ 0}) =
        fun y : Set.Icc (0 : ℝ) 1 ↦
          if y.val = 0 then {x : Set.Icc (0 : ℝ) 1 | x.val = 0}
          else {x | 0 < x.val ∧ x.val ≤ y.val} := by
    ext y x
    by_cases hy : y.val = 0
    · simp only [hy, lt_self_iff_false, and_false, false_or, ↓reduceIte, Set.mem_ofPred_eq]
      by_cases hx : 0 < x.val
      · simp [hx, show ¬ x.val = 0 from hx.ne']
      · have hx0 : x.val = 0 := le_antisymm (not_lt.mp hx) x.property.1
        simp [hx0]
    · have hy_pos : 0 < y.val := lt_of_le_of_ne y.property.1 (Ne.symm hy)
      simp only [hy, hy_pos, and_true, ↓reduceIte, Set.mem_ofPred_eq]
      by_cases hx0 : x.val = 0
      · simp [hx0]
      · have hx_pos : 0 < x.val := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
        by_cases hxy : y.val < x.val
        · simp [hx0, hxy, not_le.mpr hxy]
        · simp [hx0, hx_pos, hxy, not_lt.mp hxy]
  rw [heq] at h0
  exact not_intersectionallyClosedValued_Icc_zero_one h0

end RegularityWitnesses

end PaperLib.Topology
