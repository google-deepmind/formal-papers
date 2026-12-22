module

public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Topology.Spectral.Basic

import Mathlib.Topology.Order.UpperLowerSetTopology
import TauCeti.Topology.Spectral.ProConstructible

/-!
# Upper Vietoris Spaces, Compact Regular Opens, and Upper Vietoris Maps

This module develops specialization regular opens, compact specialization-regular opens
(`TopologicalSpace.CoReg`), upper Vietoris spaces (`UVSpace`), coherent spaces (`IsCoherentSpace`),
upper Vietoris maps (`IsUVMap`, `UVMap`), and the concrete category `UVSpaceCat` on canonical
`Mathlib` and `TauCeti` carriers, using `y ⤳ x` directly for the specialization preorder
$x \leqslant y$ (`Specialization.toEquiv_le_toEquiv`) and `GeneralizingMap` for the specialization
forth condition.

## Main declarations

- `TopologicalSpace.specInt`, `TopologicalSpace.specCl`, `TopologicalSpace.specCompl`,
  `TopologicalSpace.IsSpecRegularOpen`, `TopologicalSpace.IsCoReg`, `TopologicalSpace.CoReg`:
  specialization interior, closure, pseudocomplement, regular opens, and compact regular opens.
- `UVSpace`, `TopologicalSpace.CoReg.instBooleanAlgebra`, `TopologicalSpace.coRegFilterAt`,
  `IsCoherentSpace`, `isCoherentSpace_iff_prespectralSpace_and_quasiSeparatedSpace`,
  `UVSpace.instCompactSpace`, `UVSpace.instPrespectralSpace`, `UVSpace.instQuasiSeparatedSpace`,
  `UVSpace.isCoherentSpace`, `UVSpace.instQuasiSober`, `UVSpace.instSpectralSpace`,
  `TopologicalSpace.compactOpensFilterAt`,
  `UVSpace.existsUnique_compactOpensFilterAt_eq_of_isPrime`: upper Vietoris spaces, Boolean algebra
  structure on `CoReg`, coherence characterization, and choice-free unconditional spectrality.
- `IsUVMap`, `isUVMap_iff_isSpectralMap_and_generalizingMap`,
  `IsUVMap.isQuotientMap_of_surjective`, `UVMap`, `UVMap.coRegHom`, `UVSpaceCat`,
  `UVSpaceCat.isoOfHomeomorph`: upper Vietoris maps, spectral/generalizing and quotient-map bridges,
  contravariant `CoReg` functoriality, and the concrete category of upper Vietoris spaces.
- `TopologicalSpace.focalFinTwoTopology`, `exists_nontrivial_focalFinTwo_uvSpace`,
  `exists_nontrivial_nonDiscrete_not_uvSpace`, `TopologicalSpace.doubledNatTopology`,
  `exists_nontrivial_not_isCoherentSpace`: nontrivial positive and negative witnesses.

## References

* Joseph McDonald, *Canonical completion and duality for cylindric ortholattices and cylindric
  Boolean algebras*, arXiv:2507.17715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section SpecializationRegularOpens

variable {X : Type*} [TopologicalSpace X]

/-- The specialization upper-set interior $\mathrm{Int}_\leqslant(U) = \{x \in X \mid
\forall y,\, y \leadsto x \to y \in U\}$ of $U \subseteq X$. -/
def specInt (U : Set X) : Set X := {x : X | ∀ y : X, y ⤳ x → y ∈ U}

/-- Definitional expansion of `TopologicalSpace.specInt`. -/
lemma specInt_def (U : Set X) : specInt U = {x : X | ∀ y : X, y ⤳ x → y ∈ U} := rfl

/-- Membership in `TopologicalSpace.specInt U` holds iff every $y \leadsto x$ lies in $U$. -/
@[grind =]
lemma mem_specInt_iff {U : Set X} {x : X} : x ∈ specInt U ↔ ∀ y : X, y ⤳ x → y ∈ U := Iff.rfl

/-- The specialization upper-set closure $\mathrm{Cl}_\leqslant(U) = \{x \in X \mid
\exists y,\, y \leadsto x \wedge y \in U\}$ of $U \subseteq X$. -/
def specCl (U : Set X) : Set X := {x : X | ∃ y : X, y ⤳ x ∧ y ∈ U}

/-- Definitional expansion of `TopologicalSpace.specCl`. -/
lemma specCl_def (U : Set X) : specCl U = {x : X | ∃ y : X, y ⤳ x ∧ y ∈ U} := rfl

/-- Membership in `TopologicalSpace.specCl U` holds iff some $y \in U$ satisfies $y \leadsto x$.
-/
@[grind =]
lemma mem_specCl_iff {U : Set X} {x : X} : x ∈ specCl U ↔ ∃ y : X, y ⤳ x ∧ y ∈ U := Iff.rfl

/-- The specialization upper-set pseudocomplement $U^* = \{x \in X \mid
\forall y,\, y \leadsto x \to y \notin U\}$ of $U \subseteq X$. -/
def specCompl (U : Set X) : Set X := {x : X | ∀ y : X, y ⤳ x → y ∉ U}

/-- Definitional expansion of `TopologicalSpace.specCompl`. -/
lemma specCompl_def (U : Set X) : specCompl U = {x : X | ∀ y : X, y ⤳ x → y ∉ U} := rfl

/-- Membership in `TopologicalSpace.specCompl U` holds iff no $y \leadsto x$ lies in $U$. -/
@[grind =]
lemma mem_specCompl_iff {U : Set X} {x : X} : x ∈ specCompl U ↔ ∀ y : X, y ⤳ x → y ∉ U := Iff.rfl

/-- A subset $U \subseteq X$ is specialization-regular open if $U^{**} = U$. -/
def IsSpecRegularOpen (U : Set X) : Prop := specCompl (specCompl U) = U

/-- Unfolding characterization of `TopologicalSpace.IsSpecRegularOpen`. -/
@[simp, grind =]
lemma isSpecRegularOpen_iff {U : Set X} : IsSpecRegularOpen U ↔ specCompl (specCompl U) = U :=
  Iff.rfl

/-- A subset $U \subseteq X$ is compact specialization-regular open (`IsCoReg`) if it is
quasi-compact, open, and specialization-regular open. -/
def IsCoReg (U : Set X) : Prop := IsCompact U ∧ IsOpen U ∧ IsSpecRegularOpen U

/-- Unfolding characterization of `TopologicalSpace.IsCoReg`. -/
@[grind =]
lemma isCoReg_iff {U : Set X} : IsCoReg U ↔ IsCompact U ∧ IsOpen U ∧ IsSpecRegularOpen U := Iff.rfl

/-- De Morgan duality $\mathrm{Int}_\leqslant(U) = X \setminus \mathrm{Cl}_\leqslant(X \setminus U)$
for specialization interior and closure. -/
theorem specInt_eq_compl_specCl_compl (U : Set X) : specInt U = (specCl Uᶜ)ᶜ := by
  ext x; simp only [mem_specInt_iff, Set.mem_compl_iff, mem_specCl_iff, not_exists, not_and,
    Classical.not_not]

/-- Identity $U^* = \mathrm{Int}_\leqslant(X \setminus U)$. -/
theorem specCompl_eq_specInt_compl (U : Set X) : specCompl U = specInt Uᶜ := rfl

/-- Identity $U^{**} = \mathrm{Int}_\leqslant(\mathrm{Cl}_\leqslant(U))$. -/
theorem specCompl_specCompl_eq_specInt_specCl (U : Set X) :
    specCompl (specCompl U) = specInt (specCl U) := by
  have hc : specCompl U = (specCl U)ᶜ := by
    ext x; simp only [mem_specCompl_iff, Set.mem_compl_iff, mem_specCl_iff, not_exists, not_and]
  rw [specCompl_eq_specInt_compl, hc, compl_compl]

/-- The specialization pseudocomplement of $\emptyset$ is `Set.univ`. -/
@[simp] lemma specCompl_empty : specCompl (∅ : Set X) = Set.univ := by
  ext x; simp [mem_specCompl_iff]

/-- The specialization pseudocomplement of `Set.univ` is $\emptyset$. -/
@[simp] lemma specCompl_univ : specCompl (Set.univ : Set X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx x specializes_rfl trivial

/-- Antitonicity of `TopologicalSpace.specCompl` under set inclusion. -/
theorem specCompl_anti {U V : Set X} (hUV : U ⊆ V) : specCompl V ⊆ specCompl U :=
  fun _ hx y hyx hyU ↦ hx y hyx (hUV hyU)

/-- Every open subset is contained in its double specialization pseudocomplement. -/
theorem _root_.IsOpen.subset_specCompl_specCompl {U : Set X} (hU : IsOpen U) :
    U ⊆ specCompl (specCompl U) :=
  fun _ hx y hyx hy ↦ hy y specializes_rfl (hyx.mem_open hU hx)

/-- Every specialization-regular open subset is upward closed along `y ⤳ x`. -/
theorem IsSpecRegularOpen.mem_of_specializes {U : Set X} (hU : IsSpecRegularOpen U)
    {x y : X} (hyx : y ⤳ x) (hx : x ∈ U) : y ∈ U := by
  rw [← hU] at hx ⊢; exact fun z hzy ↦ hx z (hzy.trans hyx)

/-- De Morgan law $(U \cup V)^* = U^* \cap V^*$ for `TopologicalSpace.specCompl`. -/
theorem specCompl_union (U V : Set X) : specCompl (U ∪ V) = specCompl U ∩ specCompl V := by
  ext x; simp only [mem_specCompl_iff, Set.mem_union, not_or, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hyx ↦ (h y hyx).1, fun y hyx ↦ (h y hyx).2⟩,
    fun h y hyx ↦ ⟨h.1 y hyx, h.2 y hyx⟩⟩

/-- Binary intersections preserve specialization-regular open subsets. -/
theorem IsSpecRegularOpen.inter {U V : Set X} (hU : IsSpecRegularOpen U)
    (hV : IsSpecRegularOpen V) : IsSpecRegularOpen (U ∩ V) := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨?_, ?_⟩) fun x hx y hyx hy ↦
    hy y specializes_rfl ⟨hU.mem_of_specializes hyx hx.1, hV.mem_of_specializes hyx hx.2⟩
  · exact hU ▸ specCompl_anti (specCompl_anti Set.inter_subset_left) hx
  · exact hV ▸ specCompl_anti (specCompl_anti Set.inter_subset_right) hx

/-- The empty set is compact specialization-regular open in every topological space. -/
theorem isCoReg_empty : IsCoReg (∅ : Set X) :=
  ⟨isCompact_empty, isOpen_empty, by simp [IsSpecRegularOpen]⟩

variable (X) in
/-- The bundled type $\mathcal{COREG}(X)$ of compact specialization-regular open subsets of $X$. -/
def CoReg : Type _ := {U : Set X // IsCoReg U}

namespace CoReg

/-- `SetLike` instance viewing an element of `CoReg X` as a subset of $X$. -/
instance instSetLike : SetLike (CoReg X) X where
  coe U := U.val
  coe_injective _ _ h := Subtype.ext h

/-- Construct an element of `CoReg X` from $U \subseteq X$ and `IsCoReg U`. -/
def mk (U : Set X) (hU : IsCoReg U) : CoReg X := ⟨U, hU⟩

/-- Definitional expansion of `CoReg.mk`. -/
lemma mk_def (U : Set X) (hU : IsCoReg U) : mk U hU = ⟨U, hU⟩ := rfl

/-- Two elements of `CoReg X` are equal iff they contain the same points. -/
@[ext] theorem ext {U V : CoReg X} (h : ∀ x : X, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

/-- Coercing `CoReg.mk U hU` to `Set X` returns $U$. -/
@[simp, grind =] lemma coe_mk (U : Set X) (hU : IsCoReg U) : (mk U hU : Set X) = U := rfl

/-- Membership in `CoReg.mk U hU` coincides with membership in $U$. -/
@[simp, grind =] lemma mem_mk (U : Set X) (hU : IsCoReg U) (x : X) : x ∈ mk U hU ↔ x ∈ U := Iff.rfl

/-- Every element of `CoReg X` satisfies `TopologicalSpace.IsCoReg`. -/
theorem isCoReg (U : CoReg X) : IsCoReg (U : Set X) := U.property

/-- Every element of `CoReg X` is quasi-compact. -/
theorem isCompact (U : CoReg X) : IsCompact (U : Set X) := U.property.1

/-- Every element of `CoReg X` is open. -/
theorem isOpen (U : CoReg X) : IsOpen (U : Set X) := U.property.2.1

/-- Every element of `CoReg X` is specialization-regular open. -/
theorem isSpecRegularOpen (U : CoReg X) : IsSpecRegularOpen (U : Set X) := U.property.2.2

/-- Inclusion partial order on `CoReg X`. -/
instance instPartialOrder : PartialOrder (CoReg X) := PartialOrder.ofSetLike (CoReg X)

/-- Bottom element $\emptyset$ of `CoReg X`. -/
instance instOrderBot : OrderBot (CoReg X) where
  bot := mk ∅ isCoReg_empty
  bot_le _ := Set.empty_subset _

/-- Coercing `⊥ : CoReg X` to `Set X` yields $\emptyset$. -/
@[simp] lemma coe_bot : ((⊥ : CoReg X) : Set X) = ∅ := rfl

/-- No point belongs to `⊥ : CoReg X`. -/
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : CoReg X) := Set.notMem_empty x

/-- Canonical inclusion of `CoReg X` into `TopologicalSpace.CompactOpens X`. -/
def toCompactOpens (U : CoReg X) : CompactOpens X := ⟨⟨(U : Set X), U.isCompact⟩, U.isOpen⟩

/-- Definitional expansion of `CoReg.toCompactOpens`. -/
lemma toCompactOpens_def (U : CoReg X) :
    U.toCompactOpens = ⟨⟨(U : Set X), U.isCompact⟩, U.isOpen⟩ := rfl

/-- Coercing `U.toCompactOpens` to `Set X` returns `(U : Set X)`. -/
@[simp, grind =]
lemma coe_toCompactOpens (U : CoReg X) : (U.toCompactOpens : Set X) = (U : Set X) := rfl

end CoReg

end SpecializationRegularOpens

end TopologicalSpace

section UpperVietorisSpaces

open TopologicalSpace

/-- An upper Vietoris space (`UVSpace`) is a $T_0$ space $X$ in which `IsCoReg` subsets are closed
under $\cap$ and `specCompl`, form a topological basis for $X$, and every proper order filter in
`CoReg X` is `{U | x ∈ U}` for some $x \in X$. -/
class UVSpace (X : Type*) [TopologicalSpace X] : Prop extends T0Space X where
  /-- Binary intersections preserve compact specialization-regular open subsets. -/
  inter_isCoReg : ∀ ⦃U V : Set X⦄, IsCoReg U → IsCoReg V → IsCoReg (U ∩ V)
  /-- Specialization pseudocomplements preserve compact specialization-regular open subsets. -/
  specCompl_isCoReg : ∀ ⦃U : Set X⦄, IsCoReg U → IsCoReg (specCompl U)
  /-- Compact specialization-regular open subsets form a topological basis for $X$. -/
  isTopologicalBasis_isCoReg : IsTopologicalBasis {U : Set X | IsCoReg U}
  /-- Every proper order filter in `CoReg X` equals `{U | x ∈ U}` for some point $x \in X$. -/
  exists_eq_of_isProper :
    ∀ F : Order.PFilter (CoReg X), F.IsProper → ∃ x : X, (F : Set (CoReg X)) = {U | x ∈ U}

variable {X : Type*} [TopologicalSpace X]

/-- Unfolding characterization of `UVSpace X`. -/
@[grind =]
lemma uvSpace_iff :
    UVSpace X ↔
      T0Space X ∧
        (∀ ⦃U V : Set X⦄, IsCoReg U → IsCoReg V → IsCoReg (U ∩ V)) ∧
        (∀ ⦃U : Set X⦄, IsCoReg U → IsCoReg (specCompl U)) ∧
        IsTopologicalBasis {U : Set X | IsCoReg U} ∧
        ∀ F : Order.PFilter (CoReg X), F.IsProper → ∃ x : X, (F : Set (CoReg X)) = {U | x ∈ U} :=
  ⟨fun h ↦ ⟨h.toT0Space, h.inter_isCoReg, h.specCompl_isCoReg, h.isTopologicalBasis_isCoReg,
      h.exists_eq_of_isProper⟩,
    fun ⟨ht0, hinter, hcompl, hbas, hprop⟩ ↦
      { toT0Space := ht0, inter_isCoReg := hinter, specCompl_isCoReg := hcompl,
        isTopologicalBasis_isCoReg := hbas, exists_eq_of_isProper := hprop }⟩

namespace TopologicalSpace

/-- In an upper Vietoris space, `Set.univ` belongs to `IsCoReg` as `specCompl ∅`. -/
theorem isCoReg_univ [UVSpace X] : IsCoReg (Set.univ : Set X) :=
  specCompl_empty (X := X) ▸ UVSpace.specCompl_isCoReg isCoReg_empty

/-- In an upper Vietoris space, $\mathrm{Int}_\leqslant(\mathrm{Cl}_\leqslant(U \cup V))$ preserves
`IsCoReg`. -/
theorem isCoReg_specInt_specCl_union [UVSpace X] {U V : Set X}
    (hU : IsCoReg U) (hV : IsCoReg V) : IsCoReg (specInt (specCl (U ∪ V))) := by
  rw [← specCompl_specCompl_eq_specInt_specCl, specCompl_union]
  exact UVSpace.specCompl_isCoReg
    (UVSpace.inter_isCoReg (UVSpace.specCompl_isCoReg hU) (UVSpace.specCompl_isCoReg hV))

namespace CoReg

/-- Relative pseudocomplement $U \Rightarrow V = (U \cap V^*)^*$ in `CoReg X`. -/
def imp [UVSpace X] (U V : CoReg X) : CoReg X :=
  mk (specCompl ((U : Set X) ∩ specCompl (V : Set X)))
    (UVSpace.specCompl_isCoReg
      (UVSpace.inter_isCoReg U.isCoReg (UVSpace.specCompl_isCoReg V.isCoReg)))

/-- Definitional expansion of `CoReg.imp`. -/
lemma imp_def [UVSpace X] (U V : CoReg X) :
    imp U V = mk (specCompl ((U : Set X) ∩ specCompl (V : Set X)))
      (UVSpace.specCompl_isCoReg
        (UVSpace.inter_isCoReg U.isCoReg (UVSpace.specCompl_isCoReg V.isCoReg))) := rfl

/-- Coercing `CoReg.imp U V` to `Set X` yields `specCompl (U ∩ specCompl V)`. -/
@[simp, grind =]
lemma coe_imp [UVSpace X] (U V : CoReg X) :
    (imp U V : Set X) = specCompl ((U : Set X) ∩ specCompl (V : Set X)) := rfl

/-- Residuation law `U ∩ V ⊆ W ↔ U ⊆ imp V W` on `CoReg X`. -/
lemma subset_imp_iff [UVSpace X] {U V W : CoReg X} :
    (U : Set X) ∩ (V : Set X) ⊆ (W : Set X) ↔ (U : Set X) ⊆ (imp V W : Set X) := by
  refine ⟨fun h x hx y hyx hyVW ↦ ?_, fun h x hxUV ↦ ?_⟩
  · exact hyVW.2 y specializes_rfl (h ⟨U.isSpecRegularOpen.mem_of_specializes hyx hx, hyVW.1⟩)
  · rw [← W.isSpecRegularOpen]
    exact fun y hyx hyW ↦ h hxUV.1 y hyx ⟨V.isSpecRegularOpen.mem_of_specializes hyx hxUV.2, hyW⟩

/-- Left inclusion `(U : Set X) ⊆ specInt (specCl (U ∪ V))` for `CoReg` joins. -/
lemma le_specInt_specCl_union_left (U V : CoReg X) :
    (U : Set X) ⊆ specInt (specCl ((U : Set X) ∪ (V : Set X))) := by
  rw [← specCompl_specCompl_eq_specInt_specCl]
  exact Set.subset_union_left.trans (U.isOpen.union V.isOpen).subset_specCompl_specCompl

/-- Right inclusion `(V : Set X) ⊆ specInt (specCl (U ∪ V))` for `CoReg` joins. -/
lemma le_specInt_specCl_union_right (U V : CoReg X) :
    (V : Set X) ⊆ specInt (specCl ((U : Set X) ∪ (V : Set X))) := by
  rw [← specCompl_specCompl_eq_specInt_specCl]
  exact Set.subset_union_right.trans (U.isOpen.union V.isOpen).subset_specCompl_specCompl

/-- Least-upper-bound property for `specInt (specCl (U ∪ V))` in `CoReg X`. -/
lemma specInt_specCl_union_subset {U V W : CoReg X}
    (hUW : (U : Set X) ⊆ (W : Set X)) (hVW : (V : Set X) ⊆ (W : Set X)) :
    specInt (specCl ((U : Set X) ∪ (V : Set X))) ⊆ (W : Set X) := by
  rw [← specCompl_specCompl_eq_specInt_specCl, ← W.isSpecRegularOpen]
  exact specCompl_anti (specCompl_anti (Set.union_subset hUW hVW))

/-- For every upper Vietoris space $X$, `CoReg X` forms a Boolean algebra with $\bot = \emptyset$,
$\top = X$, $U \sqcap V = U \cap V$,
$U \sqcup V = \mathrm{Int}_\leqslant(\mathrm{Cl}_\leqslant(U \cup V))$, and $U^c = U^*$. -/
instance instBooleanAlgebra [UVSpace X] : BooleanAlgebra (CoReg X) where
  __ := instPartialOrder
  __ := instOrderBot
  top := mk Set.univ isCoReg_univ
  le_top _ _ _ := trivial
  inf U V := mk ((U : Set X) ∩ (V : Set X)) (UVSpace.inter_isCoReg U.isCoReg V.isCoReg)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup U V := mk (specInt (specCl ((U : Set X) ∪ (V : Set X))))
    (isCoReg_specInt_specCl_union U.isCoReg V.isCoReg)
  le_sup_left U V _ hx := le_specInt_specCl_union_left U V hx
  le_sup_right U V _ hx := le_specInt_specCl_union_right U V hx
  sup_le _ _ _ h₁ h₂ _ hx := specInt_specCl_union_subset h₁ h₂ hx
  compl U := mk (specCompl (U : Set X)) (UVSpace.specCompl_isCoReg U.isCoReg)
  sdiff U V := mk ((U : Set X) ∩ specCompl (V : Set X))
    (UVSpace.inter_isCoReg U.isCoReg (UVSpace.specCompl_isCoReg V.isCoReg))
  sdiff_eq _ _ := rfl
  himp := imp
  himp_eq U V := by
    have heq : (imp U V : Set X) = specInt (specCl ((V : Set X) ∪ specCompl (U : Set X))) := by
      rw [coe_imp, ← specCompl_specCompl_eq_specInt_specCl, specCompl_union, U.isSpecRegularOpen,
        Set.inter_comm]
    exact SetLike.ext' heq
  inf_compl_le_bot _ x hx := hx.2 x specializes_rfl hx.1
  top_le_sup_compl U := by
    have huniv : (Set.univ : Set X) ⊆ specInt (specCl ((U : Set X) ∪ specCompl (U : Set X))) := by
      rw [← specCompl_specCompl_eq_specInt_specCl, specCompl_union]
      exact fun _ _ y _ hy ↦ hy.2 y specializes_rfl hy.1
    exact fun _ hx ↦ huniv hx
  le_sup_inf U V W := by
    let VW : CoReg X := mk ((V : Set X) ∩ (W : Set X)) (UVSpace.inter_isCoReg V.isCoReg W.isCoReg)
    let Z : CoReg X := mk (specInt (specCl ((U : Set X) ∪ (VW : Set X))))
      (isCoReg_specInt_specCl_union U.isCoReg VW.isCoReg)
    let UV : CoReg X := mk (specInt (specCl ((U : Set X) ∪ (V : Set X))))
      (isCoReg_specInt_specCl_union U.isCoReg V.isCoReg)
    let UW : CoReg X := mk (specInt (specCl ((U : Set X) ∪ (W : Set X))))
      (isCoReg_specInt_specCl_union U.isCoReg W.isCoReg)
    have hsub : (UV : Set X) ∩ (UW : Set X) ⊆ (Z : Set X) := by
      refine (subset_imp_iff (U := UV) (V := UW) (W := Z)).mpr (specInt_specCl_union_subset ?_ ?_)
      · exact subset_imp_iff.mp (Set.inter_subset_left.trans (le_specInt_specCl_union_left U VW))
      · rw [← subset_imp_iff, Set.inter_comm, subset_imp_iff]
        exact specInt_specCl_union_subset
          (subset_imp_iff.mp (Set.inter_subset_left.trans (le_specInt_specCl_union_left U VW)))
          (subset_imp_iff.mp
            (Set.inter_comm (W : Set X) (V : Set X) ▸ le_specInt_specCl_union_right U VW))
    exact fun _ hx ↦ hsub hx

/-- Coercing `⊤ : CoReg X` to `Set X` yields `Set.univ`. -/
@[simp] lemma coe_top [UVSpace X] : ((⊤ : CoReg X) : Set X) = Set.univ := rfl

/-- Every point of $X$ belongs to `⊤ : CoReg X`. -/
@[simp] lemma mem_top [UVSpace X] (x : X) : x ∈ (⊤ : CoReg X) := trivial

/-- Coercing `U ⊓ V` in `CoReg X` to `Set X` yields `U ∩ V`. -/
@[simp] lemma coe_inf [UVSpace X] (U V : CoReg X) :
    ((U ⊓ V : CoReg X) : Set X) = (U : Set X) ∩ (V : Set X) := rfl

/-- Coercing `U ⊔ V` in `CoReg X` to `Set X` yields `specInt (specCl (U ∪ V))`. -/
@[simp] lemma coe_sup [UVSpace X] (U V : CoReg X) :
    ((U ⊔ V : CoReg X) : Set X) = specInt (specCl ((U : Set X) ∪ (V : Set X))) := rfl

/-- Coercing `U ⊔ V` in `CoReg X` to `Set X` equals `specCompl (specCompl (U ∪ V))`. -/
lemma coe_sup_eq_specCompl [UVSpace X] (U V : CoReg X) :
    ((U ⊔ V : CoReg X) : Set X) = specCompl (specCompl ((U : Set X) ∪ (V : Set X))) :=
  (specCompl_specCompl_eq_specInt_specCl ((U : Set X) ∪ (V : Set X))).symm

/-- Coercing `Uᶜ` in `CoReg X` to `Set X` yields `specCompl U`. -/
@[simp] lemma coe_compl [UVSpace X] (U : CoReg X) :
    ((Uᶜ : CoReg X) : Set X) = specCompl (U : Set X) := rfl

/-- Coercing `U \ V` in `CoReg X` to `Set X` yields `U ∩ specCompl V`. -/
@[simp] lemma coe_sdiff [UVSpace X] (U V : CoReg X) :
    ((U \ V : CoReg X) : Set X) = (U : Set X) ∩ specCompl (V : Set X) := rfl

/-- Coercing `U ⇨ V` in `CoReg X` to `Set X` yields `specCompl (U ∩ specCompl V)`. -/
@[simp] lemma coe_himp [UVSpace X] (U V : CoReg X) :
    ((U ⇨ V : CoReg X) : Set X) = specCompl ((U : Set X) ∩ specCompl (V : Set X)) := rfl

end CoReg

/-- The proper order filter $\mathcal{COREG}_X(x) = \{U \in \mathcal{COREG}(X) \mid x \in U\}$. -/
def coRegFilterAt [UVSpace X] (x : X) : Order.PFilter (CoReg X) :=
  (Order.IsPFilter.of_def (F := {U : CoReg X | x ∈ U}) ⟨⊤, CoReg.mem_top x⟩
    (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
    (fun hUV hxU ↦ hUV hxU)).toPFilter

/-- A `CoReg X` subset belongs to `coRegFilterAt x` if and only if it contains `x`. -/
@[simp, grind =]
lemma mem_coRegFilterAt_iff [UVSpace X] {x : X} {U : CoReg X} : U ∈ coRegFilterAt x ↔ x ∈ U :=
  Iff.rfl

/-- The underlying set of `coRegFilterAt x` is `{U : CoReg X | x ∈ U}`. -/
@[simp]
lemma coe_coRegFilterAt [UVSpace X] (x : X) :
    (coRegFilterAt x : Set (CoReg X)) = {U : CoReg X | x ∈ U} := rfl

/-- For every point $x$ of an upper Vietoris space $X$, `coRegFilterAt x` is proper. -/
theorem isProper_coRegFilterAt [UVSpace X] (x : X) : (coRegFilterAt x).IsProper :=
  Order.PFilter.isProper_of_notMem (x := ⊥) (CoReg.notMem_bot x)

/-- Every proper order filter in `CoReg X` equals `coRegFilterAt x` for some $x \in X$. -/
theorem _root_.UVSpace.exists_coRegFilterAt_eq [UVSpace X] {F : Order.PFilter (CoReg X)}
    (hF : F.IsProper) : ∃ x : X, F = coRegFilterAt x :=
  let ⟨x, hx⟩ := UVSpace.exists_eq_of_isProper F hF; ⟨x, SetLike.ext' hx⟩

/-- In an upper Vietoris space $X$, $y \leadsto x$ iff `coRegFilterAt x ≤ coRegFilterAt y`. -/
theorem specializes_iff_coRegFilterAt_le [UVSpace X] {x y : X} :
    y ⤳ x ↔ coRegFilterAt x ≤ coRegFilterAt y := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h U hxU ↦ h U U.isOpen hxU, fun h W hW hxW ↦ ?_⟩
  obtain ⟨U, hU, hxU, hUW⟩ :=
    UVSpace.isTopologicalBasis_isCoReg.exists_subset_of_mem_open hxW hW
  exact hUW (h (mem_coRegFilterAt_iff.mpr hxU) : CoReg.mk U hU ∈ coRegFilterAt y)

/-- On an upper Vietoris space $X$, `coRegFilterAt` is injective. -/
theorem coRegFilterAt_injective [UVSpace X] : Function.Injective (coRegFilterAt (X := X)) :=
  fun _ _ h ↦
    ((specializes_iff_coRegFilterAt_le.mpr h.ge).antisymm
      (specializes_iff_coRegFilterAt_le.mpr h.le)).eq

end TopologicalSpace

variable (X) in
/-- A topological space $X$ is coherent (`IsCoherentSpace`) if binary intersections of
quasi-compact open subsets are quasi-compact and quasi-compact opens form a topological basis. -/
def IsCoherentSpace : Prop :=
  (∀ ⦃U V : Set X⦄, IsCompact U → IsOpen U → IsCompact V → IsOpen V → IsCompact (U ∩ V)) ∧
    IsTopologicalBasis {U : Set X | IsOpen U ∧ IsCompact U}

/-- Unfolding characterization of `IsCoherentSpace X`. -/
@[grind =]
lemma isCoherentSpace_iff :
    IsCoherentSpace X ↔
      (∀ ⦃U V : Set X⦄, IsCompact U → IsOpen U → IsCompact V → IsOpen V → IsCompact (U ∩ V)) ∧
        IsTopologicalBasis {U : Set X | IsOpen U ∧ IsCompact U} := Iff.rfl

/-- A topological space is coherent if and only if it is both prespectral and quasi-separated. -/
theorem isCoherentSpace_iff_prespectralSpace_and_quasiSeparatedSpace :
    IsCoherentSpace X ↔ PrespectralSpace X ∧ QuasiSeparatedSpace X :=
  ⟨fun ⟨hinter, hbas⟩ ↦ ⟨⟨hbas⟩, ⟨fun _ _ hUo hUc hVo hVc ↦ hinter hUc hUo hVc hVo⟩⟩,
    fun ⟨hpre, _⟩ ↦
      ⟨fun U V hUc hUo hVc hVo ↦ QuasiSeparatedSpace.inter_isCompact U V hUo hUc hVo hVc,
        hpre.isTopologicalBasis⟩⟩

namespace UVSpace

/-- Every quasi-compact open subset of an upper Vietoris space is a finite union of `CoReg` opens.
-/
theorem exists_finset_coReg_eq_of_isCompact_isOpen [UVSpace X] {U : Set X}
    (hUc : IsCompact U) (hUo : IsOpen U) :
    ∃ s : Finset (CoReg X), U = ⋃ W ∈ s, (W : Set X) := by
  classical
  let Sub : Type _ := {W : CoReg X // (W : Set X) ⊆ U}
  have hcov : U ⊆ ⋃ w : Sub, (w.val : Set X) := fun x hx ↦ by
    obtain ⟨W, hW, hxW, hWU⟩ := UVSpace.isTopologicalBasis_isCoReg.exists_subset_of_mem_open hx hUo
    exact Set.mem_iUnion.mpr ⟨⟨CoReg.mk W hW, hWU⟩, hxW⟩
  obtain ⟨t, ht⟩ :=
      hUc.elim_finite_subcover (fun w : Sub ↦ (w.val : Set X)) (fun w ↦ w.val.isOpen) hcov
  refine ⟨t.image Subtype.val, Set.Subset.antisymm (ht.trans fun x hx ↦ ?_) ?_⟩
  · rcases Set.mem_iUnion₂.mp hx with ⟨w, hwt, hxw⟩
    exact Set.mem_iUnion₂.mpr ⟨w.val, Finset.mem_image_of_mem _ hwt, hxw⟩
  · refine Set.iUnion₂_subset fun W hW ↦ ?_
    rcases Finset.mem_image.mp hW with ⟨w, _, rfl⟩; exact w.property

/-- Every upper Vietoris space is quasi-compact. -/
instance (priority := 100) instCompactSpace [UVSpace X] : CompactSpace X := ⟨isCoReg_univ.1⟩

/-- Every upper Vietoris space is prespectral. -/
instance (priority := 100) instPrespectralSpace [UVSpace X] : PrespectralSpace X :=
  .of_isTopologicalBasis UVSpace.isTopologicalBasis_isCoReg fun _ hU ↦ hU.1

/-- Every upper Vietoris space is quasi-separated. -/
instance (priority := 100) instQuasiSeparatedSpace [UVSpace X] :
    QuasiSeparatedSpace X where
  inter_isCompact U V hUo hUc hVo hVc := by
    obtain ⟨s, rfl⟩ := UVSpace.exists_finset_coReg_eq_of_isCompact_isOpen hUc hUo
    obtain ⟨t, rfl⟩ := UVSpace.exists_finset_coReg_eq_of_isCompact_isOpen hVc hVo
    have hEq : (⋃ A ∈ s, (A : Set X)) ∩ (⋃ B ∈ t, (B : Set X)) =
        ⋃ A ∈ s, ⋃ B ∈ t, ((A ⊓ B : CoReg X) : Set X) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, CoReg.coe_inf]
      exact ⟨fun ⟨⟨A, hAs, hxA⟩, ⟨B, hBt, hxB⟩⟩ ↦ ⟨A, hAs, B, hBt, hxA, hxB⟩,
        fun ⟨A, hAs, B, hBt, hxA, hxB⟩ ↦ ⟨⟨A, hAs, hxA⟩, ⟨B, hBt, hxB⟩⟩⟩
    rw [hEq]
    exact s.finite_toSet.isCompact_biUnion fun A _ ↦
      t.finite_toSet.isCompact_biUnion fun B _ ↦ (A ⊓ B).isCompact

/-- Every upper Vietoris space is coherent. -/
theorem isCoherentSpace [UVSpace X] : IsCoherentSpace X :=
  isCoherentSpace_iff_prespectralSpace_and_quasiSeparatedSpace.mpr ⟨inferInstance, inferInstance⟩

/-- Every upper Vietoris space is quasi-sober. -/
instance (priority := 100) instQuasiSober [UVSpace X] : QuasiSober X where
  sober {S} hSirr hScl := by
    let F : Order.PFilter (CoReg X) :=
      (Order.IsPFilter.of_def (F := {U : CoReg X | (S ∩ (U : Set X)).Nonempty})
        ⟨⊤, by simpa only [Set.mem_ofPred_eq, CoReg.coe_top, Set.inter_univ] using hSirr.nonempty⟩
        (fun U hU V hV ↦ ⟨U ⊓ V,
          hSirr.isPreirreducible (U : Set X) (V : Set X) U.isOpen V.isOpen hU hV,
          inf_le_left, inf_le_right⟩)
        (fun hUV hU ↦ hU.mono (Set.inter_subset_inter_right S hUV))).toPFilter
    have hMemF : ∀ U : CoReg X, U ∈ F ↔ (S ∩ (U : Set X)).Nonempty := fun _ ↦ Iff.rfl
    obtain ⟨x, hx⟩ := UVSpace.exists_coRegFilterAt_eq
      (Order.PFilter.isProper_of_notMem (F := F) (x := ⊥) (by simp [hMemF]))
    have hMem : ∀ U : CoReg X, (S ∩ (U : Set X)).Nonempty ↔ x ∈ U := fun U ↦ by
      simpa only [hMemF, mem_coRegFilterAt_iff] using SetLike.ext_iff.mp hx U
    have hxS : x ∈ S := by
      by_contra hxnot
      obtain ⟨U, hU, hxU, hUS⟩ :=
        UVSpace.isTopologicalBasis_isCoReg.exists_subset_of_mem_open hxnot hScl.isOpen_compl
      obtain ⟨y, hyS, hyU⟩ := (hMem (CoReg.mk U hU)).mpr hxU
      exact hUS hyU hyS
    refine ⟨x, Set.Subset.antisymm (hScl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxS))
      (fun y hyS ↦ ?_)⟩
    by_contra hynot
    obtain ⟨U, hU, hyU, hUcl⟩ :=
      UVSpace.isTopologicalBasis_isCoReg.exists_subset_of_mem_open hynot
        isClosed_closure.isOpen_compl
    exact hUcl ((hMem (CoReg.mk U hU)).mp ⟨y, hyS, hyU⟩) (subset_closure (Set.mem_singleton x))

/-- Every upper Vietoris space is unconditionally a spectral space. -/
instance (priority := 100) instSpectralSpace [UVSpace X] : SpectralSpace X where

end UVSpace

namespace TopologicalSpace

/-- The order filter $\mathcal{CO}_X(x) = \{U \in \mathcal{CO}(X) \mid x \in U\}$ of quasi-compact
open neighborhoods of $x$ in an upper Vietoris space $X$. -/
def compactOpensFilterAt [UVSpace X] (x : X) : Order.PFilter (CompactOpens X) :=
  (Order.IsPFilter.of_def (F := {U : CompactOpens X | x ∈ (U : Set X)}) ⟨⊤, trivial⟩
    (fun U hU V hV ↦ ⟨⟨⟨(U : Set X) ∩ (V : Set X),
        QuasiSeparatedSpace.inter_isCompact (U : Set X) (V : Set X) U.isOpen U.isCompact
          V.isOpen V.isCompact⟩, U.isOpen.inter V.isOpen⟩,
      ⟨hU, hV⟩, Set.inter_subset_left, Set.inter_subset_right⟩)
    (fun hUV hxU ↦ hUV hxU)).toPFilter

/-- A quasi-compact open set belongs to `compactOpensFilterAt x` iff it contains `x`. -/
@[simp, grind =]
lemma mem_compactOpensFilterAt_iff [UVSpace X] {x : X} {U : CompactOpens X} :
    U ∈ compactOpensFilterAt x ↔ x ∈ (U : Set X) := Iff.rfl

end TopologicalSpace

/-- Compact-open prime-filter sobriety of an upper Vietoris space $X$: every prime filter in
`TopologicalSpace.CompactOpens X` equals `TopologicalSpace.compactOpensFilterAt x` for a unique
point $x \in X$. -/
theorem UVSpace.existsUnique_compactOpensFilterAt_eq_of_isPrime [UVSpace X]
    {P : Order.PFilter (CompactOpens X)} (hP : P.IsPrime) :
    ∃! x : X, P = compactOpensFilterAt x := by
  have hPbot : (⊥ : CompactOpens X) ∉ P := Order.PFilter.isProper_iff_bot_notMem.mp hP.isProper
  have hPsup : ∀ {A B : CompactOpens X}, A ⊔ B ∈ P → A ∈ P ∨ B ∈ P := fun hAB ↦ by
    by_contra! hnot; exact (hP.compl_ideal.toIdeal.sup_mem hnot.1 hnot.2) hAB
  let F : Order.PFilter (CoReg X) :=
    (Order.IsPFilter.of_def (F := {W : CoReg X | W.toCompactOpens ∈ P}) ⟨⊤, P.top_mem⟩
      (fun U hU V hV ↦ by
        obtain ⟨K₀, hK₀, hK₀U, hK₀V⟩ := P.directed U.toCompactOpens hU V.toCompactOpens hV
        exact ⟨U ⊓ V, P.mem_of_le (Set.subset_inter hK₀U hK₀V) hK₀, inf_le_left, inf_le_right⟩)
      (fun hUV hU ↦ P.mem_of_le hUV hU)).toPFilter
  have hMemF : ∀ W : CoReg X, W ∈ F ↔ W.toCompactOpens ∈ P := fun _ ↦ Iff.rfl
  obtain ⟨x, hx⟩ := UVSpace.exists_coRegFilterAt_eq
    (Order.PFilter.isProper_of_notMem (F := F) (x := ⊥) fun h ↦ hPbot ((hMemF ⊥).mp h))
  have hW : ∀ W : CoReg X, W.toCompactOpens ∈ P ↔ x ∈ W := fun W ↦ by
    simpa only [hMemF, mem_coRegFilterAt_iff] using SetLike.ext_iff.mp hx W
  have hSup : ∀ s : Finset (CoReg X), s.sup CoReg.toCompactOpens ∈ P ↔ ∃ W ∈ s, x ∈ W := by
    classical
    intro s; induction s using Finset.induction with
    | empty => simpa using hPbot
    | insert a s _ ih =>
      simp only [Finset.sup_insert, Finset.mem_insert, exists_eq_or_imp, ← hW a]
      exact ⟨fun h ↦ (hPsup h).elim Or.inl (fun hs ↦ Or.inr (ih.mp hs)),
        fun h ↦ h.elim (P.mem_of_le le_sup_left) (fun hs ↦ P.mem_of_le le_sup_right (ih.mpr hs))⟩
  have hPx : P = compactOpensFilterAt x := SetLike.ext fun K ↦ by
    obtain ⟨s, hs⟩ := UVSpace.exists_finset_coReg_eq_of_isCompact_isOpen K.isCompact K.isOpen
    have hKeq : K = s.sup CoReg.toCompactOpens := SetLike.ext' <|
      hs.trans (CompactOpens.coe_finsetSup (f := CoReg.toCompactOpens)).symm
    rw [hKeq, hSup s, mem_compactOpensFilterAt_iff, ← hKeq, hs]
    simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]
  refine ⟨x, hPx, fun y hy ↦ coRegFilterAt_injective (SetLike.ext fun W ↦ ?_)⟩
  have hxy := SetLike.ext_iff.mp (hPx.symm.trans hy) W.toCompactOpens
  simpa only [mem_coRegFilterAt_iff, mem_compactOpensFilterAt_iff, CoReg.coe_toCompactOpens,
    SetLike.mem_coe] using hxy.symm

end UpperVietorisSpaces

section UpperVietorisMaps

open TopologicalSpace

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $f : X \to Y$ is an upper Vietoris map (`IsUVMap`) if preimages of quasi-compact open
subsets of $Y$ are quasi-compact and open in $X$, and $f$ satisfies `GeneralizingMap`. -/
def IsUVMap (f : X → Y) : Prop :=
  (∀ ⦃U : Set Y⦄, IsCompact U → IsOpen U → IsCompact (f ⁻¹' U) ∧ IsOpen (f ⁻¹' U)) ∧
    GeneralizingMap f

/-- Unfolding characterization of `IsUVMap f`. -/
@[grind =]
lemma isUVMap_iff {f : X → Y} :
    IsUVMap f ↔
      (∀ ⦃U : Set Y⦄, IsCompact U → IsOpen U → IsCompact (f ⁻¹' U) ∧ IsOpen (f ⁻¹' U)) ∧
        GeneralizingMap f := Iff.rfl

/-- Preimage of a quasi-compact open subset along an upper Vietoris map is quasi-compact. -/
theorem IsUVMap.isCompact_preimage {f : X → Y} (hf : IsUVMap f) {U : Set Y}
    (hUc : IsCompact U) (hUo : IsOpen U) : IsCompact (f ⁻¹' U) := (hf.1 hUc hUo).1

/-- Preimage of a quasi-compact open subset along an upper Vietoris map is open. -/
theorem IsUVMap.isOpen_preimage {f : X → Y} (hf : IsUVMap f) {U : Set Y}
    (hUc : IsCompact U) (hUo : IsOpen U) : IsOpen (f ⁻¹' U) := (hf.1 hUc hUo).2

/-- Every upper Vietoris map is a generalizing map. -/
theorem IsUVMap.generalizingMap {f : X → Y} (hf : IsUVMap f) : GeneralizingMap f := hf.2

/-- Specialization forth property of an upper Vietoris map: if $y' \leadsto f(x)$, there exists
$y \in X$ with $y \leadsto x$ and $f(y) = y'$. -/
theorem IsUVMap.exists_specializes_and_apply_eq {f : X → Y} (hf : IsUVMap f) {x : X} {y' : Y}
    (hy' : y' ⤳ f x) : ∃ y : X, y ⤳ x ∧ f y = y' := hf.2 hy'

/-- Every generalizing spectral map is an upper Vietoris map. -/
theorem IsSpectralMap.isUVMap {f : X → Y} (hf : IsSpectralMap f) (hg : GeneralizingMap f) :
    IsUVMap f :=
  ⟨fun _ hUc hUo ↦ ⟨hf.isCompact_preimage_of_isOpen hUo hUc, hUo.preimage hf.continuous⟩, hg⟩

/-- Into a prespectral target $Y$, every upper Vietoris map is continuous. -/
theorem IsUVMap.continuous [PrespectralSpace Y] {f : X → Y} (hf : IsUVMap f) : Continuous f := by
  refine continuous_def.mpr fun W hW ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨U, ⟨hUo, hUc⟩, hfxU, hUW⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := Y)).exists_subset_of_mem_open hx hW
  exact ⟨f ⁻¹' U, Set.preimage_mono hUW, hf.isOpen_preimage hUc hUo, hfxU⟩

/-- Into a prespectral target $Y$, every upper Vietoris map is a spectral map. -/
theorem IsUVMap.isSpectralMap [PrespectralSpace Y] {f : X → Y} (hf : IsUVMap f) :
    IsSpectralMap f := ⟨hf.continuous, fun _ hUo hUc ↦ hf.isCompact_preimage hUc hUo⟩

/-- Into a prespectral target $Y$, `IsUVMap f` holds iff `IsSpectralMap f ∧ GeneralizingMap f`. -/
theorem isUVMap_iff_isSpectralMap_and_generalizingMap [PrespectralSpace Y] {f : X → Y} :
    IsUVMap f ↔ IsSpectralMap f ∧ GeneralizingMap f :=
  ⟨fun hf ↦ ⟨hf.isSpectralMap, hf.generalizingMap⟩, fun ⟨hspec, hgen⟩ ↦ hspec.isUVMap hgen⟩

/-- A surjective upper Vietoris map from a compact, quasi-sober, quasi-separated prespectral space
(in particular any spectral or upper Vietoris space) onto a spectral space is a quotient map. -/
theorem IsUVMap.isQuotientMap_of_surjective [CompactSpace X] [QuasiSober X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] [SpectralSpace Y] {f : X → Y} (hf : IsUVMap f)
    (hsurj : Function.Surjective f) : Topology.IsQuotientMap f :=
  hf.isSpectralMap.isQuotientMap_of_generalizingMap hf.generalizingMap hsurj

/-- The identity map on any topological space is an upper Vietoris map. -/
theorem IsUVMap.id : IsUVMap (_root_.id : X → X) :=
  ⟨fun _ hUc hUo ↦ ⟨hUc, hUo⟩, fun _ y' hy' ↦ ⟨y', hy', rfl⟩⟩

/-- Composition of upper Vietoris maps is an upper Vietoris map. -/
theorem IsUVMap.comp {g : Y → Z} {f : X → Y} (hg : IsUVMap g) (hf : IsUVMap f) :
    IsUVMap (g ∘ f) :=
  ⟨fun _ hUc hUo ↦ let ⟨hgc, hgo⟩ := hg.1 hUc hUo; hf.1 hgc hgo,
    hf.generalizingMap.comp hg.generalizingMap⟩

/-- Every homeomorphism $e : X \simeq_t Y$ is an upper Vietoris map. -/
theorem IsUVMap.ofHomeomorph (e : X ≃ₜ Y) : IsUVMap e :=
  ⟨fun _ hUc hUo ↦ ⟨e.isCompact_preimage.mpr hUc, hUo.preimage e.continuous⟩,
    e.isOpenEmbedding.generalizingMap⟩

/-- Preimage under an upper Vietoris map into a prespectral target commutes with `specInt`. -/
theorem IsUVMap.preimage_specInt [PrespectralSpace Y] {f : X → Y} (hf : IsUVMap f) (U : Set Y) :
    f ⁻¹' specInt U = specInt (f ⁻¹' U) := by
  ext x; simp only [Set.mem_preimage, mem_specInt_iff]
  refine ⟨fun h y hyx ↦ h (f y) (hyx.map hf.continuous), fun h y' hy' ↦ ?_⟩
  obtain ⟨y, hyx, rfl⟩ := hf.exists_specializes_and_apply_eq hy'; exact h y hyx

/-- Preimage under an upper Vietoris map into a prespectral target commutes with `specCompl`. -/
theorem IsUVMap.preimage_specCompl [PrespectralSpace Y] {f : X → Y} (hf : IsUVMap f) (U : Set Y) :
    f ⁻¹' specCompl U = specCompl (f ⁻¹' U) := hf.preimage_specInt Uᶜ

/-- Preimage under an upper Vietoris map into a prespectral target preserves `IsCoReg`. -/
theorem IsUVMap.isCoReg_preimage [PrespectralSpace Y] {f : X → Y} (hf : IsUVMap f) {U : Set Y}
    (hU : IsCoReg U) : IsCoReg (f ⁻¹' U) :=
  ⟨hf.isCompact_preimage hU.1 hU.2.1, hf.isOpen_preimage hU.1 hU.2.1, by
    rw [isSpecRegularOpen_iff, ← hf.preimage_specCompl, ← hf.preimage_specCompl, hU.2.2]⟩

variable (X Y) in
/-- Bundled upper Vietoris maps (`UVMap X Y`) between topological spaces $X$ and $Y$. -/
def UVMap : Type _ := {f : X → Y // IsUVMap f}

namespace UVMap

/-- `FunLike` instance for bundled upper Vietoris maps. -/
instance instFunLike : FunLike (UVMap X Y) X Y where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

/-- Construct a bundled `UVMap` from $f : X \to Y$ and `IsUVMap f`. -/
def mk (f : X → Y) (hf : IsUVMap f) : UVMap X Y := ⟨f, hf⟩

/-- Definitional expansion of `UVMap.mk`. -/
lemma mk_def (f : X → Y) (hf : IsUVMap f) : mk f hf = ⟨f, hf⟩ := rfl

/-- Two bundled upper Vietoris maps are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : UVMap X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

/-- Coercing `UVMap.mk f hf` to `X → Y` yields `f`. -/
@[simp] lemma coe_mk (f : X → Y) (hf : IsUVMap f) : (mk f hf : X → Y) = f := rfl

/-- Evaluating `UVMap.mk f hf` at `x` yields `f x`. -/
@[simp, grind =] lemma mk_apply (f : X → Y) (hf : IsUVMap f) (x : X) : mk f hf x = f x := rfl

/-- Every bundled `UVMap` satisfies `IsUVMap`. -/
theorem isUVMap (f : UVMap X Y) : IsUVMap f := f.property

/-- Every bundled `UVMap` into a prespectral space is continuous. -/
theorem continuous [PrespectralSpace Y] (f : UVMap X Y) : Continuous f := f.isUVMap.continuous

/-- Every bundled `UVMap` into a prespectral space is a spectral map. -/
theorem isSpectralMap [PrespectralSpace Y] (f : UVMap X Y) : IsSpectralMap f :=
  f.isUVMap.isSpectralMap

/-- A surjective bundled `UVMap` from a compact, quasi-sober, quasi-separated prespectral space
onto a spectral space is a quotient map. -/
theorem isQuotientMap_of_surjective [CompactSpace X] [QuasiSober X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] [SpectralSpace Y] (f : UVMap X Y) (hsurj : Function.Surjective f) :
    Topology.IsQuotientMap f := f.isUVMap.isQuotientMap_of_surjective hsurj

variable (X) in
/-- The identity upper Vietoris map on $X$. -/
def id : UVMap X X := mk _root_.id IsUVMap.id

/-- Evaluating `UVMap.id X` at `x` returns `x`. -/
@[simp] lemma id_apply (x : X) : UVMap.id X x = x := rfl

/-- Composition of bundled upper Vietoris maps. -/
def comp (g : UVMap Y Z) (f : UVMap X Y) : UVMap X Z := mk (g ∘ f) (g.isUVMap.comp f.isUVMap)

/-- Applying `g.comp f` to `x` yields `g (f x)`. -/
@[simp] lemma comp_apply (g : UVMap Y Z) (f : UVMap X Y) (x : X) : g.comp f x = g (f x) := rfl

/-- Left identity law for `UVMap.comp`. -/
@[simp] lemma id_comp (f : UVMap X Y) : (UVMap.id Y).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for `UVMap.comp`. -/
@[simp] lemma comp_id (f : UVMap X Y) : f.comp (UVMap.id X) = f := ext fun _ ↦ rfl

/-- Any homeomorphism $e : X \simeq_t Y$ induces a bundled upper Vietoris map. -/
def ofHomeomorph (e : X ≃ₜ Y) : UVMap X Y := mk e (IsUVMap.ofHomeomorph e)

/-- Applying `UVMap.ofHomeomorph e` to `x` yields `e x`. -/
@[simp] lemma ofHomeomorph_apply (e : X ≃ₜ Y) (x : X) : ofHomeomorph e x = e x := rfl

/-- Preimage under a bundled `UVMap` into a prespectral space commutes with `specInt`. -/
theorem preimage_specInt [PrespectralSpace Y] (f : UVMap X Y) (U : Set Y) :
    f ⁻¹' specInt U = specInt (f ⁻¹' U) := f.isUVMap.preimage_specInt U

/-- Preimage under a bundled `UVMap` into a prespectral space commutes with `specCompl`. -/
theorem preimage_specCompl [PrespectralSpace Y] (f : UVMap X Y) (U : Set Y) :
    f ⁻¹' specCompl U = specCompl (f ⁻¹' U) := f.isUVMap.preimage_specCompl U

/-- Preimage under a bundled `UVMap` into a prespectral space preserves `IsCoReg`. -/
theorem isCoReg_preimage [PrespectralSpace Y] (f : UVMap X Y) {U : Set Y} (hU : IsCoReg U) :
    IsCoReg (f ⁻¹' U) := f.isUVMap.isCoReg_preimage hU

/-- Contravariant Boolean algebra homomorphism
$f^{-1} : \mathcal{COREG}(Y) \to \mathcal{COREG}(X)$ induced by a bundled `UVMap`. -/
def coRegHom [UVSpace X] [UVSpace Y] (f : UVMap X Y) :
    BoundedLatticeHom (CoReg Y) (CoReg X) where
  toFun U := CoReg.mk (f ⁻¹' (U : Set Y)) (f.isCoReg_preimage U.isCoReg)
  map_sup' U V := CoReg.ext fun x ↦ by
    have hEq : f ⁻¹' ((U ⊔ V : CoReg Y) : Set Y) =
        ((CoReg.mk (f ⁻¹' (U : Set Y)) (f.isCoReg_preimage U.isCoReg) ⊔
          CoReg.mk (f ⁻¹' (V : Set Y)) (f.isCoReg_preimage V.isCoReg) : CoReg X) : Set X) := by
      rw [CoReg.coe_sup_eq_specCompl, CoReg.coe_sup_eq_specCompl, CoReg.coe_mk, CoReg.coe_mk,
        ← Set.preimage_union, f.preimage_specCompl, f.preimage_specCompl]
    exact Set.ext_iff.mp hEq x
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Coercing `f.coRegHom U` to `Set X` yields `f ⁻¹' (U : Set Y)`. -/
@[simp]
lemma coe_coRegHom_apply [UVSpace X] [UVSpace Y] (f : UVMap X Y) (U : CoReg Y) :
    (f.coRegHom U : Set X) = f ⁻¹' (U : Set Y) := rfl

/-- Membership in `f.coRegHom U` holds iff `f x ∈ U`. -/
@[simp, grind =]
lemma mem_coRegHom_apply_iff [UVSpace X] [UVSpace Y] (f : UVMap X Y) (U : CoReg Y) (x : X) :
    x ∈ f.coRegHom U ↔ f x ∈ U := Iff.rfl

/-- `coRegHom` sends `UVMap.id X` to the identity homomorphism on `CoReg X`. -/
@[simp]
lemma coRegHom_id [UVSpace X] : (UVMap.id X).coRegHom = BoundedLatticeHom.id (CoReg X) :=
  BoundedLatticeHom.ext fun _ ↦ CoReg.ext fun _ ↦ Iff.rfl

/-- `coRegHom` reverses composition of bundled `UVMap`s. -/
@[simp]
lemma coRegHom_comp [UVSpace X] [UVSpace Y] [UVSpace Z] (g : UVMap Y Z) (f : UVMap X Y) :
    (g.comp f).coRegHom = f.coRegHom.comp g.coRegHom :=
  BoundedLatticeHom.ext fun _ ↦ CoReg.ext fun _ ↦ Iff.rfl

end UVMap

end UpperVietorisMaps

section UVSpaceCategory

open CategoryTheory

universe u

/-- The bundled category `UVSpaceCat` of upper Vietoris spaces and upper Vietoris maps. -/
structure UVSpaceCat : Type (u + 1) where
  /-- The underlying carrier type of the upper Vietoris space. -/
  carrier : Type u
  /-- The `TopologicalSpace` structure on `UVSpaceCat.carrier`. -/
  [instTopologicalSpace : TopologicalSpace carrier]
  /-- The `UVSpace` property on `UVSpaceCat.carrier`. -/
  [instUVSpace : UVSpace carrier]

attribute [instance] UVSpaceCat.instTopologicalSpace UVSpaceCat.instUVSpace

namespace UVSpaceCat

/-- Coercion from `UVSpaceCat` to its underlying carrier type in universe $u$. -/
instance instCoeSort : CoeSort UVSpaceCat.{u} (Type u) := ⟨UVSpaceCat.carrier⟩

/-- Bundle a type $X$ equipped with `TopologicalSpace` and `UVSpace` into `UVSpaceCat`. -/
def of (X : Type u) [TopologicalSpace X] [UVSpace X] : UVSpaceCat.{u} := ⟨X⟩

/-- Definitional expansion of `UVSpaceCat.of`. -/
lemma of_def (X : Type u) [TopologicalSpace X] [UVSpace X] : of X = ⟨X⟩ := rfl

/-- Coercing `UVSpaceCat.of X` to `Type u` returns `X`. -/
@[simp] lemma coe_of (X : Type u) [TopologicalSpace X] [UVSpace X] : (of X : Type u) = X := rfl

/-- `CategoryTheory.LargeCategory` structure on `UVSpaceCat` with morphisms `UVMap`. -/
instance instLargeCategory : LargeCategory UVSpaceCat.{u} where
  Hom X Y := UVMap X Y
  id X := UVMap.id X
  comp f g := g.comp f

/-- `FunLike` instance on morphisms in `UVSpaceCat`. -/
instance instFunLikeHom (X Y : UVSpaceCat.{u}) : FunLike (X ⟶ Y) X Y := UVMap.instFunLike

/-- `CategoryTheory.ConcreteCategory` instance on `UVSpaceCat`. -/
instance instConcreteCategory : ConcreteCategory UVSpaceCat.{u} (fun X Y ↦ UVMap X Y) where
  hom f := f
  ofHom f := f

/-- Two morphisms in `UVSpaceCat` are equal iff they agree pointwise. -/
@[ext] theorem hom_ext {X Y : UVSpaceCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  UVMap.ext h

/-- Any homeomorphism $e : X \simeq_t Y$ between upper Vietoris spaces defines an isomorphism in
`UVSpaceCat`. -/
@[simps hom inv]
def isoOfHomeomorph {X Y : UVSpaceCat.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom (UVMap.ofHomeomorph e)
  inv := ConcreteCategory.ofHom (UVMap.ofHomeomorph e.symm)
  hom_inv_id := UVMap.ext e.symm_apply_apply
  inv_hom_id := UVMap.ext e.apply_symm_apply

end UVSpaceCat

end UVSpaceCategory

section Witnesses

namespace TopologicalSpace

/-- Three-point topology on `Option (Fin 2)` with focal point `none` whose only open neighborhood
is `Set.univ`, realizing the proper-filter spectrum of the four-element Boolean algebra. -/
@[instance_reducible]
def focalFinTwoTopology : TopologicalSpace (Option (Fin 2)) where
  IsOpen W := none ∈ W → W = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter _ _ hU hV h := by rw [hU h.1, hV h.2, Set.univ_inter]
  isOpen_sUnion _ hS := fun ⟨W, hWS, hnW⟩ ↦
    Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hWS) (hS W hWS hnW)

/-- Topology on $\mathbb{N} \oplus \mathrm{Fin}\;2$ with two focal points whose open neighborhoods
contain `Set.range Sum.inl`, exhibiting two quasi-compact opens whose intersection is non-compact.
-/
@[instance_reducible]
def doubledNatTopology : TopologicalSpace (ℕ ⊕ Fin 2) where
  IsOpen W := (Sum.inr 0 ∈ W → Set.range Sum.inl ⊆ W) ∧ (Sum.inr 1 ∈ W → Set.range Sum.inl ⊆ W)
  isOpen_univ := ⟨fun _ ↦ Set.subset_univ _, fun _ ↦ Set.subset_univ _⟩
  isOpen_inter _ _ h₁ h₂ :=
    ⟨fun h ↦ Set.subset_inter (h₁.1 h.1) (h₂.1 h.2),
      fun h ↦ Set.subset_inter (h₁.2 h.1) (h₂.2 h.2)⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨W, hWS, h0W⟩ ↦ ((hS W hWS).1 h0W).trans (Set.subset_sUnion_of_mem hWS),
      fun ⟨W, hWS, h1W⟩ ↦ ((hS W hWS).2 h1W).trans (Set.subset_sUnion_of_mem hWS)⟩

end TopologicalSpace

open TopologicalSpace

private lemma specializes_focalFinTwo_iff {x y : Option (Fin 2)} :
    @Specializes (Option (Fin 2)) focalFinTwoTopology y x ↔ x = none ∨ y = x := by
  let _ : TopologicalSpace (Option (Fin 2)) := focalFinTwoTopology
  rw [specializes_iff_forall_open]; refine ⟨fun h ↦ ?_, fun h W hW hxW ↦ ?_⟩
  · cases x with
    | none => exact Or.inl rfl
    | some i => exact Or.inr (Set.mem_singleton_iff.mp (h {some i} (fun hn ↦ by simp at hn) rfl))
  · rcases h with rfl | rfl; exacts [hW hxW ▸ trivial, hxW]

private lemma specCompl_focalFinTwo_singleton (i : Fin 2) :
    @specCompl (Option (Fin 2)) focalFinTwoTopology {some i} = {some (1 - i)} := by
  let _ : TopologicalSpace (Option (Fin 2)) := focalFinTwoTopology
  ext ( _ | j )
  · simp only [mem_specCompl_iff, specializes_focalFinTwo_iff, Set.mem_singleton_iff, true_or,
      true_imp_iff, reduceCtorEq, iff_false, not_forall, Classical.not_not]
    exact ⟨some i, rfl⟩
  · simp only [mem_specCompl_iff, specializes_focalFinTwo_iff, Set.mem_singleton_iff, reduceCtorEq,
      false_or, forall_eq, Option.some.injEq]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> decide

/-- Classification of compact specialization-regular open subsets of `Option (Fin 2)` under
`TopologicalSpace.focalFinTwoTopology`: they are precisely $\emptyset$, $\{\mathrm{some}\;0\}$,
$\{\mathrm{some}\;1\}$, and $\mathrm{univ}$. -/
theorem isCoReg_focalFinTwo_iff (U : Set (Option (Fin 2))) :
    @IsCoReg (Option (Fin 2)) focalFinTwoTopology U ↔
      U = ∅ ∨ U = {some 0} ∨ U = {some 1} ∨ U = Set.univ := by
  let _ : TopologicalSpace (Option (Fin 2)) := focalFinTwoTopology
  have hsingle (i : Fin 2) : IsCoReg ({some i} : Set (Option (Fin 2))) := by
    refine ⟨(Set.toFinite _).isCompact, fun hn ↦ by simp at hn, ?_⟩
    rw [isSpecRegularOpen_iff, specCompl_focalFinTwo_singleton i,
      specCompl_focalFinTwo_singleton (1 - i)]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rfl
  refine ⟨fun ⟨_, hUo, hUreg⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hn : none ∈ U
    · exact Or.inr (Or.inr (Or.inr (hUo hn)))
    · by_cases h0 : some 0 ∈ U <;> by_cases h1 : some 1 ∈ U
      · exfalso
        have hc : specCompl U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          rcases x with _ | j; · exact hx (some 0) (specializes_focalFinTwo_iff.mpr (Or.inl rfl)) h0
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> exact hx _ specializes_rfl ‹_›
        exact hn ((by rw [← hUreg, hc, specCompl_empty] : U = Set.univ) ▸ trivial)
      · refine Or.inr (Or.inl (Set.ext fun x ↦ ?_)); rcases x with _ | j; · simp [hn]
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [h0, h1]
      · refine Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_))); rcases x with _ | j; · simp [hn]
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [h0, h1]
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ↦ ?_)
        rcases x with _ | j; · exact hn
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> assumption
  · rcases h with rfl | rfl | rfl | rfl
    exacts [isCoReg_empty, hsingle 0, hsingle 1,
      ⟨(Set.toFinite _).isCompact, fun _ ↦ rfl, by simp [IsSpecRegularOpen]⟩]

/-- Positive non-vacuity witness for `UVSpace`: `Option (Fin 2)` equipped with
`TopologicalSpace.focalFinTwoTopology` is a nontrivial non-discrete upper Vietoris space. -/
theorem exists_nontrivial_focalFinTwo_uvSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧ UVSpace X := by
  let _ : TopologicalSpace (Option (Fin 2)) := focalFinTwoTopology
  have ht0 : T0Space (Option (Fin 2)) :=
    (t0Space_iff_inseparable (Option (Fin 2))).mpr fun x y h ↦ by
      rcases specializes_focalFinTwo_iff.mp h.specializes with rfl | hxy
      · rcases specializes_focalFinTwo_iff.mp h.symm.specializes with hy | hy
        exacts [hy, hy.symm]
      · exact hxy
  have hnd : ¬ DiscreteTopology (Option (Fin 2)) := fun hd ↦ by
    let _ := hd
    have ho : IsOpen ({none} : Set (Option (Fin 2))) := isOpen_discrete _
    have hmem : (some 0 : Option (Fin 2)) ∈ ({none} : Set (Option (Fin 2))) := ho rfl ▸ trivial
    simp at hmem
  refine ⟨Option (Fin 2), focalFinTwoTopology, inferInstance, hnd,
    { toT0Space := ht0
      inter_isCoReg := fun U V hU hV ↦ by
        rcases (isCoReg_focalFinTwo_iff U).mp hU with rfl | rfl | rfl | rfl <;>
          rcases (isCoReg_focalFinTwo_iff V).mp hV with rfl | rfl | rfl | rfl <;>
          rw [isCoReg_focalFinTwo_iff] <;> simp
      specCompl_isCoReg := fun U hU ↦ by
        rcases (isCoReg_focalFinTwo_iff U).mp hU with rfl | rfl | rfl | rfl
        · rw [specCompl_empty, isCoReg_focalFinTwo_iff]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [specCompl_focalFinTwo_singleton 0, isCoReg_focalFinTwo_iff]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rw [specCompl_focalFinTwo_singleton 1, isCoReg_focalFinTwo_iff]
          exact Or.inr (Or.inl rfl)
        · rw [specCompl_univ]; exact isCoReg_empty
      isTopologicalBasis_isCoReg :=
        isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.2.1) fun
          | none, W, hxW, hW => ⟨Set.univ, (isCoReg_focalFinTwo_iff _).mpr
              (Or.inr (Or.inr (Or.inr rfl))), trivial, by rw [hW hxW]⟩
          | some i, W, hxW, _ => ⟨{some i}, Set.mem_ofPred.mpr <| by
              rw [isCoReg_focalFinTwo_iff]
              rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
              exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))],
            rfl, Set.singleton_subset_iff.mpr hxW⟩
      exists_eq_of_isProper := fun F hF ↦ by
        let U₀ := CoReg.mk {some 0} ((isCoReg_focalFinTwo_iff _).mpr (Or.inr (Or.inl rfl)))
        let U₁ := CoReg.mk {some 1} ((isCoReg_focalFinTwo_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        let Utop := CoReg.mk Set.univ ((isCoReg_focalFinTwo_iff _).mpr
          (Or.inr (Or.inr (Or.inr rfl))))
        have hbot : (⊥ : CoReg (Option (Fin 2))) ∉ F :=
          Order.PFilter.isProper_iff_bot_notMem.mp hF
        have htop : Utop ∈ F := let ⟨W, hWF⟩ := F.nonempty; F.mem_of_le (fun _ _ ↦ trivial) hWF
        have hcases (W : CoReg (Option (Fin 2))) : W = ⊥ ∨ W = U₀ ∨ W = U₁ ∨ W = Utop := by
          rcases (isCoReg_focalFinTwo_iff (W : Set (Option (Fin 2)))).mp W.isCoReg with
            h | h | h | h
          exacts [Or.inl (SetLike.ext' h), Or.inr (Or.inl (SetLike.ext' h)),
            Or.inr (Or.inr (Or.inl (SetLike.ext' h))), Or.inr (Or.inr (Or.inr (SetLike.ext' h)))]
        by_cases h0 : U₀ ∈ F <;> by_cases h1 : U₁ ∈ F
        · exfalso
          obtain ⟨W, hWF, hW0, hW1⟩ := F.directed U₀ h0 U₁ h1
          refine hbot ((CoReg.ext fun x ↦ ?_ : W = ⊥) ▸ hWF)
          simp only [CoReg.notMem_bot, iff_false]; intro hxW
          have h01 : (0 : Fin 2) = 1 := Option.some.inj
            ((Set.mem_singleton_iff.mp (hW0 hxW)).symm.trans (Set.mem_singleton_iff.mp (hW1 hxW)))
          simp at h01
        · exact ⟨some 0, Set.ext fun W ↦ by
            rcases hcases W with rfl | rfl | rfl | rfl <;> simp [U₀, U₁, Utop, hbot, h0, h1, htop]⟩
        · exact ⟨some 1, Set.ext fun W ↦ by
            rcases hcases W with rfl | rfl | rfl | rfl <;> simp [U₀, U₁, Utop, hbot, h0, h1, htop]⟩
        · exact ⟨none, Set.ext fun W ↦ by
            rcases hcases W with rfl | rfl | rfl | rfl <;>
              simp [U₀, U₁, Utop, hbot, h0, h1, htop]⟩ }⟩

/-- Negative non-tautology witness for `UVSpace`: `Topology.WithUpperSet (Fin 2)` is a nontrivial
non-discrete $T_0$ space failing `UVSpace` since $\{1\}^{**} = \mathrm{univ} \ne \{1\}$. -/
theorem exists_nontrivial_nonDiscrete_not_uvSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T0Space X ∧ Nontrivial X ∧ ¬ DiscreteTopology X ∧ ¬ UVSpace X := by
  let a0 : Topology.WithUpperSet (Fin 2) := Topology.WithUpperSet.toUpperSet 0
  let a1 : Topology.WithUpperSet (Fin 2) := Topology.WithUpperSet.toUpperSet 1
  have ha01 : a0 ≤ a1 := by decide
  have ht0 : T0Space (Topology.WithUpperSet (Fin 2)) :=
    (t0Space_iff_inseparable (Topology.WithUpperSet (Fin 2))).mpr fun x y h ↦ by
      have hxy : x ≤ y := Topology.IsUpperSet.specializes_iff_le.mp h.symm.specializes
      have hyx : y ≤ x := Topology.IsUpperSet.specializes_iff_le.mp h.specializes
      exact Topology.WithUpperSet.ofUpperSet.injective (le_antisymm (α := Fin 2) hxy hyx)
  have hnt : Nontrivial (Topology.WithUpperSet (Fin 2)) :=
    ⟨⟨a0, a1, fun h ↦ by
      have h' : (0 : Fin 2) = 1 := congrArg Topology.WithUpperSet.ofUpperSet h; simp at h'⟩⟩
  have hnd : ¬ DiscreteTopology (Topology.WithUpperSet (Fin 2)) := fun hd ↦ by
    let _ := hd
    have hup := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp (isOpen_discrete ({a0} : Set _))
    have h' : (1 : Fin 2) = 0 :=
      congrArg Topology.WithUpperSet.ofUpperSet (Set.mem_singleton_iff.mp (hup ha01 rfl))
    simp at h'
  refine ⟨Topology.WithUpperSet (Fin 2), inferInstance, ht0, hnt, hnd, fun huv ↦ ?_⟩
  let _ := huv
  have h1o : IsOpen ({a1} : Set (Topology.WithUpperSet (Fin 2))) :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr fun x y hxy hx ↦ by
      have hx1 : x = a1 := Set.mem_singleton_iff.mp hx; subst hx1
      exact Set.mem_singleton_iff.mpr
        (Topology.WithUpperSet.ofUpperSet.injective (le_antisymm (α := Fin 2) (Fin.le_last _) hxy))
  obtain ⟨W, hW, h1W, hWsub⟩ :=
    UVSpace.isTopologicalBasis_isCoReg.exists_subset_of_mem_open (Set.mem_singleton a1) h1o
  have hW1 : W = {a1} := Set.Subset.antisymm hWsub (Set.singleton_subset_iff.mpr h1W)
  have hc : specCompl ({a1} : Set (Topology.WithUpperSet (Fin 2))) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      hz a1 (Topology.IsUpperSet.specializes_iff_le.mpr (Fin.le_last _)) rfl
  have hreg : specCompl (specCompl ({a1} : Set (Topology.WithUpperSet (Fin 2)))) = {a1} :=
    hW1 ▸ hW.2.2
  rw [hc, specCompl_empty] at hreg
  have h' : (0 : Fin 2) = 1 :=
    congrArg Topology.WithUpperSet.ofUpperSet (Set.mem_singleton_iff.mp (hreg ▸ trivial))
  simp at h'

private lemma isCompact_doubledNat_focal (b : Fin 2) :
    @IsCompact (ℕ ⊕ Fin 2) doubledNatTopology ({Sum.inr b} ∪ Set.range Sum.inl) :=
  (@isCompact_iff_finite_subcover (ℕ ⊕ Fin 2) doubledNatTopology _).mpr fun {ι} V hVo hcov ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Or.inl rfl))
    have hrange : Set.range Sum.inl ⊆ V i := by
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl; exacts [(hVo i).1 hi, (hVo i).2 hi]
    exact ⟨{i}, Set.union_subset (Set.singleton_subset_iff.mpr
      (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, hi⟩))
      (hrange.trans (Set.subset_iUnion₂ (s := fun j (_ : j ∈ ({i} : Finset ι)) ↦ V j)
        i (Finset.mem_singleton_self i)))⟩

/-- Negative non-tautology witness for `IsCoherentSpace` on $\mathbb{N} \oplus \mathrm{Fin}\;2$. -/
theorem exists_nontrivial_not_isCoherentSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ ¬ IsCoherentSpace X := by
  let τ := doubledNatTopology
  refine ⟨ℕ ⊕ Fin 2, τ, inferInstance, fun hcoh ↦ ?_⟩
  let U0 : Set (ℕ ⊕ Fin 2) := {Sum.inr 0} ∪ Set.range Sum.inl
  let U1 : Set (ℕ ⊕ Fin 2) := {Sum.inr 1} ∪ Set.range Sum.inl
  have hU0o : @IsOpen (ℕ ⊕ Fin 2) τ U0 := ⟨fun _ ↦ Set.subset_union_right,
    fun h ↦ False.elim (h.elim (by simp) (by rintro ⟨_, hn⟩; simp at hn))⟩
  have hU1o : @IsOpen (ℕ ⊕ Fin 2) τ U1 :=
    ⟨fun h ↦ False.elim (h.elim (by simp) (by rintro ⟨_, hn⟩; simp at hn)),
      fun _ ↦ Set.subset_union_right⟩
  have hinter := hcoh.1 (isCompact_doubledNat_focal 0) hU0o (isCompact_doubledNat_focal 1) hU1o
  have hcov : U0 ∩ U1 ⊆ ⋃ n : ℕ, ({Sum.inl n} : Set (ℕ ⊕ Fin 2)) := by
    rintro x ⟨rfl | ⟨n, rfl⟩, h1⟩
    · rcases h1 with h | ⟨_, hn⟩; exacts [by simp at h, by simp at hn]
    · exact Set.mem_iUnion.mpr ⟨n, rfl⟩
  have hSo : ∀ n : ℕ, @IsOpen (ℕ ⊕ Fin 2) τ {Sum.inl n} :=
    fun _ ↦ ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  obtain ⟨s, hs⟩ := (@isCompact_iff_finite_subcover (ℕ ⊕ Fin 2) τ _).mp hinter
    (fun n : ℕ ↦ ({Sum.inl n} : Set (ℕ ⊕ Fin 2))) hSo hcov
  have hmem : Sum.inl (s.sup id + 1) ∈ ⋃ n ∈ s, ({Sum.inl n} : Set (ℕ ⊕ Fin 2)) :=
    hs ⟨Or.inr ⟨s.sup id + 1, rfl⟩, Or.inr ⟨s.sup id + 1, rfl⟩⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨n, hns, hEq⟩
  have hnle : n ≤ s.sup id := Finset.le_sup (f := id) hns
  have hnEq : s.sup id + 1 = n := Sum.inl.inj (Set.mem_singleton_iff.mp hEq)
  omega

end Witnesses
