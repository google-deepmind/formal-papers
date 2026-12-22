module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.CategoryTheory.Functor.InverseSystem

import PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection

/-!
# Equivariant Retracts, $G$-ANR/$G$-ANE Spaces, and Equivariant Homotopy Categories

This module establishes the foundational definitions and basic permanence APIs for equivariant
retraction and shape theory:

1. **Bundled topological $G$-spaces** (`PaperLib.MulAction.TopGSpace`): carriers equipped with a
   topological space structure and a jointly continuous left $G$-action.
2. **Equivariant retracts and subset retracts** (`PaperLib.TopologicalSpace.IsEquivariantRetract`,
   `PaperLib.TopologicalSpace.IsEquivariantSubsetRetract`): equivariant retraction diagrams,
   transitivity, homeomorphism congruence, and metrizability transfer.
3. **$G$-ANR, $G$-AR, $G$-ANE, and $G$-AE spaces** (`PaperLib.TopologicalSpace.IsEquivariantANR`,
   `PaperLib.TopologicalSpace.IsEquivariantAR`, `PaperLib.TopologicalSpace.IsEquivariantANE`,
   `PaperLib.TopologicalSpace.IsEquivariantAE`): equivariant neighborhood and global retracts and
   extensors for metrizable $G$-spaces, direct implications (`ANE → ANR`, `AE → AR`), retract
   and equimorphism stability, and open invariant core neighborhood shrinking for compact groups.
4. **Equivariant homotopy category and Morita associated inverse systems**
   (`PaperLib.CategoryTheory.EquivariantHomotopyCat`,
   `PaperLib.CategoryTheory.isEquivariantANRObjectProperty`,
   `PaperLib.CategoryTheory.EquivariantANRCat`,
   `PaperLib.CategoryTheory.IsAssociatedInverseSystem`,
   `PaperLib.CategoryTheory.ObjectProperty.IsDenseSubcategory`): the homotopy category
   $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$, its full subcategory
   $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$, and Morita's associated inverse system and
   dense-subcategory conditions.

## Main definitions

* `PaperLib.MulAction.TopGSpace`: bundled topological $G$-space with continuous action.
* `PaperLib.TopologicalSpace.IsEquivariantRetract`,
  `PaperLib.TopologicalSpace.IsEquivariantSubsetRetract`: equivariant retraction predicates.
* `PaperLib.TopologicalSpace.IsEquivariantANR`, `PaperLib.TopologicalSpace.IsEquivariantAR`,
  `PaperLib.TopologicalSpace.IsEquivariantANE`, `PaperLib.TopologicalSpace.IsEquivariantAE`:
  equivariant absolute (neighborhood) retract and extensor predicates.
* `PaperLib.CategoryTheory.EquivariantHomotopyCat`, `PaperLib.CategoryTheory.EquivariantANRCat`,
  `PaperLib.CategoryTheory.IsAssociatedInverseSystem`,
  `PaperLib.CategoryTheory.ObjectProperty.IsDenseSubcategory`: equivariant homotopy categories
  and associated inverse systems.

## Main results

* `PaperLib.TopologicalSpace.exists_open_subMulAction_subset`: open $G$-invariant neighborhood
  core shrinking for compact group actions.
* `PaperLib.TopologicalSpace.isEquivariantANR_of_metrizableSpace_of_ane`,
  `PaperLib.TopologicalSpace.isEquivariantAR_of_metrizableSpace_of_ae`: metrizable $G$-ANE
  (resp. $G$-AE) spaces are $G$-ANR (resp. $G$-AR).
* `PaperLib.TopologicalSpace.IsEquivariantANE.of_equivariantRetract`,
  `PaperLib.TopologicalSpace.IsEquivariantAE.of_equivariantRetract`: stability under equivariant
  retracts.

## References

* R. S. Palais, *The classification of $G$-spaces*, Mem. Amer. Math. Soc. 36 (1960),
  DOI `10.1090/memo/0036`.
* J. Dugundji, *An extension of Tietze's theorem*, Pacific J. Math. 1 (1951), 353–367,
  DOI `10.2140/pjm.1951.1.353`.
* K. Morita, *On generalizations of Borsuk's homotopy extension theorem*, Fund. Math. 88 (1975),
  1–6, DOI `10.4064/fm-88-1-1-6`.
* M. Murayama, *On $G$-ANR's and their $G$-homotopy types*, Osaka J. Math. 20 (1983), 479–512.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics, Walter de Gruyter,
  Berlin, 1987, DOI `10.1515/9783110858372`.
* Pavel S. Gevorgyan, *Yu. M. Smirnov's General Equivariant Shape Theory*, arXiv:2307.06012
  (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Opposite Topology

universe u v w

/-! ### 1. Bundled Topological $G$-Spaces -/

namespace PaperLib.MulAction

/-- A bundled topological $G$-space: a type `carrier` equipped with a topology and a jointly
continuous left `G`-action. -/
structure TopGSpace (G : Type v) [Monoid G] [TopologicalSpace G] where
  /-- Underlying carrier type of the topological $G$-space. -/
  carrier : Type u
  /-- Ambient topology on `carrier`. -/
  str : TopologicalSpace carrier
  /-- Left monoid action of `G` on `carrier`. -/
  action : MulAction G carrier
  /-- Joint continuity of `(g, x) ↦ g • x`. -/
  cont : ContinuousSMul G carrier

namespace TopGSpace

section Basic

instance instCoeSort {G : Type v} [Monoid G] [TopologicalSpace G] :
    CoeSort (TopGSpace.{u, v} G) (Type u) where
  coe X := X.carrier

instance instTopologicalSpace {G : Type v} [Monoid G] [TopologicalSpace G]
    (X : TopGSpace.{u, v} G) : TopologicalSpace X := X.str

instance instMulAction {G : Type v} [Monoid G] [TopologicalSpace G]
    (X : TopGSpace.{u, v} G) : MulAction G X := X.action

instance instContinuousSMul {G : Type v} [Monoid G] [TopologicalSpace G]
    (X : TopGSpace.{u, v} G) : ContinuousSMul G X := X.cont

/-- Constructor for `PaperLib.MulAction.TopGSpace` from typeclass instances on `X`. -/
abbrev of (G : Type v) (X : Type u) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] : TopGSpace.{u, v} G :=
  ⟨X, inferInstance, inferInstance, inferInstance⟩

@[simp]
theorem carrier_of {G : Type v} [Monoid G] [TopologicalSpace G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] :
    (of G X).carrier = X := rfl

/-- Restricting a topological $G$-space to an invariant subset `s : SubMulAction G X`. -/
@[expose]
def subMulAction (G : Type v) {X : Type u} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (s : SubMulAction G X) : TopGSpace.{u, v} G :=
  of G s

/-- The one-point trivial topological $G$-space. -/
@[expose]
def punit (G : Type v) [Monoid G] [TopologicalSpace G] : TopGSpace.{0, v} G :=
  let a : MulAction G PUnit := MulAction.compHom PUnit (1 : G →* Equiv.Perm PUnit)
  ⟨PUnit, inferInstance, a, @ContinuousSMul.mk G PUnit a.toSMul _ _ continuous_snd⟩

/-- Trivial $G$-action on the real line as a topological $G$-space. -/
@[expose]
def trivialReal (G : Type v) [Monoid G] [TopologicalSpace G] : TopGSpace.{0, v} G :=
  let a : MulAction G ℝ := MulAction.compHom ℝ (1 : G →* Equiv.Perm ℝ)
  ⟨ℝ, inferInstance, a, @ContinuousSMul.mk G ℝ a.toSMul _ _ continuous_snd⟩

end Basic

end TopGSpace

end PaperLib.MulAction

/-! ### 2. Equivariant Retracts and Open Invariant Cores -/

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace (MetrizableSpace)

section Retract

/-- A topological $G$-space $Y$ is an equivariant retract of $X$ if there exist continuous
$G$-equivariant maps $i : Y \to X$ and $r : X \to Y$ with $r \circ i = \mathrm{id}_Y$. -/
@[expose]
def IsEquivariantRetract (G : Type v) (Y : Type u) (X : Type w) [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [MulAction G X] : Prop :=
  ∃ (i : EquivariantMap G Y X) (r : EquivariantMap G X Y), r.comp i = EquivariantMap.id G Y

theorem isEquivariantRetract_def (G : Type v) (Y : Type u) (X : Type w) [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [MulAction G X] :
    IsEquivariantRetract G Y X =
      (∃ (i : EquivariantMap G Y X) (r : EquivariantMap G X Y),
        r.comp i = EquivariantMap.id G Y) := rfl

@[grind =]
theorem isEquivariantRetract_iff {G : Type v} {Y : Type u} {X : Type w} [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [MulAction G X] :
    IsEquivariantRetract G Y X ↔
      ∃ (i : EquivariantMap G Y X) (r : EquivariantMap G X Y),
        r.comp i = EquivariantMap.id G Y := Iff.rfl

/-- An invariant subset $s \subseteq X$ is an equivariant subset retract of $X$ if there exists
a continuous $G$-equivariant map $r : X \to s$ fixing $s$ pointwise. -/
@[expose]
def IsEquivariantSubsetRetract (G : Type v) {X : Type u} [Monoid G] [TopologicalSpace X]
    [MulAction G X] (s : SubMulAction G X) : Prop :=
  ∃ r : EquivariantMap G X s, ∀ x : s, r x = x

theorem isEquivariantSubsetRetract_def (G : Type v) {X : Type u} [Monoid G] [TopologicalSpace X]
    [MulAction G X] (s : SubMulAction G X) :
    IsEquivariantSubsetRetract G s =
      (∃ r : EquivariantMap G X s, ∀ x : s, r x = x) := rfl

@[grind =]
theorem isEquivariantSubsetRetract_iff {G : Type v} {X : Type u} [Monoid G] [TopologicalSpace X]
    [MulAction G X] {s : SubMulAction G X} :
    IsEquivariantSubsetRetract G s ↔ ∃ r : EquivariantMap G X s, ∀ x : s, r x = x := Iff.rfl

/-- Every topological $G$-space is an equivariant retract of itself. -/
@[simp]
theorem IsEquivariantRetract.refl (G : Type v) (X : Type u) [Monoid G]
    [TopologicalSpace X] [MulAction G X] : IsEquivariantRetract G X X :=
  ⟨EquivariantMap.id G X, EquivariantMap.id G X, EquivariantMap.comp_id _⟩

/-- Transitivity of equivariant retracts across arbitrary universes. -/
theorem IsEquivariantRetract.trans {G : Type*} {Z Y X : Type*} [Monoid G]
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X]
    [MulAction G Z] [MulAction G Y] [MulAction G X]
    (hZY : IsEquivariantRetract G Z Y) (hYX : IsEquivariantRetract G Y X) :
    IsEquivariantRetract G Z X := by
  obtain ⟨i₁, r₁, hr₁⟩ := hZY
  obtain ⟨i₂, r₂, hr₂⟩ := hYX
  refine ⟨i₂.comp i₁, r₁.comp r₂, EquivariantMap.ext fun z ↦ ?_⟩
  change r₁ (r₂ (i₂ (i₁ z))) = z
  have h2 : r₂ (i₂ (i₁ z)) = i₁ z := congrArg (fun f : EquivariantMap G Y Y ↦ f (i₁ z)) hr₂
  rw [h2]
  exact congrArg (fun f : EquivariantMap G Z Z ↦ f z) hr₁

/-- Every equivariant homeomorphism exhibits its domain as an equivariant retract of its target. -/
theorem IsEquivariantRetract.of_equivariantHomeomorph {G : Type*} {Y X : Type*} [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [MulAction G X]
    (e : EquivariantHomeomorph G Y X) : IsEquivariantRetract G Y X :=
  ⟨e.toEquivariantMap, e.symm.toEquivariantMap, e.symm_toEquivariantMap_comp⟩

/-- Equivariant homeomorphisms preserve `PaperLib.TopologicalSpace.IsEquivariantRetract`. -/
theorem isEquivariantRetract_congr {G : Type*} {Y₁ Y₂ X₁ X₂ : Type*} [Monoid G]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace X₁] [TopologicalSpace X₂]
    [MulAction G Y₁] [MulAction G Y₂] [MulAction G X₁] [MulAction G X₂]
    (eY : EquivariantHomeomorph G Y₁ Y₂) (eX : EquivariantHomeomorph G X₁ X₂) :
    IsEquivariantRetract G Y₁ X₁ ↔ IsEquivariantRetract G Y₂ X₂ :=
  ⟨fun h ↦ (IsEquivariantRetract.of_equivariantHomeomorph eY.symm).trans
      (h.trans (IsEquivariantRetract.of_equivariantHomeomorph eX)),
   fun h ↦ (IsEquivariantRetract.of_equivariantHomeomorph eY).trans
      (h.trans (IsEquivariantRetract.of_equivariantHomeomorph eX.symm))⟩

/-- Every equivariant subset retract is an equivariant retract of the ambient space. -/
theorem IsEquivariantSubsetRetract.isEquivariantRetract {G : Type v} {X : Type u} [Monoid G]
    [TopologicalSpace X] [MulAction G X] {s : SubMulAction G X}
    (h : IsEquivariantSubsetRetract G s) : IsEquivariantRetract G s X := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨⟨Subtype.val, continuous_subtypeVal⟩, fun _ _ ↦ rfl⟩, r, EquivariantMap.ext hr⟩

/-- Any equivariant retract of a metrizable space is metrizable. -/
theorem IsEquivariantRetract.metrizableSpace {G : Type*} {Y X : Type*} [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [MulAction G X]
    [MetrizableSpace X] (h : IsEquivariantRetract G Y X) : MetrizableSpace Y := by
  obtain ⟨i, r, hri⟩ := h
  have hli : Function.LeftInverse r i := fun y ↦
    congrArg (fun f : EquivariantMap G Y Y ↦ f y) hri
  exact (hli.isEmbedding r.continuous i.continuous).metrizableSpace

/-- Every equivariant retract of a space with continuous $G$-action inherits a continuous
$G$-action. -/
theorem IsEquivariantRetract.continuousSMul {G : Type*} {Y X : Type*} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace X]
    [MulAction G Y] [MulAction G X] [ContinuousSMul G X]
    (h : IsEquivariantRetract G Y X) : ContinuousSMul G Y := by
  obtain ⟨i, r, hri⟩ := h
  have hli : Function.LeftInverse r i := fun y ↦
    congrArg (fun f : EquivariantMap G Y Y ↦ f y) hri
  exact (hli.isEmbedding r.continuous i.continuous).isInducing.continuousSMul continuous_id
    fun {g y} ↦ i.map_smul g y

/-- Every equivariant subset retract of a Hausdorff space is closed. -/
theorem IsEquivariantSubsetRetract.isClosed_of_t2Space {G : Type v} {X : Type u} [Monoid G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] {s : SubMulAction G X}
    (h : IsEquivariantSubsetRetract G s) : IsClosed (s : Set X) := by
  obtain ⟨r, hr⟩ := h
  have h_eq : (s : Set X) = {x : X | (r x : X) = x} :=
    Set.ext fun x ↦ ⟨fun hx ↦ congrArg Subtype.val (hr ⟨x, hx⟩), fun hx ↦ hx ▸ (r x).property⟩
  rw [h_eq]
  exact isClosed_eq (continuous_subtypeVal.comp r.continuous) continuous_id

end Retract

section InvariantCore

/-- For a continuous action of a compact group `G` on `Z`, any open neighborhood `W` of an
invariant subset `A : SubMulAction G Z` contains an open `G`-invariant subobject
`U : SubMulAction G Z` with `A ≤ U` and `(U : Set Z) ⊆ W`. -/
theorem exists_open_subMulAction_subset {G : Type v} {Z : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (A : SubMulAction G Z) {W : Set Z} (hW : IsOpen W) (hAW : (A : Set Z) ⊆ W) :
    ∃ U : SubMulAction G Z, IsOpen (U : Set Z) ∧ (A : Set Z) ⊆ (U : Set Z) ∧
      (U : Set Z) ⊆ W := by
  refine ⟨⟨MulAction.orbitCore G W, fun g _ hy ↦ MulAction.smul_mem_orbitCore g hy⟩,
    MulAction.isOpen_orbitCore hW, ?_, MulAction.orbitCore_subset⟩
  exact (MulAction.subset_orbitCore_iff fun g _ hy ↦ A.smul_mem g hy).mpr hAW

end InvariantCore

/-! ### 3. $G$-ANR, $G$-AR, $G$-ANE, and $G$-AE Spaces -/

section ANRDefs

/-- A $G$-space $Y$ is an equivariant absolute neighborhood retract ($G$-ANR) if it carries a
continuous $G$-action, is metrizable, and every closed equivariant embedding of $Y$ into a
metrizable $G$-space $Z$ (at universe `max u v`) admits an open $G$-invariant neighborhood
$U \subseteq Z$ and a continuous equivariant retraction $r : U \to Y$. -/
@[expose]
def IsEquivariantANR (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ContinuousSMul G Y ∧ MetrizableSpace Y ∧
    ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
      [MulAction G Z] [ContinuousSMul G Z] ⦃e : EquivariantMap G Y Z⦄,
      IsClosedEmbedding e →
        ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hU : Set.range e ⊆ (U : Set Z))
          (r : EquivariantMap G U Y), ∀ y : Y, r ⟨e y, hU ⟨y, rfl⟩⟩ = y

theorem isEquivariantANR_def (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantANR G Y =
      (ContinuousSMul G Y ∧ MetrizableSpace Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃e : EquivariantMap G Y Z⦄,
          IsClosedEmbedding e →
            ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hU : Set.range e ⊆ (U : Set Z))
              (r : EquivariantMap G U Y), ∀ y : Y, r ⟨e y, hU ⟨y, rfl⟩⟩ = y) := rfl

@[grind =]
theorem isEquivariantANR_iff {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantANR G Y ↔
      ContinuousSMul G Y ∧ MetrizableSpace Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃e : EquivariantMap G Y Z⦄,
          IsClosedEmbedding e →
            ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hU : Set.range e ⊆ (U : Set Z))
              (r : EquivariantMap G U Y), ∀ y : Y, r ⟨e y, hU ⟨y, rfl⟩⟩ = y := Iff.rfl

/-- A $G$-space $Y$ is an equivariant absolute retract ($G$-AR) if it carries a continuous
$G$-action, is metrizable, and every closed equivariant embedding of $Y$ into a metrizable
$G$-space $Z$ admits a global continuous equivariant retraction $r : Z \to Y$. -/
@[expose]
def IsEquivariantAR (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ContinuousSMul G Y ∧ MetrizableSpace Y ∧
    ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
      [MulAction G Z] [ContinuousSMul G Z] ⦃e : EquivariantMap G Y Z⦄,
      IsClosedEmbedding e → ∃ r : EquivariantMap G Z Y, ∀ y : Y, r (e y) = y

theorem isEquivariantAR_def (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantAR G Y =
      (ContinuousSMul G Y ∧ MetrizableSpace Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃e : EquivariantMap G Y Z⦄,
          IsClosedEmbedding e → ∃ r : EquivariantMap G Z Y, ∀ y : Y, r (e y) = y) := rfl

@[grind =]
theorem isEquivariantAR_iff {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantAR G Y ↔
      ContinuousSMul G Y ∧ MetrizableSpace Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃e : EquivariantMap G Y Z⦄,
          IsClosedEmbedding e → ∃ r : EquivariantMap G Z Y, ∀ y : Y, r (e y) = y := Iff.rfl

/-- A $G$-space $Y$ is an equivariant absolute neighborhood extensor ($G$-ANE) if it carries a
continuous $G$-action and every continuous equivariant map $f : A \to Y$ from a closed
$G$-invariant subset $A$ of a metrizable $G$-space $Z$ extends equivariantly to an open
$G$-invariant neighborhood $U \supseteq A$. -/
@[expose]
def IsEquivariantANE (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ContinuousSMul G Y ∧
    ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
      [MulAction G Z] [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄,
      IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
        ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
          (F : EquivariantMap G U Y), ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a

theorem isEquivariantANE_def (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantANE G Y =
      (ContinuousSMul G Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄,
          IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
            ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
              (F : EquivariantMap G U Y), ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a) := rfl

@[grind =]
theorem isEquivariantANE_iff {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantANE G Y ↔
      ContinuousSMul G Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄,
          IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
            ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
              (F : EquivariantMap G U Y), ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a := Iff.rfl

/-- A $G$-space $Y$ is an equivariant absolute extensor ($G$-AE) if it carries a continuous
$G$-action and every continuous equivariant map $f : A \to Y$ from a closed $G$-invariant subset
$A$ of a metrizable $G$-space $Z$ extends equivariantly to all of $Z$. -/
@[expose]
def IsEquivariantAE (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ContinuousSMul G Y ∧
    ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
      [MulAction G Z] [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄,
      IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
        ∃ F : EquivariantMap G Z Y, ∀ a : A, F a.val = f a

theorem isEquivariantAE_def (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantAE G Y =
      (ContinuousSMul G Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄,
          IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
            ∃ F : EquivariantMap G Z Y, ∀ a : A, F a.val = f a) := rfl

@[grind =]
theorem isEquivariantAE_iff {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantAE G Y ↔
      ContinuousSMul G Y ∧
        ∀ ⦃Z : Type (max u v)⦄ [TopologicalSpace Z] [MetrizableSpace Z]
          [MulAction G Z] [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄,
          IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
            ∃ F : EquivariantMap G Z Y, ∀ a : A, F a.val = f a := Iff.rfl

theorem IsEquivariantANR.continuousSMul {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] (h : IsEquivariantANR G Y) : ContinuousSMul G Y := h.1

theorem IsEquivariantANR.metrizableSpace {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] (h : IsEquivariantANR G Y) : MetrizableSpace Y := h.2.1

theorem IsEquivariantAR.continuousSMul {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] (h : IsEquivariantAR G Y) : ContinuousSMul G Y := h.1

theorem IsEquivariantAR.metrizableSpace {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] (h : IsEquivariantAR G Y) : MetrizableSpace Y := h.2.1

/-- Every $G$-AR space is a $G$-ANR space. -/
theorem IsEquivariantAR.isEquivariantANR {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] (h : IsEquivariantAR G Y) : IsEquivariantANR G Y := by
  refine ⟨h.1, h.2.1, fun Z _ _ _ _ e he ↦ ?_⟩
  obtain ⟨r, hr⟩ := h.2.2 he
  refine ⟨⊤, isOpen_univ, Set.subset_univ _,
    ⟨⟨fun u ↦ r u.val, r.continuous.comp continuous_subtypeVal⟩, fun g u ↦ r.map_smul g u.val⟩, hr⟩

/-- Every $G$-AE space is a $G$-ANE space. -/
theorem IsEquivariantAE.isEquivariantANE {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] (h : IsEquivariantAE G Y) : IsEquivariantANE G Y := by
  refine ⟨h.1, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨F, hF⟩ := h.2 hA f
  refine ⟨⊤, isOpen_univ, Set.subset_univ _,
    ⟨⟨fun u ↦ F u.val, F.continuous.comp continuous_subtypeVal⟩, fun g u ↦ F.map_smul g u.val⟩, hF⟩

private def rangeSubMulAction {G Y Z : Type*} [Group G] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z] (e : EquivariantMap G Y Z) : SubMulAction G Z where
  carrier := Set.range e
  smul_mem' g _ hy := by
    obtain ⟨y, rfl⟩ := hy
    exact ⟨g • y, e.map_smul g y⟩

private noncomputable def rangeEquivariantHomeomorph {G Y Z : Type*} [Group G] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]
    (e : EquivariantMap G Y Z) (he : IsClosedEmbedding e) :
    EquivariantHomeomorph G Y (rangeSubMulAction e) where
  toHomeomorph := he.isEmbedding.toHomeomorph
  map_smul' g y := Subtype.ext (e.map_smul g y)

/-- Every metrizable $G$-ANE space is a $G$-ANR space. -/
theorem isEquivariantANR_of_metrizableSpace_of_ane {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y] [MetrizableSpace Y]
    (hY : IsEquivariantANE G Y) : IsEquivariantANR G Y := by
  refine ⟨hY.1, inferInstance, fun Z _ _ _ _ e he ↦ ?_⟩
  let eh := rangeEquivariantHomeomorph e he
  obtain ⟨U, hU, hsub, F, hF⟩ :=
    hY.2 (A := rangeSubMulAction e) he.isClosed_range eh.symm.toEquivariantMap
  refine ⟨U, hU, hsub, F, fun y ↦ ?_⟩
  have h1 := hF ⟨e y, ⟨y, rfl⟩⟩
  have h2 : eh.symm.toEquivariantMap ⟨e y, ⟨y, rfl⟩⟩ = y := eh.symm_apply_apply y
  exact h1.trans h2

/-- Every metrizable $G$-AE space is a $G$-AR space. -/
theorem isEquivariantAR_of_metrizableSpace_of_ae {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y] [MetrizableSpace Y]
    (hY : IsEquivariantAE G Y) : IsEquivariantAR G Y := by
  refine ⟨hY.1, inferInstance, fun Z _ _ _ _ e he ↦ ?_⟩
  let eh := rangeEquivariantHomeomorph e he
  obtain ⟨F, hF⟩ := hY.2 (A := rangeSubMulAction e) he.isClosed_range eh.symm.toEquivariantMap
  refine ⟨F, fun y ↦ ?_⟩
  exact (hF ⟨e y, ⟨y, rfl⟩⟩).trans (eh.symm_apply_apply y)

/-- Equivariant retracts preserve `PaperLib.TopologicalSpace.IsEquivariantANE`. -/
theorem IsEquivariantANE.of_equivariantRetract {G : Type v} {X Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (hY : IsEquivariantANE G Y)
    (hXY : IsEquivariantRetract G X Y) : IsEquivariantANE G X := by
  have : ContinuousSMul G Y := hY.1
  have hcont : ContinuousSMul G X := hXY.continuousSMul
  obtain ⟨i, r, hri⟩ := hXY
  refine ⟨hcont, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨U, hU, hAU, F, hF⟩ := hY.2 hA (i.comp f)
  refine ⟨U, hU, hAU, r.comp F, fun a ↦ ?_⟩
  change r (F ⟨a.val, hAU a.property⟩) = f a
  rw [hF a]
  exact congrArg (fun φ : EquivariantMap G X X ↦ φ (f a)) hri

/-- Equivariant retracts preserve `PaperLib.TopologicalSpace.IsEquivariantAE`. -/
theorem IsEquivariantAE.of_equivariantRetract {G : Type v} {X Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (hY : IsEquivariantAE G Y)
    (hXY : IsEquivariantRetract G X Y) : IsEquivariantAE G X := by
  have : ContinuousSMul G Y := hY.1
  have hcont : ContinuousSMul G X := hXY.continuousSMul
  obtain ⟨i, r, hri⟩ := hXY
  refine ⟨hcont, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨F, hF⟩ := hY.2 hA (i.comp f)
  refine ⟨r.comp F, fun a ↦ ?_⟩
  change r (F a.val) = f a
  rw [hF a]
  exact congrArg (fun φ : EquivariantMap G X X ↦ φ (f a)) hri

/-- Equivariant homeomorphisms preserve `PaperLib.TopologicalSpace.IsEquivariantANE`. -/
theorem IsEquivariantANE.of_equivariantHomeomorph {G : Type v} {X Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (hX : IsEquivariantANE G X)
    (e : EquivariantHomeomorph G X Y) : IsEquivariantANE G Y :=
  hX.of_equivariantRetract (IsEquivariantRetract.of_equivariantHomeomorph e.symm)

/-- Equivariant homeomorphisms preserve `PaperLib.TopologicalSpace.IsEquivariantANR` when combined
with cross-universe retract or homeomorphism invariance of metrizability; directly from ANE when
metrizable. -/
theorem IsEquivariantANE.isEquivariantANR_of_equivariantHomeomorph {G : Type v} {X Y : Type u}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [MetrizableSpace X] (hX : IsEquivariantANE G X)
    (e : EquivariantHomeomorph G X Y) : IsEquivariantANR G Y := by
  have : MetrizableSpace Y := e.symm.toHomeomorph.isEmbedding.metrizableSpace
  exact isEquivariantANR_of_metrizableSpace_of_ane (hX.of_equivariantHomeomorph e)

/-- Every empty $G$-space is a $G$-ANE. -/
theorem isEquivariantANE_of_isEmpty {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] [IsEmpty Y] : IsEquivariantANE G Y := by
  have : DiscreteTopology Y := Subsingleton.discreteTopology
  have : ContinuousSMul G Y := ⟨continuous_of_discreteTopology⟩
  refine ⟨inferInstance, fun Z _ _ _ _ A _ f ↦ ?_⟩
  have : IsEmpty ↥(⊥ : SubMulAction G Z) := ⟨fun x ↦ x.property⟩
  refine ⟨⊥, isOpen_empty, fun z hz ↦ isEmptyElim (f ⟨z, hz⟩),
    EquivariantMap.ofIsEmpty G (⊥ : SubMulAction G Z) Y, fun a ↦ isEmptyElim (f a)⟩

/-- Every empty $G$-space is a $G$-ANR. -/
theorem isEquivariantANR_of_isEmpty {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] [IsEmpty Y] : IsEquivariantANR G Y := by
  have : DiscreteTopology Y := Subsingleton.discreteTopology
  exact isEquivariantANR_of_metrizableSpace_of_ane isEquivariantANE_of_isEmpty

/-- No empty space is a $G$-AR. -/
theorem not_isEquivariantAR_of_isEmpty {G : Type v} {Y : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] [IsEmpty Y] : ¬ IsEquivariantAR G Y := by
  intro h
  let Z : Type (max u v) := PUnit
  let : TopologicalSpace Z := ⊤
  let : MulAction G Z :=
    { smul := fun _ z ↦ z
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul G Z := ⟨continuous_const⟩
  let e : EquivariantMap G Y Z := EquivariantMap.ofIsEmpty G Y Z
  have he : IsClosedEmbedding e :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, Function.injective_of_subsingleton _⟩, isClosed_discrete _⟩
  obtain ⟨r, _⟩ := h.2.2 he
  exact isEmptyElim (r PUnit.unit)

/-- Every singleton $G$-space is a $G$-AE and $G$-AR. -/
theorem isEquivariantAE_punit (G : Type v) [Group G] [TopologicalSpace G] :
    IsEquivariantAE G PUnit := by
  refine ⟨⟨continuous_const⟩, fun Z _ _ _ _ _ _ _ ↦
    ⟨⟨ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩⟩

/-- Every singleton $G$-space `PUnit` is a $G$-AR space. -/
theorem isEquivariantAR_punit (G : Type v) [Group G] [TopologicalSpace G] :
    IsEquivariantAR G PUnit :=
  isEquivariantAR_of_metrizableSpace_of_ae (isEquivariantAE_punit G)

end ANRDefs

end PaperLib.TopologicalSpace

/-! ### 4. Equivariant Homotopy Category and Associated Inverse Systems -/

namespace PaperLib.CategoryTheory

/-- Objects of the equivariant homotopy category $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$,
wrapping `PaperLib.MulAction.TopGSpace`. -/
structure EquivariantHomotopyCat (G : Type v) [Group G] [TopologicalSpace G] where
  /-- Underlying bundled topological $G$-space. -/
  toTopGSpace : MulAction.TopGSpace.{u, v} G

namespace EquivariantHomotopyCat

section Category

variable {G : Type v} [Group G] [TopologicalSpace G]

@[ext]
theorem ext {X Y : EquivariantHomotopyCat.{u, v} G} (h : X.toTopGSpace = Y.toTopGSpace) :
    X = Y := by
  cases X; cases Y; congr

/-- Category instance on `EquivariantHomotopyCat G` whose morphisms are equivariant homotopy
classes `[X, Y]^G`. -/
instance instCategory : Category.{u} (EquivariantHomotopyCat.{u, v} G) where
  Hom X Y := EquivariantHomotopyClasses G X.toTopGSpace Y.toTopGSpace
  id X := EquivariantHomotopyClasses.mk (EquivariantMap.id G X.toTopGSpace)
  comp {X Y Z} f g :=
    Quotient.liftOn₂ f g (fun f₀ g₀ ↦ EquivariantHomotopyClasses.mk (g₀.comp f₀))
      (fun _ _ _ _ hf hg ↦
        EquivariantHomotopyClasses.mk_eq_mk_iff.mpr
          ((hf.comp_left _).trans (hg.comp_right _)))
  id_comp {X Y} f := by
    induction f using EquivariantHomotopyClasses.ind with
    | h f₀ => exact congrArg EquivariantHomotopyClasses.mk (EquivariantMap.comp_id f₀)
  comp_id {X Y} f := by
    induction f using EquivariantHomotopyClasses.ind with
    | h f₀ => exact congrArg EquivariantHomotopyClasses.mk (EquivariantMap.id_comp f₀)
  assoc {W X Y Z} f g h := by
    induction f using EquivariantHomotopyClasses.ind with
    | h f₀ =>
      induction g using EquivariantHomotopyClasses.ind with
      | h g₀ =>
        induction h using EquivariantHomotopyClasses.ind with
        | h h₀ => rfl

/-- The morphism in `EquivariantHomotopyCat G` represented by a continuous equivariant map. -/
@[expose]
def homMk {X Y : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) : X ⟶ Y :=
  EquivariantHomotopyClasses.mk f

theorem homMk_def {X Y : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) :
    homMk f = EquivariantHomotopyClasses.mk f := rfl

@[simp, grind =]
theorem homMk_id (X : EquivariantHomotopyCat.{u, v} G) :
    homMk (EquivariantMap.id G X.toTopGSpace) = 𝟙 X := rfl

@[simp, grind =]
theorem homMk_comp {X Y Z : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace)
    (g : EquivariantMap G Y.toTopGSpace Z.toTopGSpace) :
    homMk (g.comp f) = homMk f ≫ homMk g := rfl

@[simp, grind =]
theorem homMk_eq_iff {X Y : EquivariantHomotopyCat.{u, v} G}
    (f₀ f₁ : EquivariantMap G X.toTopGSpace Y.toTopGSpace) :
    homMk f₀ = homMk f₁ ↔ EquivariantHomotopic f₀ f₁ :=
  EquivariantHomotopyClasses.mk_eq_mk_iff

/-- Induction principle for morphisms in `EquivariantHomotopyCat G`. -/
theorem hom_ind {X Y : EquivariantHomotopyCat.{u, v} G}
    {motive : (X ⟶ Y) → Prop} (h : ∀ f, motive (homMk f)) (φ : X ⟶ Y) : motive φ :=
  EquivariantHomotopyClasses.ind h φ

end Category

end EquivariantHomotopyCat

/-- The object property selecting $G$-ANR objects in `EquivariantHomotopyCat G`. -/
@[expose]
def isEquivariantANRObjectProperty (G : Type v) [Group G] [TopologicalSpace G] :
    _root_.CategoryTheory.ObjectProperty (EquivariantHomotopyCat.{max u v, v} G) :=
  fun X ↦ TopologicalSpace.IsEquivariantANR G X.toTopGSpace

theorem isEquivariantANRObjectProperty_def (G : Type v) [Group G] [TopologicalSpace G] :
    isEquivariantANRObjectProperty.{u, v} G =
      fun X ↦ TopologicalSpace.IsEquivariantANR G X.toTopGSpace := rfl

@[simp, grind =]
theorem isEquivariantANRObjectProperty_apply (G : Type v) [Group G] [TopologicalSpace G]
    (X : EquivariantHomotopyCat.{max u v, v} G) :
    isEquivariantANRObjectProperty.{u, v} G X ↔
      TopologicalSpace.IsEquivariantANR G X.toTopGSpace := Iff.rfl

/-- The full subcategory $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ of $G$-ANR spaces inside
$\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$. -/
abbrev EquivariantANRCat (G : Type v) [Group G] [TopologicalSpace G] :=
  (isEquivariantANRObjectProperty.{u, v} G).FullSubcategory

/-- Morita's associated inverse system condition: an inverse system `F : Λᵒᵖ ⥤ P.FullSubcategory`
in `P` is associated with `X : C` via `p : ∀ k, X ⟶ (F.obj (op k)).obj` if `p` forms a cone in
`C`, every morphism `X ⟶ Q.obj` factors through some stage `k`, and any two morphisms out of
stage `k` equalized by `p k` are equalized by some later transition `p_{k, k'}`. -/
@[expose]
def IsAssociatedInverseSystem {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) (X : C)
    {Λ : Type*} [Preorder Λ] (F : Λᵒᵖ ⥤ P.FullSubcategory)
    (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj) : Prop :=
  (∀ ⦃k₁ k₂ : Λ⦄ (h : k₁ ≤ k₂), p k₂ ≫ P.ι.map (F.map (homOfLE h).op) = p k₁) ∧
    (∀ (Q : P.FullSubcategory) (f : X ⟶ Q.obj),
      ∃ (k : Λ) (fk : F.obj (op k) ⟶ Q), p k ≫ P.ι.map fk = f) ∧
    (∀ (k : Λ) (Q : P.FullSubcategory) (fk gk : F.obj (op k) ⟶ Q),
      p k ≫ P.ι.map fk = p k ≫ P.ι.map gk →
        ∃ (k' : Λ) (h : k ≤ k'),
          F.map (homOfLE h).op ≫ fk = F.map (homOfLE h).op ≫ gk)

theorem isAssociatedInverseSystem_def {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) (X : C)
    {Λ : Type*} [Preorder Λ] (F : Λᵒᵖ ⥤ P.FullSubcategory)
    (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj) :
    IsAssociatedInverseSystem P X F p =
      ((∀ ⦃k₁ k₂ : Λ⦄ (h : k₁ ≤ k₂), p k₂ ≫ P.ι.map (F.map (homOfLE h).op) = p k₁) ∧
        (∀ (Q : P.FullSubcategory) (f : X ⟶ Q.obj),
          ∃ (k : Λ) (fk : F.obj (op k) ⟶ Q), p k ≫ P.ι.map fk = f) ∧
        (∀ (k : Λ) (Q : P.FullSubcategory) (fk gk : F.obj (op k) ⟶ Q),
          p k ≫ P.ι.map fk = p k ≫ P.ι.map gk →
            ∃ (k' : Λ) (h : k ≤ k'),
              F.map (homOfLE h).op ≫ fk = F.map (homOfLE h).op ≫ gk)) := rfl

@[grind =]
theorem isAssociatedInverseSystem_iff {C : Type*} [Category* C]
    {P : _root_.CategoryTheory.ObjectProperty C} {X : C}
    {Λ : Type*} [Preorder Λ] {F : Λᵒᵖ ⥤ P.FullSubcategory}
    {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj} :
    IsAssociatedInverseSystem P X F p ↔
      (∀ ⦃k₁ k₂ : Λ⦄ (h : k₁ ≤ k₂), p k₂ ≫ P.ι.map (F.map (homOfLE h).op) = p k₁) ∧
        (∀ (Q : P.FullSubcategory) (f : X ⟶ Q.obj),
          ∃ (k : Λ) (fk : F.obj (op k) ⟶ Q), p k ≫ P.ι.map fk = f) ∧
        (∀ (k : Λ) (Q : P.FullSubcategory) (fk gk : F.obj (op k) ⟶ Q),
          p k ≫ P.ι.map fk = p k ≫ P.ι.map gk →
            ∃ (k' : Λ) (h : k ≤ k'),
              F.map (homOfLE h).op ≫ fk = F.map (homOfLE h).op ≫ gk) := Iff.rfl

/-- A full subcategory `P` is dense in `C` (at index universe `w`) if every object of `C` admits
an associated inverse system in `P.FullSubcategory` indexed by a nonempty directed preorder. -/
@[expose]
def ObjectProperty.IsDenseSubcategory {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) : Prop :=
  ∀ X : C, ∃ (Λ : Type w) (_ : Preorder Λ) (_ : IsDirectedOrder Λ) (_ : Nonempty Λ)
    (F : Λᵒᵖ ⥤ P.FullSubcategory) (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj),
    IsAssociatedInverseSystem P X F p

theorem ObjectProperty.isDenseSubcategory_def {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) :
    ObjectProperty.IsDenseSubcategory.{w} P =
      (∀ X : C, ∃ (Λ : Type w) (_ : Preorder Λ) (_ : IsDirectedOrder Λ) (_ : Nonempty Λ)
        (F : Λᵒᵖ ⥤ P.FullSubcategory) (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj),
        IsAssociatedInverseSystem P X F p) := rfl

@[grind =]
theorem ObjectProperty.isDenseSubcategory_iff {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) :
    ObjectProperty.IsDenseSubcategory.{w} P ↔
      ∀ X : C, ∃ (Λ : Type w) (_ : Preorder Λ) (_ : IsDirectedOrder Λ) (_ : Nonempty Λ)
        (F : Λᵒᵖ ⥤ P.FullSubcategory) (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj),
        IsAssociatedInverseSystem P X F p := Iff.rfl

end PaperLib.CategoryTheory
