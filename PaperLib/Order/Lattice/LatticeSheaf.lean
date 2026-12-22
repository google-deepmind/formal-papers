/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Sheaves on Bounded Distributive Lattices and Pointwise Right Kan Extensions

This module provides the canonical carrier definitions and basic API for finite-cover sheaves on a
bounded distributive lattice `L`, basis sheaves on a multiplicative join-generating basis `B ⊆ L`,
and the pointwise right Kan extension of a basis presheaf along the opposite inclusion
`(↥B)ᵒᵖ ⥤ Lᵒᵖ`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Order.SheafDiagOb`, `Order.SheafDiagHom`: the finite thin diagram shape for covers of size `n`,
  with singleton objects `sing i`, ordered pair objects `pair i j hlt`, and left/right projections.
- `Order.IsLatticeBasis`: typeclass for subsets `B : Set L` containing `⊤`, closed under binary
  meets `⊓`, and generating every element of `L` as a finite join.
- `Order.sheafDiagFunctor`, `Order.presheafDiag`, `Order.sheafCone`, `Order.IsLatticeSheaf`:
  the sheaf diagram and limit-cone sheaf condition for presheaves `F : Lᵒᵖ ⥤ C`.
- `Order.basisSheafDiagFunctor`, `Order.basisPresheafDiag`, `Order.basisSheafCone`,
  `Order.IsBasisSheaf`: the restricted sheaf diagram and basis-sheaf condition for presheaves
  `G : (↥B)ᵒᵖ ⥤ C` whenever joins stay inside `B`.
- `Order.inclusionFunctor`, `Order.inclusionOp`: fully faithful inclusion functors `↥B ⥤ L` and
  `(↥B)ᵒᵖ ⥤ Lᵒᵖ`.
- `Order.basisRan`, `Order.basisRanCounit`, `Order.basisRanCounitIso`, `Order.basisRanProj`,
  `Order.basisRanLift`, `Order.basisRanCoverCone`: pointwise right Kan extension along
  `inclusionOp B`, its extension isomorphism `inclusionOp B ⋙ basisRan B G ≅ G`, limit projections,
  universal factorization, and covering cone over `basisPresheafDiag B G α`.
- `Order.finsetSingletonBasis`: the lattice basis of `Finset (Fin n)` consisting of subsets of
  cardinality at most `1` together with `Finset.univ`.

## Main results

- `Order.SheafDiagHom.subsingleton_hom`, `Order.instIsThinSheafDiagOb`,
  `Order.instFinCategorySheafDiagOb`: `SheafDiagOb n` is a finite thin category.
- `Order.instFullInclusionFunctor`, `Order.instFaithfulInclusionFunctor`,
  `Order.instFullInclusionOp`, `Order.instFaithfulInclusionOp`,
  `Order.instIsIsoBasisRanCounit`: `inclusionOp B` is fully faithful, so the pointwise right Kan
  extension counit is a natural isomorphism.
- `Order.basisRanProj_w`, `Order.basisRan_map_comp_proj`, `Order.basisRan_hom_ext`: coherence and
  joint monicity of the limit projections defining `Order.basisRan B G`.
- `Order.isBasisSheaf_const_of_isTerminal`, `Order.isLatticeSheaf_const_of_isTerminal`:
  constant presheaves valued at a terminal object are both basis sheaves and lattice sheaves.

## References

* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Universitext, Springer, 1994,
  doi:10.1007/978-1-4612-0927-0.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.

## Tags

distributive lattice, lattice basis, sheaf, Kan extension, finite cover
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace Order

/-! ### 1. Finite Cover Diagram Shape -/

/-- Objects of the finite sheaf-cover diagram shape of size `n`: singleton indices `i` and
ordered pairs `(i, j)` with `i < j`. -/
inductive SheafDiagOb (n : ℕ) : Type
  /-- Singleton index object `i : Fin n`. -/
  | sing (i : Fin n) : SheafDiagOb n
  /-- Ordered pair object `(i, j)` with `i < j`. -/
  | pair (i j : Fin n) (hlt : i < j) : SheafDiagOb n

/-- Equivalence between `SheafDiagOb n` and `Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}`. -/
@[expose] def sheafDiagObEquiv (n : ℕ) :
    SheafDiagOb n ≃ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} where
  toFun
    | .sing i => Sum.inl i
    | .pair i j hlt => Sum.inr ⟨(i, j), hlt⟩
  invFun
    | Sum.inl i => .sing i
    | Sum.inr ⟨p, hlt⟩ => .pair p.1 p.2 hlt
  left_inv := by
    rintro (i | ⟨i, j, hlt⟩) <;> rfl
  right_inv := by
    rintro (i | ⟨⟨i, j⟩, hlt⟩) <;> rfl

/-- `SheafDiagOb n` is a finite type. -/
instance instFintypeSheafDiagOb (n : ℕ) : Fintype (SheafDiagOb n) :=
  Fintype.ofEquiv _ (sheafDiagObEquiv n).symm

/-- Morphisms in the finite sheaf-cover diagram shape of size `n`: identity arrows and left/right
projections `i ⟶ (i, j)` and `j ⟶ (i, j)`. -/
inductive SheafDiagHom (n : ℕ) : SheafDiagOb n → SheafDiagOb n → Type
  /-- Identity morphism on any diagram object. -/
  | id (x : SheafDiagOb n) : SheafDiagHom n x x
  /-- Left projection from `sing i` to `pair i j hlt`. -/
  | singPairLeft {i j : Fin n} (hlt : i < j) :
      SheafDiagHom n (.sing i) (.pair i j hlt)
  /-- Right projection from `sing j` to `pair i j hlt`. -/
  | singPairRight {i j : Fin n} (hlt : i < j) :
      SheafDiagHom n (.sing j) (.pair i j hlt)

namespace SheafDiagHom

/-- Composition of morphisms in `SheafDiagOb n` (no two non-identity morphisms are composable). -/
@[expose] def comp {n : ℕ} : ∀ {x y z : SheafDiagOb n},
    SheafDiagHom n x y → SheafDiagHom n y z → SheafDiagHom n x z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f

/-- Every hom-type in `SheafDiagOb n` has at most one morphism. -/
lemma subsingleton_hom {n : ℕ} (x y : SheafDiagOb n) : Subsingleton (SheafDiagHom n x y) := by
  refine ⟨fun f g ↦ ?_⟩
  cases f with
  | id =>
      cases g with
      | id => rfl
  | singPairLeft h₁ =>
      cases g with
      | singPairLeft h₂ => rfl
      | singPairRight h₂ => exact absurd rfl h₁.ne
  | singPairRight h₁ =>
      cases g with
      | singPairLeft h₂ => exact absurd rfl h₁.ne.symm
      | singPairRight h₂ => rfl

end SheafDiagHom

/-- Small category structure on `SheafDiagOb n`. -/
instance instSmallCategorySheafDiagOb (n : ℕ) : SmallCategory (SheafDiagOb n) where
  Hom := SheafDiagHom n
  id := SheafDiagHom.id
  comp := SheafDiagHom.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- `SheafDiagOb n` is a thin category. -/
instance instIsThinSheafDiagOb (n : ℕ) : Quiver.IsThin (SheafDiagOb n) :=
  fun x y ↦ SheafDiagHom.subsingleton_hom x y

/-- `SheafDiagOb n` is a finite category. -/
noncomputable instance instFinCategorySheafDiagOb (n : ℕ) : FinCategory (SheafDiagOb n) :=
  inferInstance

/-! ### 2. Lattice Bases, Lattice Sheaves, and Basis Sheaves -/

/-- A subset `B` of a bounded distributive lattice `L` is a basis if it contains `⊤`, is closed
under binary meets `⊓`, and generates every element of `L` as a finite join. -/
class IsLatticeBasis {L : Type u} [DistribLattice L] [BoundedOrder L] (B : Set L) : Prop where
  /-- The top element belongs to `B`. -/
  top_mem : (⊤ : L) ∈ B
  /-- `B` is closed under binary meets. -/
  inf_mem : ∀ ⦃a b : L⦄, a ∈ B → b ∈ B → a ⊓ b ∈ B
  /-- Every element of `L` equals a finite join of elements of `B`. -/
  exists_sup_eq : ∀ x : L, ∃ (n : ℕ) (b : Fin n → ↥B),
    (Finset.univ.sup fun i ↦ (b i : L)) = x

section LatticeDiagrams

variable {L : Type u} [SemilatticeInf L]
variable {C : Type v} [Category.{w} C]

/-- The diagram `SheafDiagOb n ⥤ Lᵒᵖ` associated to a finite family `α : Fin n → L`. -/
abbrev sheafDiagFunctor {n : ℕ} (α : Fin n → L) : SheafDiagOb n ⥤ Lᵒᵖ where
  obj
    | .sing i => op (α i)
    | .pair i j _ => op (α i ⊓ α j)
  map
    | .id _ => 𝟙 _
    | .singPairLeft _ => (homOfLE inf_le_left).op
    | .singPairRight _ => (homOfLE inf_le_right).op
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

/-- Value of `sheafDiagFunctor α` on singleton object `.sing i`. -/
lemma sheafDiagFunctor_obj_sing {n : ℕ} (α : Fin n → L) (i : Fin n) :
    (sheafDiagFunctor α).obj (.sing i) = op (α i) := rfl

/-- Value of `sheafDiagFunctor α` on ordered pair object `.pair i j hlt`. -/
lemma sheafDiagFunctor_obj_pair {n : ℕ} (α : Fin n → L) (i j : Fin n) (hlt : i < j) :
    (sheafDiagFunctor α).obj (.pair i j hlt) = op (α i ⊓ α j) := rfl

/-- Action of `sheafDiagFunctor α` on the left projection `.sing i ⟶ .pair i j hlt`. -/
lemma sheafDiagFunctor_map_singPairLeft {n : ℕ} (α : Fin n → L) {i j : Fin n} (hlt : i < j) :
    (sheafDiagFunctor α).map (SheafDiagHom.singPairLeft hlt) = (homOfLE inf_le_left).op := rfl

/-- Action of `sheafDiagFunctor α` on the right projection `.sing j ⟶ .pair i j hlt`. -/
lemma sheafDiagFunctor_map_singPairRight {n : ℕ} (α : Fin n → L) {i j : Fin n} (hlt : i < j) :
    (sheafDiagFunctor α).map (SheafDiagHom.singPairRight hlt) = (homOfLE inf_le_right).op := rfl

/-- The `F`-diagram associated to `α : Fin n → L` for a presheaf `F : Lᵒᵖ ⥤ C`. -/
abbrev presheafDiag (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) : SheafDiagOb n ⥤ C :=
  sheafDiagFunctor α ⋙ F

/-- Definitional unfolding of `Order.presheafDiag`. -/
lemma presheafDiag_def (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) :
    presheafDiag F α = sheafDiagFunctor α ⋙ F := rfl

/-- Value of `presheafDiag F α` on singleton object `.sing i`. -/
lemma presheafDiag_obj_sing (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) (i : Fin n) :
    (presheafDiag F α).obj (.sing i) = F.obj (op (α i)) := rfl

/-- Value of `presheafDiag F α` on ordered pair object `.pair i j hlt`. -/
lemma presheafDiag_obj_pair (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) (i j : Fin n) (hlt : i < j) :
    (presheafDiag F α).obj (.pair i j hlt) = F.obj (op (α i ⊓ α j)) := rfl

/-- Action of `presheafDiag F α` on the left projection `.sing i ⟶ .pair i j hlt`. -/
lemma presheafDiag_map_singPairLeft (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L)
    {i j : Fin n} (hlt : i < j) :
    (presheafDiag F α).map (SheafDiagHom.singPairLeft hlt) =
      F.map (homOfLE (inf_le_left : α i ⊓ α j ≤ α i)).op := rfl

/-- Action of `presheafDiag F α` on the right projection `.sing j ⟶ .pair i j hlt`. -/
lemma presheafDiag_map_singPairRight (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L)
    {i j : Fin n} (hlt : i < j) :
    (presheafDiag F α).map (SheafDiagHom.singPairRight hlt) =
      F.map (homOfLE (inf_le_right : α i ⊓ α j ≤ α j)).op := rfl

end LatticeDiagrams

section LatticeSheaves

variable {L : Type u} [DistribLattice L] [BoundedOrder L]
variable {C : Type v} [Category.{w} C]

/-- Canonical cone over `presheafDiag F α` with vertex `F.obj (op (Finset.univ.sup α))`. -/
abbrev sheafCone (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) : Cone (presheafDiag F α) where
  pt := F.obj (op (Finset.univ.sup α))
  π :=
    { app
        | .sing i => F.map (homOfLE (Finset.le_sup (Finset.mem_univ i))).op
        | .pair i _ _ =>
            F.map (homOfLE (inf_le_left.trans (Finset.le_sup (Finset.mem_univ i)))).op
      naturality := by
        intro x y f
        cases f with
        | id =>
            change 𝟙 _ ≫ _ = _ ≫ (presheafDiag F α).map (𝟙 x)
            rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
        | singPairLeft hlt =>
            change 𝟙 _ ≫ F.map (homOfLE _).op = F.map (homOfLE _).op ≫ F.map (homOfLE _).op
            rw [Category.id_comp, ← F.map_comp, ← op_comp]
            rfl
        | singPairRight hlt =>
            change 𝟙 _ ≫ F.map (homOfLE _).op = F.map (homOfLE _).op ≫ F.map (homOfLE _).op
            rw [Category.id_comp, ← F.map_comp, ← op_comp]
            congr 1 }

/-- Vertex of `sheafCone F α`. -/
lemma sheafCone_pt (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) :
    (sheafCone F α).pt = F.obj (op (Finset.univ.sup α)) := rfl

/-- Singleton leg of `sheafCone F α`. -/
lemma sheafCone_π_sing (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) (i : Fin n) :
    (sheafCone F α).π.app (.sing i) =
      F.map (homOfLE (Finset.le_sup (Finset.mem_univ i))).op := rfl

/-- Pairwise-meet leg of `sheafCone F α`. -/
lemma sheafCone_π_pair (F : Lᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → L) (i j : Fin n) (hlt : i < j) :
    (sheafCone F α).π.app (.pair i j hlt) =
      F.map (homOfLE (inf_le_left.trans (Finset.le_sup (Finset.mem_univ i)))).op := rfl

/-- A presheaf `F : Lᵒᵖ ⥤ C` on a bounded distributive lattice `L` is a lattice sheaf if every
finite cover induces a limiting cone over the associated pairwise-meet diagram. -/
def IsLatticeSheaf (F : Lᵒᵖ ⥤ C) : Prop :=
  ∀ (n : ℕ) (α : Fin n → L), Nonempty (IsLimit (sheafCone F α))

/-- Definitional unfolding of `Order.IsLatticeSheaf`. -/
lemma isLatticeSheaf_def (F : Lᵒᵖ ⥤ C) :
    IsLatticeSheaf F = ∀ (n : ℕ) (α : Fin n → L), Nonempty (IsLimit (sheafCone F α)) := by
  rfl

/-- Characterization of `Order.IsLatticeSheaf F` in terms of limit cones for all finite covers. -/
@[simp]
lemma isLatticeSheaf_iff (F : Lᵒᵖ ⥤ C) :
    IsLatticeSheaf F ↔ ∀ (n : ℕ) (α : Fin n → L), Nonempty (IsLimit (sheafCone F α)) := by
  rfl

section BasisSheaf

variable (B : Set L) [IsLatticeBasis B]

/-- The diagram `SheafDiagOb n ⥤ (↥B)ᵒᵖ` associated to a finite tuple `α : Fin n → ↥B`. -/
abbrev basisSheafDiagFunctor {n : ℕ} (α : Fin n → ↥B) : SheafDiagOb n ⥤ (↥B)ᵒᵖ where
  obj
    | .sing i => op (α i)
    | .pair i j _ => op ⟨(α i : L) ⊓ (α j : L),
      IsLatticeBasis.inf_mem (α i).property (α j).property⟩
  map
    | .id _ => 𝟙 _
    | .singPairLeft _ => (homOfLE (show _ ≤ α _ from inf_le_left)).op
    | .singPairRight _ => (homOfLE (show _ ≤ α _ from inf_le_right)).op
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

/-- Value of `basisSheafDiagFunctor B α` on singleton object `.sing i`. -/
lemma basisSheafDiagFunctor_obj_sing {n : ℕ} (α : Fin n → ↥B) (i : Fin n) :
    (basisSheafDiagFunctor B α).obj (.sing i) = op (α i) := rfl

/-- Value of `basisSheafDiagFunctor B α` on ordered pair object `.pair i j hlt`. -/
lemma basisSheafDiagFunctor_obj_pair {n : ℕ} (α : Fin n → ↥B) (i j : Fin n) (hlt : i < j) :
    (basisSheafDiagFunctor B α).obj (.pair i j hlt) =
      op ⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).property (α j).property⟩ := rfl

/-- The `G`-diagram associated to `α : Fin n → ↥B` for a basis presheaf `G : (↥B)ᵒᵖ ⥤ C`. -/
abbrev basisPresheafDiag (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) :
    SheafDiagOb n ⥤ C :=
  basisSheafDiagFunctor B α ⋙ G

/-- Definitional unfolding of `Order.basisPresheafDiag`. -/
lemma basisPresheafDiag_def (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) :
    basisPresheafDiag B G α = basisSheafDiagFunctor B α ⋙ G := rfl

/-- Value of `basisPresheafDiag B G α` on singleton object `.sing i`. -/
lemma basisPresheafDiag_obj_sing (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) (i : Fin n) :
    (basisPresheafDiag B G α).obj (.sing i) = G.obj (op (α i)) := rfl

/-- Value of `basisPresheafDiag B G α` on ordered pair object `.pair i j hlt`. -/
lemma basisPresheafDiag_obj_pair (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B)
    (i j : Fin n) (hlt : i < j) :
    (basisPresheafDiag B G α).obj (.pair i j hlt) =
      G.obj (op ⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).property (α j).property⟩) :=
        rfl

/-- Action of `basisPresheafDiag B G α` on the left projection `.sing i ⟶ .pair i j hlt`. -/
lemma basisPresheafDiag_map_singPairLeft (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B)
    {i j : Fin n} (hlt : i < j) :
    (basisPresheafDiag B G α).map (SheafDiagHom.singPairLeft hlt) =
      G.map (homOfLE (show (⟨(α i : L) ⊓ (α j : L),
        IsLatticeBasis.inf_mem (α i).property (α j).property⟩ : ↥B) ≤ α i from inf_le_left)).op :=
          rfl

/-- Action of `basisPresheafDiag B G α` on the right projection `.sing j ⟶ .pair i j hlt`. -/
lemma basisPresheafDiag_map_singPairRight (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B)
    {i j : Fin n} (hlt : i < j) :
    (basisPresheafDiag B G α).map (SheafDiagHom.singPairRight hlt) =
      G.map (homOfLE (show (⟨(α i : L) ⊓ (α j : L),
        IsLatticeBasis.inf_mem (α i).property (α j).property⟩ : ↥B) ≤ α j from inf_le_right)).op :=
          rfl

/-- Canonical cone over `basisPresheafDiag B G α` whenever the finite join `⨆ i, α i` lies in `B`
with witness `u : ↥B`. -/
abbrev basisSheafCone (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) {u : ↥B}
    (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val) :
    Cone (basisPresheafDiag B G α) where
  pt := G.obj (op u)
  π :=
    { app
        | .sing i =>
            G.map (homOfLE (show α i ≤ u from
              (Finset.le_sup (f := fun j ↦ (α j : L)) (Finset.mem_univ i)).trans_eq hu)).op
        | .pair i j _ =>
            G.map (homOfLE (show (⟨(α i : L) ⊓ (α j : L),
                IsLatticeBasis.inf_mem (α i).property (α j).property⟩ : ↥B) ≤ u from
              (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L))
                (Finset.mem_univ i))).trans_eq hu)).op
      naturality := by
        intro x y f
        cases f with
        | id =>
            change 𝟙 _ ≫ _ = _ ≫ (basisPresheafDiag B G α).map (𝟙 x)
            rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
        | singPairLeft hlt =>
            change 𝟙 _ ≫ G.map (homOfLE _).op = G.map (homOfLE _).op ≫ G.map (homOfLE _).op
            rw [Category.id_comp, ← G.map_comp, ← op_comp]
            rfl
        | singPairRight hlt =>
            change 𝟙 _ ≫ G.map (homOfLE _).op = G.map (homOfLE _).op ≫ G.map (homOfLE _).op
            rw [Category.id_comp, ← G.map_comp, ← op_comp]
            congr 1 }

/-- Vertex of `basisSheafCone B G α hu`. -/
lemma basisSheafCone_pt (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) {u : ↥B}
    (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val) :
    (basisSheafCone B G α hu).pt = G.obj (op u) := rfl

/-- Singleton leg of `basisSheafCone B G α hu`. -/
lemma basisSheafCone_π_sing (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) {u : ↥B}
    (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val) (i : Fin n) :
    (basisSheafCone B G α hu).π.app (.sing i) =
      G.map (homOfLE (show α i ≤ u from
        (Finset.le_sup (f := fun j ↦ (α j : L)) (Finset.mem_univ i)).trans_eq hu)).op := rfl

/-- Pairwise-meet leg of `basisSheafCone B G α hu`. -/
lemma basisSheafCone_π_pair (G : (↥B)ᵒᵖ ⥤ C) {n : ℕ} (α : Fin n → ↥B) {u : ↥B}
    (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val) (i j : Fin n) (hlt : i < j) :
    (basisSheafCone B G α hu).π.app (.pair i j hlt) =
      G.map (homOfLE (show (⟨(α i : L) ⊓ (α j : L),
          IsLatticeBasis.inf_mem (α i).property (α j).property⟩ : ↥B) ≤ u from
        (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L))
          (Finset.mem_univ i))).trans_eq hu)).op := rfl

/-- A presheaf `G : (↥B)ᵒᵖ ⥤ C` on a lattice basis `B` is a basis sheaf if every finite cover
whose join belongs to `B` induces a limiting cone. -/
def IsBasisSheaf (G : (↥B)ᵒᵖ ⥤ C) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ↥B) (u : ↥B)
    (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val),
    Nonempty (IsLimit (basisSheafCone B G α hu))

/-- Definitional unfolding of `Order.IsBasisSheaf`. -/
lemma isBasisSheaf_def (G : (↥B)ᵒᵖ ⥤ C) :
    IsBasisSheaf B G =
      ∀ (n : ℕ) (α : Fin n → ↥B) (u : ↥B)
        (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val),
        Nonempty (IsLimit (basisSheafCone B G α hu)) := by
  rfl

/-- Characterization of `Order.IsBasisSheaf B G` in terms of basis limit cones. -/
@[simp]
lemma isBasisSheaf_iff (G : (↥B)ᵒᵖ ⥤ C) :
    IsBasisSheaf B G ↔ ∀ (n : ℕ) (α : Fin n → ↥B) (u : ↥B)
      (hu : (Finset.univ.sup fun i ↦ (α i : L)) = u.val),
      Nonempty (IsLimit (basisSheafCone B G α hu)) := by
  rfl

end BasisSheaf

end LatticeSheaves

/-! ### 3. Basis Inclusion and Pointwise Right Kan Extension -/

section Inclusion

variable {L : Type u} [Preorder L] (B : Set L)

/-- The canonical inclusion functor `↥B ⥤ L` from a subset of a preorder, viewed as a full
sub-preorder category. -/
@[expose] def inclusionFunctor : ↥B ⥤ L where
  obj x := x.val
  map f := homOfLE (leOfHom f)

/-- The opposite inclusion functor `(↥B)ᵒᵖ ⥤ Lᵒᵖ`. -/
@[expose] def inclusionOp : (↥B)ᵒᵖ ⥤ Lᵒᵖ :=
  (inclusionFunctor B).op

/-- `inclusionFunctor B` is full. -/
instance instFullInclusionFunctor : (inclusionFunctor B).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), rfl⟩

/-- `inclusionFunctor B` is faithful. -/
instance instFaithfulInclusionFunctor : (inclusionFunctor B).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- `inclusionOp B` is full. -/
instance instFullInclusionOp : (inclusionOp B).Full :=
  inferInstanceAs ((inclusionFunctor B).op.Full)

/-- `inclusionOp B` is faithful. -/
instance instFaithfulInclusionOp : (inclusionOp B).Faithful :=
  inferInstanceAs ((inclusionFunctor B).op.Faithful)

end Inclusion

section KanExtension

variable {L : Type u} [DistribLattice L]
variable (B : Set L)
variable {C : Type v} [Category.{w} C]

/-- Pointwise right Kan extension of a basis presheaf `G : (↥B)ᵒᵖ ⥤ C` along `inclusionOp B`. -/
noncomputable def basisRan (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] : Lᵒᵖ ⥤ C :=
  (inclusionOp B).pointwiseRightKanExtension G

/-- Definitional unfolding of `Order.basisRan`. -/
lemma basisRan_def (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] :
    basisRan B G = (inclusionOp B).pointwiseRightKanExtension G := by rfl

/-- Counit natural transformation `inclusionOp B ⋙ basisRan B G ⟶ G`. -/
noncomputable def basisRanCounit (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] :
    inclusionOp B ⋙ basisRan B G ⟶ G :=
  (inclusionOp B).pointwiseRightKanExtensionCounit G

/-- Because `inclusionOp B` is fully faithful, `basisRanCounit B G` is a natural isomorphism. -/
instance instIsIsoBasisRanCounit (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] :
    IsIso (basisRanCounit B G) :=
  Functor.RightExtension.IsPointwiseRightKanExtension.isIso_hom
    ((inclusionOp B).pointwiseRightKanExtensionIsPointwiseRightKanExtension G)

/-- Natural isomorphism `inclusionOp B ⋙ basisRan B G ≅ G` showing `basisRan B G` extends `G`
up to canonical isomorphism. -/
noncomputable def basisRanCounitIso (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] :
    inclusionOp B ⋙ basisRan B G ≅ G :=
  asIso (basisRanCounit B G)

/-- The underlying morphism of `basisRanCounitIso B G` is `basisRanCounit B G`. -/
@[simp]
lemma basisRanCounitIso_hom (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] :
    (basisRanCounitIso B G).hom = basisRanCounit B G := by rfl

/-- Construct an object in the comma category `StructuredArrow (op x) (inclusionOp B)` from
`u : ↥B` with `u.1 ≤ x`. -/
abbrev basisStructuredArrow {x : L} {u : ↥B} (hle : u.val ≤ x) :
    StructuredArrow (op x) (inclusionOp B) :=
  StructuredArrow.mk (Y := op u) (homOfLE hle).op

/-- Any object `f` of `StructuredArrow (op x) (inclusionOp B)` satisfies `f.right.unop.1 ≤ x`. -/
lemma basisStructuredArrow_hom_le {x : L} (f : StructuredArrow (op x) (inclusionOp B)) :
    f.right.unop.val ≤ x :=
  leOfHom f.hom.unop

private def homMkStructuredArrow {x : L} {f g : StructuredArrow (op x) (inclusionOp B)}
    (hle : g.right.unop ≤ f.right.unop) : f ⟶ g :=
  StructuredArrow.homMk (homOfLE hle).op (Subsingleton.elim _ _)

/-- Canonical projection `(basisRan B G).obj (op x) ⟶ G.obj (op u)` for `u : ↥B` with
`u.1 ≤ x`. -/
noncomputable def basisRanProj (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {x : L} (u : ↥B) (hle : u.val ≤ x) :
    (basisRan B G).obj (op x) ⟶ G.obj (op u) :=
  limit.π (StructuredArrow.proj (op x) (inclusionOp B) ⋙ G) (basisStructuredArrow B hle)

/-- Universal lift into `(basisRan B G).obj (op x)` from a cone over the comma diagram
`StructuredArrow.proj (op x) (inclusionOp B) ⋙ G`. -/
noncomputable def basisRanLift (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {x : L}
    (s : Cone (StructuredArrow.proj (op x) (inclusionOp B) ⋙ G)) :
    s.pt ⟶ (basisRan B G).obj (op x) :=
  limit.lift (StructuredArrow.proj (op x) (inclusionOp B) ⋙ G) s

/-- Composing `basisRanLift B G s` with `basisRanProj B G u hle` recovers the corresponding leg
of the cone `s`. -/
@[simp]
lemma basisRanLift_comp_proj (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {x : L}
    (s : Cone (StructuredArrow.proj (op x) (inclusionOp B) ⋙ G))
    (u : ↥B) (hle : u.val ≤ x) :
    basisRanLift B G s ≫ basisRanProj B G u hle = s.π.app (basisStructuredArrow B hle) :=
  limit.lift_π s (basisStructuredArrow B hle)

/-- Coherence of `basisRanProj` along `v ≤ u ≤ x` with `u, v ∈ B`. -/
lemma basisRanProj_w (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {x : L} {u v : ↥B}
    (hu : u.val ≤ x) (hv : v.val ≤ x) (huv : v ≤ u) :
    basisRanProj B G u hu ≫ G.map (homOfLE huv).op = basisRanProj B G v hv :=
  limit.w (StructuredArrow.proj (op x) (inclusionOp B) ⋙ G)
    (homMkStructuredArrow B (f := basisStructuredArrow B hu) (g := basisStructuredArrow B hv) huv)

/-- Compatibility of restriction maps on `basisRan B G` with `basisRanProj` for `u ≤ x ≤ y`. -/
lemma basisRan_map_comp_proj (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {x y : L} (hxy : x ≤ y)
    (u : ↥B) (hux : u.val ≤ x) :
    (basisRan B G).map (homOfLE hxy).op ≫ basisRanProj B G u hux =
      basisRanProj B G u (hux.trans hxy) := by
  change limit.lift _ _ ≫ limit.π _ (basisStructuredArrow B hux) = _
  rw [limit.lift_π]
  rfl

/-- Joint monicity of the limit projections `basisRanProj` into `(basisRan B G).obj (op x)`. -/
lemma basisRan_hom_ext (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {x : L} {X : C}
    {m₁ m₂ : X ⟶ (basisRan B G).obj (op x)}
    (h : ∀ (u : ↥B) (hle : u.val ≤ x), m₁ ≫ basisRanProj B G u hle = m₂ ≫ basisRanProj B G u hle) :
    m₁ = m₂ := by
  apply limit.hom_ext
  intro f
  change m₁ ≫ limit.π _ (basisStructuredArrow B (basisStructuredArrow_hom_le B f)) =
    m₂ ≫ limit.π _ (basisStructuredArrow B (basisStructuredArrow_hom_le B f))
  exact h f.right.unop (basisStructuredArrow_hom_le B f)

end KanExtension

/-! ### 4. Covering Cones and Finite Subset Basis -/

section CoverCone

variable {L : Type u} [DistribLattice L] [BoundedOrder L]
variable (B : Set L) [IsLatticeBasis B]
variable {C : Type v} [Category.{w} C]

/-- Canonical cone over `basisPresheafDiag B G α` with vertex
`(basisRan B G).obj (op (⨆ i, α i))`. -/
noncomputable abbrev basisRanCoverCone (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {n : ℕ} (α : Fin n → ↥B) :
    Cone (basisPresheafDiag B G α) where
  pt := (basisRan B G).obj (op (Finset.univ.sup fun i ↦ (α i : L)))
  π :=
    { app
        | .sing i =>
            basisRanProj B G (α i) (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i))
        | .pair i j _ =>
            basisRanProj B G
              ⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).property (α j).property⟩
              (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)))
      naturality := by
        intro u v f
        cases f with
        | id =>
            change 𝟙 _ ≫ _ = _ ≫ (basisPresheafDiag B G α).map (𝟙 u)
            rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
        | singPairLeft hlt =>
            rename_i i j
            have hw := basisRanProj_w B G
              (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i))
              (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)))
              (show (⟨(α i : L) ⊓ (α j : L),
                  IsLatticeBasis.inf_mem (α i).property (α j).property⟩ : ↥B) ≤
                    α i from inf_le_left)
            simpa [Category.id_comp] using hw.symm
        | singPairRight hlt =>
            rename_i i j
            have hw := basisRanProj_w B G
              (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ j))
              (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)))
              (show (⟨(α i : L) ⊓ (α j : L),
                  IsLatticeBasis.inf_mem (α i).property (α j).property⟩ : ↥B) ≤
                    α j from inf_le_right)
            simpa [Category.id_comp] using hw.symm }

/-- Vertex of `basisRanCoverCone B G α`. -/
lemma basisRanCoverCone_pt (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {n : ℕ} (α : Fin n → ↥B) :
    (basisRanCoverCone B G α).pt =
      (basisRan B G).obj (op (Finset.univ.sup fun i ↦ (α i : L))) := rfl

/-- Singleton leg of `basisRanCoverCone B G α`. -/
lemma basisRanCoverCone_π_sing (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {n : ℕ} (α : Fin n → ↥B)
    (i : Fin n) :
    (basisRanCoverCone B G α).π.app (.sing i) =
      basisRanProj B G (α i) (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)) :=
  rfl

/-- Pairwise-meet leg of `basisRanCoverCone B G α`. -/
lemma basisRanCoverCone_π_pair (G : (↥B)ᵒᵖ ⥤ C)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {n : ℕ} (α : Fin n → ↥B)
    (i j : Fin n) (hlt : i < j) :
    (basisRanCoverCone B G α).π.app (.pair i j hlt) =
      basisRanProj B G ⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).property (α j).property⟩
        (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i))) :=
  rfl

end CoverCone

section FiniteSubsetBasis

/-- Concrete lattice basis of `Finset (Fin n)` consisting of subsets of cardinality at most `1`
together with `Finset.univ`. -/
def finsetSingletonBasis (n : ℕ) : Set (Finset (Fin n)) :=
  {s | s.card ≤ 1 ∨ s = Finset.univ}

/-- `finsetSingletonBasis n` is a lattice basis of `Finset (Fin n)`. -/
instance instIsLatticeBasisFinsetSingletonBasis (n : ℕ) :
    IsLatticeBasis (finsetSingletonBasis n) where
  top_mem := Or.inr rfl
  inf_mem {a b} ha hb := by
    rcases ha with ha | rfl
    · exact Or.inl ((Finset.card_le_card Finset.inter_subset_left).trans ha)
    · simpa [Finset.top_eq_univ] using hb
  exists_sup_eq s := by
    classical
    refine ⟨s.card, fun i ↦
      ⟨({(s.equivFin.symm i : Fin n)} : Finset (Fin n)), Or.inl (by simp)⟩, ?_⟩
    ext x
    simp only [Finset.mem_sup, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).property
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩

/-- Constant presheaves valued at a terminal object satisfy `IsBasisSheaf`. -/
theorem isBasisSheaf_const_of_isTerminal {L : Type u} [DistribLattice L] [BoundedOrder L]
    (B : Set L) [IsLatticeBasis B] {C : Type v} [Category.{w} C]
    {T : C} (hT : IsTerminal T) :
    IsBasisSheaf B ((Functor.const (↥B)ᵒᵖ).obj T) :=
  fun _ _ _ _ ↦
    ⟨{ lift := fun s ↦ hT.from s.pt
       fac := fun _ _ ↦ hT.hom_ext _ _
       uniq := fun _ _ _ ↦ hT.hom_ext _ _ }⟩

/-- Constant presheaves valued at a terminal object satisfy `IsLatticeSheaf`. -/
theorem isLatticeSheaf_const_of_isTerminal {L : Type u} [DistribLattice L] [BoundedOrder L]
    {C : Type v} [Category.{w} C] {T : C} (hT : IsTerminal T) :
    IsLatticeSheaf ((Functor.const Lᵒᵖ).obj T) :=
  fun _ _ ↦
    ⟨{ lift := fun s ↦ hT.from s.pt
       fac := fun _ _ ↦ hT.hom_ext _ _
       uniq := fun _ _ _ ↦ hT.hom_ext _ _ }⟩

end FiniteSubsetBasis

end Order
