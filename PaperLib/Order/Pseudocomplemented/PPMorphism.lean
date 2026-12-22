module

public import PaperLib.Order.Pseudocomplemented.LeeVarieties
public import Mathlib.Order.Sigma

/-!
# Maximal Majorants, Dual $p$-Algebras, and $\mathrm{pp}$-Morphisms

Maximal majorant operators `Order.maxSet` and `Order.maxAbove`, the canonical distributive
$p$-algebra structure on inclusion-ordered upper sets `(UpperSet X)ᵒᵈ`, and
pseudocomplement-preserving order morphisms (`ComplPseudocomplementedLattice.PPMorphism`,
`X →ₚₚ Y`):

1. **Maximal Elements and Maximal Majorants (`Order.maxSet`, `Order.maxAbove`)**:
   Global maxima `Order.maxSet X`, maximal majorants `Order.maxAbove x`, antitonicity, singleton
   collapse at maximal points, existence of maximal majorants in finite posets
   (`Order.exists_le_isMax`, `Order.maxAbove_nonempty`), computable finset counterparts
   (`Order.maxFinset`, `Order.maxAboveFinset`), and disjoint-union formulas
   (`Order.isMax_sigma_iff`, `Order.maxAbove_sigma`).
2. **Dual $p$-Algebra on `(UpperSet X)ᵒᵈ`**:
   Inclusion-ordered upper sets `(UpperSet X)ᵒᵈ` equipped with `UpperSet.instCompl` and
   `UpperSet.instComplPseudocomplementedLattice`, modeling `pAlgVariety`
   (`UpperSet.models_pAlgVariety`), with finite poset identities
   `UpperSet.mem_dual_compl_iff_disjoint_maxAbove`,
   `UpperSet.mem_dual_compl_compl_iff_maxAbove_subset`, and `UpperSet.sigmaEquiv`.
3. **$\mathrm{pp}$-Morphisms (`ComplPseudocomplementedLattice.PPMorphism`, `X →ₚₚ Y`)**:
   Order-preserving maps commuting with `Order.maxAbove`, contravariant dual homomorphisms
   `ComplPseudocomplementedLattice.PPMorphism.dualHom` on finite posets, injectivity from
   surjectivity (`ComplPseudocomplementedLattice.PPMorphism.dualHom_injective_of_surjective`), and
   the converse `ComplPseudocomplementedLattice.PPMorphism.ofDualHom`.

## Main declarations

- `Order.maxSet`, `Order.maxSet_def`, `Order.mem_maxSet_iff`, `Order.maxAbove`,
  `Order.maxAbove_def`, `Order.mem_maxAbove_iff`, `Order.maxAbove_anti`,
  `Order.mem_maxAbove_self_iff`, `Order.eq_of_mem_maxAbove`, `Order.maxAbove_eq_singleton`,
  `Order.exists_le_isMax`, `Order.maxAbove_nonempty`, `Order.maxFinset`, `Order.coe_maxFinset`,
  `Order.mem_maxFinset`, `Order.maxAboveFinset`, `Order.coe_maxAboveFinset`,
  `Order.mem_maxAboveFinset`, `Order.isMax_sigma_iff`, `Order.maxAbove_sigma`
- `UpperSet.instCompl`, `UpperSet.dual_compl_def`, `UpperSet.mem_dual_compl_iff`,
  `UpperSet.instComplPseudocomplementedLattice`, `UpperSet.instPAlgStructure`,
  `UpperSet.models_pAlgVariety`, `UpperSet.instFinite`,
  `UpperSet.mem_dual_compl_iff_disjoint_maxAbove`,
  `UpperSet.mem_dual_compl_compl_iff_maxAbove_subset`, `UpperSet.sigmaEquiv`,
  `UpperSet.sigmaEquiv_apply`, `UpperSet.sigmaEquiv_symm_apply`, `UpperSet.comapHom`,
  `UpperSet.mem_comapHom_iff`
- `ComplPseudocomplementedLattice.PPMorphism`,
  `ComplPseudocomplementedLattice.PPMorphism.instFunLike`,
  `ComplPseudocomplementedLattice.PPMorphism.instOrderHomClass`,
  `ComplPseudocomplementedLattice.PPMorphism.ext`,
  `ComplPseudocomplementedLattice.PPMorphism.map_maxAbove`,
  `ComplPseudocomplementedLattice.PPMorphism.map_isMax`,
  `ComplPseudocomplementedLattice.PPMorphism.id`,
  `ComplPseudocomplementedLattice.PPMorphism.id_apply`,
  `ComplPseudocomplementedLattice.PPMorphism.comp`,
  `ComplPseudocomplementedLattice.PPMorphism.comp_apply`,
  `ComplPseudocomplementedLattice.PPMorphism.ofOrderIso`,
  `ComplPseudocomplementedLattice.PPMorphism.ofOrderIso_apply`,
  `ComplPseudocomplementedLattice.PPMorphism.dualHom`,
  `ComplPseudocomplementedLattice.PPMorphism.dualHom_apply`,
  `ComplPseudocomplementedLattice.PPMorphism.dualHom_injective_of_surjective`,
  `ComplPseudocomplementedLattice.PPMorphism.ofDualHom`,
  `ComplPseudocomplementedLattice.PPMorphism.ofDualHom_apply`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open FirstOrder.Language PaperLib

/-! ### Maximal Elements and Maximal Majorants -/

namespace Order

/-- The set of maximal elements of a preorder `X`. -/
def maxSet (X : Type*) [Preorder X] : Set X :=
  {m : X | IsMax m}

/-- Definitional expansion of `Order.maxSet`. -/
theorem maxSet_def (X : Type*) [Preorder X] : maxSet X = {m : X | IsMax m} :=
  rfl

section PreorderMax

variable {X : Type*} [Preorder X]

/-- Membership in `Order.maxSet X` characterizes maximality `IsMax m`. -/
@[simp, grind =]
theorem mem_maxSet_iff {m : X} : m ∈ maxSet X ↔ IsMax m :=
  Iff.rfl

/-- The set of maximal elements of `X` lying above `x`. -/
def maxAbove (x : X) : Set X :=
  {m : X | x ≤ m ∧ IsMax m}

/-- Definitional expansion of `Order.maxAbove`. -/
theorem maxAbove_def (x : X) : maxAbove x = {m : X | x ≤ m ∧ IsMax m} :=
  rfl

/-- Membership in `Order.maxAbove x` means `x ≤ m ∧ IsMax m`. -/
@[simp, grind =]
theorem mem_maxAbove_iff {x m : X} : m ∈ maxAbove x ↔ x ≤ m ∧ IsMax m :=
  Iff.rfl

/-- `Order.maxAbove` is antitone with respect to `≤`: `x ≤ y → maxAbove y ⊆ maxAbove x`. -/
theorem maxAbove_anti {x y : X} (h : x ≤ y) : maxAbove y ⊆ maxAbove x :=
  fun _ hm ↦ ⟨h.trans hm.1, hm.2⟩

/-- An element `x` lies in `Order.maxAbove x` if and only if `x` is maximal. -/
theorem mem_maxAbove_self_iff {x : X} : x ∈ maxAbove x ↔ IsMax x :=
  and_iff_right le_rfl

end PreorderMax

section PartialOrderMax

variable {X : Type*} [PartialOrder X]

/-- Any maximal majorant of a maximal element `m` equals `m`. -/
theorem eq_of_mem_maxAbove {m y : X} (hm : IsMax m) (hy : y ∈ maxAbove m) : y = m :=
  hm.eq_of_ge hy.1

/-- For a maximal element `m`, `Order.maxAbove m` is the singleton `{m}`. -/
theorem maxAbove_eq_singleton {m : X} (hm : IsMax m) : maxAbove m = {m} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨mem_maxAbove_self_iff.mpr hm, fun _ hy ↦ eq_of_mem_maxAbove hm hy⟩

/-- Every element of a finite partial order lies below at least one maximal element. -/
theorem exists_le_isMax [Finite X] (x : X) : ∃ m : X, x ≤ m ∧ IsMax m := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let S : Finset X := Finset.univ.filter fun y : X ↦ x ≤ y
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩
  obtain ⟨m, hmS, hmMax⟩ :=
    Finset.exists_max_image S (fun y : X ↦ (Finset.univ.filter fun z : X ↦ z ≤ y).card) ⟨x, hxS⟩
  refine ⟨m, (Finset.mem_filter.mp hmS).2, fun y hmy ↦ ?_⟩
  have hyS : y ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hmS).2.trans hmy⟩
  have hsub : (Finset.univ.filter fun z : X ↦ z ≤ m) ⊆ Finset.univ.filter fun z : X ↦ z ≤ y :=
    fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hmy⟩
  have heq : (Finset.univ.filter fun z : X ↦ z ≤ m) = Finset.univ.filter fun z : X ↦ z ≤ y :=
    Finset.eq_of_subset_of_card_le hsub (hmMax y hyS)
  have hyMem : y ∈ Finset.univ.filter fun z : X ↦ z ≤ m :=
    heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl⟩
  exact (Finset.mem_filter.mp hyMem).2

/-- In a finite partial order, `Order.maxAbove x` is nonempty for every `x`. -/
theorem maxAbove_nonempty [Finite X] (x : X) : (maxAbove x).Nonempty :=
  exists_le_isMax x

end PartialOrderMax

section FintypeMax

/-- Decidability of `IsMax` on a preorder with decidable `≤` and `Fintype`. -/
@[instance_reducible]
def isMaxDecidablePred (X : Type*) [Preorder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] : DecidablePred (IsMax : X → Prop) :=
  fun m ↦ decidable_of_iff (∀ b : X, m ≤ b → b ≤ m) Iff.rfl

/-- Finset of maximal elements of a finite preorder `X`. -/
def maxFinset (X : Type*) [Preorder X] [Fintype X] [DecidableRel (· ≤ · : X → X → Prop)] :
    Finset X :=
  let _ := isMaxDecidablePred X
  Finset.univ.filter (IsMax : X → Prop)

/-- Membership in `Order.maxFinset X` characterizes maximality `IsMax m`. -/
@[simp]
theorem mem_maxFinset {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] {m : X} : m ∈ maxFinset X ↔ IsMax m := by
  let _ := isMaxDecidablePred X
  simp [maxFinset]

/-- Coercing `Order.maxFinset X` to `Set X` yields `Order.maxSet X`. -/
theorem coe_maxFinset (X : Type*) [Preorder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] :
    (maxFinset X : Set X) = maxSet X := by
  ext m
  simp

/-- Finset of maximal elements of `X` lying above `x`. -/
def maxAboveFinset {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] (x : X) : Finset X :=
  let _ := isMaxDecidablePred X
  Finset.univ.filter fun m : X ↦ x ≤ m ∧ IsMax m

/-- Membership in `Order.maxAboveFinset x` means `x ≤ m ∧ IsMax m`. -/
@[simp]
theorem mem_maxAboveFinset {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] {x m : X} :
    m ∈ maxAboveFinset x ↔ x ≤ m ∧ IsMax m := by
  let _ := isMaxDecidablePred X
  simp [maxAboveFinset]

/-- Coercing `Order.maxAboveFinset x` to `Set X` yields `Order.maxAbove x`. -/
theorem coe_maxAboveFinset {X : Type*} [Preorder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] (x : X) :
    (maxAboveFinset x : Set X) = maxAbove x := by
  ext m
  simp

end FintypeMax

section SigmaMax

/-- Maximality in a disjoint union `Σ j, X j` reduces to maximality in the fiber `X i`. -/
theorem isMax_sigma_iff {ι : Type*} {X : ι → Type*} [∀ j, Preorder (X j)]
    {i : ι} {x : X i} :
    IsMax (⟨i, x⟩ : Σ j, X j) ↔ IsMax x := by
  refine ⟨fun h y hxy ↦ Sigma.mk_le_mk_iff.mp (h (Sigma.mk_le_mk_iff.mpr hxy)), fun h p hp ↦ ?_⟩
  obtain ⟨h1, hxy⟩ := Sigma.le_def.mp hp
  cases h1
  exact Sigma.mk_le_mk_iff.mpr (h hxy)

/-- The maximal majorants of `⟨i, x⟩` in `Σ j, X j` are the images of `Order.maxAbove x`
under `Sigma.mk i`. -/
theorem maxAbove_sigma {ι : Type*} {X : ι → Type*} [∀ j, Preorder (X j)]
    (i : ι) (x : X i) :
    maxAbove (⟨i, x⟩ : Σ j, X j) = Sigma.mk i '' maxAbove x := by
  ext ⟨j, y⟩
  simp only [mem_maxAbove_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨hle, hmax⟩
    obtain ⟨h1, hxy⟩ := Sigma.le_def.mp hle
    cases h1
    exact ⟨y, ⟨hxy, isMax_sigma_iff.mp hmax⟩, rfl⟩
  · rintro ⟨y, ⟨hxy, hmax⟩, hEq⟩
    cases hEq
    exact ⟨Sigma.mk_le_mk_iff.mpr hxy, isMax_sigma_iff.mpr hmax⟩

end SigmaMax

end Order

/-! ### Dual $p$-Algebra on Inclusion-Ordered Upper Sets `(UpperSet X)ᵒᵈ` -/

open _root_.ComplPseudocomplementedLattice (PAlgHom PAlgEquiv)
open scoped _root_.ComplPseudocomplementedLattice

namespace UpperSet

section DualPAlgebra

/-- Pseudocomplement operation on `(UpperSet X)ᵒᵈ`: `Uᶜ = {x | ∀ y, x ≤ y → y ∉ U}`. -/
@[instance_reducible]
def instCompl (X : Type*) [Preorder X] : Compl (UpperSet X)ᵒᵈ where
  compl U := OrderDual.toDual
    ⟨{x : X | ∀ y : X, x ≤ y → y ∉ (OrderDual.ofDual U : UpperSet X)},
      fun _ _ hxy hx z hyz ↦ hx z (hxy.trans hyz)⟩

scoped[ComplPseudocomplementedLattice] attribute [instance] UpperSet.instCompl

/-- Definitional expansion of pseudocomplementation on `(UpperSet X)ᵒᵈ`. -/
theorem dual_compl_def {X : Type*} [Preorder X] (U : (UpperSet X)ᵒᵈ) :
    Uᶜ = OrderDual.toDual
      ⟨{x : X | ∀ y : X, x ≤ y → y ∉ (OrderDual.ofDual U : UpperSet X)},
        fun _ _ hxy hx z hyz ↦ hx z (hxy.trans hyz)⟩ :=
  rfl

/-- Membership in `Uᶜ` for `U : (UpperSet X)ᵒᵈ` means no `y ≥ x` lies in `U`. -/
theorem mem_dual_compl_iff {X : Type*} [Preorder X] {U : (UpperSet X)ᵒᵈ} {x : X} :
    x ∈ (OrderDual.ofDual Uᶜ : UpperSet X) ↔
      ∀ y : X, x ≤ y → y ∉ (OrderDual.ofDual U : UpperSet X) :=
  Iff.rfl

/-- The inclusion-ordered lattice of upper sets `(UpperSet X)ᵒᵈ` is a pseudocomplemented
lattice. -/
@[instance_reducible]
def instComplPseudocomplementedLattice (X : Type*) [Preorder X] :
    PaperLib.ComplPseudocomplementedLattice (UpperSet X)ᵒᵈ where
  inf_eq_bot_iff_le_compl U V := by
    refine ⟨fun h x hxV y hxy hyU ↦ ?_, fun h ↦ ?_⟩
    · have hyV : y ∈ (OrderDual.ofDual V : UpperSet X) :=
        (OrderDual.ofDual V : UpperSet X).upper hxy hxV
      have hyInf : y ∈ (OrderDual.ofDual (U ⊓ V) : UpperSet X) := ⟨hyU, hyV⟩
      rw [h] at hyInf
      exact UpperSet.notMem_top hyInf
    · apply OrderDual.ofDual_inj.mp
      ext x
      change x ∈ (OrderDual.ofDual U : UpperSet X) ∧
        x ∈ (OrderDual.ofDual V : UpperSet X) ↔ False
      simp only [iff_false, not_and]
      intro hxU hxV
      exact h hxV x le_rfl hxU

scoped[ComplPseudocomplementedLattice] attribute [instance]
  UpperSet.instComplPseudocomplementedLattice

/-- Canonical `pAlgLanguage.Structure` on `(UpperSet X)ᵒᵈ`. -/
@[instance_reducible]
def instPAlgStructure (X : Type*) [Preorder X] :
    pAlgLanguage.Structure (UpperSet X)ᵒᵈ :=
  pAlgStructure (UpperSet X)ᵒᵈ

scoped[ComplPseudocomplementedLattice] attribute [instance] UpperSet.instPAlgStructure

/-- Every dual $p$-algebra `(UpperSet X)ᵒᵈ` models `pAlgVariety`. -/
theorem models_pAlgVariety (X : Type*) [Preorder X] :
    pAlgVariety.Models (UpperSet X)ᵒᵈ :=
  models_pAlgVariety_of_complPseudocomplementedLattice (UpperSet X)ᵒᵈ

/-- Finiteness of `UpperSet X` (and hence of `(UpperSet X)ᵒᵈ`) when `X` is finite. -/
theorem instFinite (X : Type*) [Preorder X] [Finite X] :
    Finite (UpperSet X) :=
  Finite.of_injective ((↑) : UpperSet X → Set X) SetLike.coe_injective

scoped[ComplPseudocomplementedLattice] attribute [instance] UpperSet.instFinite

/-- Contravariant pullback of inclusion-ordered upper sets along a monotone map `f : X →o Y`
as a `BoundedLatticeHom`. -/
def comapHom {X Y : Type*} [Preorder X] [Preorder Y] (f : X →o Y) :
    BoundedLatticeHom (UpperSet Y)ᵒᵈ (UpperSet X)ᵒᵈ where
  toFun V := OrderDual.toDual
    ⟨f ⁻¹' ((OrderDual.ofDual V : UpperSet Y) : Set Y),
      (OrderDual.ofDual V : UpperSet Y).upper.preimage f.monotone⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Membership in `UpperSet.comapHom f V` coincides with membership of `f x` in `V`. -/
@[simp, grind =]
theorem mem_comapHom_iff {X Y : Type*} [Preorder X] [Preorder Y]
    (f : X →o Y) (V : (UpperSet Y)ᵒᵈ) (x : X) :
    x ∈ (OrderDual.ofDual (comapHom f V) : UpperSet X) ↔
      f x ∈ (OrderDual.ofDual V : UpperSet Y) :=
  Iff.rfl

end DualPAlgebra

section FiniteDualIdentities

variable {X : Type*} [PartialOrder X] [Finite X]

/-- In a finite partial order `X`, `x ∈ Uᶜ` holds if and only if `Order.maxAbove x` is
disjoint from `U`. -/
theorem mem_dual_compl_iff_disjoint_maxAbove (U : (UpperSet X)ᵒᵈ) (x : X) :
    x ∈ (OrderDual.ofDual Uᶜ : UpperSet X) ↔
      Disjoint (Order.maxAbove x) ((OrderDual.ofDual U : UpperSet X) : Set X) := by
  rw [mem_dual_compl_iff, Set.disjoint_left]
  refine ⟨fun h m hm ↦ h m hm.1, fun h y hxy hyU ↦ ?_⟩
  obtain ⟨m, hym, hmMax⟩ := Order.exists_le_isMax y
  exact h ⟨hxy.trans hym, hmMax⟩ ((OrderDual.ofDual U : UpperSet X).upper hym hyU)

/-- In a finite partial order `X`, `x ∈ Uᶜᶜ` holds if and only if `Order.maxAbove x ⊆ U`. -/
theorem mem_dual_compl_compl_iff_maxAbove_subset (U : (UpperSet X)ᵒᵈ) (x : X) :
    x ∈ (OrderDual.ofDual Uᶜᶜ : UpperSet X) ↔
      Order.maxAbove x ⊆ ((OrderDual.ofDual U : UpperSet X) : Set X) := by
  refine ⟨fun hx m hm ↦ ?_, fun hsub y hxy ↦ ?_⟩
  · have hnot : m ∉ (OrderDual.ofDual Uᶜ : UpperSet X) := mem_dual_compl_iff.mp hx m hm.1
    rw [mem_dual_compl_iff_disjoint_maxAbove, Order.maxAbove_eq_singleton hm.2,
      Set.disjoint_singleton_left, not_not] at hnot
    exact hnot
  · obtain ⟨m, hm⟩ := Order.maxAbove_nonempty y
    have hmU : m ∈ ((OrderDual.ofDual U : UpperSet X) : Set X) :=
      hsub (Order.maxAbove_anti hxy hm)
    rw [mem_dual_compl_iff_disjoint_maxAbove, Set.disjoint_left]
    exact fun hdisj ↦ hdisj hm hmU

end FiniteDualIdentities

open scoped _root_.ComplPseudocomplementedLattice

section SigmaEquiv

/-- Disjoint union equivalence `(UpperSet (Σ i, X i))ᵒᵈ ≃ₚ ∀ i, (UpperSet (X i))ᵒᵈ`. -/
def sigmaEquiv {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)] :
    (UpperSet (Σ i, X i))ᵒᵈ ≃ₚ (∀ i, (UpperSet (X i))ᵒᵈ) where
  toFun U i := OrderDual.toDual
    ⟨Sigma.mk i ⁻¹' ((OrderDual.ofDual U : UpperSet (Σ i, X i)) : Set (Σ i, X i)),
      fun _ _ hxy hx ↦
        (OrderDual.ofDual U : UpperSet (Σ i, X i)).upper (Sigma.mk_le_mk_iff.mpr hxy) hx⟩
  invFun g := OrderDual.toDual
    ⟨{p : Σ i, X i | p.2 ∈ (OrderDual.ofDual (g p.1) : UpperSet (X p.1))},
      fun ⟨i, x⟩ ⟨j, y⟩ hle hx ↦ by
        obtain ⟨h1, hxy⟩ := Sigma.le_def.mp hle
        cases h1
        exact (OrderDual.ofDual (g i) : UpperSet (X i)).upper hxy hx⟩
  left_inv U := by
    apply OrderDual.ofDual_inj.mp
    ext ⟨i, x⟩
    rfl
  right_inv g := by
    funext i
    apply OrderDual.ofDual_inj.mp
    ext x
    rfl
  map_rel_iff' {U V} := by
    refine ⟨fun h ⟨i, x⟩ hx ↦ h i hx, fun h i x hx ↦ h hx⟩
  map_compl' U := by
    funext i
    apply OrderDual.ofDual_inj.mp
    ext x
    dsimp only [Pi.compl_apply, OrderDual.ofDual_toDual]
    change (⟨i, x⟩ ∈ (OrderDual.ofDual Uᶜ : UpperSet (Σ j, X j))) ↔
      x ∈ (OrderDual.ofDual (OrderDual.toDual ⟨Sigma.mk i ⁻¹'
        ((OrderDual.ofDual U : UpperSet (Σ j, X j)) : Set (Σ j, X j)), fun _ _ hxy hx ↦
          (OrderDual.ofDual U : UpperSet (Σ j, X j)).upper
            (Sigma.mk_le_mk_iff.mpr hxy) hx⟩)ᶜ : UpperSet (X i))
    rw [mem_dual_compl_iff, mem_dual_compl_iff]
    refine ⟨fun h y hxy hyU ↦ h ⟨i, y⟩ (Sigma.mk_le_mk_iff.mpr hxy) hyU,
      fun h ⟨j, y⟩ hle hqU ↦ ?_⟩
    obtain ⟨h1, hxy⟩ := Sigma.le_def.mp hle
    cases h1
    exact h y hxy hqU

/-- Evaluation of `UpperSet.sigmaEquiv X U i`. -/
@[simp]
theorem sigmaEquiv_apply {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (U : (UpperSet (Σ i, X i))ᵒᵈ) (i : ι) :
    sigmaEquiv X U i = OrderDual.toDual
      ⟨Sigma.mk i ⁻¹' ((OrderDual.ofDual U : UpperSet (Σ i, X i)) : Set (Σ i, X i)),
        fun _ _ hxy hx ↦
          (OrderDual.ofDual U : UpperSet (Σ i, X i)).upper (Sigma.mk_le_mk_iff.mpr hxy) hx⟩ :=
  rfl

/-- Evaluation of `(UpperSet.sigmaEquiv X).symm g`. -/
@[simp]
theorem sigmaEquiv_symm_apply {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (g : ∀ i, (UpperSet (X i))ᵒᵈ) :
    (sigmaEquiv X).symm g = OrderDual.toDual
      ⟨{p : Σ i, X i | p.2 ∈ (OrderDual.ofDual (g p.1) : UpperSet (X p.1))},
        fun ⟨i, x⟩ ⟨j, y⟩ hle hx ↦ by
          obtain ⟨h1, hxy⟩ := Sigma.le_def.mp hle
          cases h1
          exact (OrderDual.ofDual (g i) : UpperSet (X i)).upper hxy hx⟩ :=
  rfl

end SigmaEquiv

end UpperSet

/-! ### $\mathrm{pp}$-Morphisms -/

namespace ComplPseudocomplementedLattice

/-- A $\mathrm{pp}$-morphism between preorders `X` and `Y` is an order-preserving map `f : X →o Y`
such that `f '' Order.maxAbove x = Order.maxAbove (f x)` for every `x : X`. -/
structure PPMorphism (X Y : Type*) [Preorder X] [Preorder Y] extends X →o Y where
  /-- Pointwise preservation of maximal majorants:
  `f '' Order.maxAbove x = Order.maxAbove (f x)`. -/
  protected map_maxAbove' : ∀ x : X, toFun '' Order.maxAbove x = Order.maxAbove (toFun x)

/-- Scoped notation `X →ₚₚ Y` for `PPMorphism X Y`. -/
scoped infixr:25 " →ₚₚ " => PPMorphism

open scoped _root_.ComplPseudocomplementedLattice

namespace PPMorphism

section Basic

variable {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]

instance instFunLike : FunLike (X →ₚₚ Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance instOrderHomClass : OrderHomClass (X →ₚₚ Y) X Y where
  map_rel f _ _ h := f.monotone' h

/-- Function extensionality for `PPMorphism`. -/
@[ext]
theorem ext {f g : X →ₚₚ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A `PPMorphism` commutes with `Order.maxAbove` pointwise. -/
@[simp, grind =]
theorem map_maxAbove (f : X →ₚₚ Y) (x : X) : f '' Order.maxAbove x = Order.maxAbove (f x) :=
  f.map_maxAbove' x

/-- Every `PPMorphism` preserves maximal elements. -/
theorem map_isMax (f : X →ₚₚ Y) {x : X} (hx : IsMax x) : IsMax (f x) := by
  have hmem : f x ∈ Order.maxAbove (f x) := by
    rw [← f.map_maxAbove x]
    exact ⟨x, Order.mem_maxAbove_self_iff.mpr hx, rfl⟩
  exact (Order.mem_maxAbove_iff.mp hmem).2

/-- Identity `PPMorphism` on `X`. -/
protected def id : X →ₚₚ X where
  toOrderHom := OrderHom.id
  map_maxAbove' x := Set.image_id (Order.maxAbove x)

instance : Inhabited (X →ₚₚ X) := ⟨PPMorphism.id⟩

/-- Application of `PPMorphism.id`. -/
@[simp, grind =]
theorem id_apply (x : X) : (PPMorphism.id : X →ₚₚ X) x = x :=
  rfl

/-- Composition `g.comp f` of `PPMorphism`s. -/
def comp (g : Y →ₚₚ Z) (f : X →ₚₚ Y) : X →ₚₚ Z where
  toOrderHom := g.toOrderHom.comp f.toOrderHom
  map_maxAbove' x := by
    change (g ∘ f) '' Order.maxAbove x = Order.maxAbove (g (f x))
    rw [Set.image_comp, f.map_maxAbove, g.map_maxAbove]

/-- Application of `PPMorphism.comp`. -/
@[simp, grind =]
theorem comp_apply (g : Y →ₚₚ Z) (f : X →ₚₚ Y) (x : X) : (g.comp f) x = g (f x) :=
  rfl

/-- Promote an order isomorphism `e : X ≃o Y` to a `PPMorphism`. -/
def ofOrderIso (e : X ≃o Y) : X →ₚₚ Y where
  toOrderHom := e.toOrderHom
  map_maxAbove' x := by
    ext y
    simp only [OrderHom.toFun_eq_coe, Set.mem_image, Order.mem_maxAbove_iff]
    refine ⟨?_, fun ⟨hxy, hyMax⟩ ↦ ⟨e.symm y, ⟨e.le_symm_apply.mpr hxy, fun z hz ↦ ?_⟩,
      e.apply_symm_apply y⟩⟩
    · rintro ⟨m, ⟨hxm, hmMax⟩, rfl⟩
      exact ⟨e.monotone hxm, fun z hz ↦ e.symm_apply_le.mp (hmMax (e.le_symm_apply.mpr hz))⟩
    · exact e.le_symm_apply.mpr (hyMax (e.symm_apply_le.mp hz))

/-- Application of `PPMorphism.ofOrderIso`. -/
@[simp, grind =]
theorem ofOrderIso_apply (e : X ≃o Y) (x : X) : ofOrderIso e x = e x :=
  rfl

end Basic

section DualHom

variable {X Y : Type*} [PartialOrder X] [Finite X] [PartialOrder Y] [Finite Y]

/-- Contravariant $p$-algebra homomorphism `PAlgHom (UpperSet Y)ᵒᵈ (UpperSet X)ᵒᵈ` induced by
preimage along a `PPMorphism` `f : X →ₚₚ Y` between finite partial orders. -/
def dualHom (f : X →ₚₚ Y) : PAlgHom (UpperSet Y)ᵒᵈ (UpperSet X)ᵒᵈ where
  toLatticeHom := (UpperSet.comapHom f.toOrderHom).toLatticeHom
  map_bot' := rfl
  map_compl' V := by
    apply OrderDual.ofDual_inj.mp
    ext x
    change x ∈ (OrderDual.ofDual (UpperSet.comapHom f.toOrderHom Vᶜ) : UpperSet X) ↔
      x ∈ (OrderDual.ofDual (UpperSet.comapHom f.toOrderHom V)ᶜ : UpperSet X)
    have hcoe : (f.toOrderHom : X → Y) = f := rfl
    rw [UpperSet.mem_comapHom_iff, UpperSet.mem_dual_compl_iff_disjoint_maxAbove,
      UpperSet.mem_dual_compl_iff_disjoint_maxAbove, hcoe, ← f.map_maxAbove x,
      Set.disjoint_image_left]
    rfl

/-- Evaluation of `PPMorphism.dualHom f V`. -/
@[simp, grind =]
theorem dualHom_apply (f : X →ₚₚ Y) (V : (UpperSet Y)ᵒᵈ) :
    dualHom f V = UpperSet.comapHom f.toOrderHom V :=
  rfl

/-- Surjectivity of `f : X →ₚₚ Y` implies injectivity of `PPMorphism.dualHom f`. -/
theorem dualHom_injective_of_surjective {f : X →ₚₚ Y} (hf : Function.Surjective f) :
    Function.Injective (dualHom f) := by
  intro V₁ V₂ hEq
  apply OrderDual.ofDual_inj.mp
  ext y
  obtain ⟨x, rfl⟩ := hf y
  have hx := congrArg
    (fun U : (UpperSet X)ᵒᵈ ↦ x ∈ (OrderDual.ofDual U : UpperSet X)) hEq
  rw [dualHom_apply, dualHom_apply, UpperSet.mem_comapHom_iff, UpperSet.mem_comapHom_iff] at hx
  exact eq_iff_iff.mp hx

/-- Converse: an order-preserving map `f : X →o Y` between finite partial orders whose preimage
commutes with pseudocomplementation on `(UpperSet _)ᵒᵈ` is a `PPMorphism`. -/
def ofDualHom (f : X →o Y)
    (hcompl : ∀ V : (UpperSet Y)ᵒᵈ, UpperSet.comapHom f Vᶜ = (UpperSet.comapHom f V)ᶜ) :
    X →ₚₚ Y where
  toOrderHom := f
  map_maxAbove' x := by
    have hmax : ∀ m : X, IsMax m → IsMax (f m) := by
      intro m hm
      by_contra hnot
      obtain ⟨n, hfm, hn⟩ := Order.exists_le_isMax (f m)
      have hne : f m ≠ n := fun h ↦ hnot (h ▸ hn)
      let V : (UpperSet Y)ᵒᵈ := OrderDual.toDual (UpperSet.Ici n)
      have hnotMem : m ∉ (OrderDual.ofDual (UpperSet.comapHom f Vᶜ) : UpperSet X) := by
        rw [UpperSet.mem_comapHom_iff, UpperSet.mem_dual_compl_iff]
        push Not
        exact ⟨n, hfm, le_rfl⟩
      have hmem : m ∈ (OrderDual.ofDual (UpperSet.comapHom f V)ᶜ : UpperSet X) := by
        rw [UpperSet.mem_dual_compl_iff]
        intro z hmz hz
        rw [UpperSet.mem_comapHom_iff, OrderDual.ofDual_toDual, UpperSet.mem_Ici_iff] at hz
        exact hne (hn.eq_of_ge (hz.trans (f.monotone (hm hmz))))
      exact hnotMem ((congrArg
        (fun U : (UpperSet X)ᵒᵈ ↦ m ∈ (OrderDual.ofDual U : UpperSet X))
        (hcompl V)).mpr hmem)
    ext n
    simp only [Set.mem_image, Order.mem_maxAbove_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, ⟨hxm, hm⟩, rfl⟩
      exact ⟨f.monotone hxm, hmax m hm⟩
    · rintro ⟨hfx, hn⟩
      let V : (UpperSet Y)ᵒᵈ := OrderDual.toDual (UpperSet.Ici n)
      have hxNot : x ∉ (OrderDual.ofDual (UpperSet.comapHom f V)ᶜ : UpperSet X) := by
        rw [← hcompl V, UpperSet.mem_comapHom_iff, UpperSet.mem_dual_compl_iff]
        push Not
        exact ⟨n, hfx, le_rfl⟩
      rw [UpperSet.mem_dual_compl_iff] at hxNot
      push Not at hxNot
      obtain ⟨z, hxz, hzV⟩ := hxNot
      rw [UpperSet.mem_comapHom_iff, OrderDual.ofDual_toDual, UpperSet.mem_Ici_iff] at hzV
      obtain ⟨m, hzm, hm⟩ := Order.exists_le_isMax z
      exact ⟨m, ⟨hxz.trans hzm, hm⟩, hn.eq_of_ge (hzV.trans (f.monotone hzm))⟩

/-- Application of `PPMorphism.ofDualHom`. -/
@[simp, grind =]
theorem ofDualHom_apply (f : X →o Y)
    (hcompl : ∀ V : (UpperSet Y)ᵒᵈ, UpperSet.comapHom f Vᶜ = (UpperSet.comapHom f V)ᶜ) (x : X) :
    ofDualHom f hcompl x = f x :=
  rfl

end DualHom

end PPMorphism

end ComplPseudocomplementedLattice
