module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import PaperLib.Combinatorics.Digraph.Quotient
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.Analysis.NormedSpace.BirkhoffClique
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Finset.Sort

/-!
# Orthogonality Digraphs, Twin Quotients, Chains, and Graphological Dimension

General digraph theory (`Digraph`) for twin quotients, left/right symmetric vertices,
ortho-chains, and graphological dimension `orthoDim`, applied to the spatial, projective, and
reduced Birkhoff--James orthogonality digraphs of a normed space (`NormedSpace`,
`LinearIsometryEquiv`).

## References

* Bojan Kuzma, Sushil Singla, *Non-linear classification of finite-dimensional simple
  C^*-algebras*, arXiv:2407.21582 (2024) (source licensed under CC BY 4.0).
-/

public section
open scoped LinearAlgebra.Projectivization

/-! ### 1. General Digraph Twin Quotient, Symmetry, Chains, and Graphological Dimension -/
namespace Digraph
section TwinQuotientExtensions
variable {V W : Type*}

/-- Out-neighborhood inclusion in `D.twinQuotient` coincides with that in `D`. -/
theorem outNeighborSet_twinQuotient_mk_subset_iff (D : Digraph V) (u v : V) :
    D.twinQuotient.outNeighborSet ⟦u⟧ ⊆ D.twinQuotient.outNeighborSet ⟦v⟧ ↔
      D.outNeighborSet u ⊆ D.outNeighborSet v :=
  ⟨fun h _ hw ↦ twinQuotient_adj_mk.mp (h (twinQuotient_adj_mk.mpr hw)), fun h q hq ↦
    Quotient.inductionOn q (fun _ hw ↦ twinQuotient_adj_mk.mpr (h (twinQuotient_adj_mk.mp hw)))
      hq⟩

theorem outNeighborSet_twinQuotient_mk_eq_iff (D : Digraph V) (u v : V) :
    D.twinQuotient.outNeighborSet ⟦u⟧ = D.twinQuotient.outNeighborSet ⟦v⟧ ↔
      D.outNeighborSet u = D.outNeighborSet v := by
  simp only [Set.Subset.antisymm_iff, outNeighborSet_twinQuotient_mk_subset_iff]

theorem outNeighborSet_twinQuotient_mk_ssubset_iff (D : Digraph V) (u v : V) :
    D.twinQuotient.outNeighborSet ⟦u⟧ ⊂ D.twinQuotient.outNeighborSet ⟦v⟧ ↔
      D.outNeighborSet u ⊂ D.outNeighborSet v := by
  simp only [Set.ssubset_iff_subset_ne, ne_eq, outNeighborSet_twinQuotient_mk_subset_iff,
    outNeighborSet_twinQuotient_mk_eq_iff]

theorem twinQuotient_adj_self_mk_iff (D : Digraph V) (x : V) :
    D.twinQuotient.Adj ⟦x⟧ ⟦x⟧ ↔ D.Adj x x := twinQuotient_adj_mk

/-- Transport a digraph isomorphism `φ : D₁.Iso D₂` to their twin quotients. -/
def Iso.twinQuotient {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    D₁.twinQuotient.Iso D₂.twinQuotient where
  toEquiv := Quotient.congr φ.toEquiv fun a b ↦ (φ.sameNeighbor_iff a b).symm
  map_rel_iff' := by
    intro a b; refine Quotient.inductionOn₂ a b fun u v ↦ ?_
    change D₂.twinQuotient.Adj ⟦φ u⟧ ⟦φ v⟧ ↔ D₁.twinQuotient.Adj ⟦u⟧ ⟦v⟧
    simp only [twinQuotient_adj_mk, φ.map_rel_iff]

lemma Iso.twinQuotient_def {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    φ.twinQuotient.toEquiv =
      Quotient.congr φ.toEquiv fun a b ↦ (φ.sameNeighbor_iff a b).symm := by rfl

@[simp, grind =] theorem Iso.twinQuotient_apply_mk {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) (v : V) : φ.twinQuotient ⟦v⟧ = ⟦φ v⟧ := by rfl

@[simp, grind =] theorem Iso.twinQuotient_symm_apply_mk {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) (w : W) : φ.twinQuotient.symm ⟦w⟧ = ⟦φ.symm w⟧ := by rfl
end TwinQuotientExtensions

section SymmetryAndChains
variable {V W : Type*}

/-- A vertex `x` is left-symmetric if every outgoing arc `D.Adj x y` has reverse `D.Adj y x`. -/
def IsLeftSymmetricVertex (D : Digraph V) (x : V) : Prop := ∀ y : V, D.Adj x y → D.Adj y x

lemma isLeftSymmetricVertex_def (D : Digraph V) (x : V) :
    D.IsLeftSymmetricVertex x = ∀ y : V, D.Adj x y → D.Adj y x := by rfl

@[grind =] theorem isLeftSymmetricVertex_iff {D : Digraph V} {x : V} :
    D.IsLeftSymmetricVertex x ↔ ∀ y : V, D.Adj x y → D.Adj y x := .rfl

theorem Iso.isLeftSymmetricVertex_iff {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) (x : V) :
    D₂.IsLeftSymmetricVertex (φ x) ↔ D₁.IsLeftSymmetricVertex x := by
  simp [Digraph.isLeftSymmetricVertex_iff, φ.surjective.forall, φ.map_rel_iff]

/-- A vertex `x` is right-symmetric if every incoming arc `D.Adj y x` has reverse `D.Adj x y`. -/
def IsRightSymmetricVertex (D : Digraph V) (x : V) : Prop := ∀ y : V, D.Adj y x → D.Adj x y

lemma isRightSymmetricVertex_def (D : Digraph V) (x : V) :
    D.IsRightSymmetricVertex x = ∀ y : V, D.Adj y x → D.Adj x y := by rfl

@[grind =] theorem isRightSymmetricVertex_iff {D : Digraph V} {x : V} :
    D.IsRightSymmetricVertex x ↔ ∀ y : V, D.Adj y x → D.Adj x y := .rfl

theorem Iso.isRightSymmetricVertex_iff {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂)
    (x : V) : D₂.IsRightSymmetricVertex (φ x) ↔ D₁.IsRightSymmetricVertex x := by
  simp [Digraph.isRightSymmetricVertex_iff, φ.surjective.forall, φ.map_rel_iff]

/-- An ortho-chain is a set of loopless vertices with strictly comparable out-neighborhoods. -/
def IsOrthoChain (D : Digraph V) (C : Set V) : Prop := (∀ x ∈ C, ¬ D.Adj x x) ∧ ∀ x ∈ C,
  ∀ y ∈ C, x ≠ y → D.outNeighborSet x ⊂ D.outNeighborSet y ∨ D.outNeighborSet y ⊂ D.outNeighborSet x

lemma isOrthoChain_def (D : Digraph V) (C : Set V) : D.IsOrthoChain C = ((∀ x ∈ C, ¬ D.Adj x x) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D.outNeighborSet x ⊂ D.outNeighborSet y ∨
      D.outNeighborSet y ⊂ D.outNeighborSet x) := by rfl

@[grind =] theorem isOrthoChain_iff {D : Digraph V} {C : Set V} : D.IsOrthoChain C ↔
    (∀ x ∈ C, ¬ D.Adj x x) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      D.outNeighborSet x ⊂ D.outNeighborSet y ∨ D.outNeighborSet y ⊂ D.outNeighborSet x := .rfl

theorem IsOrthoChain.not_adj_self {D : Digraph V} {C : Set V} (hC : D.IsOrthoChain C) {x : V}
    (hx : x ∈ C) : ¬ D.Adj x x := hC.1 x hx

theorem IsOrthoChain.ssubset_or_ssubset {D : Digraph V} {C : Set V} (hC : D.IsOrthoChain C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    D.outNeighborSet x ⊂ D.outNeighborSet y ∨ D.outNeighborSet y ⊂ D.outNeighborSet x :=
  hC.2 x hx y hy hxy

@[simp] theorem isOrthoChain_empty (D : Digraph V) : D.IsOrthoChain ∅ := by simp [isOrthoChain_iff]

@[simp] theorem isOrthoChain_singleton (D : Digraph V) (x : V) :
    D.IsOrthoChain {x} ↔ ¬ D.Adj x x := by simp [isOrthoChain_iff]

theorem IsOrthoChain.mono {D : Digraph V} {C₁ C₂ : Set V} (hsub : C₁ ⊆ C₂)
    (hC₂ : D.IsOrthoChain C₂) : D.IsOrthoChain C₁ :=
  ⟨fun x hx ↦ hC₂.1 x (hsub hx), fun x hx y hy hxy ↦ hC₂.2 x (hsub hx) y (hsub hy) hxy⟩

private lemma image_ssubset_image_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {s t : Set α} : f '' s ⊂ f '' t ↔ s ⊂ t := by
  simp only [Set.ssubset_iff_subset_ne, ne_eq, Set.image_subset_image_iff hf, Set.image_eq_image hf]

theorem Iso.isOrthoChain_image {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) {C : Set V} :
    D₂.IsOrthoChain (φ '' C) ↔ D₁.IsOrthoChain C := by
  simp only [isOrthoChain_iff, Set.forall_mem_image, φ.map_rel_iff, ← φ.image_outNeighborSet,
    image_ssubset_image_iff φ.injective, ne_eq, φ.injective.eq_iff]

theorem isOrthoChain_range_iff {D : Digraph V} {ι : Type*} {f : ι → V}
    (hf : Function.Injective f) : D.IsOrthoChain (Set.range f) ↔
      (∀ i : ι, ¬ D.Adj (f i) (f i)) ∧ ∀ i j : ι, i ≠ j → D.outNeighborSet (f i) ⊂
        D.outNeighborSet (f j) ∨ D.outNeighborSet (f j) ⊂ D.outNeighborSet (f i) := by
  simp only [isOrthoChain_iff, Set.forall_mem_range, ne_eq, hf.eq_iff]

/-- Every finite ortho-chain `C` admits a strictly increasing enumeration `Fin C.ncard → V`. -/
theorem IsOrthoChain.strictMono_fin {D : Digraph V} {C : Set V} (hC : D.IsOrthoChain C)
    (hfin : C.Finite) : ∃ f : Fin C.ncard → V, Function.Injective f ∧ Set.range f = C ∧
      ∀ i j : Fin C.ncard, i < j → D.outNeighborSet (f i) ⊂ D.outNeighborSet (f j) := by
  classical
  have : Fintype C := hfin.fintype
  let r : C → C → Prop := fun x y ↦ D.outNeighborSet x.val ⊂ D.outNeighborSet y.val
  have : IsStrictTotalOrder C r :=
    { irrefl := fun _ hx ↦ ssubset_irrefl _ hx
      trans := fun _ _ _ ↦ ssubset_trans
      trichotomous := fun x y hxy hyx ↦ by
        by_contra hne
        rcases hC.2 x.val x.property y.val y.property (Subtype.coe_injective.ne hne) with h1 | h2
        exacts [hxy h1, hyx h2] }
  have hdec : DecidableRel r := Classical.decRel r
  let instLO : LinearOrder C := linearOrderOfSTO r
  let e := Fintype.orderIsoFinOfCardEq C ((Set.ncard_def C).trans Nat.card_eq_fintype_card).symm
  refine ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective, ?_, fun _ _ hij ↦
    e.strictMono hij⟩
  ext v; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩

/-- Every finite nonempty ortho-chain `C` has a member with strictly largest out-neighborhood. -/
theorem IsOrthoChain.exists_mem_maximal_outNeighborSet {D : Digraph V} {C : Set V}
    (hC : D.IsOrthoChain C) (hfin : C.Finite) (hne : C.Nonempty) :
    ∃ m ∈ C, ∀ x ∈ C, x ≠ m → D.outNeighborSet x ⊂ D.outNeighborSet m := by
  obtain ⟨f, _, hf_range, hf_mono⟩ := hC.strictMono_fin hfin
  let last : Fin C.ncard := ⟨C.ncard - 1, Nat.sub_lt (hne.ncard_pos hfin) Nat.one_pos⟩
  refine ⟨f last, hf_range ▸ ⟨last, rfl⟩, fun x hx hxm ↦ ?_⟩; obtain ⟨i, rfl⟩ := hf_range ▸ hx
  exact hf_mono i last (lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt) fun h ↦ hxm (congrArg f h))

/-- A maximal ortho-chain in `D` is an ortho-chain contained in no strictly larger one. -/
def IsMaximalOrthoChain (D : Digraph V) (C : Set V) : Prop :=
  D.IsOrthoChain C ∧ ∀ C', D.IsOrthoChain C' → C ⊆ C' → C' = C

lemma isMaximalOrthoChain_def (D : Digraph V) (C : Set V) : D.IsMaximalOrthoChain C =
    (D.IsOrthoChain C ∧ ∀ C', D.IsOrthoChain C' → C ⊆ C' → C' = C) := by rfl

@[grind =] theorem isMaximalOrthoChain_iff {D : Digraph V} {C : Set V} :
    D.IsMaximalOrthoChain C ↔ D.IsOrthoChain C ∧ ∀ C', D.IsOrthoChain C' → C ⊆ C' → C' = C := .rfl

theorem IsMaximalOrthoChain.isOrthoChain {D : Digraph V} {C : Set V}
    (hC : D.IsMaximalOrthoChain C) : D.IsOrthoChain C := hC.1

theorem IsMaximalOrthoChain.eq_of_subset {D : Digraph V} {C C' : Set V}
    (hC : D.IsMaximalOrthoChain C) (hC' : D.IsOrthoChain C') (hsub : C ⊆ C') : C' = C :=
  hC.2 C' hC' hsub

/-- Single-element insertion characterization of maximal ortho-chains. -/
theorem isMaximalOrthoChain_iff_forall_not_mem {D : Digraph V} {C : Set V}
    (hC : D.IsOrthoChain C) : D.IsMaximalOrthoChain C ↔ ∀ z : V, z ∉ C → ¬ D.Adj z z →
      ∃ x ∈ C, ¬ (D.outNeighborSet x ⊂ D.outNeighborSet z ∨
        D.outNeighborSet z ⊂ D.outNeighborSet x) := by
  refine ⟨fun hmax z hzC hzloop ↦ ?_, fun hno ↦ ⟨hC, fun C' hC' hsub ↦ Set.Subset.antisymm
      (fun z hzC' ↦ ?_) hsub⟩⟩
  · by_contra hcmp; push Not at hcmp
    have hins : D.IsOrthoChain (insert z C) :=
      ⟨fun x hx ↦ hx.elim (fun h ↦ h ▸ hzloop) (hC.1 x), fun x hx y hy hxy ↦ by
        rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
        exacts [(hxy rfl).elim, (hcmp y hyC).symm, hcmp x hxC, hC.2 x hxC y hyC hxy]⟩
    exact hzC ((hmax.2 (insert z C) hins (Set.subset_insert z C)) ▸ Set.mem_insert z C)
  · by_contra hzC; obtain ⟨x, hxC, hxnot⟩ := hno z hzC (hC'.1 z hzC')
    exact hxnot (hC'.2 x (hsub hxC) z hzC' fun h ↦ hzC (h ▸ hxC))

theorem Iso.isMaximalOrthoChain_image {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂)
    {C : Set V} : D₂.IsMaximalOrthoChain (φ '' C) ↔ D₁.IsMaximalOrthoChain C := by
  refine ⟨fun h ↦ ⟨φ.isOrthoChain_image.mp h.1, fun C' hC' hsub ↦ (Set.image_eq_image
      φ.injective).mp (h.2 (φ '' C') (φ.isOrthoChain_image.mpr hC') (Set.image_mono hsub))⟩,
    fun h ↦ ⟨φ.isOrthoChain_image.mpr h.1, fun C' hC' hsub ↦ ?_⟩⟩
  have himg : φ '' (φ.symm '' C') = C' := by ext w; simp
  exact himg ▸ congrArg (φ '' ·) (h.2 (φ.symm '' C') (φ.isOrthoChain_image.mp (himg.symm ▸ hC'))
    fun x hx ↦ ⟨φ x, hsub ⟨x, hx, rfl⟩, by simp⟩)

theorem IsMaximalOrthoChain.not_outNeighborSet_ssubset_of_not_adj_self {D : Digraph V}
    {C : Set V} (hC : D.IsMaximalOrthoChain C) {m : V}
    (hmax : ∀ x ∈ C, D.outNeighborSet x ⊆ D.outNeighborSet m) {z : V} (hz : ¬ D.Adj z z) :
    ¬ D.outNeighborSet m ⊂ D.outNeighborSet z := by
  intro hlt; have hzC : z ∉ C := fun hmem ↦ (hmax z hmem).not_ssubset hlt
  obtain ⟨x, hxC, hxnot⟩ := (isMaximalOrthoChain_iff_forall_not_mem hC.1).mp hC z hzC hz
  exact hxnot (Or.inl (ssubset_of_subset_of_ssubset (hmax x hxC) hlt))

/-- Every finite nonempty maximal ortho-chain has a globally maximal out-neighborhood member. -/
theorem IsMaximalOrthoChain.exists_mem_maximal_outNeighborSet {D : Digraph V} {C : Set V}
    (hC : D.IsMaximalOrthoChain C) (hfin : C.Finite) (hne : C.Nonempty) :
    ∃ m ∈ C, (∀ x ∈ C, x ≠ m → D.outNeighborSet x ⊂ D.outNeighborSet m) ∧
      ∀ z : V, ¬ D.Adj z z → ¬ D.outNeighborSet m ⊂ D.outNeighborSet z := by
  obtain ⟨m, hmC, hmlast⟩ := hC.1.exists_mem_maximal_outNeighborSet hfin hne
  refine ⟨m, hmC, hmlast, fun z hz ↦ hC.not_outNeighborSet_ssubset_of_not_adj_self (fun x hx ↦
    (eq_or_ne x m).elim (fun h ↦ h ▸ Set.Subset.rfl) fun h ↦ (hmlast x hx h).subset) hz⟩
end SymmetryAndChains

section GraphologicalDimension
variable {V W : Type*}

/-- A digraph has an infinite loopless clique if some infinite loopless set is pairwise
adjacent. -/
def HasInfiniteLooplessClique (D : Digraph V) : Prop :=
  ∃ S : Set V, S.Infinite ∧ (∀ x ∈ S, ¬ D.Adj x x) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.Adj x y

lemma hasInfiniteLooplessClique_def (D : Digraph V) : D.HasInfiniteLooplessClique = (∃ S : Set V,
    S.Infinite ∧ (∀ x ∈ S, ¬ D.Adj x x) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.Adj x y) := by rfl

theorem hasInfiniteLooplessClique_iff {D : Digraph V} : D.HasInfiniteLooplessClique ↔
    ∃ S : Set V, S.Infinite ∧ (∀ x ∈ S, ¬ D.Adj x x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.Adj x y := .rfl

private lemma hasInfiniteLooplessClique_map {A B : Type*} {G₁ : Digraph A} {G₂ : Digraph B}
    (ψ : G₁.Iso G₂) (h : G₁.HasInfiniteLooplessClique) : G₂.HasInfiniteLooplessClique := by
  rcases h with ⟨S, hSinf, hSloop, hSadj⟩
  refine ⟨ψ '' S, hSinf.image ψ.injective.injOn, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ψ.map_rel_iff.not.mpr (hSloop x hx)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact ψ.map_rel_iff.mpr (hSadj x hx y hy fun h ↦ hxy (congrArg ψ h))

theorem Iso.hasInfiniteLooplessClique_iff {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    D₁.HasInfiniteLooplessClique ↔ D₂.HasInfiniteLooplessClique :=
  ⟨hasInfiniteLooplessClique_map φ, hasInfiniteLooplessClique_map φ.symm⟩

/-- The twin quotient `D.twinQuotient` has an infinite loopless clique iff `D` does. -/
theorem hasInfiniteLooplessClique_twinQuotient_iff (D : Digraph V) :
    D.twinQuotient.HasInfiniteLooplessClique ↔ D.HasInfiniteLooplessClique := by
  constructor
  · rintro ⟨Sbar, hSinf, hSloop, hSadj⟩
    refine ⟨Quotient.out '' Sbar, hSinf.image fun _ _ _ _ h ↦ Quotient.out_inj.mp h, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      have h := hSloop q hq; rwa [← Quotient.out_eq q, twinQuotient_adj_self_mk_iff] at h
    · rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
      have h := hSadj q₁ hq₁ q₂ hq₂ fun h ↦ hne (congrArg Quotient.out h)
      rwa [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, twinQuotient_adj_mk] at h
  · rintro ⟨S, hSinf, hSloop, hSadj⟩
    have hinj : Set.InjOn (Quotient.mk D.sameNeighborSetoid) S := fun x hx y hy hxy ↦ by
      by_contra hne; have hs : D.SameNeighbor x y := Quotient.eq.mp hxy
      exact hSloop y hy ((sameOutNeighbor_iff.mp hs.sameOutNeighbor y).mp (hSadj x hx y hy hne))
    refine ⟨Quotient.mk D.sameNeighborSetoid '' S, hSinf.image hinj, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [twinQuotient_adj_self_mk_iff]; exact hSloop x hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      rw [twinQuotient_adj_mk]; exact hSadj x hx y hy fun h ↦ hne (congrArg _ h)

/-- Graphological dimension of `D`: `⊤` if `D` has an infinite loopless clique, else the infimum
cardinality of finite `Ω` with common out-neighborhood equal to `{y | D.Adj y y}`. -/
noncomputable def orthoDim (D : Digraph V) : ℕ∞ := by
  classical
  exact if D.HasInfiniteLooplessClique then ⊤ else sInf {n : ℕ∞ | ∃ Ω : Set V, Ω.Finite ∧
    (⋂ x ∈ Ω, D.outNeighborSet x) = {y | D.Adj y y} ∧ (Ω.ncard : ℕ∞) = n}

theorem orthoDim_eq_top_of_hasInfiniteLooplessClique {D : Digraph V}
    (h : D.HasInfiniteLooplessClique) : D.orthoDim = ⊤ := by
  classical
  dsimp only [orthoDim]; exact ite_eq_left_iff.mpr (absurd h)

theorem orthoDim_eq_sInf_of_not_hasInfiniteLooplessClique {D : Digraph V}
    (h : ¬ D.HasInfiniteLooplessClique) : D.orthoDim = sInf {n : ℕ∞ | ∃ Ω : Set V, Ω.Finite ∧
      (⋂ x ∈ Ω, D.outNeighborSet x) = {y | D.Adj y y} ∧ (Ω.ncard : ℕ∞) = n} := by
  classical
  dsimp only [orthoDim]; exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

theorem orthoDim_def (D : Digraph V) [Decidable D.HasInfiniteLooplessClique] :
    D.orthoDim = if D.HasInfiniteLooplessClique then ⊤ else sInf {n : ℕ∞ | ∃ Ω : Set V,
      Ω.Finite ∧ (⋂ x ∈ Ω, D.outNeighborSet x) = {y | D.Adj y y} ∧ (Ω.ncard : ℕ∞) = n} := by
  by_cases h : D.HasInfiniteLooplessClique
  · rw [orthoDim_eq_top_of_hasInfiniteLooplessClique h, ite_eq_left_iff.mpr (absurd h)]
  · rw [orthoDim_eq_sInf_of_not_hasInfiniteLooplessClique h,
      ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

theorem orthoDim_le_ncard {D : Digraph V} (h : ¬ D.HasInfiniteLooplessClique) {Ω : Set V}
    (hfin : Ω.Finite) (hinter : (⋂ x ∈ Ω, D.outNeighborSet x) = {y | D.Adj y y}) :
    D.orthoDim ≤ Ω.ncard := by
  rw [orthoDim_eq_sInf_of_not_hasInfiniteLooplessClique h]; exact sInf_le ⟨Ω, hfin, hinter, rfl⟩

theorem le_orthoDim_of_forall {D : Digraph V} (h : ¬ D.HasInfiniteLooplessClique) {k : ℕ∞}
    (hk : ∀ Ω : Set V, Ω.Finite → (⋂ x ∈ Ω, D.outNeighborSet x) = {y | D.Adj y y} → k ≤ Ω.ncard) :
    k ≤ D.orthoDim := by
  rw [orthoDim_eq_sInf_of_not_hasInfiniteLooplessClique h]
  exact le_sInf fun _ ⟨Ω, hfin, hinter, heq⟩ ↦ heq ▸ hk Ω hfin hinter

private lemma biInter_outNeighborSet_image_eq {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂)
    {Ω : Set V} (h : (⋂ x ∈ Ω, D₁.outNeighborSet x) = {y | D₁.Adj y y}) :
    (⋂ w ∈ φ '' Ω, D₂.outNeighborSet w) = {z | D₂.Adj z z} := by
  ext z; obtain ⟨v, rfl⟩ := φ.surjective z
  have hv : v ∈ ⋂ x ∈ Ω, D₁.outNeighborSet x ↔ v ∈ {y | D₁.Adj y y} := by rw [h]
  simpa only [Set.mem_iInter, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_outNeighborSet_iff, φ.map_rel_iff, Set.mem_ofPred_eq] using hv

/-- Graphological dimension is invariant under digraph isomorphism. -/
theorem Iso.orthoDim_eq {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    D₁.orthoDim = D₂.orthoDim := by
  by_cases h1 : D₁.HasInfiniteLooplessClique
  · rw [orthoDim_eq_top_of_hasInfiniteLooplessClique h1,
      orthoDim_eq_top_of_hasInfiniteLooplessClique (φ.hasInfiniteLooplessClique_iff.mp h1)]
  · have h2 : ¬ D₂.HasInfiniteLooplessClique := fun hc ↦ h1 (φ.hasInfiniteLooplessClique_iff.mpr hc)
    refine le_antisymm (le_orthoDim_of_forall h2 fun Ω hfin hinter ↦ ?_)
      (le_orthoDim_of_forall h1 fun Ω hfin hinter ↦ ?_)
    · have hle := orthoDim_le_ncard h1 (hfin.image φ.symm)
        (biInter_outNeighborSet_image_eq φ.symm hinter)
      rwa [Set.ncard_image_of_injective Ω φ.symm.injective] at hle
    · have hle := orthoDim_le_ncard h2 (hfin.image φ) (biInter_outNeighborSet_image_eq φ hinter)
      rwa [Set.ncard_image_of_injective Ω φ.injective] at hle

/-- The twin quotient `D.twinQuotient` has the same graphological dimension as `D`. -/
theorem orthoDim_twinQuotient (D : Digraph V) : D.twinQuotient.orthoDim = D.orthoDim := by
  by_cases h : D.HasInfiniteLooplessClique
  · rw [orthoDim_eq_top_of_hasInfiniteLooplessClique h, orthoDim_eq_top_of_hasInfiniteLooplessClique
      ((hasInfiniteLooplessClique_twinQuotient_iff D).mpr h)]
  · have hq : ¬ D.twinQuotient.HasInfiniteLooplessClique :=
      fun hc ↦ h ((hasInfiniteLooplessClique_twinQuotient_iff D).mp hc)
    refine le_antisymm (le_orthoDim_of_forall h fun Ω hfin hinter ↦ ?_)
      (le_orthoDim_of_forall hq fun Ωbar hfin hinter ↦ ?_)
    · have hinter' : (⋂ q ∈ Quotient.mk D.sameNeighborSetoid '' Ω,
          D.twinQuotient.outNeighborSet q) = {r | D.twinQuotient.Adj r r} := by
        ext r; refine Quotient.inductionOn r fun y ↦ ?_
        have hy : y ∈ ⋂ x ∈ Ω, D.outNeighborSet x ↔ y ∈ {z | D.Adj z z} := by rw [hinter]
        simpa only [Set.mem_iInter, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, mem_outNeighborSet_iff, twinQuotient_adj_mk,
          Set.mem_ofPred_eq] using hy
      exact (orthoDim_le_ncard hq (hfin.image _) hinter').trans
        (Nat.cast_le.mpr (Set.ncard_image_le hfin))
    · have hout : Function.Injective (Quotient.out : D.TwinClass → V) :=
        fun _ _ h ↦ Quotient.out_inj.mp h
      have hinter' : (⋂ x ∈ Quotient.out '' Ωbar, D.outNeighborSet x) = {y | D.Adj y y} := by
        ext y
        have hy : (⟦y⟧ : D.TwinClass) ∈ ⋂ q ∈ Ωbar, D.twinQuotient.outNeighborSet q ↔
            (⟦y⟧ : D.TwinClass) ∈ {r | D.twinQuotient.Adj r r} := by rw [hinter]
        have hadj (q : D.TwinClass) : D.twinQuotient.Adj q ⟦y⟧ ↔ D.Adj q.out y := by
          (conv_lhs => rw [← Quotient.out_eq q]); exact twinQuotient_adj_mk
        simp only [Set.mem_iInter, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, mem_outNeighborSet_iff, Set.mem_ofPred_eq] at hy ⊢
        rw [twinQuotient_adj_self_mk_iff] at hy; simpa only [hadj] using hy
      have hle := orthoDim_le_ncard h (hfin.image Quotient.out) hinter'
      rwa [Set.ncard_image_of_injective Ωbar hout] at hle
end GraphologicalDimension
end Digraph

/-! ### 2. Birkhoff--James Ortho-Digraphs on Normed Spaces -/
namespace NormedSpace
section SemiDefinitions
/-- The spatial Birkhoff--James orthogonality digraph on `E`. -/
def spatialOrthoDigraph (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] :
    Digraph E where Adj := IsBirkhoffOrthogonal 𝕜

lemma spatialOrthoDigraph_def (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] :
    spatialOrthoDigraph 𝕜 E = ⟨IsBirkhoffOrthogonal 𝕜⟩ := by rfl

/-- The reduced ortho-digraph on the twin quotient of `spatialOrthoDigraph 𝕜 E`. -/
def reducedOrthoDigraph (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] :
    Digraph (spatialOrthoDigraph 𝕜 E).TwinClass := (spatialOrthoDigraph 𝕜 E).twinQuotient

lemma reducedOrthoDigraph_def (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] :
    reducedOrthoDigraph 𝕜 E = (spatialOrthoDigraph 𝕜 E).twinQuotient := by rfl
section
variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
@[simp, grind =] theorem spatialOrthoDigraph_adj (x y : E) :
    (spatialOrthoDigraph 𝕜 E).Adj x y ↔ IsBirkhoffOrthogonal 𝕜 x y := .rfl

theorem spatialOrthoDigraph_adj_zero_left (y : E) : (spatialOrthoDigraph 𝕜 E).Adj 0 y :=
  isBirkhoffOrthogonal_zero_left y

theorem spatialOrthoDigraph_adj_zero_right (x : E) : (spatialOrthoDigraph 𝕜 E).Adj x 0 :=
  isBirkhoffOrthogonal_zero_right x

@[simp] theorem reducedOrthoDigraph_adj_mk (x y : E) :
    (reducedOrthoDigraph 𝕜 E).Adj ⟦x⟧ ⟦y⟧ ↔ IsBirkhoffOrthogonal 𝕜 x y := by
  rw [reducedOrthoDigraph_def, Digraph.twinQuotient_adj_mk, spatialOrthoDigraph_adj]
end
@[simp] theorem spatialOrthoDigraph_outNeighborSet_zero (𝕜 E : Type*) [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] :
    (spatialOrthoDigraph 𝕜 E).outNeighborSet 0 = Set.univ := by ext y; simp

theorem reducedOrthoDigraph_isTwinFree (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] : (reducedOrthoDigraph 𝕜 E).IsTwinFree :=
  (spatialOrthoDigraph 𝕜 E).isTwinFree_twinQuotient
end SemiDefinitions

section NormedLoopDefs
section
variable {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
theorem spatialOrthoDigraph_adj_self_iff (x : E) :
    (spatialOrthoDigraph 𝕜 E).Adj x x ↔ x = 0 := isBirkhoffOrthogonal_self_iff_eq_zero

theorem reducedOrthoDigraph_adj_self_mk_iff (x : E) :
    (reducedOrthoDigraph 𝕜 E).Adj ⟦x⟧ ⟦x⟧ ↔ x = 0 := by
  rw [reducedOrthoDigraph_adj_mk, isBirkhoffOrthogonal_self_iff_eq_zero]

@[simp] theorem reducedOrthoDigraph_mk_eq_zero_iff (x : E) :
    (⟦x⟧ : (spatialOrthoDigraph 𝕜 E).TwinClass) = ⟦0⟧ ↔ x = 0 := by
  refine ⟨fun h ↦ (reducedOrthoDigraph_adj_self_mk_iff (𝕜 := 𝕜) x).mp ?_, fun h ↦ by subst h; rfl⟩
  rw [h]; exact (reducedOrthoDigraph_adj_self_mk_iff (𝕜 := 𝕜) 0).mpr rfl
end
variable (𝕜 E : Type*) [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
theorem spatialOrthoDigraph_loopSet :
    {y : E | (spatialOrthoDigraph 𝕜 E).Adj y y} = {0} := by ext y; simp

@[simp] theorem reducedOrthoDigraph_loopSet :
    {q : (spatialOrthoDigraph 𝕜 E).TwinClass | (reducedOrthoDigraph 𝕜 E).Adj q q} = {⟦0⟧} := by
  ext q; refine Quotient.inductionOn q fun x ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, reducedOrthoDigraph_adj_self_mk_iff]
  exact (reducedOrthoDigraph_mk_eq_zero_iff (𝕜 := 𝕜) x).symm
end NormedLoopDefs

section ProjectiveDefs
/-- The projective Birkhoff--James orthogonality digraph on `ℙ 𝕜 E`. -/
noncomputable def projectiveOrthoDigraph (𝕜 E : Type*) [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] : Digraph (ℙ 𝕜 E) where
  Adj p q := IsBirkhoffOrthogonal 𝕜 p.rep q.rep

lemma projectiveOrthoDigraph_def (𝕜 E : Type*) [DivisionRing 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] :
    projectiveOrthoDigraph 𝕜 E = ⟨fun p q ↦ IsBirkhoffOrthogonal 𝕜 p.rep q.rep⟩ := by rfl

theorem projectiveOrthoDigraph_adj_iff {𝕜 E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (p q : ℙ 𝕜 E) :
    (projectiveOrthoDigraph 𝕜 E).Adj p q ↔ IsBirkhoffOrthogonal 𝕜 p.rep q.rep := .rfl

@[simp, grind =] theorem projectiveOrthoDigraph_adj_mk {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) : (projectiveOrthoDigraph 𝕜 E).Adj (Projectivization.mk 𝕜 x hx)
      (Projectivization.mk 𝕜 y hy) ↔ IsBirkhoffOrthogonal 𝕜 x y := by
  rw [projectiveOrthoDigraph_adj_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 y hy
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, isBirkhoffOrthogonal_smul_left_iff a.ne_zero,
    isBirkhoffOrthogonal_smul_right_iff b.ne_zero]

theorem projectiveOrthoDigraph_isLoopless (𝕜 E : Type*) [DivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] : (projectiveOrthoDigraph 𝕜 E).IsLoopless :=
  fun p hp ↦ p.rep_ne_zero (isBirkhoffOrthogonal_self_iff_eq_zero.mp hp)

@[simp] theorem projectiveOrthoDigraph_adj_self {𝕜 E : Type*} [DivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] (p : ℙ 𝕜 E) :
    ¬ (projectiveOrthoDigraph 𝕜 E).Adj p p := projectiveOrthoDigraph_isLoopless 𝕜 E p

theorem projectiveOrthoDigraph_loopSet (𝕜 E : Type*) [DivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] :
    {q : ℙ 𝕜 E | (projectiveOrthoDigraph 𝕜 E).Adj q q} = ∅ := by ext q; simp
end ProjectiveDefs

section OutNeighborAndLoops
private lemma eq_singleton_iff_encard_eq_one_of_mem {α : Type*} {S : Set α} {a : α} (ha : a ∈ S) :
    S = {a} ↔ S.encard = 1 := by
  rw [Set.encard_eq_one]; refine ⟨fun h ↦ ⟨a, h⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  have hab : a = b := Set.mem_singleton_iff.mp (hb ▸ ha); rwa [← hab] at hb

private lemma eq_singleton_iff_ncard_eq_one_of_mem {α : Type*} {S : Set α} {a : α} (ha : a ∈ S) :
    S = {a} ↔ S.ncard = 1 := by
  rw [Set.ncard_eq_one]; refine ⟨fun h ↦ ⟨a, h⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  have hab : a = b := Set.mem_singleton_iff.mp (hb ▸ ha); rwa [← hab] at hb

section ProjectiveOutNeighbor
variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E]
/-- Out-neighborhood inclusion in `projectiveOrthoDigraph` agrees with `spatialOrthoDigraph`. -/
theorem projectiveOrthoDigraph_outNeighborSet_mk_subset_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (projectiveOrthoDigraph 𝕜 E).outNeighborSet (Projectivization.mk 𝕜 x hx) ⊆
      (projectiveOrthoDigraph 𝕜 E).outNeighborSet (Projectivization.mk 𝕜 y hy) ↔
      (spatialOrthoDigraph 𝕜 E).outNeighborSet x ⊆ (spatialOrthoDigraph 𝕜 E).outNeighborSet y := by
  refine ⟨fun h z hz ↦ ?_, fun h q hq ↦ ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · exact (projectiveOrthoDigraph_adj_mk hy hz0).mp
        (h ((projectiveOrthoDigraph_adj_mk hx hz0).mpr hz))
  · induction q using Projectivization.ind with | h z hz =>
    exact (projectiveOrthoDigraph_adj_mk hy hz).mpr
      (h ((projectiveOrthoDigraph_adj_mk hx hz).mp hq))

theorem projectiveOrthoDigraph_outNeighborSet_mk_eq_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (projectiveOrthoDigraph 𝕜 E).outNeighborSet (Projectivization.mk 𝕜 x hx) =
      (projectiveOrthoDigraph 𝕜 E).outNeighborSet (Projectivization.mk 𝕜 y hy) ↔
      (spatialOrthoDigraph 𝕜 E).outNeighborSet x = (spatialOrthoDigraph 𝕜 E).outNeighborSet y := by
  simp only [Set.Subset.antisymm_iff, projectiveOrthoDigraph_outNeighborSet_mk_subset_iff]

theorem projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (projectiveOrthoDigraph 𝕜 E).outNeighborSet (Projectivization.mk 𝕜 x hx) ⊂
      (projectiveOrthoDigraph 𝕜 E).outNeighborSet (Projectivization.mk 𝕜 y hy) ↔
      (spatialOrthoDigraph 𝕜 E).outNeighborSet x ⊂ (spatialOrthoDigraph 𝕜 E).outNeighborSet y := by
  simp only [Set.ssubset_iff_subset_ne, ne_eq, projectiveOrthoDigraph_outNeighborSet_mk_subset_iff,
    projectiveOrthoDigraph_outNeighborSet_mk_eq_iff]
end ProjectiveOutNeighbor

section ReducedAndLoopSet
variable {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
/-- Out-neighborhood inclusion in `reducedOrthoDigraph` agrees with `spatialOrthoDigraph`. -/
theorem reducedOrthoDigraph_outNeighborSet_mk_subset_iff (x y : E) :
    (reducedOrthoDigraph 𝕜 E).outNeighborSet ⟦x⟧ ⊆ (reducedOrthoDigraph 𝕜 E).outNeighborSet ⟦y⟧ ↔
      (spatialOrthoDigraph 𝕜 E).outNeighborSet x ⊆ (spatialOrthoDigraph 𝕜 E).outNeighborSet y :=
  (spatialOrthoDigraph 𝕜 E).outNeighborSet_twinQuotient_mk_subset_iff x y

theorem reducedOrthoDigraph_outNeighborSet_mk_eq_iff (x y : E) :
    (reducedOrthoDigraph 𝕜 E).outNeighborSet ⟦x⟧ = (reducedOrthoDigraph 𝕜 E).outNeighborSet ⟦y⟧ ↔
      (spatialOrthoDigraph 𝕜 E).outNeighborSet x = (spatialOrthoDigraph 𝕜 E).outNeighborSet y :=
  (spatialOrthoDigraph 𝕜 E).outNeighborSet_twinQuotient_mk_eq_iff x y

theorem reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff (x y : E) :
    (reducedOrthoDigraph 𝕜 E).outNeighborSet ⟦x⟧ ⊂ (reducedOrthoDigraph 𝕜 E).outNeighborSet ⟦y⟧ ↔
      (spatialOrthoDigraph 𝕜 E).outNeighborSet x ⊂ (spatialOrthoDigraph 𝕜 E).outNeighborSet y :=
  (spatialOrthoDigraph 𝕜 E).outNeighborSet_twinQuotient_mk_ssubset_iff x y

theorem spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff (Ω : Set E) :
    (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x) =
      {y : E | (spatialOrthoDigraph 𝕜 E).Adj y y} ↔
      (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x) = {0} := by
  rw [spatialOrthoDigraph_loopSet]

theorem spatialOrthoDigraph_biInter_outNeighborSet_encard_eq_one_iff (Ω : Set E) :
    (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x) =
      {y : E | (spatialOrthoDigraph 𝕜 E).Adj y y} ↔
      (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x).encard = 1 := by
  rw [spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff]
  exact eq_singleton_iff_encard_eq_one_of_mem (by simp)

theorem spatialOrthoDigraph_biInter_outNeighborSet_ncard_eq_one_iff (Ω : Set E) :
    (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x) =
      {y : E | (spatialOrthoDigraph 𝕜 E).Adj y y} ↔
      (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x).ncard = 1 := by
  rw [spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff]
  exact eq_singleton_iff_ncard_eq_one_of_mem (by simp)

/-- Elementwise common out-neighborhood loop condition in `spatialOrthoDigraph 𝕜 E`. -/
theorem spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff_forall (Ω : Set E) :
    (⋂ x ∈ Ω, (spatialOrthoDigraph 𝕜 E).outNeighborSet x) =
      {y : E | (spatialOrthoDigraph 𝕜 E).Adj y y} ↔
      ∀ y : E, (∀ x ∈ Ω, IsBirkhoffOrthogonal 𝕜 x y) → y = 0 := by
  rw [spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff, Set.ext_iff]
  simp only [Set.mem_iInter, Digraph.mem_outNeighborSet_iff, spatialOrthoDigraph_adj,
    Set.mem_singleton_iff]
  exact ⟨fun h y hy ↦ (h y).mp hy, fun h y ↦ ⟨h y, fun hy ↦ by simp [hy]⟩⟩

private lemma mem_biInter_reduced_zero (Ω : Set (spatialOrthoDigraph 𝕜 E).TwinClass) :
    ⟦(0 : E)⟧ ∈ ⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q := by
  simp only [Set.mem_iInter, Digraph.mem_outNeighborSet_iff]
  exact fun q _ ↦ Quotient.inductionOn q fun x ↦ by simp

theorem reducedOrthoDigraph_biInter_outNeighborSet_eq_loops_iff
    (Ω : Set (spatialOrthoDigraph 𝕜 E).TwinClass) :
    (⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q) =
      {r | (reducedOrthoDigraph 𝕜 E).Adj r r} ↔
      (⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q) = {⟦0⟧} := by
  rw [reducedOrthoDigraph_loopSet]

theorem reducedOrthoDigraph_biInter_outNeighborSet_encard_eq_one_iff
    (Ω : Set (spatialOrthoDigraph 𝕜 E).TwinClass) :
    (⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q) =
      {r | (reducedOrthoDigraph 𝕜 E).Adj r r} ↔
      (⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q).encard = 1 := by
  rw [reducedOrthoDigraph_biInter_outNeighborSet_eq_loops_iff]
  exact eq_singleton_iff_encard_eq_one_of_mem (mem_biInter_reduced_zero Ω)

theorem reducedOrthoDigraph_biInter_outNeighborSet_ncard_eq_one_iff
    (Ω : Set (spatialOrthoDigraph 𝕜 E).TwinClass) :
    (⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q) =
      {r | (reducedOrthoDigraph 𝕜 E).Adj r r} ↔
      (⋂ q ∈ Ω, (reducedOrthoDigraph 𝕜 E).outNeighborSet q).ncard = 1 := by
  rw [reducedOrthoDigraph_biInter_outNeighborSet_eq_loops_iff]
  exact eq_singleton_iff_ncard_eq_one_of_mem (mem_biInter_reduced_zero Ω)
end ReducedAndLoopSet

section ProjectiveLoopSet
variable {𝕜 E : Type*} [DivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
theorem projectiveOrthoDigraph_biInter_outNeighborSet_eq_loops_iff (Ω : Set (ℙ 𝕜 E)) :
    (⋂ p ∈ Ω, (projectiveOrthoDigraph 𝕜 E).outNeighborSet p) =
      {q : ℙ 𝕜 E | (projectiveOrthoDigraph 𝕜 E).Adj q q} ↔
      (⋂ p ∈ Ω, (projectiveOrthoDigraph 𝕜 E).outNeighborSet p) = ∅ := by
  rw [projectiveOrthoDigraph_loopSet]

theorem projectiveOrthoDigraph_biInter_outNeighborSet_encard_eq_zero_iff (Ω : Set (ℙ 𝕜 E)) :
    (⋂ p ∈ Ω, (projectiveOrthoDigraph 𝕜 E).outNeighborSet p) =
      {q : ℙ 𝕜 E | (projectiveOrthoDigraph 𝕜 E).Adj q q} ↔
      (⋂ p ∈ Ω, (projectiveOrthoDigraph 𝕜 E).outNeighborSet p).encard = 0 := by
  rw [projectiveOrthoDigraph_biInter_outNeighborSet_eq_loops_iff, Set.encard_eq_zero]

/-- Elementwise common out-neighborhood loop condition in `projectiveOrthoDigraph 𝕜 E`. -/
theorem projectiveOrthoDigraph_biInter_outNeighborSet_eq_loops_iff_forall (Ω : Set (ℙ 𝕜 E)) :
    (⋂ p ∈ Ω, (projectiveOrthoDigraph 𝕜 E).outNeighborSet p) =
      {q : ℙ 𝕜 E | (projectiveOrthoDigraph 𝕜 E).Adj q q} ↔
      ∀ q : ℙ 𝕜 E, ¬ ∀ p ∈ Ω, IsBirkhoffOrthogonal 𝕜 p.rep q.rep := by
  rw [projectiveOrthoDigraph_biInter_outNeighborSet_eq_loops_iff, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_iInter, Digraph.mem_outNeighborSet_iff, projectiveOrthoDigraph_adj_iff]
end ProjectiveLoopSet
end OutNeighborAndLoops
end NormedSpace

/-! ### 3. Isometry Transport and Graph-Isomorphism Lifting -/
namespace LinearIsometryEquiv
section Spatial
variable {𝕜 E₁ E₂ : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E₁]
  [SeminormedAddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- A linear isometry equivalence induces an isomorphism between spatial ortho-digraphs. -/
def toSpatialOrthoDigraphIso (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    (NormedSpace.spatialOrthoDigraph 𝕜 E₁).Iso (NormedSpace.spatialOrthoDigraph 𝕜 E₂) where
  toEquiv := e.toEquiv; map_rel_iff' := e.isBirkhoffOrthogonal_iff

lemma toSpatialOrthoDigraphIso_def (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    e.toSpatialOrthoDigraphIso.toEquiv = e.toEquiv := by rfl

@[simp] theorem toSpatialOrthoDigraphIso_apply (e : E₁ ≃ₗᵢ[𝕜] E₂) (x : E₁) :
    e.toSpatialOrthoDigraphIso x = e x := by rfl

@[simp] theorem toSpatialOrthoDigraphIso_symm_apply (e : E₁ ≃ₗᵢ[𝕜] E₂) (y : E₂) :
    e.toSpatialOrthoDigraphIso.symm y = e.symm y := by rfl

/-- A linear isometry equivalence induces an isomorphism between reduced ortho-digraphs. -/
def toReducedOrthoDigraphIso (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    (NormedSpace.reducedOrthoDigraph 𝕜 E₁).Iso (NormedSpace.reducedOrthoDigraph 𝕜 E₂) :=
  e.toSpatialOrthoDigraphIso.twinQuotient

lemma toReducedOrthoDigraphIso_def (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    e.toReducedOrthoDigraphIso.toEquiv = e.toSpatialOrthoDigraphIso.twinQuotient.toEquiv := by rfl

@[simp] theorem toReducedOrthoDigraphIso_apply_mk (e : E₁ ≃ₗᵢ[𝕜] E₂) (x : E₁) :
    e.toReducedOrthoDigraphIso ⟦x⟧ = ⟦e x⟧ := by rfl

@[simp] theorem toReducedOrthoDigraphIso_symm_apply_mk (e : E₁ ≃ₗᵢ[𝕜] E₂) (y : E₂) :
    e.toReducedOrthoDigraphIso.symm ⟦y⟧ = ⟦e.symm y⟧ := by rfl
end Spatial

section Projective
variable {𝕜 E₁ E₂ : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E₁]
  [SeminormedAddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂] [NormSMulClass 𝕜 E₁]
  [NormSMulClass 𝕜 E₂]

/-- A linear isometry equivalence induces an isomorphism between projective ortho-digraphs. -/
noncomputable def toProjectiveOrthoDigraphIso (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    (NormedSpace.projectiveOrthoDigraph 𝕜 E₁).Iso
      (NormedSpace.projectiveOrthoDigraph 𝕜 E₂) where
  toFun := Projectivization.map e.toLinearEquiv.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearEquiv.toLinearMap e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h x hx =>
    simp only [Projectivization.map_mk, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.symm_apply_apply]
  right_inv q := by
    induction q using Projectivization.ind with | h y hy =>
    simp only [Projectivization.map_mk, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.apply_symm_apply]
  map_rel_iff' := by
    intro p q; induction p using Projectivization.ind with | h x hx =>
    induction q using Projectivization.ind with | h y hy =>
    change (NormedSpace.projectiveOrthoDigraph 𝕜 E₂).Adj
      (Projectivization.map e.toLinearEquiv.toLinearMap e.injective (Projectivization.mk 𝕜 x hx))
      (Projectivization.map e.toLinearEquiv.toLinearMap e.injective (Projectivization.mk 𝕜 y hy)) ↔
      (NormedSpace.projectiveOrthoDigraph 𝕜 E₁).Adj (Projectivization.mk 𝕜 x hx)
        (Projectivization.mk 𝕜 y hy)
    simp only [Projectivization.map_mk, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, NormedSpace.projectiveOrthoDigraph_adj_mk,
      e.isBirkhoffOrthogonal_iff]

lemma toProjectiveOrthoDigraphIso_def (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    (e.toProjectiveOrthoDigraphIso : ℙ 𝕜 E₁ → ℙ 𝕜 E₂) =
      Projectivization.map e.toLinearEquiv.toLinearMap e.injective := by rfl

@[simp] theorem toProjectiveOrthoDigraphIso_apply_mk (e : E₁ ≃ₗᵢ[𝕜] E₂) {x : E₁}
    (hx : x ≠ 0) : e.toProjectiveOrthoDigraphIso (Projectivization.mk 𝕜 x hx) =
      Projectivization.mk 𝕜 (e x) (map_zero e ▸ e.injective.ne hx) := by rfl

@[simp] theorem toProjectiveOrthoDigraphIso_symm_apply_mk (e : E₁ ≃ₗᵢ[𝕜] E₂) {y : E₂}
    (hy : y ≠ 0) : e.toProjectiveOrthoDigraphIso.symm (Projectivization.mk 𝕜 y hy) =
      Projectivization.mk 𝕜 (e.symm y) (map_zero e.symm ▸ e.symm.injective.ne hy) := by rfl
end Projective
end LinearIsometryEquiv

namespace NormedSpace
private lemma exists_equiv_real_zero_fixing (𝕜 : Type*) [RCLike 𝕜] : ∃ e : 𝕜 ≃ ℝ, e 0 = 0 := by
  obtain ⟨eProd⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.mk_real, Cardinal.continuum_mul_self] : Cardinal.mk (ℝ × ℝ) = Cardinal.mk ℝ)
  let f : ℝ ↪ 𝕜 := ⟨RCLike.ofReal, fun _ _ h ↦ RCLike.ofReal_inj.mp h⟩
  let g : 𝕜 ↪ ℝ := (⟨fun z : 𝕜 ↦ (RCLike.re z, RCLike.im z),
    fun z w h ↦ RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩ :
      𝕜 ↪ ℝ × ℝ).trans eProd.toEmbedding
  obtain ⟨e₀⟩ := Function.Embedding.antisymm g f
  exact ⟨e₀.trans (Equiv.swap (e₀ 0) 0), by simp⟩

/-- Any two `RCLike` scalar fields admit a bijection between their nonzero elements. -/
theorem exists_nonzero_scalar_equiv_of_rclike (𝕜₁ 𝕜₂ : Type*) [RCLike 𝕜₁] [RCLike 𝕜₂] :
    Nonempty ({c : 𝕜₁ // c ≠ 0} ≃ {c : 𝕜₂ // c ≠ 0}) := by
  obtain ⟨e₁, he₁⟩ := exists_equiv_real_zero_fixing 𝕜₁
  obtain ⟨e₂, he₂⟩ := exists_equiv_real_zero_fixing 𝕜₂
  let ψ₁ : {c : 𝕜₁ // c ≠ 0} ≃ {r : ℝ // r ≠ 0} :=
    e₁.subtypeEquiv fun _ ↦ by simp [← he₁, e₁.injective.eq_iff]
  let ψ₂ : {c : 𝕜₂ // c ≠ 0} ≃ {r : ℝ // r ≠ 0} :=
    e₂.subtypeEquiv fun _ ↦ by simp [← he₂, e₂.injective.eq_iff]
  exact ⟨ψ₁.trans ψ₂.symm⟩

private lemma exists_smul_rep_eq {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {x : E} (hx : x ≠ 0) :
    ∃ c : {c : 𝕜 // c ≠ 0}, c.val • (Projectivization.mk 𝕜 x hx).rep = x := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 x hx
  exact ⟨⟨a.val⁻¹, inv_ne_zero a.ne_zero⟩, by rw [← ha, Units.smul_def, inv_smul_smul₀ a.ne_zero]⟩

private noncomputable def nonzeroProjectiveDecomposition (𝕜 E : Type*) [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] : E ≃ Option (ℙ 𝕜 E × {c : 𝕜 // c ≠ 0}) := by
  classical
  refine
    { toFun := fun x ↦ if hx : x = 0 then none
        else some (Projectivization.mk 𝕜 x hx, Classical.choose (exists_smul_rep_eq (𝕜 := 𝕜) hx))
      invFun := fun o ↦ match o with | none => 0 | some (p, c) => c.val • p.rep
      left_inv := fun x ↦ by
        by_cases hx : x = 0 <;> [simp [hx]; simpa [hx] using Classical.choose_spec
          (exists_smul_rep_eq (𝕜 := 𝕜) hx)]
      right_inv := fun o ↦ by
        rcases o with _ | ⟨p, c⟩
        · simp
        · have hy : c.val • p.rep ≠ 0 := smul_ne_zero c.property p.rep_ne_zero
          have hp : Projectivization.mk 𝕜 (c.val • p.rep) hy = p :=
            ((Projectivization.mk_eq_mk_iff' 𝕜 (c.val • p.rep) p.rep hy p.rep_ne_zero).mpr
              ⟨c.val, rfl⟩).trans (Projectivization.mk_rep p)
          have hspec : (Classical.choose (exists_smul_rep_eq (𝕜 := 𝕜) hy)).val • p.rep =
              c.val • p.rep := by
            conv_lhs => arg 2; rw [← congrArg Projectivization.rep hp]
            exact Classical.choose_spec (exists_smul_rep_eq (𝕜 := 𝕜) hy)
          have hc : Classical.choose (exists_smul_rep_eq (𝕜 := 𝕜) hy) = c :=
            Subtype.ext (smul_left_injective 𝕜 p.rep_ne_zero hspec)
          change (if h : c.val • p.rep = 0 then none else some _) = some (p, c)
          split_ifs with h0 <;> [exact absurd h0 hy; exact congrArg some (Prod.ext hp hc)] }

/-- Any projective ortho-digraph isomorphism lifts to a spatial ortho-digraph isomorphism given
a bijection between nonzero scalars. -/
theorem spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso {𝕜₁ 𝕜₂ E₁ E₂ : Type*}
    [NormedDivisionRing 𝕜₁] [NormedDivisionRing 𝕜₂] [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [Module 𝕜₁ E₁] [Module 𝕜₂ E₂] [NormSMulClass 𝕜₁ E₁]
    [NormSMulClass 𝕜₂ E₂]
    (φ : (projectiveOrthoDigraph 𝕜₁ E₁).Iso (projectiveOrthoDigraph 𝕜₂ E₂))
    (hψ : Nonempty ({c : 𝕜₁ // c ≠ 0} ≃ {c : 𝕜₂ // c ≠ 0})) :
    Nonempty ((spatialOrthoDigraph 𝕜₁ E₁).Iso (spatialOrthoDigraph 𝕜₂ E₂)) := by
  classical
  rcases hψ with ⟨ψ⟩
  let d₁ := nonzeroProjectiveDecomposition 𝕜₁ E₁
  let d₂ := nonzeroProjectiveDecomposition 𝕜₂ E₂
  let e : E₁ ≃ E₂ := d₁.trans ((Equiv.optionCongr (φ.toEquiv.prodCongr ψ)).trans d₂.symm)
  have he0 : e 0 = 0 := by simp [e, d₁, d₂, nonzeroProjectiveDecomposition]
  have he_nz : ∀ {x : E₁} (hx : x ≠ 0),
      ∃ c₂ : 𝕜₂, c₂ ≠ 0 ∧ e x = c₂ • (φ (Projectivization.mk 𝕜₁ x hx)).rep := fun {x} hx ↦ by
    refine ⟨(ψ (Classical.choose (exists_smul_rep_eq (𝕜 := 𝕜₁) hx))).val, (ψ _).property, ?_⟩
    have hd1 : d₁ x = some (Projectivization.mk 𝕜₁ x hx,
        Classical.choose (exists_smul_rep_eq (𝕜 := 𝕜₁) hx)) := by
      change (if h : x = 0 then none else some _) = some _
      split_ifs with h0 <;> [exact absurd h0 hx; rfl]
    change d₂.symm (Equiv.optionCongr (φ.toEquiv.prodCongr ψ) (d₁ x)) = _
    rw [hd1]; rfl
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  rcases eq_or_ne x 0 with rfl | hx; · simp [he0]
  rcases eq_or_ne y 0 with rfl | hy; · simp [he0]
  obtain ⟨c₁, hc₁, hxc⟩ := he_nz hx; obtain ⟨c₂, hc₂, hyc⟩ := he_nz hy
  obtain ⟨a₁, ha₁⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜₁ x hx
  obtain ⟨a₂, ha₂⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜₁ y hy
  simp only [spatialOrthoDigraph_adj]
  rw [hxc, hyc, isBirkhoffOrthogonal_smul_left_iff hc₁, isBirkhoffOrthogonal_smul_right_iff hc₂]
  have hrel := φ.map_rel_iff (a := Projectivization.mk 𝕜₁ x hx) (b := Projectivization.mk 𝕜₁ y hy)
  simp only [projectiveOrthoDigraph_adj_iff] at hrel
  rw [hrel, ← ha₁, ← ha₂, Units.smul_def, Units.smul_def,
    isBirkhoffOrthogonal_smul_left_iff a₁.ne_zero, isBirkhoffOrthogonal_smul_right_iff a₂.ne_zero]

/-- Any projective ortho-digraph isomorphism over `RCLike` fields lifts to a spatial
ortho-digraph isomorphism. -/
theorem spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso_of_rclike {𝕜₁ 𝕜₂ E₁ E₂ : Type*}
    [RCLike 𝕜₁] [RCLike 𝕜₂] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [NormedSpace 𝕜₁ E₁] [NormedSpace 𝕜₂ E₂]
    (φ : (projectiveOrthoDigraph 𝕜₁ E₁).Iso (projectiveOrthoDigraph 𝕜₂ E₂)) :
    Nonempty ((spatialOrthoDigraph 𝕜₁ E₁).Iso (spatialOrthoDigraph 𝕜₂ E₂)) :=
  spatialOrthoDigraph_iso_of_projectiveOrthoDigraph_iso φ
    (exists_nonzero_scalar_equiv_of_rclike 𝕜₁ 𝕜₂)

/-- Any spatial ortho-digraph isomorphism descends to a reduced ortho-digraph isomorphism. -/
theorem reducedOrthoDigraph_iso_of_spatialOrthoDigraph_iso {𝕜₁ 𝕜₂ E₁ E₂ : Type*}
    [Semiring 𝕜₁] [Semiring 𝕜₂] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [Module 𝕜₁ E₁] [Module 𝕜₂ E₂]
    (φ : (spatialOrthoDigraph 𝕜₁ E₁).Iso (spatialOrthoDigraph 𝕜₂ E₂)) :
    Nonempty ((reducedOrthoDigraph 𝕜₁ E₁).Iso (reducedOrthoDigraph 𝕜₂ E₂)) := ⟨φ.twinQuotient⟩
end NormedSpace

/-! ### 4. Graphological Dimension Theorem -/
namespace NormedSpace
section InfiniteCliques
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- `projectiveOrthoDigraph 𝕜 E` has an infinite loopless clique iff `E` is
infinite-dimensional. -/
theorem hasInfiniteLooplessClique_projective_iff_not_finiteDimensional :
    (projectiveOrthoDigraph 𝕜 E).HasInfiniteLooplessClique ↔ ¬ FiniteDimensional 𝕜 E := by
  rw [Digraph.hasInfiniteLooplessClique_iff,
    not_finiteDimensional_iff_exists_infinite_birkhoffClique]
  exact ⟨fun ⟨S, hSinf, _, hSadj⟩ ↦ ⟨S, hSinf, hSadj⟩,
    fun ⟨S, hSinf, hSorth⟩ ↦ ⟨S, hSinf, fun p _ ↦ projectiveOrthoDigraph_adj_self p, hSorth⟩⟩

/-- `spatialOrthoDigraph 𝕜 E` has an infinite loopless clique iff `E` is infinite-dimensional. -/
theorem hasInfiniteLooplessClique_spatial_iff_not_finiteDimensional :
    (spatialOrthoDigraph 𝕜 E).HasInfiniteLooplessClique ↔ ¬ FiniteDimensional 𝕜 E := by
  rw [← hasInfiniteLooplessClique_projective_iff_not_finiteDimensional (𝕜 := 𝕜) (E := E)]
  constructor
  · rintro ⟨S, hSinf, hSloop, hSadj⟩
    have hSne : ∀ x ∈ S, x ≠ (0 : E) :=
      fun x hx ↦ (spatialOrthoDigraph_adj_self_iff x).not.mp (hSloop x hx)
    let f : S → ℙ 𝕜 E := fun x ↦ Projectivization.mk 𝕜 x.val (hSne x.val x.property)
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      by_contra hne
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 x.val y.val
        (hSne x.val x.property) (hSne y.val y.property)).mp hxy
      have hc0 : c ≠ 0 := fun h0 ↦ hSne x.val x.property (by simp [← hc, h0])
      have horth := hSadj x.val x.property y.val y.property (Subtype.coe_injective.ne hne)
      rw [← hc, spatialOrthoDigraph_adj, isBirkhoffOrthogonal_smul_left_iff hc0,
        isBirkhoffOrthogonal_self_iff_eq_zero] at horth
      exact hSne y.val y.property horth
    have : Infinite S := hSinf.to_subtype
    refine ⟨Set.range f, Set.infinite_range_of_injective hfinj,
      fun p _ ↦ projectiveOrthoDigraph_adj_self p, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hpq; rw [projectiveOrthoDigraph_adj_mk]
    exact hSadj x.val x.property y.val y.property fun h ↦ hpq (congrArg f (Subtype.ext h))
  · rintro ⟨S, hSinf, _, hSadj⟩
    have hinj : Function.Injective (Projectivization.rep : ℙ 𝕜 E → E) := fun p q h ↦ by
      rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]; congr 1
    refine ⟨Projectivization.rep '' S, hSinf.image hinj.injOn, ?_, ?_⟩
    · rintro _ ⟨p, _, rfl⟩; rw [spatialOrthoDigraph_adj_self_iff]; exact p.rep_ne_zero
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact hSadj p hp q hq fun h ↦ hne (congrArg Projectivization.rep h)

/-- `reducedOrthoDigraph 𝕜 E` has an infinite loopless clique iff `E` is infinite-dimensional. -/
theorem hasInfiniteLooplessClique_reduced_iff_not_finiteDimensional :
    (reducedOrthoDigraph 𝕜 E).HasInfiniteLooplessClique ↔ ¬ FiniteDimensional 𝕜 E := by
  rw [reducedOrthoDigraph_def, Digraph.hasInfiniteLooplessClique_twinQuotient_iff]
  exact hasInfiniteLooplessClique_spatial_iff_not_finiteDimensional
end InfiniteCliques

section FiniteDimensionProofs
private lemma finrank_le_ncard_of_forall_birkhoff {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Ω : Set E} (hfin : Ω.Finite)
    (horth : ∀ y : E, (∀ x ∈ Ω, IsBirkhoffOrthogonal 𝕜 x y) → y = 0) :
    Module.finrank 𝕜 E ≤ Ω.ncard := by
  classical
  have : Fintype Ω := hfin.fintype
  choose f hf using fun x : Ω ↦ TauCeti.dualitySet_nonempty 𝕜 x.val
  let T : E →ₗ[𝕜] (Ω → 𝕜) :=
    { toFun := fun y x ↦ f x y, map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun y hy ↦ horth y fun x hx ↦ isBirkhoffOrthogonal_iff_exists_dualitySet.mpr
      ⟨f ⟨x, hx⟩, hf ⟨x, hx⟩, congrFun (LinearMap.mem_ker.mp hy) ⟨x, hx⟩⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hTinj
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hle

private lemma exists_fin_birkhoff_basis_chain {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∀ (k : ℕ) (M : Submodule 𝕜 E), Module.finrank 𝕜 M = k →
      ∃ x : Fin k → E, (∀ i, x i ∈ M) ∧ (∀ i, x i ≠ 0) ∧
        (∀ y ∈ M, (∀ i, IsBirkhoffOrthogonal 𝕜 (x i) y) → y = 0) ∧
        (∀ i j : Fin k, i < j → IsBirkhoffOrthogonal 𝕜 (x i) (x j)) := by
  intro k; induction k with
  | zero =>
    intro M hM; refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun y hy _ ↦ ?_,
      fun i ↦ i.elim0⟩
    rwa [Submodule.finrank_eq_zero.mp hM, Submodule.mem_bot] at hy
  | succ k ih =>
    intro M hM
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (by rw [hM]; exact Nat.succ_pos k)
    obtain ⟨u, hu_norm, hu_sub⟩ :=
      exists_dualitySet_subsingleton_of_finiteDimensional (𝕜 := 𝕜) (E := M)
    obtain ⟨f, hf_mem⟩ := TauCeti.dualitySet_nonempty 𝕜 u
    have hfu : f u = 1 := by simp [(TauCeti.mem_dualitySet_iff.mp hf_mem).1, hu_norm]
    have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := Subtype.ext h0; rw [hu0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    have hker_iff : ∀ y : M, IsBirkhoffOrthogonal 𝕜 u y ↔ f y = 0 := fun y ↦
      ⟨fun h ↦ let ⟨g, hg, hgy⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp h
          hu_sub hg hf_mem ▸ hgy,
        fun h ↦ isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hf_mem, h⟩⟩
    have hrn := f.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr fun c ↦ ⟨c • u, by simp [hfu]⟩, finrank_top,
      Module.finrank_self, hM, add_comm, Nat.add_right_cancel_iff] at hrn
    let M' : Submodule 𝕜 E := (LinearMap.ker f.toLinearMap).map M.subtype
    have hM'_finrank : Module.finrank 𝕜 M' = k := by
      rw [← hrn]; exact (Submodule.equivMapOfInjective M.subtype Subtype.val_injective
        (LinearMap.ker f.toLinearMap)).symm.finrank_eq
    obtain ⟨x', hx'M', hx'ne, hx'orth, hx'lt⟩ := ih M' hM'_finrank
    refine ⟨Fin.cons (u : E) x', ?_, Fin.cases hu_ne hx'ne, ?_, ?_⟩
    · refine Fin.cases u.property fun j ↦ ?_; obtain ⟨m, _, hm_eq⟩ := hx'M' j
      rw [Fin.cons_succ, ← hm_eq]; exact m.property
    · intro y hyM horthy
      have hyM_orth : IsBirkhoffOrthogonal 𝕜 u ⟨y, hyM⟩ := isBirkhoffOrthogonal_def.mpr fun c ↦ by
        change ‖(u : E)‖ ≤ ‖((u + c • ⟨y, hyM⟩ : M) : E)‖
        rw [Submodule.coe_add, Submodule.coe_smul_of_tower]
        simpa only [Fin.cons_zero] using isBirkhoffOrthogonal_def.mp (horthy 0) c
      exact hx'orth y ⟨⟨y, hyM⟩, (hker_iff ⟨y, hyM⟩).mp hyM_orth, rfl⟩ fun j ↦ horthy j.succ
    · intro i j hij; refine Fin.cases (fun j' hj ↦ ?_) (fun i' j' hij' ↦ ?_) i j hij
      · refine Fin.cases (fun h0 ↦ (lt_irrefl 0 h0).elim) (fun j0 _ ↦ ?_) j' hj
        obtain ⟨m, hm_ker, hm_eq⟩ := hx'M' j0
        exact isBirkhoffOrthogonal_def.mpr fun c ↦ by
          rw [Fin.cons_zero, Fin.cons_succ, ← hm_eq, Submodule.coe_subtype]
          have hm : ‖(u : E)‖ ≤ ‖((u + c • m : M) : E)‖ :=
            isBirkhoffOrthogonal_def.mp ((hker_iff m).mpr hm_ker) c
          rwa [Submodule.coe_add, Submodule.coe_smul_of_tower] at hm
      · exact Fin.cases (fun h0 ↦ (Nat.not_lt_zero _ h0).elim)
          (fun j0 hlt ↦ hx'lt i' j0 (Fin.succ_lt_succ_iff.mp hlt)) j' hij'
end FiniteDimensionProofs

section DimensionTheorem
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In finite dimensions over `RCLike 𝕜`, `(spatialOrthoDigraph 𝕜 E).orthoDim = finrank 𝕜 E`. -/
theorem finiteDimensional_orthoDim_spatial_eq_finrank [FiniteDimensional 𝕜 E] :
    (spatialOrthoDigraph 𝕜 E).orthoDim = Module.finrank 𝕜 E := by
  have hno : ¬ (spatialOrthoDigraph 𝕜 E).HasInfiniteLooplessClique :=
    hasInfiniteLooplessClique_spatial_iff_not_finiteDimensional.not.mpr (not_not.mpr ‹_›)
  refine le_antisymm ?_ (Digraph.le_orthoDim_of_forall hno fun Ω hfin hinter ↦ ?_)
  · obtain ⟨x, _, hxne, hxorth, hxlt⟩ :=
      exists_fin_birkhoff_basis_chain (Module.finrank 𝕜 E) (⊤ : Submodule 𝕜 E) (finrank_top 𝕜 E)
    have hxinj : Function.Injective x := fun i j hij ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxne j (isBirkhoffOrthogonal_self_iff_eq_zero.mp (hij ▸ hxlt i j hlt))
      · exact hxne i (isBirkhoffOrthogonal_self_iff_eq_zero.mp (hij.symm ▸ hxlt j i hgt))
    have hinter : (⋂ v ∈ Set.range x, (spatialOrthoDigraph 𝕜 E).outNeighborSet v) =
        {y : E | (spatialOrthoDigraph 𝕜 E).Adj y y} := by
      rw [spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff_forall]
      exact fun y hy ↦ hxorth y Submodule.mem_top fun i ↦ hy (x i) ⟨i, rfl⟩
    have hle := Digraph.orthoDim_le_ncard hno (Set.finite_range x) hinter
    rwa [Set.ncard_range_of_injective hxinj, Nat.card_fin] at hle
  · rw [spatialOrthoDigraph_biInter_outNeighborSet_eq_loops_iff_forall] at hinter
    exact Nat.cast_le.mpr (finrank_le_ncard_of_forall_birkhoff hfin hinter)

/-- In finite dimensions over `RCLike 𝕜`,
`(projectiveOrthoDigraph 𝕜 E).orthoDim = finrank 𝕜 E`. -/
theorem finiteDimensional_orthoDim_projective_eq_finrank [FiniteDimensional 𝕜 E] :
    (projectiveOrthoDigraph 𝕜 E).orthoDim = Module.finrank 𝕜 E := by
  have hno : ¬ (projectiveOrthoDigraph 𝕜 E).HasInfiniteLooplessClique :=
    hasInfiniteLooplessClique_projective_iff_not_finiteDimensional.not.mpr (not_not.mpr ‹_›)
  refine le_antisymm ?_ (Digraph.le_orthoDim_of_forall hno fun Ω hfin hinter ↦ ?_)
  · obtain ⟨x, _, hxne, hxorth, hxlt⟩ :=
      exists_fin_birkhoff_basis_chain (Module.finrank 𝕜 E) (⊤ : Submodule 𝕜 E) (finrank_top 𝕜 E)
    let p : Fin (Module.finrank 𝕜 E) → ℙ 𝕜 E := fun i ↦ Projectivization.mk 𝕜 (x i) (hxne i)
    have hpinj : Function.Injective p := fun i j hij ↦ by
      by_contra hne
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 (x i) (x j) (hxne i) (hxne j)).mp hij
      have hc0 : c ≠ 0 := fun h0 ↦ hxne i (by simp [← hc, h0])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hxlt i j hlt
        rw [← hc, isBirkhoffOrthogonal_smul_left_iff hc0,
          isBirkhoffOrthogonal_self_iff_eq_zero] at h1; exact hxne j h1
      · have h1 := hxlt j i hgt
        rw [← hc, isBirkhoffOrthogonal_smul_right_iff hc0,
          isBirkhoffOrthogonal_self_iff_eq_zero] at h1; exact hxne j h1
    have hinter : (⋂ q ∈ Set.range p, (projectiveOrthoDigraph 𝕜 E).outNeighborSet q) =
        {r : ℙ 𝕜 E | (projectiveOrthoDigraph 𝕜 E).Adj r r} := by
      rw [projectiveOrthoDigraph_biInter_outNeighborSet_eq_loops_iff_forall]
      intro q hq; refine q.rep_ne_zero (hxorth q.rep Submodule.mem_top fun i ↦ ?_)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 (x i) (hxne i)
      have h := hq (p i) ⟨i, rfl⟩
      rwa [← ha, Units.smul_def, isBirkhoffOrthogonal_smul_left_iff a.ne_zero] at h
    have hle := Digraph.orthoDim_le_ncard hno (Set.finite_range p) hinter
    rwa [Set.ncard_range_of_injective hpinj, Nat.card_fin] at hle
  · rw [projectiveOrthoDigraph_biInter_outNeighborSet_eq_loops_iff_forall] at hinter
    have hsp : ∀ y : E, (∀ x ∈ Projectivization.rep '' Ω, IsBirkhoffOrthogonal 𝕜 x y) →
        y = 0 := by
      intro y hy; by_contra hy0
      refine hinter (Projectivization.mk 𝕜 y hy0) fun q hq ↦ ?_
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 y hy0
      rw [← ha, Units.smul_def, isBirkhoffOrthogonal_smul_right_iff a.ne_zero]
      exact hy q.rep ⟨q, hq, rfl⟩
    exact Nat.cast_le.mpr ((finrank_le_ncard_of_forall_birkhoff (hfin.image _) hsp).trans
      (Set.ncard_image_le hfin))

/-- In finite dimensions over `RCLike 𝕜`, `(reducedOrthoDigraph 𝕜 E).orthoDim = finrank 𝕜 E`. -/
theorem finiteDimensional_orthoDim_reduced_eq_finrank [FiniteDimensional 𝕜 E] :
    (reducedOrthoDigraph 𝕜 E).orthoDim = Module.finrank 𝕜 E := by
  rw [reducedOrthoDigraph_def, Digraph.orthoDim_twinQuotient]
  exact finiteDimensional_orthoDim_spatial_eq_finrank

/-- Graphological dimension of `spatialOrthoDigraph 𝕜 E` over `RCLike 𝕜`: equal to `finrank 𝕜 E`
when `E` is finite-dimensional and `⊤` otherwise. -/
theorem orthoDim_spatial_eq :
    (FiniteDimensional 𝕜 E → (spatialOrthoDigraph 𝕜 E).orthoDim = Module.finrank 𝕜 E) ∧
      (¬ FiniteDimensional 𝕜 E → (spatialOrthoDigraph 𝕜 E).orthoDim = ⊤) :=
  ⟨fun _ ↦ finiteDimensional_orthoDim_spatial_eq_finrank, fun h ↦
    Digraph.orthoDim_eq_top_of_hasInfiniteLooplessClique
      (hasInfiniteLooplessClique_spatial_iff_not_finiteDimensional.mpr h)⟩

/-- Graphological dimension of `projectiveOrthoDigraph 𝕜 E` over `RCLike 𝕜`: equal to `finrank 𝕜 E`
when `E` is finite-dimensional and `⊤` otherwise. -/
theorem orthoDim_projective_eq :
    (FiniteDimensional 𝕜 E → (projectiveOrthoDigraph 𝕜 E).orthoDim = Module.finrank 𝕜 E) ∧
      (¬ FiniteDimensional 𝕜 E → (projectiveOrthoDigraph 𝕜 E).orthoDim = ⊤) :=
  ⟨fun _ ↦ finiteDimensional_orthoDim_projective_eq_finrank, fun h ↦
    Digraph.orthoDim_eq_top_of_hasInfiniteLooplessClique
      (hasInfiniteLooplessClique_projective_iff_not_finiteDimensional.mpr h)⟩

/-- Graphological dimension of `reducedOrthoDigraph 𝕜 E` over `RCLike 𝕜`: equal to `finrank 𝕜 E`
when `E` is finite-dimensional and `⊤` otherwise. -/
theorem orthoDim_reduced_eq :
    (FiniteDimensional 𝕜 E → (reducedOrthoDigraph 𝕜 E).orthoDim = Module.finrank 𝕜 E) ∧
      (¬ FiniteDimensional 𝕜 E → (reducedOrthoDigraph 𝕜 E).orthoDim = ⊤) := by
  rw [reducedOrthoDigraph_def, Digraph.orthoDim_twinQuotient]; exact orthoDim_spatial_eq

theorem orthoDim_spatial_ne_top_iff_finiteDimensional :
    (spatialOrthoDigraph 𝕜 E).orthoDim ≠ ⊤ ↔ FiniteDimensional 𝕜 E := by
  by_cases h : FiniteDimensional 𝕜 E
  · simp [orthoDim_spatial_eq.1 h, h, ENat.natCast_ne_top]
  · simp [orthoDim_spatial_eq.2 h, h]

theorem orthoDim_projective_ne_top_iff_finiteDimensional :
    (projectiveOrthoDigraph 𝕜 E).orthoDim ≠ ⊤ ↔ FiniteDimensional 𝕜 E := by
  by_cases h : FiniteDimensional 𝕜 E
  · simp [orthoDim_projective_eq.1 h, h, ENat.natCast_ne_top]
  · simp [orthoDim_projective_eq.2 h, h]

theorem orthoDim_reduced_ne_top_iff_finiteDimensional :
    (reducedOrthoDigraph 𝕜 E).orthoDim ≠ ⊤ ↔ FiniteDimensional 𝕜 E := by
  rw [reducedOrthoDigraph_def, Digraph.orthoDim_twinQuotient]
  exact orthoDim_spatial_ne_top_iff_finiteDimensional
end DimensionTheorem

section Witnesses
/-- Sanity check: `spatialOrthoDigraph ℝ ℝ` has graphological dimension `1`. -/
theorem orthoDim_spatial_real : (spatialOrthoDigraph ℝ ℝ).orthoDim = 1 := by
  rw [finiteDimensional_orthoDim_spatial_eq_finrank, Module.finrank_self, Nat.cast_one]

/-- Boundary check: `spatialOrthoDigraph ℝ (Fin 0 → ℝ)` has graphological dimension `0`. -/
theorem orthoDim_spatial_fin_zero : (spatialOrthoDigraph ℝ (Fin 0 → ℝ)).orthoDim = 0 := by
  rw [finiteDimensional_orthoDim_spatial_eq_finrank, Module.finrank_fin_fun, Nat.cast_zero]

/-- Negative witness on `Fin 2 → ℝ`: some vertex is not left-symmetric. -/
theorem exists_not_isLeftSymmetricVertex_spatial_fin_two :
    ∃ x : Fin 2 → ℝ, ¬ (spatialOrthoDigraph ℝ (Fin 2 → ℝ)).IsLeftSymmetricVertex x := by
  obtain ⟨x, y, hxy, hyx⟩ := exists_isBirkhoffOrthogonal_and_not_symm
  exact ⟨x, fun h ↦ hyx (h y hxy)⟩

/-- Nontrivial ortho-chain witness on `Fin 2 → ℝ`: `{![1, 0], ![1, 1]}`. -/
theorem exists_orthoChain_fin_two_spatial :
    ∃ C : Set (Fin 2 → ℝ), C.ncard = 2 ∧ (spatialOrthoDigraph ℝ (Fin 2 → ℝ)).IsOrthoChain C := by
  let u : Fin 2 → ℝ := ![1, 0]; let v : Fin 2 → ℝ := ![1, 1]
  have huv : u ≠ v := fun h ↦ zero_ne_one (congrFun h 1)
  have hn : ∀ w : Fin 2 → ℝ, w 0 = 1 → |w 1| ≤ 1 → ‖w‖ = 1 := fun w h0 h1 ↦ le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [h0, h1])
    (by simpa [h0] using norm_le_pi_norm w 0)
  have hu_mem : ∀ y : Fin 2 → ℝ, y ∈ (spatialOrthoDigraph ℝ (Fin 2 → ℝ)).outNeighborSet u →
      y 0 = 0 := fun y hy ↦ by
    by_contra hy0; let t : ℝ := (2 * (1 + |y 1 / y 0|))⁻¹; let c : ℝ := -(t / y 0)
    have htp : 0 < t := by positivity
    have h0 : |1 + c * y 0| < 1 := by
      have ht1 : t ≤ 1 / 2 := by
        dsimp [t]; rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by positivity)]
        linarith [abs_nonneg (y 1 / y 0)]
      have : 1 + c * y 0 = 1 - t := by dsimp [c]; field_simp [hy0]; ring
      rw [this, abs_of_pos (by linarith)]; linarith
    have h1 : |c * y 1| < 1 := by
      have hc1 : c * y 1 = -(t * (y 1 / y 0)) := by dsimp [c]; ring
      have heq : t * (1 + |y 1 / y 0|) = 1 / 2 := by dsimp [t]; field_simp
      rw [hc1, abs_neg, abs_mul, abs_of_pos htp]
      linarith [mul_lt_mul_of_pos_left (lt_one_add |y 1 / y 0|) htp]
    have hm : ‖u + c • y‖ ≤ max |1 + c * y 0| |c * y 1| :=
      (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ by
        fin_cases i <;> [simp [u]; simp [u]]
    have hnu : ‖u‖ = 1 := hn u rfl (by simp [u])
    linarith [isBirkhoffOrthogonal_def.mp hy c, lt_of_le_of_lt hm (max_lt h0 h1)]
  have hv_sub : (spatialOrthoDigraph ℝ (Fin 2 → ℝ)).outNeighborSet u ⊂
      (spatialOrthoDigraph ℝ (Fin 2 → ℝ)).outNeighborSet v := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ isBirkhoffOrthogonal_def.mpr fun c ↦ ?_,
      fun heq ↦ ?_⟩
    · have hnv : ‖v‖ = 1 := hn v rfl (by simp [v])
      have h0 : 1 ≤ ‖v + c • y‖ := by simpa [v, hu_mem y hy] using norm_le_pi_norm (v + c • y) 0
      linarith
    · let w : Fin 2 → ℝ := ![1, -1]
      have hwv : w ∈ (spatialOrthoDigraph ℝ (Fin 2 → ℝ)).outNeighborSet v :=
        isBirkhoffOrthogonal_def.mpr fun c ↦ by
          have hnv : ‖v‖ = 1 := hn v rfl (by simp [v])
          rw [hnv]; rcases le_or_gt 0 c with hc | hc
          · have h0 : |1 + c| ≤ ‖v + c • w‖ := by
              simpa [v, w] using norm_le_pi_norm (v + c • w) 0
            exact le_trans (by rw [abs_of_nonneg (by linarith)]; linarith) h0
          · have h0 : |1 - c| ≤ ‖v + c • w‖ := by
              simpa [v, w, sub_eq_add_neg] using norm_le_pi_norm (v + c • w) 1
            exact le_trans (by rw [abs_of_nonneg (by linarith)]; linarith) h0
      exact one_ne_zero (hu_mem w (heq ▸ hwv))
  refine ⟨{u, v}, Set.ncard_pair huv, Digraph.isOrthoChain_iff.mpr ⟨?_, ?_⟩⟩
  · rintro x (rfl | rfl) <;> simp [u, v]
  · rintro x (rfl | rfl) y (rfl | rfl) hxy
    exacts [(hxy rfl).elim, Or.inl hv_sub, Or.inr hv_sub, (hxy rfl).elim]
end Witnesses
end NormedSpace
