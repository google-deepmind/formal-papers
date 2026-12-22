module

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.FuzzySubgroup
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-!
# Fuzzy Subgroup Equivalence Relations, Volf's Correspondence, and Murali–Makamba Identity

This module develops the equivalence relations of Tărnăuceanu–Bentea and Murali–Makamba on fuzzy
subgroups and normal fuzzy subgroups over `unitInterval`, together with Volf's correspondence with
top-ended chains of classical subgroups:

- **Tărnăuceanu–Bentea and Murali–Makamba equivalences** (`PaperLib.FuzzySubgroup.ChainEquiv`,
  `PaperLib.FuzzySubgroup.chainSetoid`, `PaperLib.FuzzySubgroup.SupportChainEquiv`,
  `PaperLib.FuzzySubgroup.supportChainSetoid`, and their normal counterparts
  `PaperLib.NormalFuzzySubgroup.ChainEquiv`, `PaperLib.NormalFuzzySubgroup.chainSetoid`,
  `PaperLib.NormalFuzzySubgroup.SupportChainEquiv`,
  `PaperLib.NormalFuzzySubgroup.supportChainSetoid`): equivalence of fuzzy subgroups having
  identical strict membership ordering, and refinement by support equality on normalized fuzzy
  subgroups (`μ 1 = 1`).
- **Volf's subgroup-chain correspondence** (`PaperLib.TopChain`,
  `PaperLib.FuzzySubgroup.quotientChainEquivTopChain`,
  `PaperLib.NormalFuzzySubgroup.quotientChainEquivTopChain`): explicit bijections between
  Tărnăuceanu–Bentea equivalence classes of (normal) fuzzy subgroups of a finite group `G` and
  top-ended chains of (normal) subgroups of `G`.
- **Murali–Makamba $2N - 1$ identity**
  (`PaperLib.FuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one`,
  `PaperLib.NormalFuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one`): exact cardinality
  relation between support-refined classes on normalized (normal) fuzzy subgroups and level-order
  classes.

## Main declarations

- `PaperLib.FuzzySubgroup.ChainEquiv`, `PaperLib.FuzzySubgroup.chainEquiv_iff_le`,
  `PaperLib.FuzzySubgroup.chainEquiv_iff_gt`, `PaperLib.FuzzySubgroup.chainSetoid`,
  `PaperLib.FuzzySubgroup.principalCut`, `PaperLib.FuzzySubgroup.Normalized`,
  `PaperLib.FuzzySubgroup.SupportChainEquiv`, `PaperLib.FuzzySubgroup.supportChainSetoid`.
- `PaperLib.NormalFuzzySubgroup.ChainEquiv`, `PaperLib.NormalFuzzySubgroup.chainSetoid`,
  `PaperLib.NormalFuzzySubgroup.Normalized`, `PaperLib.NormalFuzzySubgroup.SupportChainEquiv`,
  `PaperLib.NormalFuzzySubgroup.supportChainSetoid`.
- `PaperLib.TopChain`, `PaperLib.TopChain.singletonTop`, `PaperLib.Subgroup.allSubgroups`,
  `PaperLib.Subgroup.allNormalSubgroups`, `PaperLib.FuzzySubgroup.quotientChainEquivTopChain`,
  `PaperLib.NormalFuzzySubgroup.quotientChainEquivTopChain`,
  `PaperLib.NormalFuzzySubgroup.toTopChain`, `PaperLib.NormalFuzzySubgroup.ofTopChain`.
- `PaperLib.FuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one`,
  `PaperLib.NormalFuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one`.

## References

* Marek Hyčko, *An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$*,
  arXiv:2402.12543 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open unitInterval

/-! ### 1. Tărnăuceanu–Bentea and Murali–Makamba Equivalence Relations -/

namespace FuzzySubgroup

section Equivalence

variable {G : Type*} [Group G]

/-- Two fuzzy subgroups `μ` and `ν` of `G` are level-order equivalent (Tărnăuceanu–Bentea)
when `μ x < μ y ↔ ν x < ν y` for all `x, y : G`. -/
@[expose] def ChainEquiv (μ ν : FuzzySubgroup G) : Prop :=
  ∀ x y : G, μ x < μ y ↔ ν x < ν y

/-- Definitional unfolding of `FuzzySubgroup.ChainEquiv`. -/
@[grind =] lemma chainEquiv_iff {μ ν : FuzzySubgroup G} :
    ChainEquiv μ ν ↔ ∀ x y : G, μ x < μ y ↔ ν x < ν y :=
  Iff.rfl

/-- Characterization of `ChainEquiv` via weak inequalities `μ x ≤ μ y ↔ ν x ≤ ν y`. -/
lemma chainEquiv_iff_le {μ ν : FuzzySubgroup G} :
    ChainEquiv μ ν ↔ ∀ x y : G, μ x ≤ μ y ↔ ν x ≤ ν y := by
  constructor
  · intro h x y
    rw [← not_lt, ← not_lt]
    exact (h y x).not
  · intro h x y
    rw [← not_le, ← not_le]
    exact (h y x).not

/-- Characterization of `ChainEquiv` via reverse strict inequalities `μ y < μ x ↔ ν y < ν x`. -/
lemma chainEquiv_iff_gt {μ ν : FuzzySubgroup G} :
    ChainEquiv μ ν ↔ ∀ x y : G, μ y < μ x ↔ ν y < ν x :=
  ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Reflexivity of `FuzzySubgroup.ChainEquiv`. -/
@[refl] lemma chainEquiv_refl (μ : FuzzySubgroup G) : ChainEquiv μ μ :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `FuzzySubgroup.ChainEquiv`. -/
@[symm] lemma chainEquiv_symm {μ ν : FuzzySubgroup G} (h : ChainEquiv μ ν) : ChainEquiv ν μ :=
  fun x y ↦ (h x y).symm

/-- Transitivity of `FuzzySubgroup.ChainEquiv`. -/
@[trans] lemma chainEquiv_trans {μ ν ρ : FuzzySubgroup G}
    (h₁ : ChainEquiv μ ν) (h₂ : ChainEquiv ν ρ) : ChainEquiv μ ρ :=
  fun x y ↦ (h₁ x y).trans (h₂ x y)

/-- Principal level-cut subgroup `{x : G | μ g ≤ μ x}` associated with `g : G`. -/
@[expose] def principalCut (μ : FuzzySubgroup G) (g : G) : Subgroup G :=
  μ.alphaCut (μ g) (μ.apply_le_one g)

/-- Membership in `μ.principalCut g` holds iff `μ g ≤ μ x`. -/
@[simp, grind =] lemma mem_principalCut {μ : FuzzySubgroup G} {g x : G} :
    x ∈ μ.principalCut g ↔ μ g ≤ μ x :=
  Iff.rfl

/-- Inclusion of principal level-cut subgroups reverses membership grades. -/
@[simp, grind =] lemma principalCut_le_iff {μ : FuzzySubgroup G} {g h : G} :
    μ.principalCut h ≤ μ.principalCut g ↔ μ g ≤ μ h :=
  ⟨fun hsub ↦ hsub (mem_principalCut.mpr le_rfl), fun hle _ hx ↦ hle.trans hx⟩

/-- Strict inclusion of principal level-cut subgroups reverses strict membership grades. -/
@[simp, grind =] lemma principalCut_lt_iff {μ : FuzzySubgroup G} {g h : G} :
    μ.principalCut h < μ.principalCut g ↔ μ g < μ h := by
  simp only [lt_iff_le_not_ge, principalCut_le_iff]

/-- Two fuzzy subgroups are `ChainEquiv` iff all their principal level-cut subgroups coincide. -/
theorem chainEquiv_iff_principalCut_eq {μ ν : FuzzySubgroup G} :
    ChainEquiv μ ν ↔ ∀ g : G, μ.principalCut g = ν.principalCut g := by
  rw [chainEquiv_iff_le]
  simp only [Subgroup.ext_iff, mem_principalCut]

end Equivalence

/-- Setoid on `FuzzySubgroup G` induced by `FuzzySubgroup.ChainEquiv`. -/
@[expose] def chainSetoid (G : Type*) [Group G] : Setoid (FuzzySubgroup G) where
  r := ChainEquiv
  iseqv := ⟨chainEquiv_refl, chainEquiv_symm, chainEquiv_trans⟩

/-- A normalized fuzzy subgroup `μ : FuzzySubgroup G` satisfying `μ 1 = 1`. -/
abbrev Normalized (G : Type*) [Group G] : Type _ :=
  {μ : FuzzySubgroup G // μ 1 = 1}

/-- Murali–Makamba equivalence relation on normalized fuzzy subgroups: level-order equivalence
together with equality of supports `{x : G | 0 < μ x}`. -/
@[expose] def SupportChainEquiv {G : Type*} [Group G] (μ ν : Normalized G) : Prop :=
  ChainEquiv μ.val ν.val ∧ {x : G | 0 < μ.val x} = {x : G | 0 < ν.val x}

/-- Definitional unfolding of `FuzzySubgroup.SupportChainEquiv`. -/
@[simp, grind =] lemma supportChainEquiv_iff {G : Type*} [Group G] {μ ν : Normalized G} :
    SupportChainEquiv μ ν ↔
      ChainEquiv μ.val ν.val ∧ {x : G | 0 < μ.val x} = {x : G | 0 < ν.val x} :=
  Iff.rfl

/-- Setoid on `FuzzySubgroup.Normalized G` induced by `SupportChainEquiv`. -/
@[expose] def supportChainSetoid (G : Type*) [Group G] : Setoid (Normalized G) where
  r := SupportChainEquiv
  iseqv :=
    ⟨fun _ ↦ ⟨chainEquiv_refl _, rfl⟩,
     fun h ↦ ⟨chainEquiv_symm h.1, h.2.symm⟩,
     fun h₁ h₂ ↦ ⟨chainEquiv_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩⟩

end FuzzySubgroup

namespace NormalFuzzySubgroup

section Equivalence

variable {G : Type*} [Group G]

/-- Level-order equivalence (Tărnăuceanu–Bentea) on normal fuzzy subgroups of `G`. -/
@[expose] def ChainEquiv (μ ν : NormalFuzzySubgroup G) : Prop :=
  FuzzySubgroup.ChainEquiv μ.toFuzzySubgroup ν.toFuzzySubgroup

/-- Definitional unfolding of `NormalFuzzySubgroup.ChainEquiv`. -/
@[simp, grind =] lemma chainEquiv_iff {μ ν : NormalFuzzySubgroup G} :
    ChainEquiv μ ν ↔ FuzzySubgroup.ChainEquiv μ.toFuzzySubgroup ν.toFuzzySubgroup :=
  Iff.rfl

end Equivalence

/-- Setoid on `NormalFuzzySubgroup G` induced by `NormalFuzzySubgroup.ChainEquiv`. -/
@[expose] def chainSetoid (G : Type*) [Group G] : Setoid (NormalFuzzySubgroup G) where
  r := ChainEquiv
  iseqv :=
    ⟨fun _ ↦ FuzzySubgroup.chainEquiv_refl _,
     fun h ↦ FuzzySubgroup.chainEquiv_symm h,
     fun h₁ h₂ ↦ FuzzySubgroup.chainEquiv_trans h₁ h₂⟩

/-- A normalized normal fuzzy subgroup `μ : NormalFuzzySubgroup G` satisfying `μ 1 = 1`. -/
abbrev Normalized (G : Type*) [Group G] : Type _ :=
  {μ : NormalFuzzySubgroup G // μ 1 = 1}

/-- Murali–Makamba equivalence relation on normalized normal fuzzy subgroups of `G`. -/
@[expose] def SupportChainEquiv {G : Type*} [Group G] (μ ν : Normalized G) : Prop :=
  ChainEquiv μ.val ν.val ∧ {x : G | 0 < μ.val x} = {x : G | 0 < ν.val x}

/-- Definitional unfolding of `NormalFuzzySubgroup.SupportChainEquiv`. -/
@[simp, grind =] lemma supportChainEquiv_iff {G : Type*} [Group G] {μ ν : Normalized G} :
    SupportChainEquiv μ ν ↔
      ChainEquiv μ.val ν.val ∧ {x : G | 0 < μ.val x} = {x : G | 0 < ν.val x} :=
  Iff.rfl

/-- Setoid on `NormalFuzzySubgroup.Normalized G` induced by `SupportChainEquiv`. -/
@[expose] def supportChainSetoid (G : Type*) [Group G] : Setoid (Normalized G) where
  r := SupportChainEquiv
  iseqv :=
    ⟨fun _ ↦ ⟨FuzzySubgroup.chainEquiv_refl _, rfl⟩,
     fun h ↦ ⟨FuzzySubgroup.chainEquiv_symm h.1, h.2.symm⟩,
     fun h₁ h₂ ↦ ⟨FuzzySubgroup.chainEquiv_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩⟩

end NormalFuzzySubgroup

/-! ### 2. Top-Ended Chains in Finite Posets and Volf's Chain Bijection -/

/-- A top-ended chain in a finite subset `S` of a poset with top element `⊤`: a finite subset
`C ⊆ S` containing `⊤` that is totally ordered under `≤`. -/
@[ext]
structure TopChain {α : Type*} [PartialOrder α] [OrderTop α] (S : Finset α) where
  /-- The underlying finite set of elements in the chain. -/
  carrier : Finset α
  /-- Every element of the chain belongs to `S`. -/
  subset' : carrier ⊆ S
  /-- The top element `⊤` belongs to the chain. -/
  top_mem' : ⊤ ∈ carrier
  /-- The elements of the chain are pairwise comparable under `≤`. -/
  isChain' : IsChain (· ≤ ·) (carrier : Set α)

namespace TopChain

section Basic

variable {α : Type*} [PartialOrder α] [OrderTop α] {S : Finset α}

instance instDecidableEq [DecidableEq α] : DecidableEq (TopChain S) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.carrier = C₂.carrier) TopChain.ext_iff.symm

instance instFintype [DecidableEq α] [DecidableRel (· ≤ · : α → α → Prop)] :
    Fintype (TopChain S) :=
  Fintype.ofEquiv
    {C : S.powerset // ⊤ ∈ C.val ∧ ∀ x ∈ C.val, ∀ y ∈ C.val, x ≤ y ∨ y ≤ x}
    { toFun := fun C ↦ ⟨C.val.val, Finset.mem_powerset.mp C.val.property, C.property.1,
        fun _ hx _ hy _ ↦ C.property.2 _ hx _ hy⟩
      invFun := fun C ↦ ⟨⟨C.carrier, Finset.mem_powerset.mpr C.subset'⟩,
        C.top_mem', fun _ hx _ hy ↦ C.isChain'.total hx hy⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Inclusion of `C.carrier` in `S`. -/
lemma subset (C : TopChain S) : C.carrier ⊆ S := C.subset'

/-- Membership of `⊤` in `C.carrier`. -/
@[simp] lemma top_mem (C : TopChain S) : ⊤ ∈ C.carrier := C.top_mem'

/-- Nonemptiness of `C.carrier`. -/
lemma nonempty (C : TopChain S) : C.carrier.Nonempty := ⟨⊤, C.top_mem⟩

/-- Chain property of `C.carrier`. -/
lemma isChain (C : TopChain S) : IsChain (· ≤ ·) (C.carrier : Set α) := C.isChain'

/-- Pairwise comparability of elements in `C.carrier`. -/
lemma le_or_le (C : TopChain S) {x y : α} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    x ≤ y ∨ y ≤ x :=
  C.isChain.total hx hy

/-- Every nonempty sub-finset `T ⊆ C.carrier` has a unique minimum element in `T`. -/
lemma exists_least (C : TopChain S) {T : Finset α} (hTS : T ⊆ C.carrier) (hT : T.Nonempty) :
    ∃ m ∈ T, ∀ x ∈ T, m ≤ x := by
  obtain ⟨m, hmT, hmmin⟩ := Finset.exists_minimal hT
  refine ⟨m, hmT, fun x hxT ↦ ?_⟩
  rcases C.le_or_le (hTS hmT) (hTS hxT) with hmx | hxm
  · exact hmx
  · exact hmmin hxT hxm

/-- Every nonempty sub-finset `T ⊆ C.carrier` has a unique maximum element in `T`. -/
lemma exists_greatest (C : TopChain S) {T : Finset α} (hTS : T ⊆ C.carrier) (hT : T.Nonempty) :
    ∃ M ∈ T, ∀ x ∈ T, x ≤ M := by
  obtain ⟨M, hmT, hmmax⟩ := Finset.exists_maximal hT
  refine ⟨M, hmT, fun x hxT ↦ ?_⟩
  rcases C.le_or_le (hTS hxT) (hTS hmT) with hxM | hMx
  · exact hxM
  · exact hmmax hxT hMx

/-- The trivial singleton chain `{⊤}` when `⊤ ∈ S`. -/
@[expose] def singletonTop (hTop : ⊤ ∈ S) : TopChain S where
  carrier := {⊤}
  subset' := Finset.singleton_subset_iff.mpr hTop
  top_mem' := Finset.mem_singleton_self ⊤
  isChain' := by
    intro x hx y hy hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact False.elim (hne (hx.trans hy.symm))

/-- Carrier of `TopChain.singletonTop`. -/
@[simp] lemma carrier_singletonTop (hTop : ⊤ ∈ S) :
    (singletonTop hTop).carrier = {⊤} :=
  rfl

/-- A top-ended chain equals `singletonTop hTop` iff its carrier has cardinality `1`. -/
lemma eq_singletonTop_iff_card_eq_one (hTop : ⊤ ∈ S) (C : TopChain S) :
    C = singletonTop hTop ↔ C.carrier.card = 1 := by
  constructor
  · rintro rfl; rfl
  · intro hcard
    ext x
    rw [carrier_singletonTop, Finset.mem_singleton]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have htop : ⊤ = y := Finset.mem_singleton.mp (hy ▸ C.top_mem)
    rw [hy, ← htop, Finset.mem_singleton]

/-- Whenever `C ≠ singletonTop hTop`, removing `⊤` leaves a nonempty chain with a maximum element
strictly below `⊤`. -/
lemma exists_max_lt_top (hTop : ⊤ ∈ S) {C : TopChain S} (hC : C ≠ singletonTop hTop) :
    ∃ K ∈ C.carrier, K < ⊤ ∧ ∀ H ∈ C.carrier, H < ⊤ → H ≤ K := by
  classical
  have hne : (C.carrier.erase ⊤).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hC
    ext x
    rw [carrier_singletonTop, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxtop
      have : x ∈ C.carrier.erase ⊤ := Finset.mem_erase.mpr ⟨hxtop, hx⟩
      rw [hempty] at this
      exact Finset.notMem_empty x this
    · rintro rfl; exact C.top_mem
  obtain ⟨K, hKerase, hKmax⟩ := C.exists_greatest (Finset.erase_subset ⊤ C.carrier) hne
  obtain ⟨hKne, hKC⟩ := Finset.mem_erase.mp hKerase
  refine ⟨K, hKC, lt_top_iff_ne_top.mpr hKne, fun H hHC hHlt ↦ ?_⟩
  exact hKmax H (Finset.mem_erase.mpr ⟨ne_of_lt hHlt, hHC⟩)

end Basic

end TopChain

namespace Subgroup

/-- Finite set $SG(G)$ of all subgroups of a finite group `G`. -/
@[expose] noncomputable def allSubgroups (G : Type*) [Group G] [Finite G] : Finset (Subgroup G) :=
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  (Fintype.ofFinite (Subgroup G)).elems

/-- Every subgroup of a finite group `G` belongs to `Subgroup.allSubgroups G`. -/
@[simp] lemma mem_allSubgroups {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    H ∈ allSubgroups G := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact (Fintype.ofFinite (Subgroup G)).complete H

/-- Finite set $SG_n(G)$ of all normal subgroups of a finite group `G`. -/
@[expose] noncomputable def allNormalSubgroups (G : Type*) [Group G] [Finite G] :
    Finset (Subgroup G) := by
  classical exact (allSubgroups G).filter (fun H ↦ H.Normal)

/-- Membership in `Subgroup.allNormalSubgroups G` holds iff `H.Normal`. -/
@[simp] lemma mem_allNormalSubgroups {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    H ∈ allNormalSubgroups G ↔ H.Normal := by
  classical
  simp [allNormalSubgroups]

/-- `⊤` belongs to `Subgroup.allNormalSubgroups G`. -/
lemma top_mem_allNormalSubgroups {G : Type*} [Group G] [Finite G] :
    (⊤ : Subgroup G) ∈ allNormalSubgroups G :=
  (mem_allNormalSubgroups ⊤).mpr inferInstance

end Subgroup

section VolfBijection

section FiniteGroupChains

variable {G : Type*} [Group G] [Finite G]

/-- Principal level-cut chain `{μ.principalCut g | g : G}` attached to a fuzzy subgroup `μ`. -/
@[expose] noncomputable def FuzzySubgroup.toTopChain (μ : FuzzySubgroup G) :
    TopChain (Subgroup.allSubgroups G) where
  carrier := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    exact Finset.univ.image μ.principalCut
  subset' H _ := Subgroup.mem_allSubgroups H
  top_mem' := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    obtain ⟨gmin, _, hgmin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset G) μ ⟨1, Finset.mem_univ 1⟩
    refine Finset.mem_image.mpr ⟨gmin, Finset.mem_univ gmin, ?_⟩
    ext x
    simp only [FuzzySubgroup.mem_principalCut, Subgroup.mem_top, iff_true]
    exact hgmin x (Finset.mem_univ x)
  isChain' := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    intro H₁ hH₁ H₂ hH₂ _
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₁) with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₂) with ⟨g₂, _, rfl⟩
    rcases le_total (μ g₁) (μ g₂) with hle | hle
    · right; exact FuzzySubgroup.principalCut_le_iff.mpr hle
    · left; exact FuzzySubgroup.principalCut_le_iff.mpr hle

/-- Membership characterization for `FuzzySubgroup.toTopChain`. -/
@[simp] lemma FuzzySubgroup.mem_toTopChain {μ : FuzzySubgroup G} {H : Subgroup G} :
    H ∈ μ.toTopChain.carrier ↔ ∃ g : G, μ.principalCut g = H := by
  classical
  simp [FuzzySubgroup.toTopChain]

/-- `FuzzySubgroup.toTopChain` is invariant under `FuzzySubgroup.ChainEquiv`. -/
lemma FuzzySubgroup.toTopChain_congr {μ ν : FuzzySubgroup G} (h : ChainEquiv μ ν) :
    μ.toTopChain = ν.toTopChain := by
  ext H
  simp only [mem_toTopChain]
  have hcut := chainEquiv_iff_principalCut_eq.mp h
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g, (hcut g).symm⟩
  · rintro ⟨g, rfl⟩; exact ⟨g, hcut g⟩

/-- `FuzzySubgroup.toTopChain` is injective modulo `FuzzySubgroup.ChainEquiv`. -/
lemma FuzzySubgroup.chainEquiv_of_toTopChain_eq {μ ν : FuzzySubgroup G}
    (h : μ.toTopChain = ν.toTopChain) : ChainEquiv μ ν := by
  rw [chainEquiv_iff_principalCut_eq]
  intro z
  have hmem₁ : ν.principalCut z ∈ μ.toTopChain.carrier := by
    rw [h]; exact mem_toTopChain.mpr ⟨z, rfl⟩
  have hmem₂ : μ.principalCut z ∈ ν.toTopChain.carrier := by
    rw [← h]; exact mem_toTopChain.mpr ⟨z, rfl⟩
  rcases mem_toTopChain.mp hmem₁ with ⟨g₁, hg₁⟩
  rcases mem_toTopChain.mp hmem₂ with ⟨g₂, hg₂⟩
  have hle₁ : μ.principalCut z ≤ ν.principalCut z := by
    rw [← hg₁, principalCut_le_iff, ← mem_principalCut, hg₁, mem_principalCut]
  have hle₂ : ν.principalCut z ≤ μ.principalCut z := by
    rw [← hg₂, principalCut_le_iff, ← mem_principalCut, hg₂, mem_principalCut]
  exact le_antisymm hle₁ hle₂

end FiniteGroupChains

section ChainConstruction

variable {G : Type*} [Group G]

private noncomputable def minContainingSubgroup {S : Finset (Subgroup G)} (C : TopChain S)
    (x : G) : Subgroup G := by
  classical
  exact Classical.choose <|
    C.exists_least (Finset.filter_subset (fun H : Subgroup G ↦ x ∈ H) C.carrier)
      ⟨⊤, Finset.mem_filter.mpr ⟨C.top_mem, Subgroup.mem_top x⟩⟩

private lemma minContainingSubgroup_spec {S : Finset (Subgroup G)} (C : TopChain S) (x : G) :
    minContainingSubgroup C x ∈ C.carrier ∧ x ∈ minContainingSubgroup C x ∧
      ∀ H ∈ C.carrier, x ∈ H → minContainingSubgroup C x ≤ H := by
  classical
  have h := Classical.choose_spec <|
    C.exists_least (Finset.filter_subset (fun H : Subgroup G ↦ x ∈ H) C.carrier)
      ⟨⊤, Finset.mem_filter.mpr ⟨C.top_mem, Subgroup.mem_top x⟩⟩
  rw [Finset.mem_filter] at h
  refine ⟨h.1.1, h.1.2, fun H hHC hxH ↦ h.2 H (Finset.mem_filter.mpr ⟨hHC, hxH⟩)⟩

private lemma mem_minContainingSubgroup_iff {S : Finset (Subgroup G)} (C : TopChain S)
    (g x : G) [DecidablePred (fun H : Subgroup G ↦ g ∈ H)]
    [DecidablePred (fun H : Subgroup G ↦ x ∈ H)] :
    x ∈ minContainingSubgroup C g ↔
      (C.carrier.filter (fun H : Subgroup G ↦ g ∈ H)).card ≤
        (C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card := by
  classical
  obtain ⟨hgC, hgg, hgmin⟩ := minContainingSubgroup_spec C g
  obtain ⟨hxC, hxx, hxmin⟩ := minContainingSubgroup_spec C x
  have hsub_g : C.carrier.filter (fun H : Subgroup G ↦ g ∈ H) =
      C.carrier.filter (fun H : Subgroup G ↦ minContainingSubgroup C g ≤ H) := by
    ext H
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hHC, hgH⟩ ↦ ⟨hHC, hgmin H hHC hgH⟩, fun ⟨hHC, hle⟩ ↦ ⟨hHC, hle hgg⟩⟩
  have hsub_x : C.carrier.filter (fun H : Subgroup G ↦ x ∈ H) =
      C.carrier.filter (fun H : Subgroup G ↦ minContainingSubgroup C x ≤ H) := by
    ext H
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hHC, hxH⟩ ↦ ⟨hHC, hxmin H hHC hxH⟩, fun ⟨hHC, hle⟩ ↦ ⟨hHC, hle hxx⟩⟩
  rw [Finset.filter_congr_decidable,
    Finset.filter_congr_decidable (p := fun H : Subgroup G ↦ x ∈ H), hsub_g, hsub_x]
  constructor
  · intro hxm
    have hle : minContainingSubgroup C x ≤ minContainingSubgroup C g := hxmin _ hgC hxm
    exact Finset.card_le_card (fun H hH ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).1, hle.trans (Finset.mem_filter.mp hH).2⟩)
  · intro hcard
    rcases C.le_or_le hxC hgC with hle | hle
    · exact hle hxx
    · by_contra hnot
      have hne : minContainingSubgroup C g ≠ minContainingSubgroup C x :=
        fun heq ↦ hnot (heq ▸ hxx)
      have hlt : minContainingSubgroup C g < minContainingSubgroup C x :=
        lt_of_le_of_ne hle hne
      have hssub :
          C.carrier.filter (fun H : Subgroup G ↦ minContainingSubgroup C x ≤ H) ⊂
            C.carrier.filter (fun H : Subgroup G ↦ minContainingSubgroup C g ≤ H) := by
        rw [Finset.ssubset_iff_of_subset (fun H hH ↦
          Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hH).1, hle.trans (Finset.mem_filter.mp hH).2⟩)]
        refine ⟨minContainingSubgroup C g, Finset.mem_filter.mpr ⟨hgC, le_rfl⟩, ?_⟩
        rw [Finset.mem_filter]
        rintro ⟨_, hbad⟩
        exact not_le_of_gt hlt hbad
      exact not_lt_of_ge hcard (Finset.card_lt_card hssub)

/-- Canonical normalized fuzzy subgroup constructed from a top-ended chain of subgroups `C` by
`μ x = #{H ∈ C | x ∈ H} / #C`. -/
@[expose] noncomputable def FuzzySubgroup.ofTopChain {S : Finset (Subgroup G)} (C : TopChain S) :
    FuzzySubgroup G where
  memGrade x := by
    classical
    refine ⟨((C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card : ℝ) / C.carrier.card, ?_, ?_⟩
    · positivity
    · have hpos : (0 : ℝ) < C.carrier.card := Nat.cast_pos.mpr C.nonempty.card_pos
      rw [div_le_one hpos, Nat.cast_le]
      exact Finset.card_filter_le _ _
  min_le_mul' x y := by
    classical
    obtain ⟨hxC, hxx, _⟩ := minContainingSubgroup_spec C x
    obtain ⟨hyC, hyy, _⟩ := minContainingSubgroup_spec C y
    rw [← Subtype.coe_le_coe]
    have hpos : (0 : ℝ) < C.carrier.card := Nat.cast_pos.mpr C.nonempty.card_pos
    rcases C.le_or_le hxC hyC with hxy | hyx
    · have hmem : x * y ∈ minContainingSubgroup C y :=
        (minContainingSubgroup C y).mul_mem (hxy hxx) hyy
      have hcard :
          (C.carrier.filter (fun H : Subgroup G ↦ y ∈ H)).card ≤
            (C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H)).card :=
        (mem_minContainingSubgroup_iff C y (x * y)).mp hmem
      exact min_le_of_right_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hpos.le)
    · have hmem : x * y ∈ minContainingSubgroup C x :=
        (minContainingSubgroup C x).mul_mem hxx (hyx hyy)
      have hcard :
          (C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card ≤
            (C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H)).card :=
        (mem_minContainingSubgroup_iff C x (x * y)).mp hmem
      exact min_le_of_left_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hpos.le)
  le_inv' x := by
    classical
    have heq :
        C.carrier.filter (fun H : Subgroup G ↦ x ∈ H) =
          C.carrier.filter (fun H : Subgroup G ↦ x⁻¹ ∈ H) := by
      ext H
      simp only [Finset.mem_filter, Subgroup.inv_mem_iff]
    simp only [heq, le_rfl]

/-- `FuzzySubgroup.ofTopChain C` is normalized: `(FuzzySubgroup.ofTopChain C) 1 = 1`. -/
@[simp] lemma FuzzySubgroup.ofTopChain_one {S : Finset (Subgroup G)} (C : TopChain S) :
    FuzzySubgroup.ofTopChain C 1 = 1 := by
  classical
  ext
  have hfilt : C.carrier.filter (fun H : Subgroup G ↦ (1 : G) ∈ H) = C.carrier :=
    Finset.filter_true_of_mem (fun H _ ↦ H.one_mem)
  have hne : (C.carrier.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr C.nonempty.card_ne_zero
  change ((C.carrier.filter (fun H : Subgroup G ↦ (1 : G) ∈ H)).card : ℝ) / C.carrier.card = 1
  rw [hfilt, div_self hne]

/-- Every element `x : G` has strictly positive membership grade under
`FuzzySubgroup.ofTopChain C`. -/
lemma FuzzySubgroup.ofTopChain_pos {S : Finset (Subgroup G)} (C : TopChain S) (x : G) :
    0 < FuzzySubgroup.ofTopChain C x := by
  classical
  rw [← Subtype.coe_lt_coe]
  have h1 : 0 < (C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card :=
    Finset.card_pos.mpr ⟨⊤, Finset.mem_filter.mpr ⟨C.top_mem, Subgroup.mem_top x⟩⟩
  have h2 : 0 < C.carrier.card := C.nonempty.card_pos
  exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)

/-- Right-inverse property: `(FuzzySubgroup.ofTopChain C).toTopChain.carrier = C.carrier`. -/
lemma FuzzySubgroup.carrier_toTopChain_ofTopChain [Finite G] {S : Finset (Subgroup G)}
    (C : TopChain S) :
    (FuzzySubgroup.ofTopChain C).toTopChain.carrier = C.carrier := by
  classical
  have hpos : (0 : ℝ) < C.carrier.card := Nat.cast_pos.mpr C.nonempty.card_pos
  have hcut : ∀ g : G, (FuzzySubgroup.ofTopChain C).principalCut g = minContainingSubgroup C g := by
    intro g
    ext x
    rw [mem_principalCut, ← Subtype.coe_le_coe]
    change
      ((C.carrier.filter (fun H : Subgroup G ↦ g ∈ H)).card : ℝ) / C.carrier.card ≤
        ((C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card : ℝ) / C.carrier.card ↔
      x ∈ minContainingSubgroup C g
    rw [div_le_div_iff_of_pos_right hpos, Nat.cast_le, ← mem_minContainingSubgroup_iff C g x]
  ext K
  rw [mem_toTopChain]
  constructor
  · rintro ⟨g, rfl⟩
    rw [hcut g]
    exact (minContainingSubgroup_spec C g).1
  · intro hKC
    by_cases hmin : ∃ H ∈ C.carrier, H < K
    · obtain ⟨K', hK'erase, hK'max⟩ :=
        C.exists_greatest (Finset.filter_subset (fun H : Subgroup G ↦ H < K) C.carrier) (by
          rcases hmin with ⟨H, hHC, hHK⟩
          exact ⟨H, Finset.mem_filter.mpr ⟨hHC, hHK⟩⟩)
      obtain ⟨hK'C, hK'lt⟩ := Finset.mem_filter.mp hK'erase
      have hnotle : ¬ (K ≤ K') := not_le_of_gt hK'lt
      rw [not_le_iff_exists_mem_notMem] at hnotle
      obtain ⟨g, hgK, hgK'⟩ := hnotle
      refine ⟨g, ?_⟩
      rw [hcut g]
      obtain ⟨hgC, hgg, hgmin⟩ := minContainingSubgroup_spec C g
      apply le_antisymm (hgmin K hKC hgK)
      by_contra hnot
      rcases C.le_or_le hKC hgC with hle | hle
      · exact hnot hle
      · have hlt : minContainingSubgroup C g < K :=
          lt_of_le_of_ne hle (fun h ↦ hnot (le_of_eq h.symm))
        have hleK' := hK'max _ (Finset.mem_filter.mpr ⟨hgC, hlt⟩)
        exact hgK' (hleK' hgg)
    · push Not at hmin
      refine ⟨1, ?_⟩
      rw [hcut 1]
      obtain ⟨h1C, _, h1min⟩ := minContainingSubgroup_spec C 1
      refine le_antisymm (h1min K hKC K.one_mem) ?_
      rcases C.le_or_le hKC h1C with hle | hle
      · exact hle
      · by_contra hnot
        exact hmin (minContainingSubgroup C 1) h1C
          (lt_of_le_of_ne hle (fun h ↦ hnot (le_of_eq h.symm)))

end ChainConstruction

/-- Volf's bijection between Tărnăuceanu–Bentea equivalence classes of fuzzy subgroups of `G` and
top-ended chains of subgroups of `G`. -/
@[expose] noncomputable def FuzzySubgroup.quotientChainEquivTopChain (G : Type*) [Group G]
    [Finite G] :
    Quotient (FuzzySubgroup.chainSetoid G) ≃ TopChain (Subgroup.allSubgroups G) where
  toFun := Quotient.lift FuzzySubgroup.toTopChain (fun _ _ h ↦ FuzzySubgroup.toTopChain_congr h)
  invFun C := Quotient.mk (FuzzySubgroup.chainSetoid G) (FuzzySubgroup.ofTopChain C)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h μ =>
      apply Quotient.sound
      apply FuzzySubgroup.chainEquiv_of_toTopChain_eq
      ext H
      exact (FuzzySubgroup.carrier_toTopChain_ofTopChain μ.toTopChain).symm ▸ Iff.rfl
  right_inv C := by
    ext H
    exact (FuzzySubgroup.carrier_toTopChain_ofTopChain C).symm ▸ Iff.rfl

@[simp] lemma FuzzySubgroup.quotientChainEquivTopChain_mk {G : Type*} [Group G] [Finite G]
    (μ : FuzzySubgroup G) :
    FuzzySubgroup.quotientChainEquivTopChain G
        (Quotient.mk (FuzzySubgroup.chainSetoid G) μ) =
      μ.toTopChain :=
  rfl

@[simp] lemma FuzzySubgroup.quotientChainEquivTopChain_symm_apply {G : Type*} [Group G] [Finite G]
    (C : TopChain (Subgroup.allSubgroups G)) :
    (FuzzySubgroup.quotientChainEquivTopChain G).symm C =
      Quotient.mk (FuzzySubgroup.chainSetoid G) (FuzzySubgroup.ofTopChain C) :=
  rfl

section NormalChainConstruction

variable {G : Type*} [Group G]

private lemma normal_mul_comm_iff {H : Subgroup G} (hN : H.Normal) (x y : G) :
    x * y ∈ H ↔ y * x ∈ H :=
  ⟨fun h ↦ by simpa [mul_assoc] using hN.conj_mem (x * y) h x⁻¹,
   fun h ↦ by simpa [mul_assoc] using hN.conj_mem (y * x) h y⁻¹⟩

/-- For a top-ended chain of normal subgroups, `FuzzySubgroup.ofTopChain` is a normal fuzzy
subgroup of `G`. -/
@[expose] noncomputable def NormalFuzzySubgroup.ofTopChain [Finite G]
    (C : TopChain (Subgroup.allNormalSubgroups G)) : NormalFuzzySubgroup G where
  toFuzzySubgroup := FuzzySubgroup.ofTopChain C
  mul_comm' x y := by
    classical
    ext
    have heq :
        C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H) =
          C.carrier.filter (fun H : Subgroup G ↦ y * x ∈ H) := by
      ext H
      simp only [Finset.mem_filter]
      refine and_congr_right (fun hHC ↦ ?_)
      exact normal_mul_comm_iff ((Subgroup.mem_allNormalSubgroups H).mp (C.subset hHC)) x y
    change
      ((C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H)).card : ℝ) / C.carrier.card =
        ((C.carrier.filter (fun H : Subgroup G ↦ y * x ∈ H)).card : ℝ) / C.carrier.card
    rw [heq]

@[simp] private lemma NormalFuzzySubgroup.coe_ofTopChain [Finite G]
    (C : TopChain (Subgroup.allNormalSubgroups G)) :
    (NormalFuzzySubgroup.ofTopChain C).toFuzzySubgroup = FuzzySubgroup.ofTopChain C :=
  rfl

private lemma NormalFuzzySubgroup.ofTopChain_one [Finite G]
    (C : TopChain (Subgroup.allNormalSubgroups G)) :
    NormalFuzzySubgroup.ofTopChain C 1 = 1 :=
  FuzzySubgroup.ofTopChain_one C

/-- Principal normal level-cut chain attached to a normal fuzzy subgroup `μ`. -/
@[expose] noncomputable def NormalFuzzySubgroup.toTopChain [Finite G] (μ : NormalFuzzySubgroup G) :
    TopChain (Subgroup.allNormalSubgroups G) where
  carrier := μ.toFuzzySubgroup.toTopChain.carrier
  subset' H hH := by
    rcases FuzzySubgroup.mem_toTopChain.mp hH with ⟨g, rfl⟩
    exact (Subgroup.mem_allNormalSubgroups _).mpr
      (μ.alphaCut_normal (μ g) (μ.toFuzzySubgroup.apply_le_one g))
  top_mem' := μ.toFuzzySubgroup.toTopChain.top_mem
  isChain' := μ.toFuzzySubgroup.toTopChain.isChain

/-- Membership characterization for `NormalFuzzySubgroup.toTopChain`. -/
@[simp] lemma NormalFuzzySubgroup.mem_toTopChain [Finite G] {μ : NormalFuzzySubgroup G}
    {H : Subgroup G} :
    H ∈ μ.toTopChain.carrier ↔ ∃ g : G, μ.toFuzzySubgroup.principalCut g = H :=
  FuzzySubgroup.mem_toTopChain

end NormalChainConstruction

/-- Volf's bijection between Tărnăuceanu–Bentea equivalence classes of normal fuzzy subgroups of `G`
and top-ended chains of normal subgroups of `G`. -/
@[expose] noncomputable def NormalFuzzySubgroup.quotientChainEquivTopChain (G : Type*) [Group G]
    [Finite G] :
    Quotient (NormalFuzzySubgroup.chainSetoid G) ≃
      TopChain (Subgroup.allNormalSubgroups G) where
  toFun := Quotient.lift NormalFuzzySubgroup.toTopChain (fun μ ν h ↦ by
    ext H
    exact (congrArg (fun C ↦ H ∈ C.carrier) (FuzzySubgroup.toTopChain_congr h)).to_iff)
  invFun C := Quotient.mk (NormalFuzzySubgroup.chainSetoid G) (NormalFuzzySubgroup.ofTopChain C)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h μ =>
      apply Quotient.sound
      change FuzzySubgroup.ChainEquiv
        (FuzzySubgroup.ofTopChain μ.toTopChain) μ.toFuzzySubgroup
      apply FuzzySubgroup.chainEquiv_of_toTopChain_eq
      ext H
      exact (FuzzySubgroup.carrier_toTopChain_ofTopChain μ.toTopChain).symm ▸ Iff.rfl
  right_inv C := by
    ext H
    exact (FuzzySubgroup.carrier_toTopChain_ofTopChain C).symm ▸ Iff.rfl

@[simp] lemma NormalFuzzySubgroup.quotientChainEquivTopChain_mk {G : Type*} [Group G] [Finite G]
    (μ : NormalFuzzySubgroup G) :
    NormalFuzzySubgroup.quotientChainEquivTopChain G
        (Quotient.mk (NormalFuzzySubgroup.chainSetoid G) μ) =
      μ.toTopChain :=
  rfl

@[simp] lemma NormalFuzzySubgroup.quotientChainEquivTopChain_symm_apply {G : Type*} [Group G]
    [Finite G] (C : TopChain (Subgroup.allNormalSubgroups G)) :
    (NormalFuzzySubgroup.quotientChainEquivTopChain G).symm C =
      Quotient.mk (NormalFuzzySubgroup.chainSetoid G) (NormalFuzzySubgroup.ofTopChain C) :=
  rfl

end VolfBijection

/-! ### 3. Murali–Makamba $2N - 1$ Support-Refinement Identity -/

section MuraliMakamba

section MuraliHelpers

variable {G : Type*} [Group G]

private noncomputable def FuzzySubgroup.ofTopChainZero {S : Finset (Subgroup G)}
    (C : TopChain S) : FuzzySubgroup G where
  memGrade x := by
    classical
    by_cases hsingle : C.carrier.card ≤ 1
    · exact 1
    · refine ⟨(((C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card - 1 : ℕ) : ℝ) /
        ((C.carrier.card - 1 : ℕ) : ℝ), ?_, ?_⟩
      · positivity
      · have hpos : (0 : ℝ) < (C.carrier.card - 1 : ℕ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt (lt_of_not_ge hsingle))
        rw [div_le_one hpos, Nat.cast_le]
        exact Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1
  min_le_mul' x y := by
    classical
    by_cases hsingle : C.carrier.card ≤ 1
    · simp [hsingle]
    · simp only [hsingle, ↓reduceDIte]
      obtain ⟨hxC, hxx, _⟩ := minContainingSubgroup_spec C x
      obtain ⟨hyC, hyy, _⟩ := minContainingSubgroup_spec C y
      rw [← Subtype.coe_le_coe]
      have hpos : (0 : ℝ) < (C.carrier.card - 1 : ℕ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (lt_of_not_ge hsingle))
      rcases C.le_or_le hxC hyC with hxy | hyx
      · have hcard :
            (C.carrier.filter (fun H : Subgroup G ↦ y ∈ H)).card ≤
              (C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H)).card :=
          (mem_minContainingSubgroup_iff C y (x * y)).mp
            ((minContainingSubgroup C y).mul_mem (hxy hxx) hyy)
        exact min_le_of_right_le
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hcard 1)) hpos.le)
      · have hcard :
            (C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card ≤
              (C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H)).card :=
          (mem_minContainingSubgroup_iff C x (x * y)).mp
            ((minContainingSubgroup C x).mul_mem hxx (hyx hyy))
        exact min_le_of_left_le
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hcard 1)) hpos.le)
  le_inv' x := by
    classical
    by_cases hsingle : C.carrier.card ≤ 1
    · simp [hsingle]
    · have heq :
          C.carrier.filter (fun H : Subgroup G ↦ x ∈ H) =
            C.carrier.filter (fun H : Subgroup G ↦ x⁻¹ ∈ H) := by
        ext H; simp only [Finset.mem_filter, Subgroup.inv_mem_iff]
      simp [hsingle, heq]

private lemma FuzzySubgroup.ofTopChainZero_one {S : Finset (Subgroup G)} (C : TopChain S) :
    FuzzySubgroup.ofTopChainZero C 1 = 1 := by
  classical
  by_cases hsingle : C.carrier.card ≤ 1
  · ext; simp [FuzzySubgroup.ofTopChainZero, hsingle]
  · ext
    have hfilt : C.carrier.filter (fun H : Subgroup G ↦ (1 : G) ∈ H) = C.carrier :=
      Finset.filter_true_of_mem (fun H _ ↦ H.one_mem)
    have hne : ((C.carrier.card - 1 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_not_ge hsingle)))
    simp only [FuzzySubgroup.ofTopChainZero, hsingle, ↓reduceDIte, hfilt]
    exact div_self hne

private lemma FuzzySubgroup.chainEquiv_ofTopChainZero {S : Finset (Subgroup G)}
    (hTop : ⊤ ∈ S) {C : TopChain S} (hC : C ≠ TopChain.singletonTop hTop) :
    FuzzySubgroup.ChainEquiv (FuzzySubgroup.ofTopChainZero C) (FuzzySubgroup.ofTopChain C) := by
  classical
  have hnotle : ¬ (C.carrier.card ≤ 1) := by
    intro hle
    exact hC ((C.eq_singletonTop_iff_card_eq_one hTop).mpr (le_antisymm hle C.nonempty.card_pos))
  have hpos₁ : (0 : ℝ) < (C.carrier.card - 1 : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (lt_of_not_ge hnotle))
  have hpos₂ : (0 : ℝ) < C.carrier.card := Nat.cast_pos.mpr C.nonempty.card_pos
  intro x y
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe]
  simp only [FuzzySubgroup.ofTopChainZero, hnotle, ↓reduceDIte, FuzzySubgroup.ofTopChain]
  rw [div_lt_div_iff_of_pos_right hpos₁, div_lt_div_iff_of_pos_right hpos₂,
    Nat.cast_lt, Nat.cast_lt]
  have hx1 : 1 ≤ (C.carrier.filter (fun H : Subgroup G ↦ x ∈ H)).card :=
    Finset.card_pos.mpr ⟨⊤, Finset.mem_filter.mpr ⟨C.top_mem, Subgroup.mem_top x⟩⟩
  have hy1 : 1 ≤ (C.carrier.filter (fun H : Subgroup G ↦ y ∈ H)).card :=
    Finset.card_pos.mpr ⟨⊤, Finset.mem_filter.mpr ⟨C.top_mem, Subgroup.mem_top y⟩⟩
  omega

private lemma FuzzySubgroup.support_ofTopChainZero_ne_univ {S : Finset (Subgroup G)}
    (hTop : ⊤ ∈ S) {C : TopChain S} (hC : C ≠ TopChain.singletonTop hTop) :
    {x : G | 0 < FuzzySubgroup.ofTopChainZero C x} ≠ Set.univ := by
  classical
  obtain ⟨K, hKC, hKlt, hKmax⟩ := C.exists_max_lt_top hTop hC
  have hnot : ¬ (⊤ ≤ K) := not_le_of_gt hKlt
  rw [not_le_iff_exists_mem_notMem] at hnot
  obtain ⟨x, _, hxK⟩ := hnot
  have hfilt : C.carrier.filter (fun H : Subgroup G ↦ x ∈ H) = {⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hHC, hxH⟩
      by_contra hHtop
      have hHle : H ≤ K := hKmax H hHC (lt_top_iff_ne_top.mpr hHtop)
      exact hxK (hHle hxH)
    · rintro rfl
      exact ⟨C.top_mem, Subgroup.mem_top x⟩
  have hnotle : ¬ (C.carrier.card ≤ 1) := by
    intro hle
    exact hC ((C.eq_singletonTop_iff_card_eq_one hTop).mpr (le_antisymm hle C.nonempty.card_pos))
  have hxzero : FuzzySubgroup.ofTopChainZero C x = 0 := by
    ext
    simp [FuzzySubgroup.ofTopChainZero, hnotle, hfilt]
  intro huniv
  have hxpos : 0 < FuzzySubgroup.ofTopChainZero C x := by
    change x ∈ {y : G | 0 < FuzzySubgroup.ofTopChainZero C y}
    rw [huniv]
    exact Set.mem_univ x
  rw [hxzero] at hxpos
  exact lt_irrefl _ hxpos

private lemma FuzzySubgroup.support_of_singletonTop [Finite G]
    {μ : FuzzySubgroup.Normalized G}
    (hC : μ.val.toTopChain = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤)) :
    {x : G | 0 < μ.val x} = Set.univ := by
  ext x
  rw [Set.mem_ofPred_eq]
  simp only [Set.mem_univ, iff_true]
  have hmem : μ.val.principalCut 1 ∈ μ.val.toTopChain.carrier :=
    FuzzySubgroup.mem_toTopChain.mpr ⟨1, rfl⟩
  rw [hC, TopChain.carrier_singletonTop, Finset.mem_singleton] at hmem
  have hle : μ.val 1 ≤ μ.val x := by
    change x ∈ μ.val.principalCut 1
    rw [hmem]
    exact Subgroup.mem_top x
  rw [μ.property] at hle
  exact lt_of_lt_of_le zero_lt_one hle

private lemma FuzzySubgroup.support_eq_univ_or_max_proper [Finite G]
    {μ : FuzzySubgroup.Normalized G}
    (hC : μ.val.toTopChain ≠ TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤)) :
    ∃ K ∈ μ.val.toTopChain.carrier, K < ⊤ ∧
      (∀ H ∈ μ.val.toTopChain.carrier, H < ⊤ → H ≤ K) ∧
      ({x : G | 0 < μ.val x} = Set.univ ∨ {x : G | 0 < μ.val x} = (K : Set G)) := by
  obtain ⟨K, hKC, hKlt, hKmax⟩ :=
    μ.val.toTopChain.exists_max_lt_top (Subgroup.mem_allSubgroups ⊤) hC
  refine ⟨K, hKC, hKlt, hKmax, ?_⟩
  rcases FuzzySubgroup.mem_toTopChain.mp hKC with ⟨_, hgK⟩
  have hnot : ¬ (⊤ ≤ K) := not_le_of_gt hKlt
  rw [not_le_iff_exists_mem_notMem] at hnot
  obtain ⟨y₀, _, hy₀K⟩ := hnot
  have hy₀_cut : ∀ y : G, y ∉ K → μ.val.principalCut y = ⊤ := by
    intro y hyK
    by_contra htop
    have hle : μ.val.principalCut y ≤ K :=
      hKmax _ (FuzzySubgroup.mem_toTopChain.mpr ⟨y, rfl⟩) (lt_top_iff_ne_top.mpr htop)
    exact hyK (hle (le_rfl : μ.val y ≤ μ.val y))
  have hy₀_eq : ∀ y : G, y ∉ K → μ.val y = μ.val y₀ := by
    intro y hyK
    have h1 := hy₀_cut y hyK
    have h2 := hy₀_cut y₀ hy₀K
    have ha : μ.val y₀ ≤ μ.val y := by
      rw [← FuzzySubgroup.principalCut_le_iff, h1, h2]
    have hb : μ.val y ≤ μ.val y₀ := by
      rw [← FuzzySubgroup.principalCut_le_iff, h1, h2]
    exact le_antisymm hb ha
  have hx_pos : ∀ x ∈ K, 0 < μ.val x := by
    intro x hxK
    have hlt_cut : μ.val.principalCut x < μ.val.principalCut y₀ := by
      rw [hy₀_cut y₀ hy₀K]
      have hleK : μ.val.principalCut x ≤ K := by
        rw [← hgK, FuzzySubgroup.principalCut_le_iff]
        rw [← hgK, FuzzySubgroup.mem_principalCut] at hxK
        exact hxK
      exact lt_of_le_of_lt hleK hKlt
    rw [FuzzySubgroup.principalCut_lt_iff] at hlt_cut
    exact lt_of_le_of_lt (μ.val y₀).property.1 hlt_cut
  by_cases hy₀pos : 0 < μ.val y₀
  · left
    ext x
    rw [Set.mem_ofPred_eq]
    simp only [Set.mem_univ, iff_true]
    by_cases hxK : x ∈ K
    · exact hx_pos x hxK
    · rw [hy₀_eq x hxK]; exact hy₀pos
  · right
    ext x
    rw [Set.mem_ofPred_eq, SetLike.mem_coe]
    refine ⟨fun hxpos ↦ ?_, hx_pos x⟩
    by_contra hxK
    rw [hy₀_eq x hxK] at hxpos
    exact hy₀pos hxpos

end MuraliHelpers

private noncomputable def FuzzySubgroup.supportClassEquiv (G : Type*) [Group G] [Finite G] :
    Quotient (FuzzySubgroup.supportChainSetoid G) ≃
      {C : TopChain (Subgroup.allSubgroups G) //
          C = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤)} ⊕
        ({C : TopChain (Subgroup.allSubgroups G) //
            C ≠ TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤)} × Bool) where
  toFun := Quotient.lift
    (fun μ : FuzzySubgroup.Normalized G ↦ by
      classical
      exact if h : μ.val.toTopChain = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) then
        Sum.inl ⟨μ.val.toTopChain, h⟩
      else
        Sum.inr (⟨μ.val.toTopChain, h⟩, decide ({x : G | 0 < μ.val x} = Set.univ)))
    (fun μ ν h ↦ by
      classical
      have hchain : μ.val.toTopChain = ν.val.toTopChain := FuzzySubgroup.toTopChain_congr h.1
      by_cases h1 : μ.val.toTopChain = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤)
      · have h2 : ν.val.toTopChain = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) :=
          hchain.symm.trans h1
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 1
        exact Subtype.ext hchain
      · have h2 : ν.val.toTopChain ≠ TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) :=
          fun h' ↦ h1 (hchain.trans h')
        rw [dite_eq_right h1, dite_eq_right h2]
        simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq]
        exact ⟨hchain, by simp [h.2]⟩)
  invFun
    | Sum.inl C => Quotient.mk (FuzzySubgroup.supportChainSetoid G)
        ⟨FuzzySubgroup.ofTopChain C.val, FuzzySubgroup.ofTopChain_one C.val⟩
    | Sum.inr (C, true) => Quotient.mk (FuzzySubgroup.supportChainSetoid G)
        ⟨FuzzySubgroup.ofTopChain C.val, FuzzySubgroup.ofTopChain_one C.val⟩
    | Sum.inr (C, false) => Quotient.mk (FuzzySubgroup.supportChainSetoid G)
        ⟨FuzzySubgroup.ofTopChainZero C.val, FuzzySubgroup.ofTopChainZero_one C.val⟩
  left_inv q := by
    classical
    induction q using Quotient.inductionOn with
    | h μ =>
      have hretract : (FuzzySubgroup.ofTopChain μ.val.toTopChain).toTopChain =
          μ.val.toTopChain := by
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain μ.val.toTopChain).symm ▸ Iff.rfl
      by_cases h1 : μ.val.toTopChain = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤)
      · rw [Quotient.lift_mk, dite_eq_left h1]
        apply Quotient.sound
        refine ⟨FuzzySubgroup.chainEquiv_of_toTopChain_eq hretract, ?_⟩
        rw [FuzzySubgroup.support_of_singletonTop h1]
        ext x
        simp [FuzzySubgroup.ofTopChain_pos]
      · obtain ⟨K, hKC, hKlt, hKmax, hsupp⟩ := FuzzySubgroup.support_eq_univ_or_max_proper h1
        by_cases huniv : {x : G | 0 < μ.val x} = Set.univ
        · rw [Quotient.lift_mk, dite_eq_right h1]
          simp only [huniv, decide_true]
          apply Quotient.sound
          refine ⟨FuzzySubgroup.chainEquiv_of_toTopChain_eq hretract, ?_⟩
          rw [huniv]
          ext x
          simp [FuzzySubgroup.ofTopChain_pos]
        · rw [Quotient.lift_mk, dite_eq_right h1]
          simp only [huniv, decide_false]
          apply Quotient.sound
          have hce0 := FuzzySubgroup.chainEquiv_ofTopChainZero (Subgroup.mem_allSubgroups ⊤) h1
          have hce : FuzzySubgroup.ChainEquiv
              (FuzzySubgroup.ofTopChainZero μ.val.toTopChain) μ.val :=
            FuzzySubgroup.chainEquiv_trans hce0
              (FuzzySubgroup.chainEquiv_of_toTopChain_eq hretract)
          refine ⟨hce, ?_⟩
          rcases hsupp with huniv' | hKeq
          · exact absurd huniv' huniv
          · rw [hKeq]
            let ν₀ : FuzzySubgroup.Normalized G :=
              ⟨FuzzySubgroup.ofTopChainZero μ.val.toTopChain,
                FuzzySubgroup.ofTopChainZero_one μ.val.toTopChain⟩
            have h0norm : ν₀.val.toTopChain = μ.val.toTopChain :=
              (FuzzySubgroup.toTopChain_congr hce0).trans hretract
            obtain ⟨K', hK'C, hK'lt, hK'max, hsupp0⟩ :=
              FuzzySubgroup.support_eq_univ_or_max_proper
                (h0norm ▸ h1 : ν₀.val.toTopChain ≠
                  TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤))
            rw [h0norm] at hK'C hK'max
            have hKK' : K = K' := le_antisymm (hK'max K hKC hKlt) (hKmax K' hK'C hK'lt)
            rcases hsupp0 with huniv0 | hK'eq
            · exact absurd huniv0
                (FuzzySubgroup.support_ofTopChainZero_ne_univ (Subgroup.mem_allSubgroups ⊤) h1)
            · exact hK'eq.trans (congrArg SetLike.coe hKK'.symm)
  right_inv x := by
    classical
    rcases x with ⟨C, rfl⟩ | ⟨⟨C, hC⟩, false | true⟩
    · have htop : (FuzzySubgroup.ofTopChain
          (TopChain.singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))).toTopChain =
          TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) := by
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain
          (TopChain.singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))).symm ▸ Iff.rfl
      rw [Quotient.lift_mk, dite_eq_left htop]
      congr 1
      exact Subtype.ext htop
    · have hce0 := FuzzySubgroup.chainEquiv_ofTopChainZero (Subgroup.mem_allSubgroups ⊤) hC
      have htop : (FuzzySubgroup.ofTopChainZero C).toTopChain = C := by
        refine (FuzzySubgroup.toTopChain_congr hce0).trans ?_
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain C).symm ▸ Iff.rfl
      have hne : (FuzzySubgroup.ofTopChainZero C).toTopChain ≠
          TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) := htop.symm ▸ hC
      rw [Quotient.lift_mk, dite_eq_right hne]
      have huniv : {x : G | 0 < FuzzySubgroup.ofTopChainZero C x} ≠ Set.univ :=
        FuzzySubgroup.support_ofTopChainZero_ne_univ (Subgroup.mem_allSubgroups ⊤) hC
      refine congrArg Sum.inr (Prod.ext (Subtype.ext htop) ?_)
      change decide ({x : G | 0 < FuzzySubgroup.ofTopChainZero C x} = Set.univ) = false
      exact decide_eq_false huniv
    · have htop : (FuzzySubgroup.ofTopChain C).toTopChain = C := by
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain C).symm ▸ Iff.rfl
      have hne : (FuzzySubgroup.ofTopChain C).toTopChain ≠
          TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) := htop.symm ▸ hC
      rw [Quotient.lift_mk, dite_eq_right hne]
      have huniv : {x : G | 0 < FuzzySubgroup.ofTopChain C x} = Set.univ := by
        ext z; simp [FuzzySubgroup.ofTopChain_pos]
      refine congrArg Sum.inr (Prod.ext (Subtype.ext htop) ?_)
      change decide ({x : G | 0 < FuzzySubgroup.ofTopChain C x} = Set.univ) = true
      rw [huniv, decide_eq_true rfl]

private lemma natCard_split_sum_bool {T : Type*} [Finite T] (t₀ : T) :
    Nat.card ({x : T // x = t₀} ⊕ ({x : T // x ≠ t₀} × Bool)) = 2 * Nat.card T - 1 := by
  classical
  have _ : Fintype T := Fintype.ofFinite T
  have e : T ≃ {x : T // x = t₀} ⊕ {x : T // x ≠ t₀} :=
    { toFun := fun x ↦ if h : x = t₀ then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases h : x = t₀ <;> simp [h]
      right_inv := by
        rintro (⟨x, rfl⟩ | ⟨x, h⟩)
        · simp
        · simp [h] }
  have hcardT : Fintype.card T = 1 + Fintype.card {x : T // x ≠ t₀} := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unique]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unique, Fintype.card_prod, Fintype.card_bool]
  omega

/-- Murali–Makamba's cardinality formula: for any finite group `G`, the number of
support-equivalence classes of normalized fuzzy subgroups equals `2 * N - 1`, where `N` is the
number of Tărnăuceanu–Bentea equivalence classes of fuzzy subgroups of `G`. -/
theorem FuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one (G : Type*) [Group G] [Finite G] :
    Nat.card (Quotient (FuzzySubgroup.supportChainSetoid G)) =
      2 * Nat.card (Quotient (FuzzySubgroup.chainSetoid G)) - 1 := by
  classical
  rw [Nat.card_congr (FuzzySubgroup.supportClassEquiv G),
    Nat.card_congr (FuzzySubgroup.quotientChainEquivTopChain G)]
  exact natCard_split_sum_bool (TopChain.singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))

section NormalMuraliHelpers

variable {G : Type*} [Group G]

private noncomputable def NormalFuzzySubgroup.ofTopChainZero [Finite G]
    (C : TopChain (Subgroup.allNormalSubgroups G)) : NormalFuzzySubgroup G where
  toFuzzySubgroup := FuzzySubgroup.ofTopChainZero C
  mul_comm' x y := by
    classical
    by_cases hsingle : C.carrier.card ≤ 1
    · ext; simp [FuzzySubgroup.ofTopChainZero, hsingle]
    · ext
      have heq :
          C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H) =
            C.carrier.filter (fun H : Subgroup G ↦ y * x ∈ H) := by
        ext H
        simp only [Finset.mem_filter]
        refine and_congr_right (fun hHC ↦ ?_)
        exact normal_mul_comm_iff ((Subgroup.mem_allNormalSubgroups H).mp (C.subset hHC)) x y
      have h1 : (((FuzzySubgroup.ofTopChainZero C) (x * y) : unitInterval) : ℝ) =
          (((C.carrier.filter (fun H : Subgroup G ↦ x * y ∈ H)).card - 1 : ℕ) : ℝ) /
            ((C.carrier.card - 1 : ℕ) : ℝ) := by
        simp [FuzzySubgroup.ofTopChainZero, hsingle]
      have h2 : (((FuzzySubgroup.ofTopChainZero C) (y * x) : unitInterval) : ℝ) =
          (((C.carrier.filter (fun H : Subgroup G ↦ y * x ∈ H)).card - 1 : ℕ) : ℝ) /
            ((C.carrier.card - 1 : ℕ) : ℝ) := by
        simp [FuzzySubgroup.ofTopChainZero, hsingle]
      exact h1.trans ((congrArg (fun S : Finset (Subgroup G) ↦
        ((S.card - 1 : ℕ) : ℝ) / ((C.carrier.card - 1 : ℕ) : ℝ)) heq).trans h2.symm)

@[simp] private lemma NormalFuzzySubgroup.coe_ofTopChainZero [Finite G]
    (C : TopChain (Subgroup.allNormalSubgroups G)) :
    (NormalFuzzySubgroup.ofTopChainZero C).toFuzzySubgroup = FuzzySubgroup.ofTopChainZero C :=
  rfl

private lemma NormalFuzzySubgroup.ofTopChainZero_one [Finite G]
    (C : TopChain (Subgroup.allNormalSubgroups G)) :
    NormalFuzzySubgroup.ofTopChainZero C 1 = 1 :=
  FuzzySubgroup.ofTopChainZero_one C

end NormalMuraliHelpers

private noncomputable def NormalFuzzySubgroup.supportClassEquiv
    (G : Type*) [Group G] [Finite G] :
    Quotient (NormalFuzzySubgroup.supportChainSetoid G) ≃
      {C : TopChain (Subgroup.allNormalSubgroups G) //
          C = TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups} ⊕
        ({C : TopChain (Subgroup.allNormalSubgroups G) //
            C ≠ TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups} × Bool) where
  toFun := Quotient.lift
    (fun μ : NormalFuzzySubgroup.Normalized G ↦ by
      classical
      exact if h : μ.val.toTopChain = TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups then
        Sum.inl ⟨μ.val.toTopChain, h⟩
      else
        Sum.inr (⟨μ.val.toTopChain, h⟩, decide ({x : G | 0 < μ.val x} = Set.univ)))
    (fun μ ν h ↦ by
      classical
      have hchain : μ.val.toTopChain = ν.val.toTopChain := by
        ext H
        exact (congrArg (fun C ↦ H ∈ C.carrier) (FuzzySubgroup.toTopChain_congr h.1)).to_iff
      by_cases h1 : μ.val.toTopChain = TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups
      · have h2 : ν.val.toTopChain = TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups :=
          hchain.symm.trans h1
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 1
        exact Subtype.ext hchain
      · have h2 : ν.val.toTopChain ≠ TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups :=
          fun h' ↦ h1 (hchain.trans h')
        rw [dite_eq_right h1, dite_eq_right h2]
        simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq]
        exact ⟨hchain, by simp [h.2]⟩)
  invFun
    | Sum.inl C => Quotient.mk (NormalFuzzySubgroup.supportChainSetoid G)
        ⟨NormalFuzzySubgroup.ofTopChain C.val, NormalFuzzySubgroup.ofTopChain_one C.val⟩
    | Sum.inr (C, true) => Quotient.mk (NormalFuzzySubgroup.supportChainSetoid G)
        ⟨NormalFuzzySubgroup.ofTopChain C.val, NormalFuzzySubgroup.ofTopChain_one C.val⟩
    | Sum.inr (C, false) => Quotient.mk (NormalFuzzySubgroup.supportChainSetoid G)
        ⟨NormalFuzzySubgroup.ofTopChainZero C.val, NormalFuzzySubgroup.ofTopChainZero_one C.val⟩
  left_inv q := by
    classical
    induction q using Quotient.inductionOn with
    | h μ =>
      let μ₀ : FuzzySubgroup.Normalized G := ⟨μ.val.toFuzzySubgroup, μ.property⟩
      have hretract :
          (FuzzySubgroup.ofTopChain μ.val.toTopChain).toTopChain = μ₀.val.toTopChain := by
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain μ.val.toTopChain).symm ▸ Iff.rfl
      by_cases h1 : μ.val.toTopChain = TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups
      · have h1' : μ₀.val.toTopChain = TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) := by
          ext H
          have hmem : H ∈ μ.val.toTopChain.carrier ↔
              H ∈ (TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups).carrier :=
            (congrArg (fun C ↦ H ∈ C.carrier) h1).to_iff
          exact hmem
        rw [Quotient.lift_mk, dite_eq_left h1]
        apply Quotient.sound
        change NormalFuzzySubgroup.SupportChainEquiv _ μ
        refine ⟨FuzzySubgroup.chainEquiv_of_toTopChain_eq hretract, ?_⟩
        rw [FuzzySubgroup.support_of_singletonTop h1']
        ext x
        simp [FuzzySubgroup.ofTopChain_pos]
      · have h1' : μ₀.val.toTopChain ≠ TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤) := by
          intro h'
          apply h1
          ext H
          have hmem : H ∈ μ₀.val.toTopChain.carrier ↔
              H ∈ (TopChain.singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G))).carrier :=
            (congrArg (fun C ↦ H ∈ C.carrier) h').to_iff
          exact hmem
        obtain ⟨K, hKC, hKlt, hKmax, hsupp⟩ := FuzzySubgroup.support_eq_univ_or_max_proper h1'
        by_cases huniv : {x : G | 0 < μ.val x} = Set.univ
        · rw [Quotient.lift_mk, dite_eq_right h1]
          simp only [huniv, decide_true]
          apply Quotient.sound
          change NormalFuzzySubgroup.SupportChainEquiv _ μ
          refine ⟨FuzzySubgroup.chainEquiv_of_toTopChain_eq hretract, ?_⟩
          rw [huniv]
          ext x
          simp [FuzzySubgroup.ofTopChain_pos]
        · rw [Quotient.lift_mk, dite_eq_right h1]
          simp only [huniv, decide_false]
          apply Quotient.sound
          change NormalFuzzySubgroup.SupportChainEquiv _ μ
          have hce0 :=
            FuzzySubgroup.chainEquiv_ofTopChainZero Subgroup.top_mem_allNormalSubgroups h1
          have hce : FuzzySubgroup.ChainEquiv
              (NormalFuzzySubgroup.ofTopChainZero μ.val.toTopChain).toFuzzySubgroup
              μ.val.toFuzzySubgroup :=
            FuzzySubgroup.chainEquiv_trans hce0
              (FuzzySubgroup.chainEquiv_of_toTopChain_eq hretract)
          refine ⟨hce, ?_⟩
          rcases hsupp with huniv' | hKeq
          · exact absurd huniv' huniv
          · rw [hKeq]
            let ν₀ : FuzzySubgroup.Normalized G :=
              ⟨FuzzySubgroup.ofTopChainZero μ.val.toTopChain,
                FuzzySubgroup.ofTopChainZero_one μ.val.toTopChain⟩
            have h0norm : ν₀.val.toTopChain = μ₀.val.toTopChain :=
              (FuzzySubgroup.toTopChain_congr hce0).trans hretract
            obtain ⟨K', hK'C, hK'lt, hK'max, hsupp0⟩ :=
              FuzzySubgroup.support_eq_univ_or_max_proper
                (h0norm.symm ▸ h1' : ν₀.val.toTopChain ≠
                  TopChain.singletonTop (Subgroup.mem_allSubgroups ⊤))
            rw [h0norm] at hK'C hK'max
            have hKK' : K = K' := le_antisymm (hK'max K hKC hKlt) (hKmax K' hK'C hK'lt)
            rcases hsupp0 with huniv0 | hK'eq
            · exact absurd huniv0
                (FuzzySubgroup.support_ofTopChainZero_ne_univ
                  Subgroup.top_mem_allNormalSubgroups h1)
            · exact hK'eq.trans (congrArg SetLike.coe hKK'.symm)
  right_inv x := by
    classical
    rcases x with ⟨C, rfl⟩ | ⟨⟨C, hC⟩, false | true⟩
    · have htop : (NormalFuzzySubgroup.ofTopChain
          (TopChain.singletonTop (Subgroup.top_mem_allNormalSubgroups (G := G)))).toTopChain =
          TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups := by
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain
          (TopChain.singletonTop (Subgroup.top_mem_allNormalSubgroups (G := G)))).symm ▸ Iff.rfl
      rw [Quotient.lift_mk, dite_eq_left htop]
      congr 1
      exact Subtype.ext htop
    · have hce0 := FuzzySubgroup.chainEquiv_ofTopChainZero Subgroup.top_mem_allNormalSubgroups hC
      have htop : (NormalFuzzySubgroup.ofTopChainZero C).toTopChain = C := by
        ext H
        have h1 := congrArg (fun T ↦ H ∈ T.carrier) (FuzzySubgroup.toTopChain_congr hce0)
        have h2 := congrArg (fun T ↦ H ∈ T) (FuzzySubgroup.carrier_toTopChain_ofTopChain C)
        exact (h1.trans h2).to_iff
      have hne : (NormalFuzzySubgroup.ofTopChainZero C).toTopChain ≠
          TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups := htop.symm ▸ hC
      rw [Quotient.lift_mk, dite_eq_right hne]
      have huniv : {x : G | 0 < NormalFuzzySubgroup.ofTopChainZero C x} ≠ Set.univ :=
        FuzzySubgroup.support_ofTopChainZero_ne_univ Subgroup.top_mem_allNormalSubgroups hC
      refine congrArg Sum.inr (Prod.ext (Subtype.ext htop) ?_)
      change decide ({x : G | 0 < NormalFuzzySubgroup.ofTopChainZero C x} = Set.univ) = false
      exact decide_eq_false huniv
    · have htop : (NormalFuzzySubgroup.ofTopChain C).toTopChain = C := by
        ext H
        exact (FuzzySubgroup.carrier_toTopChain_ofTopChain C).symm ▸ Iff.rfl
      have hne : (NormalFuzzySubgroup.ofTopChain C).toTopChain ≠
          TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups := htop.symm ▸ hC
      rw [Quotient.lift_mk, dite_eq_right hne]
      have huniv : {x : G | 0 < NormalFuzzySubgroup.ofTopChain C x} = Set.univ := by
        ext z; simp [FuzzySubgroup.ofTopChain_pos]
      refine congrArg Sum.inr (Prod.ext (Subtype.ext htop) ?_)
      change decide ({x : G | 0 < NormalFuzzySubgroup.ofTopChain C x} = Set.univ) = true
      rw [huniv, decide_eq_true rfl]

/-- Murali–Makamba's cardinality formula for normal fuzzy subgroups: for any finite group `G`,
the number of support-equivalence classes of normalized normal fuzzy subgroups equals
`2 * N - 1`, where `N` is the number of Tărnăuceanu–Bentea equivalence classes of normal fuzzy
subgroups of `G`. -/
theorem NormalFuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one
    (G : Type*) [Group G] [Finite G] :
    Nat.card (Quotient (NormalFuzzySubgroup.supportChainSetoid G)) =
      2 * Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid G)) - 1 := by
  classical
  rw [Nat.card_congr (NormalFuzzySubgroup.supportClassEquiv G),
    Nat.card_congr (NormalFuzzySubgroup.quotientChainEquivTopChain G)]
  exact natCard_split_sum_bool (TopChain.singletonTop Subgroup.top_mem_allNormalSubgroups)

end MuraliMakamba

end PaperLib
