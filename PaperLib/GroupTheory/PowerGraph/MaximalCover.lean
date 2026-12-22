module

public import PaperLib.GroupTheory.PowerGraph.Complement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Maximal Irredundant Unrestricted Subgroup Covers of Finite Groups

For a group `G`, a collection `C : Set (Subgroup G)` is an **unrestricted subgroup cover** if
every element of `G` belongs to at least one subgroup in `C` (allowing `⊤` as a member, in contrast
with the proper subgroup covers `H < ⊤` studied in `PaperLib.GroupTheory.Subgroup.Cover.Defs`),
and is an **irredundant unrestricted subgroup cover** if no proper subcollection `C \ {H}`
(`H ∈ C`) covers `G`. The **maximal irredundant cover size** `Group.maxIrredundantCoverSize G` is
the supremum of `C.ncard` over all finite irredundant unrestricted subgroup covers `C` of `G`.

This module develops the general theory of maximal irredundant unrestricted subgroup covers and
computes exact values for classical group families:

1. **Unrestricted subgroup covers and Rogério's theorem**: defines
   `Group.IsUnrestrictedSubgroupCover`, `Group.IsIrredundantUnrestrictedSubgroupCover`, and
   `Group.maxIrredundantCoverSize`, proves isomorphism invariance
   (`MulEquiv.maxIrredundantCoverSize_eq`), and establishes Rogério's theorem that for every
   finite group `G`, `Group.maximalCyclicSubgroups G` is an irredundant unrestricted subgroup
   cover of maximum cardinality:
   `Group.maxIrredundantCoverSize G = (Group.maximalCyclicSubgroups G).ncard`.
   Deduces the bounds `1 ≤ maxIrredundantCoverSize G`, `maxIrredundantCoverSize G = 1 ↔ IsCyclic G`,
   and `maxIrredundantCoverSize G < Nat.card G` for finite nontrivial `G`.
2. **Subgroups, quotients, and the maximal-cyclic core**: proves monotonicity under subgroups
   (`Group.maxIrredundantCoverSize_subgroup_le`) and quotients
   (`Group.maxIrredundantCoverSize_quotient_le`), introduces `Group.maximalCyclicCore G` (the
   intersection of all maximal cyclic subgroups of `G`), proves it is characteristic and coincides
   with `Group.cyc G` when `G` is finite, and proves invariance under quotienting by it:
   `Group.maxIrredundantCoverSize (G ⧸ Group.maximalCyclicCore G) =`
   `Group.maxIrredundantCoverSize G`.
3. **Exact evaluations for $C_p \times C_{p^k}$, dihedral groups, and generalized quaternion
   groups**:
   - `Group.maxIrredundantCoverSize_zmod_prod_zmod_pow`: for a prime `p` and `1 ≤ k`,
     `maxIrredundantCoverSize (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))) =`
     `k * p - k + 2`.
   - `DihedralGroup.maxIrredundantCoverSize_eq`: for `2 ≤ n`,
     `Group.maxIrredundantCoverSize (DihedralGroup n) = n + 1`.
   - `QuaternionGroup.maxIrredundantCoverSize_eq`,
     `QuaternionGroup.maxIrredundantCoverSize_two_pow`,
     `QuaternionGroup.maxIrredundantCoverSize_two_pow_sub`: for `2 ≤ n`,
     `Group.maxIrredundantCoverSize (QuaternionGroup n) = n + 1`, and in particular
     `Group.maxIrredundantCoverSize (QuaternionGroup (2 ^ k)) = 2 ^ k + 1` for `1 ≤ k` and
     `Group.maxIrredundantCoverSize (QuaternionGroup (2 ^ (n - 2))) = 2 ^ (n - 2) + 1` for
     `3 ≤ n`.
4. **Concrete witnesses**: evaluates `DihedralGroup 3` (`4`), `QuaternionGroup 2` (`3`), and the
   degenerate boundary `DihedralGroup 1` (`1`).

## Main declarations

- `Group.IsUnrestrictedSubgroupCover`, `Group.isUnrestrictedSubgroupCover_def`,
  `Group.isUnrestrictedSubgroupCover_iff`.
- `Group.IsIrredundantUnrestrictedSubgroupCover`,
  `Group.isIrredundantUnrestrictedSubgroupCover_def`,
  `Group.isIrredundantUnrestrictedSubgroupCover_iff`.
- `Group.maxIrredundantCoverSize`, `Group.maxIrredundantCoverSize_def`,
  `Group.le_maxIrredundantCoverSize`, `MulEquiv.maxIrredundantCoverSize_eq`.
- `Group.isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups`,
  `Group.ncard_le_ncard_maximalCyclicSubgroups_of_isIrredundantUnrestrictedSubgroupCover`,
  `Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups`,
  `Group.one_le_maxIrredundantCoverSize`, `Group.maxIrredundantCoverSize_eq_one_iff_isCyclic`,
  `Group.maxIrredundantCoverSize_of_subsingleton`, `Group.maxIrredundantCoverSize_le_natCard`,
  `Group.maxIrredundantCoverSize_lt_natCard_of_nontrivial`.
- `Group.maxIrredundantCoverSize_subgroup_le`, `Group.maxIrredundantCoverSize_quotient_le`,
  `Group.maximalCyclicCore`, `Group.maximalCyclicCore_def`, `Group.mem_maximalCyclicCore_iff`,
  `Group.characteristic_maximalCyclicCore`, `Group.maximalCyclicCore_eq_cyc`,
  `Group.maxIrredundantCoverSize_quotient_maximalCyclicCore`.
- `Group.maxIrredundantCoverSize_zmod_prod_zmod_pow`,
  `DihedralGroup.maxIrredundantCoverSize_eq`, `QuaternionGroup.maxIrredundantCoverSize_eq`,
  `QuaternionGroup.maxIrredundantCoverSize_two_pow`,
  `QuaternionGroup.maxIrredundantCoverSize_two_pow_sub`.
- `DihedralGroup.maxIrredundantCoverSize_three`, `QuaternionGroup.maxIrredundantCoverSize_two`,
  `DihedralGroup.maxIrredundantCoverSize_one`.

## References

* Lifang Wang, Lijian An, *Finite groups which have maximal covers*, arXiv:2103.10598 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-! ### 1. Unrestricted Subgroup Covers, Irredundancy, and Maximal Cover Size -/

section SubgroupCoverDefs

/-- A collection `C : Set (Subgroup G)` is an **unrestricted subgroup cover** of `G` (allowing `⊤`,
in contrast with proper subgroup covers) if every element `g : G` lies in at least one subgroup
`H ∈ C`. -/
@[expose]
def IsUnrestrictedSubgroupCover (G : Type*) [Group G] (C : Set (Subgroup G)) : Prop :=
  ∀ g : G, ∃ H ∈ C, g ∈ H

/-- Definitional expansion of `Group.IsUnrestrictedSubgroupCover`. -/
lemma isUnrestrictedSubgroupCover_def {G : Type*} [Group G] {C : Set (Subgroup G)} :
    IsUnrestrictedSubgroupCover G C ↔ ∀ g : G, ∃ H ∈ C, g ∈ H :=
  Iff.rfl

/-- Characterization of `Group.IsUnrestrictedSubgroupCover`. -/
theorem isUnrestrictedSubgroupCover_iff {G : Type*} [Group G] {C : Set (Subgroup G)} :
    IsUnrestrictedSubgroupCover G C ↔ ∀ g : G, ∃ H ∈ C, g ∈ H :=
  Iff.rfl

/-- A collection `C : Set (Subgroup G)` is an **irredundant unrestricted subgroup cover** of `G`
if it covers `G` and removing any member `H ∈ C` destroys the covering property. -/
@[expose]
def IsIrredundantUnrestrictedSubgroupCover (G : Type*) [Group G] (C : Set (Subgroup G)) : Prop :=
  IsUnrestrictedSubgroupCover G C ∧ ∀ H ∈ C, ¬ IsUnrestrictedSubgroupCover G (C \ {H})

/-- Definitional expansion of `Group.IsIrredundantUnrestrictedSubgroupCover`. -/
lemma isIrredundantUnrestrictedSubgroupCover_def {G : Type*} [Group G] {C : Set (Subgroup G)} :
    IsIrredundantUnrestrictedSubgroupCover G C ↔
      IsUnrestrictedSubgroupCover G C ∧ ∀ H ∈ C, ¬ IsUnrestrictedSubgroupCover G (C \ {H}) :=
  Iff.rfl

/-- Characterization of `Group.IsIrredundantUnrestrictedSubgroupCover`. -/
theorem isIrredundantUnrestrictedSubgroupCover_iff {G : Type*} [Group G] {C : Set (Subgroup G)} :
    IsIrredundantUnrestrictedSubgroupCover G C ↔
      IsUnrestrictedSubgroupCover G C ∧ ∀ H ∈ C, ¬ IsUnrestrictedSubgroupCover G (C \ {H}) :=
  Iff.rfl

private lemma isIrredundantUnrestrictedSubgroupCover_iff_exists_unique {G : Type*} [Group G]
    {C : Set (Subgroup G)} :
    IsIrredundantUnrestrictedSubgroupCover G C ↔
      IsUnrestrictedSubgroupCover G C ∧ ∀ H ∈ C, ∃ g ∈ H, ∀ K ∈ C, K ≠ H → g ∉ K := by
  rw [isIrredundantUnrestrictedSubgroupCover_iff]
  refine and_congr_right fun hcov ↦ forall₂_congr fun H hHC ↦ ?_
  rw [isUnrestrictedSubgroupCover_iff]
  push Not
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨K, hKC, hgK⟩ := hcov g
    have hKH : K = H := by
      by_contra hne
      exact hg K ⟨hKC, hne⟩ hgK
    exact ⟨g, hKH ▸ hgK, fun L hLC hne hgL ↦ hg L ⟨hLC, hne⟩ hgL⟩
  · rintro ⟨g, _, hg⟩
    exact ⟨g, fun K ⟨hKC, hne⟩ ↦ hg K hKC hne⟩

/-- The **maximal irredundant cover size** of a group `G`: the supremum of `C.ncard` over all
finite irredundant unrestricted subgroup covers `C` of `G`. -/
@[expose]
noncomputable def maxIrredundantCoverSize (G : Type*) [Group G] : ℕ :=
  sSup {n : ℕ |
    ∃ C : Set (Subgroup G), IsIrredundantUnrestrictedSubgroupCover G C ∧ C.Finite ∧ C.ncard = n}

/-- Definitional expansion of `Group.maxIrredundantCoverSize`. -/
lemma maxIrredundantCoverSize_def (G : Type*) [Group G] :
    maxIrredundantCoverSize G =
      sSup {n : ℕ |
        ∃ C : Set (Subgroup G),
          IsIrredundantUnrestrictedSubgroupCover G C ∧ C.Finite ∧ C.ncard = n} :=
  rfl

/-- Every irredundant unrestricted subgroup cover `C` of a finite group `G` has cardinality at most
`Group.maxIrredundantCoverSize G`. -/
theorem le_maxIrredundantCoverSize {G : Type*} [Group G] [Finite G] {C : Set (Subgroup G)}
    (hC : IsIrredundantUnrestrictedSubgroupCover G C) : C.ncard ≤ maxIrredundantCoverSize G := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  refine le_csSup ⟨Nat.card (Subgroup G), ?_⟩ ⟨C, hC, Set.toFinite C, rfl⟩
  rintro n ⟨C', _, _hfin, rfl⟩
  exact (Set.ncard_le_ncard (Set.subset_univ C') (Set.toFinite Set.univ)).trans_eq
    (Set.ncard_univ (Subgroup G))

end SubgroupCoverDefs

end Group

namespace MulEquiv

section CoverSizeIso

private def subgroupEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun L := L.map e.symm.toMonoidHom
  left_inv K := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv L := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

private lemma mem_subgroupEquiv_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {K : Subgroup G} {x : G} : e x ∈ subgroupEquiv e K ↔ x ∈ K := by
  simp only [subgroupEquiv, Equiv.coe_fn_mk, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma isUnrestrictedSubgroupCover_image_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {C : Set (Subgroup G)} :
    Group.IsUnrestrictedSubgroupCover H (subgroupEquiv e '' C) ↔
      Group.IsUnrestrictedSubgroupCover G C := by
  simp only [Group.isUnrestrictedSubgroupCover_iff]
  constructor
  · intro h g
    obtain ⟨L, ⟨K, hKC, rfl⟩, hgL⟩ := h (e g)
    exact ⟨K, hKC, (mem_subgroupEquiv_iff e).mp hgL⟩
  · intro h y
    obtain ⟨g, rfl⟩ := e.surjective y
    obtain ⟨K, hKC, hgK⟩ := h g
    exact ⟨subgroupEquiv e K, ⟨K, hKC, rfl⟩, (mem_subgroupEquiv_iff e).mpr hgK⟩

private lemma isIrredundantUnrestrictedSubgroupCover_image_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {C : Set (Subgroup G)} :
    Group.IsIrredundantUnrestrictedSubgroupCover H (subgroupEquiv e '' C) ↔
      Group.IsIrredundantUnrestrictedSubgroupCover G C := by
  simp only [Group.isIrredundantUnrestrictedSubgroupCover_iff,
    isUnrestrictedSubgroupCover_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K hKC hcov ↦ ?_, fun h L hLC hcov ↦ ?_⟩
  · have himg : (subgroupEquiv e '' C) \ {subgroupEquiv e K} = subgroupEquiv e '' (C \ {K}) := by
      ext L
      simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨K', hK', rfl⟩, hne⟩
        exact ⟨K', ⟨hK', fun hKK ↦ hne (congrArg _ hKK)⟩, rfl⟩
      · rintro ⟨K', ⟨hK', hne⟩, rfl⟩
        exact ⟨⟨K', hK', rfl⟩, fun hEq ↦ hne ((subgroupEquiv e).injective hEq)⟩
    apply h (subgroupEquiv e K) ⟨K, hKC, rfl⟩
    rw [himg, isUnrestrictedSubgroupCover_image_iff]
    exact hcov
  · obtain ⟨K, hKC, rfl⟩ := hLC
    have himg : (subgroupEquiv e '' C) \ {subgroupEquiv e K} = subgroupEquiv e '' (C \ {K}) := by
      ext L'
      simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨K', hK', rfl⟩, hne⟩
        exact ⟨K', ⟨hK', fun hKK ↦ hne (congrArg _ hKK)⟩, rfl⟩
      · rintro ⟨K', ⟨hK', hne⟩, rfl⟩
        exact ⟨⟨K', hK', rfl⟩, fun hEq ↦ hne ((subgroupEquiv e).injective hEq)⟩
    rw [himg, isUnrestrictedSubgroupCover_image_iff] at hcov
    exact h K hKC hcov

/-- Isomorphic groups have equal maximal irredundant cover sizes. -/
theorem maxIrredundantCoverSize_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.maxIrredundantCoverSize G = Group.maxIrredundantCoverSize H := by
  rw [Group.maxIrredundantCoverSize_def, Group.maxIrredundantCoverSize_def]
  congr 1
  ext n
  constructor
  · rintro ⟨C, hC, hfin, rfl⟩
    refine ⟨subgroupEquiv e '' C, (isIrredundantUnrestrictedSubgroupCover_image_iff e).mpr hC,
      hfin.image (subgroupEquiv e), ?_⟩
    exact Set.ncard_image_of_injective C (subgroupEquiv e).injective
  · rintro ⟨D, hD, hfin, rfl⟩
    let C : Set (Subgroup G) := (subgroupEquiv e).symm '' D
    have himg : subgroupEquiv e '' C = D := by
      ext L
      simp only [C, Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨L', hL', rfl⟩, rfl⟩; simpa using hL',
        fun hL ↦ ⟨(subgroupEquiv e).symm L, ⟨L, hL, rfl⟩, Equiv.apply_symm_apply _ _⟩⟩
    have hC : Group.IsIrredundantUnrestrictedSubgroupCover G C :=
      (isIrredundantUnrestrictedSubgroupCover_image_iff e).mp (himg ▸ hD)
    have hCfin : C.Finite := hfin.image (subgroupEquiv e).symm
    refine ⟨C, hC, hCfin, ?_⟩
    exact Set.ncard_image_of_injective D (subgroupEquiv e).symm.injective

end CoverSizeIso

end MulEquiv

namespace Group

/-! ### 2. Rogério's Theorem on Maximal Cyclic Subgroup Covers -/

section RogerioTheorem

variable {G : Type*} [Group G]

/-- In any finite group `G`, the family `Group.maximalCyclicSubgroups G` of all maximal cyclic
subgroups is an irredundant unrestricted subgroup cover of `G`. -/
theorem isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups [Finite G] :
    IsIrredundantUnrestrictedSubgroupCover G (maximalCyclicSubgroups G) := by
  refine ⟨fun g ↦ ?_, fun M hM hcov ↦ ?_⟩
  · obtain ⟨z, hz, hgz⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers g
    exact ⟨Subgroup.zpowers z, hz, hgz⟩
  · rw [mem_maximalCyclicSubgroups_iff] at hM
    obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
    obtain ⟨K, ⟨hKM, hne⟩, hzK⟩ := hcov z
    rw [mem_maximalCyclicSubgroups_iff] at hKM
    exact hne (hM.eq_of_le hKM.isCyclic (Subgroup.zpowers_le.mpr hzK)).symm

/-- **Rogério's upper bound**: in a finite group `G`, every irredundant unrestricted subgroup cover
`C` has cardinality at most `(Group.maximalCyclicSubgroups G).ncard`. -/
theorem ncard_le_ncard_maximalCyclicSubgroups_of_isIrredundantUnrestrictedSubgroupCover [Finite G]
    {C : Set (Subgroup G)} (hC : IsIrredundantUnrestrictedSubgroupCover G C) :
    C.ncard ≤ (maximalCyclicSubgroups G).ncard := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨hcov, huniq⟩ := isIrredundantUnrestrictedSubgroupCover_iff_exists_unique.mp hC
  have hex : ∀ H : ↥C, ∃ M ∈ maximalCyclicSubgroups G,
      (∃ g ∈ H.val, (∀ K ∈ C, K ≠ H.val → g ∉ K) ∧ g ∈ M) ∧ M ≤ H.val := by
    rintro ⟨H, hHC⟩
    obtain ⟨g, hgH, hg⟩ := huniq H hHC
    obtain ⟨z, hzM, hgz⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers g
    obtain ⟨K, hKC, hzK⟩ := hcov z
    have hMK : Subgroup.zpowers z ≤ K := Subgroup.zpowers_le.mpr hzK
    have hKH : K = H := by
      by_contra hne
      exact hg K hKC hne (hMK hgz)
    exact ⟨Subgroup.zpowers z, hzM, ⟨g, hgH, hg, hgz⟩, hKH ▸ hMK⟩
  let f : ↥C → ↥(maximalCyclicSubgroups G) := fun H ↦ ⟨(hex H).choose, (hex H).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro H₁ H₂ hEq
    have hspec₁ := (hex H₁).choose_spec.2
    have hspec₂ := (hex H₂).choose_spec.2
    obtain ⟨g₁, _, hg₁uniq, hg₁M⟩ := hspec₁.1
    have hMeq : (hex H₁).choose = (hex H₂).choose := congrArg Subtype.val hEq
    have hg₁H₂ : g₁ ∈ H₂.val := hspec₂.2 (hMeq ▸ hg₁M)
    apply Subtype.ext
    by_contra hne
    exact hg₁uniq H₂.val H₂.property (fun h ↦ hne h.symm) hg₁H₂
  have hcard : Nat.card ↥C ≤ Nat.card ↥(maximalCyclicSubgroups G) :=
    Nat.card_le_card_of_injective f hfinj
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard

/-- **Rogério's theorem**: for any finite group `G`, the maximal irredundant cover size equals the
number of maximal cyclic subgroups of `G`. -/
theorem maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups [Finite G] :
    maxIrredundantCoverSize G = (maximalCyclicSubgroups G).ncard := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  refine le_antisymm ?_
    (le_maxIrredundantCoverSize isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups)
  have hne : {n : ℕ | ∃ C : Set (Subgroup G),
      IsIrredundantUnrestrictedSubgroupCover G C ∧ C.Finite ∧ C.ncard = n}.Nonempty :=
    ⟨(maximalCyclicSubgroups G).ncard, maximalCyclicSubgroups G,
      isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups, Set.toFinite _, rfl⟩
  refine csSup_le hne ?_
  rintro n ⟨C, hC, _, rfl⟩
  exact ncard_le_ncard_maximalCyclicSubgroups_of_isIrredundantUnrestrictedSubgroupCover hC

/-- For any finite group `G`, `1 ≤ Group.maxIrredundantCoverSize G`. -/
theorem one_le_maxIrredundantCoverSize [Finite G] : 1 ≤ maxIrredundantCoverSize G := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have hfin : (maximalCyclicSubgroups G).Finite := Set.toFinite _
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  obtain ⟨z, hz, -⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers (1 : G)
  exact (Set.ncard_pos hfin).mpr ⟨Subgroup.zpowers z, hz⟩

/-- A finite group `G` has `Group.maxIrredundantCoverSize G = 1` if and only if `G` is cyclic. -/
theorem maxIrredundantCoverSize_eq_one_iff_isCyclic [Finite G] :
    maxIrredundantCoverSize G = 1 ↔ IsCyclic G := by
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups,
    ncard_maximalCyclicSubgroups_eq_one_iff_isCyclic]

/-- Every subsingleton group `G` has `Group.maxIrredundantCoverSize G = 1`. -/
theorem maxIrredundantCoverSize_of_subsingleton [Subsingleton G] :
    maxIrredundantCoverSize G = 1 :=
  maxIrredundantCoverSize_eq_one_iff_isCyclic.mpr inferInstance

/-- For any finite group `G`, `Group.maxIrredundantCoverSize G ≤ Nat.card G`. -/
theorem maxIrredundantCoverSize_le_natCard [Finite G] :
    maxIrredundantCoverSize G ≤ Nat.card G := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Finite ↥(maximalCyclicSubgroups G) := Set.toFinite _
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  have hgen : ∀ M : ↥(maximalCyclicSubgroups G), ∃ z : G, Subgroup.zpowers z = M.val :=
    fun M ↦ M.val.isCyclic_iff_exists_zpowers_eq.mp
        (mem_maximalCyclicSubgroups_iff.mp M.property).isCyclic
  let f : ↥(maximalCyclicSubgroups G) → G := fun M ↦ (hgen M).choose
  have hfinj : Function.Injective f := fun M₁ M₂ hEq ↦ Subtype.ext <| by
    have h₁ : Subgroup.zpowers (f M₁) = M₁.val := (hgen M₁).choose_spec
    have h₂ : Subgroup.zpowers (f M₂) = M₂.val := (hgen M₂).choose_spec
    rw [← h₁, ← h₂, hEq]
  calc (maximalCyclicSubgroups G).ncard
      = Nat.card ↥(maximalCyclicSubgroups G) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card G := Nat.card_le_card_of_injective f hfinj

/-- For any finite nontrivial group `G`, `Group.maxIrredundantCoverSize G < Nat.card G`. -/
theorem maxIrredundantCoverSize_lt_natCard_of_nontrivial [Finite G] [Nontrivial G] :
    maxIrredundantCoverSize G < Nat.card G := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Finite ↥(maximalCyclicSubgroups G) := Set.toFinite _
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  have hgen : ∀ M : ↥(maximalCyclicSubgroups G), ∃ z : G, Subgroup.zpowers z = M.val :=
    fun M ↦ M.val.isCyclic_iff_exists_zpowers_eq.mp
        (mem_maximalCyclicSubgroups_iff.mp M.property).isCyclic
  have hne1 : ∀ M : ↥(maximalCyclicSubgroups G), (hgen M).choose ≠ 1 := fun M h1 ↦ by
    have hbot : M.val = ⊥ := by
      rw [← (hgen M).choose_spec, h1, Subgroup.zpowers_one_eq_bot]
    exact not_isMaximalCyclicSubgroup_bot (hbot ▸ mem_maximalCyclicSubgroups_iff.mp M.property)
  let f : ↥(maximalCyclicSubgroups G) → {g : G // g ≠ 1} :=
    fun M ↦ ⟨(hgen M).choose, hne1 M⟩
  have hfinj : Function.Injective f := fun M₁ M₂ hEq ↦ Subtype.ext <| by
    have h₁ : Subgroup.zpowers ((f M₁).val) = M₁.val := (hgen M₁).choose_spec
    have h₂ : Subgroup.zpowers ((f M₂).val) = M₂.val := (hgen M₂).choose_spec
    rw [← h₁, ← h₂, congrArg Subtype.val hEq]
  have : Fintype G := Fintype.ofFinite G
  have hcard_lt : Nat.card {g : G // g ≠ 1} < Nat.card G := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    have h1lt : 1 < Fintype.card G := Fintype.one_lt_card
    omega
  calc (maximalCyclicSubgroups G).ncard
      = Nat.card ↥(maximalCyclicSubgroups G) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card {g : G // g ≠ 1} := Nat.card_le_card_of_injective f hfinj
    _ < Nat.card G := hcard_lt

end RogerioTheorem

/-! ### 3. Subgroup Monotonicity, Quotient Monotonicity, and the Maximal-Cyclic Core -/

section SubgroupQuotientCore

variable {G : Type*} [Group G]

private lemma isCyclic_map_subtype {H : Subgroup G} {K : Subgroup H} (_hK : IsCyclic K) :
    IsCyclic (K.map H.subtype) :=
  isCyclic_of_surjective _ (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).surjective

private lemma isCyclic_subgroupOf {H M : Subgroup G} (hM : IsCyclic M) :
    IsCyclic (M.subgroupOf H) := by
  have hle : (M.subgroupOf H).map H.subtype ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hcyc_inf : IsCyclic ((M.subgroupOf H).map H.subtype) := Subgroup.isCyclic_of_le hle
  exact isCyclic_of_surjective _
    (Subgroup.equivMapOfInjective (M.subgroupOf H) H.subtype H.subtype_injective).symm.surjective

/-- Maximal irredundant cover size is monotone under taking subgroups in a finite group. -/
theorem maxIrredundantCoverSize_subgroup_le [Finite G] (H : Subgroup G) :
    maxIrredundantCoverSize H ≤ maxIrredundantCoverSize G := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Finite ↥(maximalCyclicSubgroups G) := Set.toFinite _
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups,
    maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  have hex : ∀ K : ↥(maximalCyclicSubgroups H),
      ∃ M ∈ maximalCyclicSubgroups G, K.val.map H.subtype ≤ M := fun K ↦
    exists_isMaximalCyclicSubgroup_le
      (isCyclic_map_subtype (mem_maximalCyclicSubgroups_iff.mp K.property).isCyclic)
  let f : ↥(maximalCyclicSubgroups H) → ↥(maximalCyclicSubgroups G) :=
    fun K ↦ ⟨(hex K).choose, (hex K).choose_spec.1⟩
  have hfinj : Function.Injective f := fun K₁ K₂ hEq ↦ Subtype.ext <| by
    have hMeq : (hex K₁).choose = (hex K₂).choose := congrArg Subtype.val hEq
    have hMcyc : IsCyclic ((hex K₂).choose) :=
      (mem_maximalCyclicSubgroups_iff.mp (hex K₂).choose_spec.1).isCyclic
    have hsubcyc : IsCyclic (((hex K₂).choose).subgroupOf H) := isCyclic_subgroupOf hMcyc
    have hle₁ : K₁.val ≤ ((hex K₂).choose).subgroupOf H := fun x hx ↦ by
      change (x : G) ∈ (hex K₂).choose
      exact hMeq ▸ (hex K₁).choose_spec.2 ⟨x, hx, rfl⟩
    have hle₂ : K₂.val ≤ ((hex K₂).choose).subgroupOf H := fun x hx ↦ by
      change (x : G) ∈ (hex K₂).choose
      exact (hex K₂).choose_spec.2 ⟨x, hx, rfl⟩
    have h1 : K₁.val = ((hex K₂).choose).subgroupOf H :=
      (mem_maximalCyclicSubgroups_iff.mp K₁.property).eq_of_le hsubcyc hle₁
    have h2 : K₂.val = ((hex K₂).choose).subgroupOf H :=
      (mem_maximalCyclicSubgroups_iff.mp K₂.property).eq_of_le hsubcyc hle₂
    exact h1.trans h2.symm
  calc (maximalCyclicSubgroups H).ncard
      = Nat.card ↥(maximalCyclicSubgroups H) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card ↥(maximalCyclicSubgroups G) := Nat.card_le_card_of_injective f hfinj
    _ = (maximalCyclicSubgroups G).ncard := Nat.card_coe_set_eq _

private lemma isCyclic_map_hom {A B : Type*} [Group A] [Group B] (φ : A →* B) {M : Subgroup A}
    (hM : IsCyclic M) : IsCyclic (M.map φ) := by
  obtain ⟨z, hz⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM
  rw [← hz, MonoidHom.map_zpowers]
  exact Subgroup.isCyclic_zpowers (φ z)

/-- Maximal irredundant cover size is monotone under taking quotients in a finite group. -/
theorem maxIrredundantCoverSize_quotient_le [Finite G] (N : Subgroup G) [N.Normal] :
    maxIrredundantCoverSize (G ⧸ N) ≤ maxIrredundantCoverSize G := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Finite ↥(maximalCyclicSubgroups G) := Set.toFinite _
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups,
    maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hex : ∀ K : ↥(maximalCyclicSubgroups (G ⧸ N)),
      ∃ M ∈ maximalCyclicSubgroups G, K.val ≤ M.map q := fun K ↦ by
    obtain ⟨k, hk⟩ := K.val.isCyclic_iff_exists_zpowers_eq.mp
      (mem_maximalCyclicSubgroups_iff.mp K.property).isCyclic
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective k
    obtain ⟨z, hzM, hxz⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers x
    refine ⟨Subgroup.zpowers z, hzM, ?_⟩
    rw [← hk, Subgroup.zpowers_le]
    exact ⟨x, hxz, rfl⟩
  let f : ↥(maximalCyclicSubgroups (G ⧸ N)) → ↥(maximalCyclicSubgroups G) :=
    fun K ↦ ⟨(hex K).choose, (hex K).choose_spec.1⟩
  have hfinj : Function.Injective f := fun K₁ K₂ hEq ↦ Subtype.ext <| by
    have hMeq : (hex K₁).choose = (hex K₂).choose := congrArg Subtype.val hEq
    have hMcyc : IsCyclic (((hex K₂).choose).map q) :=
      isCyclic_map_hom q (mem_maximalCyclicSubgroups_iff.mp (hex K₂).choose_spec.1).isCyclic
    have h1 : K₁.val = ((hex K₂).choose).map q :=
      (mem_maximalCyclicSubgroups_iff.mp K₁.property).eq_of_le hMcyc (hMeq ▸ (hex K₁).choose_spec.2)
    have h2 : K₂.val = ((hex K₂).choose).map q :=
      (mem_maximalCyclicSubgroups_iff.mp K₂.property).eq_of_le hMcyc (hex K₂).choose_spec.2
    exact h1.trans h2.symm
  calc (maximalCyclicSubgroups (G ⧸ N)).ncard
      = Nat.card ↥(maximalCyclicSubgroups (G ⧸ N)) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card ↥(maximalCyclicSubgroups G) := Nat.card_le_card_of_injective f hfinj
    _ = (maximalCyclicSubgroups G).ncard := Nat.card_coe_set_eq _

variable (G) in
/-- The **maximal-cyclic core** of a group `G`: the intersection of all maximal cyclic subgroups
of `G`. When `G` is finite, its underlying set coincides with `Group.cyc G`. -/
@[expose]
def maximalCyclicCore : Subgroup G :=
  ⨅ M ∈ maximalCyclicSubgroups G, M

variable (G) in
/-- Definitional expansion of `Group.maximalCyclicCore`. -/
lemma maximalCyclicCore_def :
    maximalCyclicCore G = ⨅ M ∈ maximalCyclicSubgroups G, M :=
  rfl

/-- An element `g : G` belongs to `Group.maximalCyclicCore G` if and only if it belongs to every
maximal cyclic subgroup of `G`. -/
@[simp, grind =]
theorem mem_maximalCyclicCore_iff {g : G} :
    g ∈ maximalCyclicCore G ↔ ∀ M ∈ maximalCyclicSubgroups G, g ∈ M := by
  simp [maximalCyclicCore_def]

/-- `Group.maximalCyclicCore G` is a characteristic subgroup of `G`. -/
instance characteristic_maximalCyclicCore : (maximalCyclicCore G).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun φ g hg ↦ ?_
  rw [Subgroup.mem_comap, mem_maximalCyclicCore_iff] at hg
  rw [mem_maximalCyclicCore_iff]
  intro M hM
  have hM' : M.map φ.toMonoidHom ∈ maximalCyclicSubgroups G :=
    (isMaximalCyclicSubgroup_map_iff φ).mpr hM
  obtain ⟨y, hyM, hy⟩ := hg _ hM'
  exact (φ.injective hy) ▸ hyM

/-- In a finite group `G`, the underlying set of `Group.maximalCyclicCore G` coincides with the
cycle `Group.cyc G`. -/
theorem maximalCyclicCore_eq_cyc [Finite G] : (maximalCyclicCore G : Set G) = cyc G := by
  ext g
  rw [SetLike.mem_coe, mem_maximalCyclicCore_iff, mem_cyc_iff_forall_isMaximalCyclicSubgroup]
  rfl

private lemma maximalCyclicCore_le_of_mem {M : Subgroup G} (hM : M ∈ maximalCyclicSubgroups G) :
    maximalCyclicCore G ≤ M :=
  fun _ hg ↦ (mem_maximalCyclicCore_iff.mp hg) M hM

private lemma eq_of_map_mk'_eq_of_core_le {M₁ M₂ : Subgroup G}
    (h₁ : maximalCyclicCore G ≤ M₁) (h₂ : maximalCyclicCore G ≤ M₂)
    (heq : M₁.map (QuotientGroup.mk' (maximalCyclicCore G)) =
      M₂.map (QuotientGroup.mk' (maximalCyclicCore G))) :
    M₁ = M₂ := by
  have hle : ∀ {A B : Subgroup G}, maximalCyclicCore G ≤ B →
      A.map (QuotientGroup.mk' (maximalCyclicCore G)) ≤
        B.map (QuotientGroup.mk' (maximalCyclicCore G)) → A ≤ B := by
    intro A B hB hmap x hxA
    obtain ⟨y, hyB, hyx⟩ := hmap ⟨x, hxA, rfl⟩
    have hker : y⁻¹ * x ∈ maximalCyclicCore G := by
      rw [← QuotientGroup.eq]
      exact hyx
    have hmul : y * (y⁻¹ * x) = x := mul_inv_cancel_left y x
    exact hmul ▸ B.mul_mem hyB (hB hker)
  exact le_antisymm (hle h₂ heq.le) (hle h₁ heq.symm.le)

/-- Quotienting a finite group `G` by its maximal-cyclic core `Group.maximalCyclicCore G` preserves
`Group.maxIrredundantCoverSize`. -/
theorem maxIrredundantCoverSize_quotient_maximalCyclicCore [Finite G] :
    maxIrredundantCoverSize (G ⧸ maximalCyclicCore G) = maxIrredundantCoverSize G := by
  classical
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups,
    maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  let N := maximalCyclicCore G
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hmap_max : ∀ M ∈ maximalCyclicSubgroups G, M.map q ∈ maximalCyclicSubgroups (G ⧸ N) := by
    intro M hM
    refine ⟨isCyclic_map_hom q (mem_maximalCyclicSubgroups_iff.mp hM).isCyclic, fun K hK hMK ↦ ?_⟩
    obtain ⟨k, hk⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective k
    obtain ⟨z, hzM', hxz⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers x
    have hKM' : K ≤ (Subgroup.zpowers z).map q := by
      rw [← hk, Subgroup.zpowers_le]
      exact ⟨x, hxz, rfl⟩
    have hMM' : M ≤ Subgroup.zpowers z := by
      intro m hmM
      obtain ⟨y, hyM', hym⟩ := (hMK.trans hKM') ⟨m, hmM, rfl⟩
      have hker : y⁻¹ * m ∈ N := (QuotientGroup.eq).mp hym
      have hmul : y * (y⁻¹ * m) = m := mul_inv_cancel_left y m
      exact hmul ▸ (Subgroup.zpowers z).mul_mem hyM' (maximalCyclicCore_le_of_mem hzM' hker)
    have hMeq : M = Subgroup.zpowers z :=
      (mem_maximalCyclicSubgroups_iff.mp hM).eq_of_le (Subgroup.isCyclic_zpowers z) hMM'
    exact le_antisymm hMK (hMeq ▸ hKM')
  let f : ↥(maximalCyclicSubgroups G) → ↥(maximalCyclicSubgroups (G ⧸ N)) :=
    fun M ↦ ⟨M.val.map q, hmap_max M.val M.property⟩
  have hfbij : Function.Bijective f := by
    refine ⟨fun M₁ M₂ hEq ↦ Subtype.ext ?_, fun K ↦ ?_⟩
    · exact eq_of_map_mk'_eq_of_core_le (maximalCyclicCore_le_of_mem M₁.property)
        (maximalCyclicCore_le_of_mem M₂.property) (congrArg Subtype.val hEq)
    · obtain ⟨k, hk⟩ := K.val.isCyclic_iff_exists_zpowers_eq.mp
        (mem_maximalCyclicSubgroups_iff.mp K.property).isCyclic
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective k
      obtain ⟨z, hzM, hxz⟩ := exists_isMaximalCyclicSubgroup_mem_zpowers x
      have hKM : K.val ≤ (Subgroup.zpowers z).map q := by
        rw [← hk, Subgroup.zpowers_le]
        exact ⟨x, hxz, rfl⟩
      refine ⟨⟨Subgroup.zpowers z, hzM⟩, Subtype.ext ?_⟩
      exact ((mem_maximalCyclicSubgroups_iff.mp K.property).eq_of_le
        (isCyclic_map_hom q (Subgroup.isCyclic_zpowers z)) hKM).symm
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hfbij)).symm

end SubgroupQuotientCore

/-! ### 4. Exact Maximal Cover Size of $C_p \times C_{p^k}$ -/

section ZModProdZModPow

private lemma zmod_prod_pow_eq_one {p k : ℕ} (hk : 1 ≤ k)
    (x : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))) :
    x ^ (p ^ k) = 1 := by
  rcases x with ⟨a, b⟩
  ext
  · change ((p ^ k : ℕ) • Multiplicative.toAdd a) = 0
    have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    rw [nsmul_eq_mul]
    rcases hdvd with ⟨m, hm⟩
    rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  · change ((p ^ k : ℕ) • Multiplicative.toAdd b) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma zpowers_pow_eq_self_of_coprime {A : Type*} [Group A] {x : A} {m : ℕ}
    (hcop : Nat.Coprime m (orderOf x)) :
    Subgroup.zpowers (x ^ m) = Subgroup.zpowers x := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x m)) ?_
  rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
  refine ⟨m.gcdA (orderOf x), ?_⟩
  have hbez : (1 : ℤ) = (m : ℤ) * m.gcdA (orderOf x) + (orderOf x : ℤ) * m.gcdB (orderOf x) := by
    have := Nat.gcd_eq_gcd_ab m (orderOf x)
    rw [hcop] at this
    exact this
  rw [← zpow_natCast, ← zpow_mul,
    show (m : ℤ) * m.gcdA (orderOf x) = 1 - (orderOf x : ℤ) * m.gcdB (orderOf x) by omega,
    zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]

private lemma isMaximalCyclicSubgroup_zpowers_of_fst_ne_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {g : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))} (hg : g.1 ≠ 1) :
    IsMaximalCyclicSubgroup (Subgroup.zpowers g) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  refine ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ ?_⟩
  obtain ⟨h, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hle (Subgroup.mem_zpowers g))
  have hm1 : h.1 ^ m = g.1 := congrArg Prod.fst hm
  have hm_not_dvd : ¬ p ∣ m := by
    intro hdvd
    apply hg
    rw [← hm1]
    change Multiplicative.ofAdd ((m : ℕ) • Multiplicative.toAdd h.1) = 1
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m p).mpr hdvd, zero_mul]
    rfl
  have hcop_pow : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hm_not_dvd).symm.pow_right k
  have hord_dvd : orderOf h ∣ p ^ k := orderOf_dvd_of_pow_eq_one (zmod_prod_pow_eq_one hk h)
  have hcop_ord : Nat.Coprime m (orderOf h) := hcop_pow.coprime_dvd_right hord_dvd
  rw [← hm, zpowers_pow_eq_self_of_coprime hcop_ord]

private lemma orderOf_ofAdd_one_zmod (m : ℕ) [NeZero m] :
    orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
  have htop : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod m)) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod m)) = x
    simp
  rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

private lemma orderOf_ofAdd_ne_zero_prime {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    orderOf (Multiplicative.ofAdd a) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine orderOf_eq_prime (p := p) (hp := ⟨hp⟩) ?_ ?_
  · change Multiplicative.ofAdd (p • a) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  · intro h1
    exact ha (Multiplicative.ofAdd.injective h1)

private lemma isMaximalCyclicSubgroup_zpowers_one_ofAdd_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsMaximalCyclicSubgroup
      (Subgroup.zpowers ((1, Multiplicative.ofAdd (1 : ZMod (p ^ k))) :
        Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
  obtain ⟨h, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  have hcard₁ : Nat.card ↥(Subgroup.zpowers
      ((1, Multiplicative.ofAdd (1 : ZMod (p ^ k))) :
        Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k)))) = p ^ k := by
    rw [Nat.card_zpowers, Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left, orderOf_ofAdd_one_zmod]
  have hcard₂ : Nat.card ↥(Subgroup.zpowers h) ≤ p ^ k := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (pow_pos hp.pos k)
      (orderOf_dvd_of_pow_eq_one (zmod_prod_pow_eq_one hk h))
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard₁]; exact hcard₂)

private abbrev ZModProdIdx (p k : ℕ) : Type :=
  Fin p ⊕ (Fin (k - 1) × {a : ZMod p // a ≠ 0}) ⊕ Unit

private def zmodProdGen (p k : ℕ) :
    ZModProdIdx p k → Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))
  | .inl i => (Multiplicative.ofAdd (i : ZMod p), Multiplicative.ofAdd 1)
  | .inr (.inl (j, a)) =>
      (Multiplicative.ofAdd a.val, Multiplicative.ofAdd ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)))
  | .inr (.inr ()) => (Multiplicative.ofAdd 1, 1)

private lemma zmodProdGen_isMaximalCyclic {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (t : ZModProdIdx p k) : IsMaximalCyclicSubgroup (Subgroup.zpowers (zmodProdGen p k t)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases t with i | ⟨j, a⟩ | ⟨⟩
  · by_cases hi : i.val = 0
    · have hi0 : (i : ZMod p) = 0 := by simp [hi]
      simp only [zmodProdGen, hi0, ofAdd_zero]
      exact isMaximalCyclicSubgroup_zpowers_one_ofAdd_one hp hk
    · refine isMaximalCyclicSubgroup_zpowers_of_fst_ne_one hp hk fun h1 ↦ hi ?_
      have h0 : ((i.val : ℕ) : ZMod p) = 0 := Multiplicative.ofAdd.injective h1
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 i.isLt
  · refine isMaximalCyclicSubgroup_zpowers_of_fst_ne_one hp hk fun h1 ↦ ?_
    exact a.property (Multiplicative.ofAdd.injective h1)
  · refine isMaximalCyclicSubgroup_zpowers_of_fst_ne_one hp hk fun h1 ↦ ?_
    exact one_ne_zero (Multiplicative.ofAdd.injective h1)

private lemma zmodProdGen_orderOf_mid {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (j : Fin (k - 1)) (a : {a : ZMod p // a ≠ 0}) :
    orderOf (zmodProdGen p k (.inr (.inl (j, a)))) = p ^ (k - (j.val + 1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hj_lt : j.val + 1 < k := by omega
  have h1le : 1 ≤ k - (j.val + 1) := by omega
  have hpow2 : (zmodProdGen p k (.inr (.inl (j, a)))).2 =
      (Multiplicative.ofAdd (1 : ZMod (p ^ k))) ^ (p ^ (j.val + 1)) := by
    change Multiplicative.ofAdd ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) =
      Multiplicative.ofAdd ((p ^ (j.val + 1) : ℕ) • (1 : ZMod (p ^ k)))
    rw [nsmul_eq_mul, mul_one]
  rw [zmodProdGen, Prod.orderOf_mk, orderOf_ofAdd_ne_zero_prime hp a.property,
    show Multiplicative.ofAdd ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) =
      (Multiplicative.ofAdd (1 : ZMod (p ^ k))) ^ (p ^ (j.val + 1)) from hpow2,
    orderOf_pow, orderOf_ofAdd_one_zmod,
    Nat.gcd_eq_right (Nat.pow_dvd_pow p hj_lt.le),
    Nat.pow_div hj_lt.le hp.pos]
  exact Nat.lcm_eq_right (dvd_pow_self p (by omega))

private lemma zmodProd_phi_injective {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Function.Injective (fun t : ZModProdIdx p k ↦ Subgroup.zpowers (zmodProdGen p k t)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hmem_snd_eq_one : ∀ x ∈ Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))), x.2 = 1 := by
    rintro x hx
    obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hx
    simp [zmodProdGen]
  have hmem_pi_eq_zero : ∀ j a, ∀ x ∈ Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j, a)))),
      π (Multiplicative.toAdd x.2) = 0 := by
    intro j a x hx
    obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hx
    change π ((m : ℕ) • ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k))) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul, map_natCast, mul_comm, pow_succ', mul_assoc, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have hnot_snd_one_inl : ∀ i : Fin p, (zmodProdGen p k (.inl i)).2 ≠ 1 := by
    intro i h1
    have h0 : (1 : ZMod (p ^ k)) = 0 := Multiplicative.ofAdd.injective h1
    have hdvd : p ^ k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ k)).mp (by simpa using h0)
    have hle : p ^ k ≤ 1 := Nat.le_of_dvd one_pos hdvd
    have h2le : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have hnot_snd_one_mid : ∀ j a, (zmodProdGen p k (.inr (.inl (j, a)))).2 ≠ 1 := by
    intro j a h1
    have h0 : ((p ^ (j.val + 1) : ℕ) : ZMod (p ^ k)) = 0 := Multiplicative.ofAdd.injective h1
    have hdvd : p ^ k ∣ p ^ (j.val + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle : p ^ k ≤ p ^ (j.val + 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (j.val + 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hnot_pi_zero_inl :
      ∀ i : Fin p, π (Multiplicative.toAdd (zmodProdGen p k (.inl i)).2) ≠ 0 := by
    intro i h0
    change π 1 = 0 at h0
    rw [map_one] at h0
    exact one_ne_zero h0
  intro t₁ t₂ hEq
  rcases t₁ with i₁ | ⟨j₁, a₁⟩ | ⟨⟩ <;> rcases t₂ with i₂ | ⟨j₂, a₂⟩ | ⟨⟩
  · have hmem : zmodProdGen p k (.inl i₁) ∈ Subgroup.zpowers (zmodProdGen p k (.inl i₂)) := by
      change Subgroup.zpowers (zmodProdGen p k (.inl i₁)) =
        Subgroup.zpowers (zmodProdGen p k (.inl i₂)) at hEq
      rw [← hEq]; exact Subgroup.mem_zpowers _
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    have hm1 : ((m : ℕ) : ZMod p) * (i₂ : ZMod p) = (i₁ : ZMod p) := by
      have := congrArg (Multiplicative.toAdd ∘ Prod.fst) hm
      simpa [zmodProdGen, nsmul_eq_mul] using this
    have hm2 : ((m : ℕ) : ZMod (p ^ k)) = 1 := by
      have := congrArg (Multiplicative.toAdd ∘ Prod.snd) hm
      simpa [zmodProdGen, nsmul_eq_mul] using this
    have hmp : ((m : ℕ) : ZMod p) = 1 := by
      have := congrArg π hm2
      simpa [π, map_one] using this
    rw [hmp, one_mul] at hm1
    have hval := congrArg ZMod.val hm1
    rw [ZMod.val_natCast_of_lt i₂.isLt, ZMod.val_natCast_of_lt i₁.isLt] at hval
    exact congrArg Sum.inl (Fin.ext hval.symm)
  · exfalso
    have hmem : zmodProdGen p k (.inl i₁) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₂, a₂)))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inl i₁)) =
        Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₂, a₂)))) at hEq
      rw [← hEq]; exact Subgroup.mem_zpowers _
    exact hnot_pi_zero_inl i₁ (hmem_pi_eq_zero j₂ a₂ _ hmem)
  · exfalso
    have hmem : zmodProdGen p k (.inl i₁) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inl i₁)) =
        Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) at hEq
      rw [← hEq]; exact Subgroup.mem_zpowers _
    exact hnot_snd_one_inl i₁ (hmem_snd_eq_one _ hmem)
  · exfalso
    have hmem : zmodProdGen p k (.inl i₂) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₁)))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₁)))) =
        Subgroup.zpowers (zmodProdGen p k (.inl i₂)) at hEq
      rw [hEq]; exact Subgroup.mem_zpowers _
    exact hnot_pi_zero_inl i₂ (hmem_pi_eq_zero j₁ a₁ _ hmem)
  · have hcard : Nat.card ↥(Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₁))))) =
        Nat.card ↥(Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₂, a₂))))) :=
      congrArg (fun S : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))) ↦
        Nat.card ↥S) hEq
    rw [Nat.card_zpowers, Nat.card_zpowers, zmodProdGen_orderOf_mid hp hk,
      zmodProdGen_orderOf_mid hp hk] at hcard
    have hexp : k - (j₁.val + 1) = k - (j₂.val + 1) := Nat.pow_right_injective hp.two_le hcard
    have hj_eq : j₁ = j₂ := Fin.ext (by omega)
    subst hj_eq
    have hmem : zmodProdGen p k (.inr (.inl (j₁, a₁))) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₂)))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₁)))) =
        Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₂)))) at hEq
      rw [← hEq]; exact Subgroup.mem_zpowers _
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    have hm1 : ((m : ℕ) : ZMod p) * a₂.val = a₁.val := by
      have := congrArg (Multiplicative.toAdd ∘ Prod.fst) hm
      simpa [zmodProdGen, nsmul_eq_mul] using this
    have hm2 : ((m : ℕ) : ZMod (p ^ k)) * ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) =
        ((p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) := by
      have := congrArg (Multiplicative.toAdd ∘ Prod.snd) hm
      simpa [zmodProdGen, nsmul_eq_mul] using this
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, zero_mul] at hm1
      exact a₁.property hm1.symm
    have hsub : (((m - 1) * p ^ (j₁.val + 1) : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one, sub_mul,
        one_mul, hm2, sub_self]
    have hdvd : p ^ k ∣ (m - 1) * p ^ (j₁.val + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hpow_eq : p ^ k = p ^ (k - (j₁.val + 1)) * p ^ (j₁.val + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow_eq] at hdvd
    have hdvd' : p ^ (k - (j₁.val + 1)) ∣ m - 1 :=
      (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdvd
    have hpdvd : p ∣ m - 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd'
    have hmp : ((m : ℕ) : ZMod p) = 1 := by
      have hm1z : (((m - 1 : ℕ) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one, sub_eq_zero] at hm1z
      exact hm1z
    rw [hmp, one_mul] at hm1
    exact congrArg (fun x ↦ Sum.inr (Sum.inl (j₁, x))) (Subtype.ext hm1.symm)
  · exfalso
    have hmem : zmodProdGen p k (.inr (.inl (j₁, a₁))) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₁, a₁)))) =
        Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) at hEq
      rw [← hEq]; exact Subgroup.mem_zpowers _
    exact hnot_snd_one_mid j₁ a₁ (hmem_snd_eq_one _ hmem)
  · exfalso
    have hmem : zmodProdGen p k (.inl i₂) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) =
        Subgroup.zpowers (zmodProdGen p k (.inl i₂)) at hEq
      rw [hEq]; exact Subgroup.mem_zpowers _
    exact hnot_snd_one_inl i₂ (hmem_snd_eq_one _ hmem)
  · exfalso
    have hmem : zmodProdGen p k (.inr (.inl (j₂, a₂))) ∈
        Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) := by
      change Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) =
        Subgroup.zpowers (zmodProdGen p k (.inr (.inl (j₂, a₂)))) at hEq
      rw [hEq]; exact Subgroup.mem_zpowers _
    exact hnot_snd_one_mid j₂ a₂ (hmem_snd_eq_one _ hmem)
  · rfl

private lemma zmodProd_phi_surjective {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (M : ↥(maximalCyclicSubgroups (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))))) :
    ∃ t : ZModProdIdx p k, Subgroup.zpowers (zmodProdGen p k t) = M.val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hM : IsMaximalCyclicSubgroup M.val := mem_maximalCyclicSubgroups_iff.mp M.property
  obtain ⟨g, hg⟩ := M.val.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  rcases g with ⟨a, b⟩
  let a' : ZMod p := Multiplicative.toAdd a
  let b' : ZMod (p ^ k) := Multiplicative.toAdd b
  by_cases ha : a' = 0
  · have ha1 : a = 1 := Multiplicative.toAdd.injective ha
    have hle : M.val ≤ Subgroup.zpowers (zmodProdGen p k (.inl 0)) := by
      rw [← hg, Subgroup.zpowers_le, ha1]
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨(b'.val : ℤ), ?_⟩
      ext
      · simp [zmodProdGen]
      · change Multiplicative.ofAdd (((b'.val : ℤ) • (1 : ZMod (p ^ k)))) = b
        simp [b']
    exact ⟨.inl 0, (hM.eq_of_le (Subgroup.isCyclic_zpowers _) hle).symm⟩
  · by_cases hb : b' = 0
    · have hb1 : b = 1 := Multiplicative.toAdd.injective hb
      have hle : M.val ≤ Subgroup.zpowers (zmodProdGen p k (.inr (.inr ()))) := by
        rw [← hg, Subgroup.zpowers_le, hb1]
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨(a'.val : ℤ), ?_⟩
        ext
        · change Multiplicative.ofAdd (((a'.val : ℤ) • (1 : ZMod p))) = a
          simp [a']
        · simp [zmodProdGen]
      exact ⟨.inr (.inr ()), (hM.eq_of_le (Subgroup.isCyclic_zpowers _) hle).symm⟩
    · have hbval_pos : 0 < b'.val := Nat.pos_of_ne_zero fun hz ↦
        hb (by rw [← ZMod.natCast_zmod_val b', hz, Nat.cast_zero])
      let j : ℕ := b'.val.factorization p
      let c : ℕ := b'.val / p ^ j
      have hjc : p ^ j * c = b'.val := Nat.ordProj_mul_ordCompl_eq_self b'.val p
      have hc_not_dvd : ¬ p ∣ c := Nat.not_dvd_ordCompl hp hbval_pos.ne'
      have hj_lt : j < k := by
        by_contra hge
        have hpk_le : p ^ k ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
        have hc_pos : 0 < c := Nat.pos_of_ne_zero fun hc0 ↦ by
          rw [hc0, mul_zero] at hjc; exact hbval_pos.ne' hjc.symm
        have hle_val : p ^ k ≤ b'.val := by
          calc p ^ k ≤ p ^ j := hpk_le
            _ = p ^ j * 1 := (mul_one _).symm
            _ ≤ p ^ j * c := Nat.mul_le_mul_left _ hc_pos
            _ = b'.val := hjc
        exact absurd hle_val (not_le_of_gt b'.val_lt)
      have hcop_ck : Nat.Coprime c (p ^ k) :=
        (hp.coprime_iff_not_dvd.mpr hc_not_dvd).symm.pow_right k
      let r : ℕ := Int.toNat (c.gcdA (p ^ k) % ((p ^ k : ℕ) : ℤ))
      have hr_mod : (c * r) % p ^ k = 1 := by
        have hpk_pos : (0 : ℤ) < p ^ k := Int.natCast_pos.mpr (pow_pos hp.pos k)
        have hr_nonneg : 0 ≤ c.gcdA (p ^ k) % ((p ^ k : ℕ) : ℤ) :=
          Int.emod_nonneg _ hpk_pos.ne'
        have hr_int : (r : ℤ) = c.gcdA (p ^ k) % ((p ^ k : ℕ) : ℤ) :=
          Int.toNat_of_nonneg hr_nonneg
        have hbez : (1 : ℤ) = (c : ℤ) * c.gcdA (p ^ k) + ((p ^ k : ℕ) : ℤ) * c.gcdB (p ^ k) := by
          have := Nat.gcd_eq_gcd_ab c (p ^ k)
          rw [hcop_ck] at this
          exact this
        have h1lt : (1 : ℤ) < ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast Nat.one_lt_pow (by omega) hp.one_lt
        have hmod_int : (((c * r : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ) = 1 := by
          rw [Nat.cast_mul, hr_int, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          have hc_eq : (c : ℤ) * c.gcdA (p ^ k) =
              1 + ((p ^ k : ℕ) : ℤ) * (-c.gcdB (p ^ k)) := by
            rw [mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
            exact hbez.symm
          rw [hc_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt zero_le_one h1lt]
        exact Int.ofNat.inj (by push_cast; exact hmod_int)
      have hcop_rk : Nat.Coprime r (p ^ k) := by
        refine Nat.coprime_of_dvd' fun q hq hqr hqpk ↦ ?_
        have hqc : q ∣ c * r := dvd_mul_of_dvd_right hqr c
        have hdiv : q ∣ (c * r) % p ^ k :=
          (Nat.dvd_mod_iff hqpk).mpr hqc
        rw [hr_mod] at hdiv
        exact absurd hdiv hq.not_dvd_one
      have hr_not_dvd : ¬ p ∣ r := fun hpr ↦ by
        have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
        have h1 : p ∣ 1 := Nat.dvd_trans (Nat.dvd_gcd hpr hpk) (by rw [hcop_rk])
        exact hp.not_dvd_one h1
      have hr_mod_eq : ((r * c : ℕ) : ZMod (p ^ k)) = 1 := by
        rw [← ZMod.natCast_mod, mul_comm, hr_mod, Nat.cast_one]
      have hrb : (r • b') = ((p ^ j : ℕ) : ZMod (p ^ k)) := by
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val b', ← hjc, Nat.cast_mul]
        calc (r : ZMod (p ^ k)) * ((p ^ j : ℕ) * (c : ZMod (p ^ k)))
            = ((r * c : ℕ) : ZMod (p ^ k)) * (p ^ j : ℕ) := by push_cast; ring
          _ = 1 * (p ^ j : ℕ) := by rw [hr_mod_eq]
          _ = (p ^ j : ℕ) := one_mul _
      have hra : (r • a') ≠ 0 := by
        intro h0
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val a', ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff] at h0
        rcases hp.dvd_mul.mp h0 with hpr | hpa
        · exact hr_not_dvd hpr
        · apply ha
          rw [← ZMod.natCast_zmod_val a', ZMod.natCast_eq_zero_iff]
          exact hpa
      have hord_dvd : orderOf (a, b) ∣ p ^ k :=
        orderOf_dvd_of_pow_eq_one (zmod_prod_pow_eq_one hk (a, b))
      have hpow_eq : Subgroup.zpowers ((a, b) ^ r) = M.val := by
        rw [← hg]
        exact zpowers_pow_eq_self_of_coprime (hcop_rk.coprime_dvd_right hord_dvd)
      rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos
      · have hj0' : j = 0 := hj0.symm
        refine ⟨.inl ⟨(r • a').val, (r • a').val_lt⟩, ?_⟩
        rw [← hpow_eq]
        congr 1
        ext
        · change Multiplicative.ofAdd (((r • a').val : ℕ) : ZMod p) = Multiplicative.ofAdd (r • a')
          rw [ZMod.natCast_zmod_val]
        · change Multiplicative.ofAdd (1 : ZMod (p ^ k)) = Multiplicative.ofAdd (r • b')
          rw [hrb, hj0', pow_zero, Nat.cast_one]
      · refine ⟨.inr (.inl (⟨j - 1, by omega⟩, ⟨r • a', hra⟩)), ?_⟩
        rw [← hpow_eq]
        congr 1
        ext
        · rfl
        · change Multiplicative.ofAdd ((p ^ (j - 1 + 1) : ℕ) : ZMod (p ^ k)) =
            Multiplicative.ofAdd (r • b')
          rw [hrb, Nat.sub_add_cancel hj_pos]

/-- Exact maximal irredundant cover size of $C_p \times C_{p^k}$ (`p` prime, `1 ≤ k`):
`k * p - k + 2`. -/
theorem maxIrredundantCoverSize_zmod_prod_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    maxIrredundantCoverSize (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))) =
      k * p - k + 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  let f : ZModProdIdx p k →
      ↥(maximalCyclicSubgroups (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k)))) :=
    fun t ↦ ⟨Subgroup.zpowers (zmodProdGen p k t), zmodProdGen_isMaximalCyclic hp hk t⟩
  have hfbij : Function.Bijective f :=
    ⟨fun t₁ t₂ hEq ↦ zmodProd_phi_injective hp hk (congrArg Subtype.val hEq),
     fun M ↦ let ⟨t, ht⟩ := zmodProd_phi_surjective hp hk M; ⟨t, Subtype.ext ht⟩⟩
  have hcard_nz : Nat.card {a : ZMod p // a ≠ 0} = p - 1 := by
    have : Fintype {a : ZMod p // a ≠ 0} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp only [Fintype.card_unique, ZMod.card]
  have hcard_idx : Nat.card (ZModProdIdx p k) = k * p - k + 2 := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      hcard_nz, Nat.card_unique]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
    have h1 : (k' + 1) * (p' + 2) = k' * p' + 2 * k' + p' + 2 := by ring
    have h2 : (k' + 1 - 1) * (p' + 2 - 1) = k' * p' + k' := by simp; ring
    omega
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hfbij), hcard_idx]

end ZModProdZModPow

end Group

/-! ### 5. Exact Maximal Cover Sizes of Dihedral and Generalized Quaternion Groups -/

namespace DihedralGroup

private lemma isMaximalCyclicSubgroup_rotations {n : ℕ} (hn : 2 ≤ n) :
    Group.IsMaximalCyclicSubgroup (TauCeti.dihedralRotations n) := by
  refine ⟨TauCeti.isCyclic_dihedralRotations n, fun K hK hle ↦ ?_⟩
  by_contra hne
  have hnot : ¬ K ≤ TauCeti.dihedralRotations n := fun hle' ↦ hne (le_antisymm hle hle')
  have hsr : ∃ j : ZMod n, sr j ∈ K := by
    by_contra hno
    push Not at hno
    refine hnot fun g hg ↦ ?_
    rcases g with i | j
    · exact TauCeti.r_mem_dihedralRotations i
    · exact absurd hg (hno j)
  obtain ⟨j, hj⟩ := hsr
  have htop : K = ⊤ := (Subgroup.eq_top_iff' K).mpr fun g ↦ by
    rcases g with i | k
    · exact hle (TauCeti.r_mem_dihedralRotations i)
    · have hmul : sr j * r (k - j) = sr k := by rw [sr_mul_r, add_sub_cancel]
      exact hmul ▸ K.mul_mem hj (hle (TauCeti.r_mem_dihedralRotations (k - j)))
  have hcycK : IsCyclic K := hK
  have hcycD : IsCyclic (DihedralGroup n) :=
    isCyclic_of_surjective _ ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).surjective
  exact DihedralGroup.not_isCyclic (by omega) hcycD

private lemma isMaximalCyclicSubgroup_zpowers_sr {n : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (sr i : DihedralGroup n)) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨Subgroup.isCyclic_zpowers (sr i), fun K hK hle ↦ ?_⟩
  obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  rcases z with j | j
  · exfalso
    have hsub : Subgroup.zpowers (r j) ≤ TauCeti.dihedralRotations n :=
      Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations j)
    exact TauCeti.sr_notMem_dihedralRotations i (hsub (hle (Subgroup.mem_zpowers (sr i))))
  · have hcard₁ : Nat.card ↥(Subgroup.zpowers (sr i : DihedralGroup n)) = 2 := by
      rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
    have hcard₂ : Nat.card ↥(Subgroup.zpowers (sr j : DihedralGroup n)) = 2 := by
      rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
    exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq (hcard₂.trans hcard₁.symm))

/-- Exact maximal irredundant cover size of the finite dihedral group `DihedralGroup n`
(of order `2 * n`, for `2 ≤ n`): `n + 1`. -/
theorem maxIrredundantCoverSize_eq {n : ℕ} (hn : 2 ≤ n) :
    Group.maxIrredundantCoverSize (DihedralGroup n) = n + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  let f : Option (ZMod n) → ↥(Group.maximalCyclicSubgroups (DihedralGroup n))
    | none => ⟨TauCeti.dihedralRotations n, isMaximalCyclicSubgroup_rotations hn⟩
    | some i => ⟨Subgroup.zpowers (sr i), isMaximalCyclicSubgroup_zpowers_sr hn i⟩
  have hfbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (rfl | i₁) (rfl | i₂) hEq
      · rfl
      · exfalso
        have hmem : sr i₂ ∈ TauCeti.dihedralRotations n := by
          have hsub : (f none).val = (f (some i₂)).val := congrArg Subtype.val hEq
          rw [show (f none).val = TauCeti.dihedralRotations n from rfl,
            show (f (some i₂)).val = Subgroup.zpowers (sr i₂) from rfl] at hsub
          rw [hsub]
          exact Subgroup.mem_zpowers (sr i₂)
        exact TauCeti.sr_notMem_dihedralRotations i₂ hmem
      · exfalso
        have hmem : sr i₁ ∈ TauCeti.dihedralRotations n := by
          have hsub : (f (some i₁)).val = (f none).val := congrArg Subtype.val hEq
          rw [show (f none).val = TauCeti.dihedralRotations n from rfl,
            show (f (some i₁)).val = Subgroup.zpowers (sr i₁) from rfl] at hsub
          rw [← hsub]
          exact Subgroup.mem_zpowers (sr i₁)
        exact TauCeti.sr_notMem_dihedralRotations i₁ hmem
      · have hmem : sr i₁ ∈ Subgroup.zpowers (sr i₂) := by
          have hsub : (f (some i₁)).val = (f (some i₂)).val := congrArg Subtype.val hEq
          rw [show (f (some i₁)).val = Subgroup.zpowers (sr i₁) from rfl,
            show (f (some i₂)).val = Subgroup.zpowers (sr i₂) from rfl] at hsub
          rw [← hsub]
          exact Subgroup.mem_zpowers (sr i₁)
        rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hmem with h1 | hsr
        · exact absurd h1 (TauCeti.dihedralSr_ne_one i₁)
        · exact congrArg some (sr.inj hsr)
    · rintro ⟨M, hM⟩
      have hM' : Group.IsMaximalCyclicSubgroup M := Group.mem_maximalCyclicSubgroups_iff.mp hM
      obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
      rcases z with i | i
      · refine ⟨none, Subtype.ext ?_⟩
        exact (hM'.eq_of_le (TauCeti.isCyclic_dihedralRotations n)
          (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations i))).symm
      · exact ⟨some i, rfl⟩
  have hcard_opt : Nat.card (Option (ZMod n)) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hfbij), hcard_opt]

end DihedralGroup

namespace QuaternionGroup

private lemma not_isCyclic_of_two_le {m : ℕ} (hm : 2 ≤ m) : ¬ IsCyclic (QuaternionGroup m) := by
  intro hcyc
  have hcomm : (xa (0 : ZMod (2 * m))) * a 1 = a 1 * xa 0 := hcyc.isMulCommutative.is_comm.comm _ _
  rw [xa_mul_a, zero_add, a_mul_xa, zero_sub] at hcomm
  have h2 : (2 : ZMod (2 * m)) = 0 := by
    have := congrArg (· + 1) (xa.inj hcomm)
    simpa [one_add_one_eq_two] using this
  have hdvd : 2 * m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * m)).mp h2
  have hle : 2 * m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma isMaximalCyclicSubgroup_rotations {m : ℕ} (hm : 2 ≤ m) :
    Group.IsMaximalCyclicSubgroup (TauCeti.quaternionRotations m) := by
  refine ⟨TauCeti.isCyclic_quaternionRotations m, fun K hK hle ↦ ?_⟩
  by_contra hne
  have hnot : ¬ K ≤ TauCeti.quaternionRotations m := fun hle' ↦ hne (le_antisymm hle hle')
  have hxa : ∃ j : ZMod (2 * m), xa j ∈ K := by
    by_contra hno
    push Not at hno
    refine hnot fun g hg ↦ ?_
    rcases g with i | j
    · exact TauCeti.a_mem_quaternionRotations i
    · exact absurd hg (hno j)
  obtain ⟨j, hj⟩ := hxa
  have htop : K = ⊤ := (Subgroup.eq_top_iff' K).mpr fun g ↦ by
    rcases g with i | k
    · exact hle (TauCeti.a_mem_quaternionRotations i)
    · have hmul : xa j * a (k - j) = xa k := by rw [xa_mul_a, add_sub_cancel]
      exact hmul ▸ K.mul_mem hj (hle (TauCeti.a_mem_quaternionRotations (k - j)))
  have hcycK : IsCyclic K := hK
  have hcycQ : IsCyclic (QuaternionGroup m) :=
    isCyclic_of_surjective _ ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).surjective
  exact not_isCyclic_of_two_le hm hcycQ

private lemma isMaximalCyclicSubgroup_zpowers_xa {m : ℕ} (hm : 2 ≤ m) (j : ZMod (2 * m)) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (xa j : QuaternionGroup m)) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨Subgroup.isCyclic_zpowers (xa j), fun K hK hle ↦ ?_⟩
  obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  rcases z with i | i
  · exfalso
    have hsub : Subgroup.zpowers (a i) ≤ TauCeti.quaternionRotations m :=
      Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations i)
    exact TauCeti.xa_notMem_quaternionRotations j (hsub (hle (Subgroup.mem_zpowers (xa j))))
  · have hcard₁ : Nat.card ↥(Subgroup.zpowers (xa j : QuaternionGroup m)) = 4 := by
      rw [Nat.card_zpowers, QuaternionGroup.orderOf_xa]
    have hcard₂ : Nat.card ↥(Subgroup.zpowers (xa i : QuaternionGroup m)) = 4 := by
      rw [Nat.card_zpowers, QuaternionGroup.orderOf_xa]
    exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq (hcard₂.trans hcard₁.symm))

private lemma xa_mem_zpowers_xa_iff {m : ℕ} (hm : 2 ≤ m) (j l : ZMod (2 * m)) :
    xa l ∈ Subgroup.zpowers (xa j : QuaternionGroup m) ↔ l = j ∨ l = j + (m : ZMod (2 * m)) := by
  have : NeZero m := ⟨by omega⟩
  have h3 : (xa j : QuaternionGroup m) ^ 3 = xa (j + (m : ZMod (2 * m))) := by
    calc (xa j : QuaternionGroup m) ^ 3
        = (xa j : QuaternionGroup m) ^ 2 * xa j := by rw [pow_succ]
      _ = a (m : ZMod (2 * m)) * xa j := by rw [xa_sq]
      _ = xa (j - (m : ZMod (2 * m))) := a_mul_xa _ _
      _ = xa (j + (m : ZMod (2 * m))) := by
          congr 1
          rw [sub_eq_iff_eq_add, add_assoc, ← two_mul,
            show (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by
              push_cast; ring,
            ZMod.natCast_self, add_zero]
  constructor
  · intro hl
    obtain ⟨t, ht⟩ := mem_powers_iff_mem_zpowers.mpr hl
    dsimp only at ht
    have ht' : (xa j : QuaternionGroup m) ^ (t % 4) = xa l := by
      have h4 : (xa j : QuaternionGroup m) ^ 4 = 1 := xa_pow_four j
      rw [← Nat.div_add_mod t 4, pow_add, pow_mul, h4, one_pow, one_mul] at ht
      exact ht
    have hlt : t % 4 < 4 := Nat.mod_lt t (by decide)
    interval_cases t % 4
    · simp only [pow_zero, one_def] at ht'; nomatch ht'
    · simp only [pow_one, xa.injEq] at ht'; exact Or.inl ht'.symm
    · simp only [xa_sq] at ht'; nomatch ht'
    · rw [h3, xa.injEq] at ht'; exact Or.inr ht'.symm
  · rintro (rfl | rfl)
    · exact Subgroup.mem_zpowers _
    · rw [← h3]
      exact Subgroup.npow_mem_zpowers (xa j) 3

/-- Exact maximal irredundant cover size of `QuaternionGroup n` (`2 ≤ n`, of order `4 * n`):
`n + 1`. -/
theorem maxIrredundantCoverSize_eq {n : ℕ} (hn : 2 ≤ n) :
    Group.maxIrredundantCoverSize (QuaternionGroup n) = n + 1 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups]
  let f : Option (ZMod n) → ↥(Group.maximalCyclicSubgroups (QuaternionGroup n))
    | none => ⟨TauCeti.quaternionRotations n, isMaximalCyclicSubgroup_rotations hn⟩
    | some i =>
        ⟨Subgroup.zpowers (xa (i.val : ZMod (2 * n))), isMaximalCyclicSubgroup_zpowers_xa hn _⟩
  have hfbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (rfl | i₁) (rfl | i₂) hEq
      · rfl
      · exfalso
        have hmem : xa (i₂.val : ZMod (2 * n)) ∈ TauCeti.quaternionRotations n := by
          have hsub : (f none).val = (f (some i₂)).val := congrArg Subtype.val hEq
          rw [show (f none).val = TauCeti.quaternionRotations n from rfl,
            show (f (some i₂)).val = Subgroup.zpowers (xa (i₂.val : ZMod (2 * n))) from rfl] at hsub
          rw [hsub]
          exact Subgroup.mem_zpowers _
        exact TauCeti.xa_notMem_quaternionRotations _ hmem
      · exfalso
        have hmem : xa (i₁.val : ZMod (2 * n)) ∈ TauCeti.quaternionRotations n := by
          have hsub : (f (some i₁)).val = (f none).val := congrArg Subtype.val hEq
          rw [show (f none).val = TauCeti.quaternionRotations n from rfl,
            show (f (some i₁)).val = Subgroup.zpowers (xa (i₁.val : ZMod (2 * n))) from rfl] at hsub
          rw [← hsub]
          exact Subgroup.mem_zpowers _
        exact TauCeti.xa_notMem_quaternionRotations _ hmem
      · have hmem : xa (i₁.val : ZMod (2 * n)) ∈
            Subgroup.zpowers (xa (i₂.val : ZMod (2 * n))) := by
          have hsub : (f (some i₁)).val = (f (some i₂)).val := congrArg Subtype.val hEq
          rw [show (f (some i₁)).val = Subgroup.zpowers (xa (i₁.val : ZMod (2 * n))) from rfl,
            show (f (some i₂)).val = Subgroup.zpowers (xa (i₂.val : ZMod (2 * n))) from rfl] at hsub
          rw [← hsub]
          exact Subgroup.mem_zpowers _
        rcases (xa_mem_zpowers_xa_iff hn _ _).mp hmem with heq | heq
        · have hval := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (lt_trans i₁.val_lt (by omega)),
            ZMod.val_natCast_of_lt (lt_trans i₂.val_lt (by omega))] at hval
          exact congrArg some (ZMod.val_injective n hval)
        · exfalso
          have heq' : ((i₁.val : ℕ) : ZMod (2 * n)) = ((i₂.val + n : ℕ) : ZMod (2 * n)) := by
            simpa [Nat.cast_add] using heq
          have hval := congrArg ZMod.val heq'
          rw [ZMod.val_natCast_of_lt (lt_trans i₁.val_lt (by omega)),
            ZMod.val_natCast_of_lt (by have := i₂.val_lt; omega)] at hval
          have := i₁.val_lt
          omega
    · rintro ⟨M, hM⟩
      have hM' : Group.IsMaximalCyclicSubgroup M := Group.mem_maximalCyclicSubgroups_iff.mp hM
      obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
      rcases z with j | j
      · refine ⟨none, Subtype.ext ?_⟩
        exact (hM'.eq_of_le (TauCeti.isCyclic_quaternionRotations n)
          (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations j))).symm
      · by_cases hj : j.val < n
        · refine ⟨some (j.val : ZMod n), Subtype.ext ?_⟩
          dsimp only [f]
          rw [ZMod.val_natCast_of_lt hj, ZMod.natCast_zmod_val]
        · have hle : Subgroup.zpowers (xa j) ≤
              Subgroup.zpowers
                (xa (((((j.val - n : ℕ) : ZMod n)).val : ℕ) : ZMod (2 * n))) := by
            rw [Subgroup.zpowers_le, xa_mem_zpowers_xa_iff hn]
            right
            rw [ZMod.val_natCast_of_lt (by have := j.val_lt; omega),
              Nat.cast_sub (not_lt.mp hj), sub_add_cancel, ZMod.natCast_zmod_val]
          refine ⟨some ((j.val - n : ℕ) : ZMod n), Subtype.ext ?_⟩
          exact (hM'.eq_of_le (Subgroup.isCyclic_zpowers _) hle).symm
  have hcard_opt : Nat.card (Option (ZMod n)) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hfbij), hcard_opt]

/-- Exact maximal irredundant cover size of the generalized quaternion group
`QuaternionGroup (2 ^ k)` (`1 ≤ k`, of order `2 ^ (k + 2)`): `2 ^ k + 1`. -/
theorem maxIrredundantCoverSize_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Group.maxIrredundantCoverSize (QuaternionGroup (2 ^ k)) = 2 ^ k + 1 :=
  maxIrredundantCoverSize_eq
    (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk))

/-- Exact maximal irredundant cover size of `QuaternionGroup (2 ^ (n - 2))` (`3 ≤ n`, of order
`2 ^ n`): `2 ^ (n - 2) + 1`. -/
theorem maxIrredundantCoverSize_two_pow_sub {n : ℕ} (hn : 3 ≤ n) :
    Group.maxIrredundantCoverSize (QuaternionGroup (2 ^ (n - 2))) = 2 ^ (n - 2) + 1 :=
  maxIrredundantCoverSize_two_pow (by omega)

end QuaternionGroup

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace DihedralGroup

/-- Concrete evaluation: `DihedralGroup 3` ($S_3$, of order `6`) has maximal irredundant cover
size `4`. -/
theorem maxIrredundantCoverSize_three :
    Group.maxIrredundantCoverSize (DihedralGroup 3) = 4 :=
  maxIrredundantCoverSize_eq (by decide)

/-- Boundary sharpness witness at `n = 1`: `DihedralGroup 1` (cyclic of order `2`) has maximal
irredundant cover size `1`, showing that `2 ≤ n` is indispensable in
`DihedralGroup.maxIrredundantCoverSize_eq`. -/
theorem maxIrredundantCoverSize_one :
    Group.maxIrredundantCoverSize (DihedralGroup 1) = 1 :=
  Group.maxIrredundantCoverSize_eq_one_iff_isCyclic.mpr (DihedralGroup.isCyclic_iff.mpr rfl)

end DihedralGroup

namespace QuaternionGroup

/-- Concrete evaluation: `QuaternionGroup 2` ($Q_8$, of order `8`) has maximal irredundant cover
size `3`. -/
theorem maxIrredundantCoverSize_two :
    Group.maxIrredundantCoverSize (QuaternionGroup 2) = 3 :=
  maxIrredundantCoverSize_eq (by decide)

end QuaternionGroup
