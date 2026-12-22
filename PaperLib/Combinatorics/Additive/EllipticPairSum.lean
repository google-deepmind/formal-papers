module

public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import Mathlib.Algebra.Module.Torsion.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Pairing and Coset Infrastructure for Restricted Subset Sums in Finite Abelian Groups

This module provides pairing-involution bounds, disjoint-pair extraction lemmas, `2`-torsion
divisibility and doubling-image cardinality invariants, small-sum surjectivity criteria
(`k = 2, 3`), and index-`2` coset decompositions for restricted `k`-subset sums in general finite
abelian groups.

## Main declarations

* `PaperLib.AddCommGroup.pairSet`: finset of unordered `2`-element subsets `{x, c - x} ⊆ U` with
  `x ≠ c - x`.
* `PaperLib.AddCommGroup.two_mul_card_pairSet_ge` and `PaperLib.AddCommGroup.card_pairSet_bounds`:
  fundamental pairing inequalities and equality rigidity for `pairSet U c`.
* `PaperLib.AddCommGroup.add_nsmul_mem_subsumSet_of_le_card_pairSet` and
  `PaperLib.AddCommGroup.mem_subsumSet_of_two_nsmul_mem_pairSet`: combining a base subset with
  disjoint pairs from `pairSet U c`.
* `PaperLib.AddCommGroup.natCard_torsionBy_two_dvd_card`,
  `PaperLib.AddCommGroup.natCard_nsmul_two_range`,
  `PaperLib.AddCommGroup.exists_pow_two_natCard_torsionBy_two`,
  `PaperLib.AddCommGroup.natCard_torsionBy_two_eq_one_of_not_two_dvd`, and
  `PaperLib.AddCommGroup.natCard_torsionBy_two_le_two_of_not_four_dvd`: cardinality and
  divisibility invariants of `A[2]` and `2 • A`.
* `PaperLib.AddCommGroup.subsumSet_two_eq_univ_of_two_mul_gt` and
  `PaperLib.AddCommGroup.subsumSet_three_eq_univ`: surjectivity for `k = 2` and `k = 3`.
* `PaperLib.AddCommGroup.two_nsmul_eq_zero_of_disjoint_pairSet`: equality rigidity on `S \ p₁`
  and `S \ p₂` for two disjoint zero-sum pairs in `S`.
* `PaperLib.AddCommGroup.exists_coset_decomp_of_two_dvd_card`: index-`2` subgroup decomposition of
  `S` whenever `2 ∣ |A|` and `g₀ ∉ S.val.subsumSet k`.

## References

* John E. Olson, *A combinatorial problem on finite Abelian groups, I*, J. Number Theory 1 (1969),
  8–10.
* Zhi-Wei Sun, *On Snevily's conjecture and restricted sumsets*, J. Combin. Theory Ser. A 103
  (2003), 291–304.
* Weidong Gao and Alfred Geroldinger, *Zero-sum problems in finite abelian groups: A survey*,
  Expo. Math. 24 (2006), 337–369.
* Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing, *A new construction of nonlinear codes via
  algebraic function fields*, arXiv:2208.14569 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.AddCommGroup

section SubsetSumBasic

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- Membership in `S.val.subsumSet k` in terms of `Finset` subsets of `S`. -/
theorem mem_subsumSet_iff_exists_finset {S : Finset A} {k : ℕ} {g : A} :
    g ∈ S.val.subsumSet k ↔ ∃ T ⊆ S, T.card = k ∧ T.sum id = g := by
  rw [Multiset.mem_subsumSet]
  constructor
  · rintro ⟨T, hTS, hTc, rfl⟩
    have hnd : T.Nodup := Multiset.nodup_of_le hTS S.nodup
    refine ⟨⟨T, hnd⟩, Finset.val_le_iff.mp hTS, hTc, ?_⟩
    simp
  · rintro ⟨T, hTS, hTc, rfl⟩
    exact ⟨T.val, Finset.val_le_iff.mpr hTS, hTc, by simp⟩

/-- Complement symmetry for restricted `k`-subset sums of a `Finset`. -/
theorem subsumSet_sub_eq_image (S : Finset A) {k : ℕ} (hk : k ≤ S.card) :
    S.val.subsumSet (S.card - k) = (S.val.subsumSet k).image (S.sum id - ·) := by
  ext g
  simp only [Finset.mem_image, Multiset.mem_subsumSet]
  constructor
  · rintro ⟨T, hTS, hTc, rfl⟩
    refine ⟨(S.val - T).sum, ⟨S.val - T, Multiset.sub_le_self S.val T, ?_, rfl⟩, ?_⟩
    · rw [Multiset.card_sub hTS, hTc, ← Finset.card_def]
      omega
    · have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hTS)
      rw [Multiset.sum_add] at hs
      have hSsum : S.sum id = S.val.sum := by simp
      rw [hSsum, ← hs, add_sub_cancel_left]
  · rintro ⟨y, ⟨T, hTS, hTc, rfl⟩, rfl⟩
    refine ⟨S.val - T, Multiset.sub_le_self S.val T, ?_, ?_⟩
    · rw [Multiset.card_sub hTS, hTc, ← Finset.card_def]
    · have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hTS)
      rw [Multiset.sum_add] at hs
      have hSsum : S.sum id = S.val.sum := by simp
      rw [hSsum, ← hs, add_sub_cancel_right]

/-- Complement symmetry preserves full coverage `S.val.subsumSet k = Finset.univ`. -/
theorem subsumSet_sub_eq_univ [Fintype A] {S : Finset A} {k : ℕ} (hk : k ≤ S.card)
    (huniv : S.val.subsumSet k = Finset.univ) :
    S.val.subsumSet (S.card - k) = Finset.univ := by
  rw [subsumSet_sub_eq_image S hk, huniv]
  exact Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_inj.mp h), Finset.card_univ])

/-- Complement symmetry preserves non-surjectivity `S.val.subsumSet k ≠ Finset.univ`. -/
theorem subsumSet_sub_ne_univ_iff [Fintype A] {S : Finset A} {k : ℕ} (hk : k ≤ S.card) :
    S.val.subsumSet (S.card - k) ≠ Finset.univ ↔ S.val.subsumSet k ≠ Finset.univ := by
  rw [subsumSet_sub_eq_image S hk, ne_eq, ne_eq, not_iff_not]
  have hinj : Function.Injective (fun x : A ↦ S.sum id - x) := fun _ _ h ↦ sub_right_inj.mp h
  constructor
  · intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hc
    exact Finset.eq_univ_of_card _ hc
  · intro h
    rw [h]
    exact Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ])

/-- The finset of unordered `2`-element pairs `{x, c - x} ⊆ U` with `x ≠ c - x`. -/
@[expose]
def pairSet (U : Finset A) (c : A) : Finset (Finset A) :=
  (U.filter fun x ↦ x ≠ c - x ∧ c - x ∈ U).image fun x ↦ {x, c - x}

/-- Defining formula for `pairSet`. -/
theorem pairSet_def (U : Finset A) (c : A) :
    pairSet U c = (U.filter fun x ↦ x ≠ c - x ∧ c - x ∈ U).image fun x ↦ {x, c - x} := rfl

/-- Membership characterization for `pairSet U c`. -/
theorem mem_pairSet {U : Finset A} {c : A} {p : Finset A} :
    p ∈ pairSet U c ↔ ∃ x ∈ U, x ≠ c - x ∧ c - x ∈ U ∧ p = {x, c - x} := by
  simp only [pairSet_def, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨x, ⟨hxU, hne, hcx⟩, hp⟩ ↦ ⟨x, hxU, hne, hcx, hp.symm⟩,
    fun ⟨x, hxU, hne, hcx, hp⟩ ↦ ⟨x, ⟨hxU, hne, hcx⟩, hp.symm⟩⟩

/-- Every pair in `pairSet U c` is a `2`-element subset of `U` with sum `c`. -/
theorem pairSet_spec {U : Finset A} {c : A} {p : Finset A} (hp : p ∈ pairSet U c) :
    p ⊆ U ∧ p.card = 2 ∧ p.sum id = c := by
  obtain ⟨x, hxU, hne, hcx, rfl⟩ := mem_pairSet.mp hp
  refine ⟨Finset.insert_subset_iff.mpr ⟨hxU, Finset.singleton_subset_iff.mpr hcx⟩,
    Finset.card_pair hne, ?_⟩
  rw [Finset.sum_pair hne, id_eq, id_eq, add_sub_cancel]

/-- An element of a pair in `pairSet U c` cannot satisfy `2 • z = c`. -/
theorem not_two_nsmul_mem_pairSet {U : Finset A} {c z : A} {p : Finset A}
    (hp : p ∈ pairSet U c) (hzp : z ∈ p) : 2 • z ≠ c := fun h2z ↦ by
  obtain ⟨x, _, hne, _, rfl⟩ := mem_pairSet.mp hp
  have hzz : z = c - z := eq_sub_of_add_eq (two_nsmul z ▸ h2z)
  rcases Finset.mem_insert.mp hzp with rfl | hz'
  · exact hne hzz
  · have hzx : z = c - x := Finset.mem_singleton.mp hz'
    have hx_eq : x = c - z := eq_sub_of_add_eq (by rw [hzx, add_comm, sub_add_cancel])
    exact hne (hx_eq.trans hzz.symm |>.trans hzx)

/-- Distinct pairs in `pairSet U c` are pairwise disjoint. -/
theorem pairSet_pairwiseDisjoint (U : Finset A) (c : A) :
    (pairSet U c : Set (Finset A)).PairwiseDisjoint (fun p ↦ p) := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, _, _, _, rfl⟩ := mem_pairSet.mp hp₁
  obtain ⟨x₂, _, _, _, rfl⟩ := mem_pairSet.mp hp₂
  have hp1_eq : ({x₁, c - x₁} : Finset A) = {z, c - z} := by
    rcases Finset.mem_insert.mp hz₁ with rfl | hz₁'
    · rfl
    · rw [Finset.mem_singleton.mp hz₁', sub_sub_cancel, Finset.pair_comm]
  have hp2_eq : ({x₂, c - x₂} : Finset A) = {z, c - z} := by
    rcases Finset.mem_insert.mp hz₂ with rfl | hz₂'
    · rfl
    · rw [Finset.mem_singleton.mp hz₂', sub_sub_cancel, Finset.pair_comm]
  exact hne (hp1_eq.trans hp2_eq.symm)

/-- Fundamental pairing inequality and equality rigidity for `pairSet U c`. -/
theorem two_mul_card_pairSet_ge [Fintype A] (U : Finset A) (c : A) :
    2 * U.card + (Finset.univ.filter fun x : A ↦ 2 • x = c).card ≤
      Fintype.card A + 2 * (U.filter fun x ↦ 2 • x = c).card + 2 * (pairSet U c).card ∧
      (pairSet U c = ∅ →
        2 * U.card = Fintype.card A + (Finset.univ.filter fun x : A ↦ 2 • x = c).card →
        (Finset.univ.filter fun x : A ↦ 2 • x = c) ⊆ U ∧
          ∀ x ∉ U, c - x ∈ U ∧ c - x ≠ x) := by
  set Fc := Finset.univ.filter fun x : A ↦ 2 • x = c
  set U₁ := U.filter fun x ↦ 2 • x = c
  set U₂ := U.filter fun x ↦ x ≠ c - x ∧ c - x ∈ U
  set U₃ := U.filter fun x ↦ x ≠ c - x ∧ c - x ∉ U
  have h2_iff : ∀ x : A, 2 • x = c ↔ x = c - x := fun x ↦ by
    rw [two_nsmul, eq_sub_iff_add_eq]
  have hU_part1 : U.card = U₁.card + (U.filter fun x ↦ x ≠ c - x).card := by
    have hp := (Finset.card_filter_add_card_filter_not (s := U) (fun x ↦ 2 • x = c)).symm
    have hflt : (U.filter fun x ↦ ¬ 2 • x = c) = U.filter fun x ↦ x ≠ c - x := by
      ext x; simp [h2_iff]
    rw [hflt] at hp
    exact hp
  have hU_part2 : (U.filter fun x ↦ x ≠ c - x).card = U₂.card + U₃.card := by
    have h1 : (U.filter fun x ↦ x ≠ c - x) = U₂ ∪ U₃ := by
      ext x; simp only [U₂, U₃, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint U₂ U₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ h3.2 h2.2
    rw [h1, Finset.card_union_of_disjoint hdisj]
  have hU_card : U.card = U₁.card + U₂.card + U₃.card := by omega
  have hU₂_eq : (pairSet U c).biUnion (fun p ↦ p) = U₂ := by
    ext z
    simp only [Finset.mem_biUnion, mem_pairSet, U₂, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨x, hxU, hne, hcx, rfl⟩, hzp⟩
      rcases Finset.mem_insert.mp hzp with rfl | hzp'
      · exact ⟨hxU, hne, hcx⟩
      · rw [Finset.mem_singleton.mp hzp', sub_sub_cancel]
        exact ⟨hcx, hne.symm, hxU⟩
    · rintro ⟨hzU, hne, hcz⟩
      exact ⟨{z, c - z}, ⟨z, hzU, hne, hcz, rfl⟩, Finset.mem_insert_self _ _⟩
  have hU₂_card : U₂.card = 2 * (pairSet U c).card := by
    rw [← hU₂_eq, Finset.card_biUnion (pairSet_pairwiseDisjoint U c),
      Finset.sum_congr rfl fun p hp ↦ (pairSet_spec hp).2.1, Finset.sum_const, smul_eq_mul,
      mul_comm]
  set V₃ := U₃.image (c - ·)
  have hV₃_card : V₃.card = U₃.card :=
    Finset.card_image_of_injective U₃ fun _ _ h ↦ sub_right_inj.mp h
  have hV₃_sub : ∀ y ∈ V₃, y ∉ U ∧ y ∉ Fc := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hne, hcU⟩ := Finset.mem_filter.mp hx
    refine ⟨hcU, fun hyF ↦ hne ?_⟩
    have hy2 := (Finset.mem_filter.mp hyF).2
    rw [h2_iff, sub_sub_cancel] at hy2
    exact hy2.symm
  have hdisj_Fc_U₂ : Disjoint Fc U₂ := Finset.disjoint_left.mpr fun x hxF hx₂ ↦
    (Finset.mem_filter.mp hx₂).2.1 ((h2_iff x).mp (Finset.mem_filter.mp hxF).2)
  have hdisj_Fc_U₃ : Disjoint Fc U₃ := Finset.disjoint_left.mpr fun x hxF hx₃ ↦
    (Finset.mem_filter.mp hx₃).2.1 ((h2_iff x).mp (Finset.mem_filter.mp hxF).2)
  have hdisj_U₂_U₃ : Disjoint U₂ U₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ h3.2 h2.2
  have hdisj_Fc_V₃ : Disjoint Fc V₃ := Finset.disjoint_left.mpr fun y hyF hyV ↦
    (hV₃_sub y hyV).2 hyF
  have hdisj_U₂_V₃ : Disjoint U₂ V₃ := Finset.disjoint_left.mpr fun y hy₂ hyV ↦
    (hV₃_sub y hyV).1 (Finset.mem_filter.mp hy₂).1
  have hdisj_U₃_V₃ : Disjoint U₃ V₃ := Finset.disjoint_left.mpr fun y hy₃ hyV ↦
    (hV₃_sub y hyV).1 (Finset.mem_filter.mp hy₃).1
  have huniv_ge : Fc.card + U₂.card + 2 * U₃.card ≤ Fintype.card A := by
    have hsub := Finset.card_le_univ (Fc ∪ U₂ ∪ U₃ ∪ V₃)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_Fc_V₃, hdisj_U₂_V₃⟩, hdisj_U₃_V₃⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_Fc_U₃, hdisj_U₂_U₃⟩),
      Finset.card_union_of_disjoint hdisj_Fc_U₂, hV₃_card] at hsub
    omega
  refine ⟨by omega, fun hempty heq ↦ ?_⟩
  rw [hempty, Finset.card_empty, mul_zero] at hU₂_card
  have hU₁_sub : U₁ ⊆ Fc := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hx).2⟩
  have hU₁_le : U₁.card ≤ Fc.card := Finset.card_le_card hU₁_sub
  have hU₁_ge_Fc : Fc.card ≤ U₁.card := by
    have hmain : 2 * U.card + Fc.card ≤ Fintype.card A + 2 * U₁.card := by
      linarith [hU_card, hU₂_card, huniv_ge]
    change 2 * U.card = Fintype.card A + Fc.card at heq
    linarith
  have hU₁_eq_Fc : U₁.card = Fc.card := le_antisymm hU₁_le hU₁_ge_Fc
  have hFc_eq_U₁ : Fc = U₁ := (Finset.eq_of_subset_of_card_le hU₁_sub (by omega)).symm
  have hFc_sub_U : Fc ⊆ U := fun x hx ↦ (Finset.mem_filter.mp (hFc_eq_U₁ ▸ hx)).1
  have huniv_eq : (Fc ∪ U₃ ∪ V₃) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_Fc_V₃, hdisj_U₃_V₃⟩),
      Finset.card_union_of_disjoint hdisj_Fc_U₃, hV₃_card]
    change 2 * U.card = Fintype.card A + Fc.card at heq
    linarith [hU_card, hU₂_card, heq, hU₁_eq_Fc]
  refine ⟨hFc_sub_U, fun x hxU ↦ ?_⟩
  have hx_mem : x ∈ Fc ∪ U₃ ∪ V₃ := huniv_eq ▸ Finset.mem_univ x
  have hx_not_Fc : x ∉ Fc := fun h ↦ hxU (hFc_sub_U h)
  have hx_not_U₃ : x ∉ U₃ := fun h ↦ hxU (Finset.mem_filter.mp h).1
  have hx_V₃ : x ∈ V₃ := by
    rcases Finset.mem_union.mp hx_mem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact absurd h1 hx_not_Fc
      · exact absurd h2 hx_not_U₃
    · exact h3
  obtain ⟨y, hyU₃, hyx⟩ := Finset.mem_image.mp hx_V₃
  have hcx : c - x = y := by rw [← hyx, sub_sub_cancel]
  exact ⟨hcx ▸ (Finset.mem_filter.mp hyU₃).1, fun h ↦ hx_not_Fc
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h2_iff x).mpr h.symm⟩)⟩

/-- Exact cardinality of `{x | 2 • x = c}` when a solution exists. -/
theorem card_filter_two_nsmul_eq_of_exists [Fintype A] {c x₀ : A} (hx₀ : 2 • x₀ = c) :
    (Finset.univ.filter fun x : A ↦ 2 • x = c).card =
      Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) := by
  classical
  rw [← Fintype.card_coe]
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy A (2 : ℤ))
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.val - x₀, by
        change (2 : ℤ) • (x.val - x₀) = 0
        rw [zsmul_sub, two_zsmul, two_zsmul, ← two_nsmul, ← two_nsmul,
          (Finset.mem_filter.mp x.property).2, hx₀, sub_self]⟩
      invFun := fun y ↦ ⟨y.val + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hy2 : (2 : ℤ) • y.val = 0 := y.property
        rw [two_zsmul, ← two_nsmul] at hy2
        rw [nsmul_add, hy2, zero_add, hx₀]⟩⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.val x₀)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.val x₀) }

/-- Upper bound `|{x | 2 • x = c}| ≤ |A[2]|`. -/
theorem card_filter_two_nsmul_eq_le [Fintype A] (c : A) :
    (Finset.univ.filter fun x : A ↦ 2 • x = c).card ≤
      Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) := by
  by_cases hex : ∃ x₀ : A, 2 • x₀ = c
  · obtain ⟨x₀, hx₀⟩ := hex
    exact (card_filter_two_nsmul_eq_of_exists hx₀).le
  · push Not at hex
    have hempty : (Finset.univ.filter fun x : A ↦ 2 • x = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ↦ hex x
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Packaged pairing bounds for `pairSet U c` under `|A[2]| ≤ t₂`. -/
theorem card_pairSet_bounds [Fintype A] {U : Finset A} {c : A} {t₂ : ℕ}
    (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ t₂) :
    (c ∉ U.val.subsumSet 2 →
      2 * U.card ≤ Fintype.card A + (U.filter fun x ↦ 2 • x = c).card ∧
      2 * U.card ≤ Fintype.card A + (Finset.univ.filter fun x : A ↦ 2 • x = c).card) ∧
      2 * U.card - Fintype.card A - t₂ ≤ 2 * (pairSet U c).card ∧
      ((∀ x : A, 2 • x ≠ c) → 2 * U.card - Fintype.card A ≤ 2 * (pairSet U c).card) := by
  have hmain := (two_mul_card_pairSet_ge U c).1
  have hU₁_le : (U.filter fun x ↦ 2 • x = c).card ≤
      (Finset.univ.filter fun x : A ↦ 2 • x = c).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))
  have hFc_le : (Finset.univ.filter fun x : A ↦ 2 • x = c).card ≤ t₂ :=
    (card_filter_two_nsmul_eq_le c).trans ht₂
  refine ⟨fun hnot ↦ ?_, by omega, fun hno ↦ ?_⟩
  · have hempty : pairSet U c = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hne
      obtain ⟨hpU, hpc, hps⟩ := pairSet_spec hp
      exact hnot (mem_subsumSet_iff_exists_finset.mpr ⟨p, hpU, hpc, hps⟩)
    rw [hempty, Finset.card_empty, mul_zero, add_zero] at hmain
    omega
  · have hFc0 : (Finset.univ.filter fun x : A ↦ 2 • x = c).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ ↦ hno x
    have hU₁0 : (U.filter fun x ↦ 2 • x = c).card = 0 := by omega
    rw [hFc0, hU₁0] at hmain
    omega

/-- At most `|T|` pairs in `pairSet U c` intersect a subset `T`. -/
theorem card_filter_not_disjoint_le {U T : Finset A} (c : A) :
    ((pairSet U c).filter (fun p ↦ ¬ Disjoint p T)).card ≤ T.card := by
  let Qbad := (pairSet U c).filter (fun p ↦ ¬ Disjoint p T)
  let g : Finset A → A := fun p ↦
    if hp : p ∈ Qbad then (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2).choose else 0
  refine Finset.card_le_card_of_injOn g (fun p hp ↦ ?_) fun p₁ hp₁ p₂ hp₂ hfeq ↦ ?_
  · dsimp only [g]
    split_ifs with h
    · exact (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp h).2).choose_spec.2
    · exact absurd (Finset.mem_coe.mp hp) h
  · dsimp only [g] at hfeq
    split_ifs at hfeq with h₁ h₂
    · by_contra hne
      have hdisj := pairSet_pairwiseDisjoint U c
        (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
      exact Finset.disjoint_left.mp hdisj
        (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp h₁).2).choose_spec.1
        (hfeq ▸ (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp h₂).2).choose_spec.1)
    · exact absurd (Finset.mem_coe.mp hp₂) h₂
    · exact absurd (Finset.mem_coe.mp hp₁) h₁
    · exact absurd (Finset.mem_coe.mp hp₁) h₁

private lemma add_nsmul_mem_subsumSet_of_filter_disjoint
    {U T : Finset A} (hTU : T ⊆ U) (c : A) (m : ℕ)
    (hcard : m ≤ ((pairSet U c).filter (Disjoint · T)).card) :
    T.sum id + m • c ∈ U.val.subsumSet (T.card + 2 * m) := by
  let Q := (pairSet U c).filter (Disjoint · T)
  obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq hcard
  let P_union := Q'.biUnion (fun p ↦ p)
  have hQ'_pair : ∀ p ∈ Q', p ∈ pairSet U c := fun p hp ↦ (Finset.mem_filter.mp (hQ'Q hp)).1
  have hQ'_disj_pair : (Q' : Set (Finset A)).PairwiseDisjoint (fun p ↦ p) :=
    (pairSet_pairwiseDisjoint U c).subset fun p hp ↦ hQ'_pair p hp
  have hP_card : P_union.card = 2 * m := by
    rw [Finset.card_biUnion hQ'_disj_pair, Finset.sum_congr rfl fun p hp ↦
      (pairSet_spec (hQ'_pair p hp)).2.1, Finset.sum_const, smul_eq_mul, hQ'card, mul_comm]
  have hP_sum : P_union.sum id = m • c := by
    rw [Finset.sum_biUnion hQ'_disj_pair, Finset.sum_congr rfl fun p hp ↦
      (pairSet_spec (hQ'_pair p hp)).2.2, Finset.sum_const, hQ'card]
  have hTP_disj : Disjoint T P_union := Finset.disjoint_left.mpr fun x hxT hxP ↦ by
    obtain ⟨p, hpQ', hxp⟩ := Finset.mem_biUnion.mp hxP
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hQ'Q hpQ')).2.symm hxT hxp
  have hTP_sub : T ∪ P_union ⊆ U := Finset.union_subset hTU
    (Finset.biUnion_subset.mpr fun p hp ↦ (pairSet_spec (hQ'_pair p hp)).1)
  refine mem_subsumSet_iff_exists_finset.mpr ⟨T ∪ P_union, hTP_sub, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hTP_disj, hP_card]
  · rw [Finset.sum_union hTP_disj, hP_sum]

/-- Adjoining `m` disjoint `c`-pairs to a subset `T ⊆ U` whenever `|T| + m ≤ |pairSet U c|`. -/
theorem add_nsmul_mem_subsumSet_of_le_card_pairSet
    {U T : Finset A} (hTU : T ⊆ U) (c : A) (m : ℕ)
    (hcard : T.card + m ≤ (pairSet U c).card) :
    T.sum id + m • c ∈ U.val.subsumSet (T.card + 2 * m) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := pairSet U c) (fun p ↦ Disjoint p T)
  have hbad := card_filter_not_disjoint_le (U := U) (T := T) c
  exact add_nsmul_mem_subsumSet_of_filter_disjoint hTU c m (by omega)

/-- Adjoining a `2`-torsion element `a` and `m` zero-sum pairs to a `c'`-pair avoiding `a`. -/
theorem mem_subsumSet_of_two_nsmul_mem_pairSet
    {U : Finset A} {a c' : A} (haU : a ∈ U) (ha2 : 2 • a = 0)
    {q : Finset A} (hq : q ∈ pairSet U c') (haq : a ∉ q) (m : ℕ)
    (hcard : 2 + m ≤ (pairSet U 0).card) :
    a + c' ∈ U.val.subsumSet (3 + 2 * m) := by
  have hq_spec := pairSet_spec hq
  let T := insert a q
  have hQ_eq : (pairSet U 0).filter (Disjoint · T) = (pairSet U 0).filter (Disjoint · q) := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hp
    have hap : a ∉ p := fun ha_mem ↦ not_two_nsmul_mem_pairSet hp ha_mem ha2
    exact ⟨fun hd ↦ hd.mono_right (Finset.subset_insert a q),
      fun hd ↦ Finset.disjoint_insert_right.mpr ⟨hap, hd⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := pairSet U 0) (fun p ↦ Disjoint p q)
  have hbad := card_filter_not_disjoint_le (U := U) (T := q) 0
  have hmem := add_nsmul_mem_subsumSet_of_filter_disjoint
    (Finset.insert_subset_iff.mpr ⟨haU, hq_spec.1⟩) 0 m (by rw [hQ_eq]; omega)
  rw [Finset.card_insert_of_notMem haq, hq_spec.2.1, Finset.sum_insert haq, id_eq,
    hq_spec.2.2, nsmul_zero, add_zero] at hmem
  exact hmem

/-- When `2 ≤ |pairSet U c|`, there is a pair avoiding any given element `a`. -/
theorem mem_pairSet_avoiding {U : Finset A} {a c : A}
    (hcard : 2 ≤ (pairSet U c).card) :
    ∃ q ∈ pairSet U c, a ∉ q := by
  by_contra hall
  push Not at hall
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (pairSet U c).card)
  have hdisj := pairSet_pairwiseDisjoint U c hq₁ hq₂ hne
  exact Finset.disjoint_left.mp hdisj (hall q₁ hq₁) (hall q₂ hq₂)

/-- An odd-order finite abelian group has trivial `2`-torsion. -/
theorem natCard_torsionBy_two_eq_one_of_not_two_dvd
    (G : Type*) [AddCommGroup G] [Fintype G] (hndvd : ¬ 2 ∣ Fintype.card G) :
    Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) = 1 := by
  classical
  by_contra hne1
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) := Nat.card_pos
  have hgt1 : 1 < Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) := by omega
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy G (2 : ℤ))
  obtain ⟨x, hx0⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa [Nat.card_eq_fintype_card] using hgt1) (0 : AddSubgroup.torsionBy G (2 : ℤ))
  have hx2 : 2 • x.val = 0 := by
    have hmx : (2 : ℤ) • x.val = 0 := x.property
    rwa [two_zsmul, ← two_nsmul] at hmx
  have hord : addOrderOf x.val = 2 :=
    addOrderOf_eq_prime hx2 fun h ↦ hx0 (Subtype.ext h)
  exact hndvd (hord ▸ addOrderOf_dvd_card)

end SubsetSumBasic

private lemma natCard_nsmul_two_range_mul_torsionBy
    (A : Type*) [AddCommGroup A] [Fintype A] :
    Nat.card (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range *
      Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) = Fintype.card A := by
  classical
  let φ : A →+ A := nsmulAddMonoidHom 2
  have hker : φ.ker = AddSubgroup.torsionBy A (2 : ℤ) := by
    ext x
    change 2 • x = 0 ↔ (2 : ℤ) • x = 0
    rw [two_zsmul, ← two_nsmul]
  have heq := QuotientAddGroup.quotientKerEquivRange φ
  have hprod : Nat.card (A ⧸ φ.ker) * Nat.card φ.ker = Fintype.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm
  rw [Nat.card_congr heq.toEquiv, hker] at hprod
  exact hprod

/-- The order of the `2`-torsion subgroup divides the order of a finite abelian group. -/
theorem natCard_torsionBy_two_dvd_card (A : Type*) [AddCommGroup A] [Fintype A] :
    Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ∣ Fintype.card A :=
  ⟨Nat.card (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range, by
    rw [mul_comm]
    exact (natCard_nsmul_two_range_mul_torsionBy A).symm⟩

/-- The doubling image `2 • A` has cardinality `|A| / |A[2]|`. -/
theorem natCard_nsmul_two_range (A : Type*) [AddCommGroup A] [Fintype A] :
    Nat.card (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range =
      Fintype.card A / Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) :=
  (Nat.div_eq_of_eq_mul_left Nat.card_pos (natCard_nsmul_two_range_mul_torsionBy A).symm).symm

/-- The order of the `2`-torsion subgroup of a finite abelian group is a power of `2`. -/
theorem exists_pow_two_natCard_torsionBy_two (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ k : ℕ, Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) = 2 ^ k := by
  classical
  set n := Nat.card (AddSubgroup.torsionBy A (2 : ℤ))
  have hn0 : n ≠ 0 := Nat.ne_of_gt Nat.card_pos
  have hmem : ∀ p ∈ n.primeFactorsList, p = 2 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp
    have : Fact p.Prime := ⟨hprime⟩
    let _ := Fintype.ofFinite (AddSubgroup.torsionBy A (2 : ℤ))
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := AddSubgroup.torsionBy A (2 : ℤ)) p
      (by rwa [← Nat.card_eq_fintype_card])
    have hxp : addOrderOf x.val = p := by simpa using hx
    have hx2 : 2 • x.val = 0 := by
      have hmx : (2 : ℤ) • x.val = 0 := x.property
      rwa [two_zsmul, ← two_nsmul] at hmx
    have hp2 : p ∣ 2 := hxp ▸ addOrderOf_dvd_of_nsmul_eq_zero hx2
    exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hp2
  refine ⟨n.primeFactorsList.length, ?_⟩
  conv_lhs =>
    rw [← Nat.prod_primeFactorsList hn0, List.eq_replicate_iff.mpr ⟨rfl, hmem⟩, List.prod_replicate]

/-- If `4 ∤ |A|`, then the `2`-torsion subgroup has cardinality at most `2`. -/
theorem natCard_torsionBy_two_le_two_of_not_four_dvd (A : Type*) [AddCommGroup A] [Fintype A]
    (hndvd : ¬ 4 ∣ Fintype.card A) :
    Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2 := by
  obtain ⟨k, hk⟩ := exists_pow_two_natCard_torsionBy_two A
  have hdvd : 2 ^ k ∣ Fintype.card A := hk ▸ natCard_torsionBy_two_dvd_card A
  have hk_le : k ≤ 1 := by
    by_contra hgt
    have h4k : 4 ∣ 2 ^ k := by
      change 2 ^ 2 ∣ 2 ^ k
      exact Nat.pow_dvd_pow 2 (by omega)
    exact hndvd (h4k.trans hdvd)
  rw [hk]
  calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hk_le
    _ = 2 := by norm_num

section SubsetSumLemmas

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- If `|A| + t₂ < 2 |U|` and `|A[2]| ≤ t₂`, then `U.val.subsumSet 2 = Finset.univ`. -/
theorem subsumSet_two_eq_univ_of_two_mul_gt {U : Finset A} {t₂ : ℕ}
    (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ t₂)
    (hcard : Fintype.card A + t₂ < 2 * U.card) :
    U.val.subsumSet 2 = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun c ↦ ?_
  by_contra hnot
  have hle := ((card_pairSet_bounds (U := U) (c := c) ht₂).1 hnot).2
  have hfc := (card_filter_two_nsmul_eq_le c).trans ht₂
  omega

/-- If `|A| + 4 ≤ 2 |S|`, then `S.val.subsumSet 3 = Finset.univ`. -/
theorem subsumSet_three_eq_univ {S : Finset A}
    (h2S : Fintype.card A + 4 ≤ 2 * S.card) :
    S.val.subsumSet 3 = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun g₀ ↦ ?_
  have hS_pos : 0 < S.card := by
    have hN : 0 < Fintype.card A := Fintype.card_pos
    omega
  have hadd_x : ∀ x ∈ S, g₀ - x ∈ (S.erase x).val.subsumSet 2 → g₀ ∈ S.val.subsumSet 3 :=
    fun x hxS hmem2 ↦ by
      obtain ⟨T, hTU, hTc, hTs⟩ := mem_subsumSet_iff_exists_finset.mp hmem2
      have hxT : x ∉ T := fun hx ↦ (Finset.mem_erase.mp (hTU hx)).1 rfl
      refine mem_subsumSet_iff_exists_finset.mpr ⟨insert x T,
        Finset.insert_subset_iff.mpr ⟨hxS, hTU.trans (Finset.erase_subset x S)⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxT, hTc]
      · rw [Finset.sum_insert hxT, id_eq, hTs, add_sub_cancel]
  by_cases ht1 : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) = 1
  · obtain ⟨x, hxS⟩ := Finset.card_pos.mp hS_pos
    have hU_card : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
    refine hadd_x x hxS ?_
    rw [subsumSet_two_eq_univ_of_two_mul_gt (le_of_eq ht1) (by omega)]
    exact Finset.mem_univ _
  · have ht_pos : 0 < Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) := Nat.card_pos
    have ht_ge2 : 2 ≤ Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) := by omega
    have hlt_range : Nat.card (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range < S.card := by
      rw [natCard_nsmul_two_range A]
      have hdiv : Fintype.card A / Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤
          Fintype.card A / 2 :=
        Nat.div_le_div_left ht_ge2 (by decide)
      omega
    let R := Finset.univ.filter fun y : A ↦ y ∈ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range
    have hR_card : R.card = Nat.card (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range := by
      rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun y ↦ ⟨y.val, (Finset.mem_filter.mp y.property).2⟩
          invFun := fun y ↦ ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have himg_card : (S.image (g₀ - ·)).card = S.card :=
      Finset.card_image_of_injective S fun _ _ h ↦ sub_right_inj.mp h
    obtain ⟨y, hy_img, hyR⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := R) (t := S.image (g₀ - ·)) (by omega)
    obtain ⟨x, hxS, hxy⟩ := Finset.mem_image.mp hy_img
    have hno : ∀ z : A, 2 • z ≠ g₀ - x := fun z hz ↦ by
      apply hyR
      rw [← hxy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz⟩⟩
    have hU_card : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
    refine hadd_x x hxS ?_
    by_contra hnot
    have hle := ((card_pairSet_bounds (U := S.erase x) (c := g₀ - x) le_rfl).1 hnot).2
    have hFc0 : (Finset.univ.filter fun z : A ↦ 2 • z = g₀ - x).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun z _ ↦ hno z
    rw [hFc0, add_zero, hU_card] at hle
    omega

/-- Equality rigidity for two disjoint zero-sum pairs in `S` when `2(|S| - 2) = |A| + t₂`. -/
theorem two_nsmul_eq_zero_of_disjoint_pairSet {S : Finset A} {p₁ p₂ : Finset A}
    (hp₁ : p₁ ∈ pairSet S 0) (hp₂ : p₂ ∈ pairSet S 0) (hne : p₁ ≠ p₂) {g₀ : A}
    {t₂ : ℕ} (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ t₂)
    (hnot : g₀ ∉ S.val.subsumSet 4)
    (heq : 2 * (S.card - 2) = Fintype.card A + t₂) :
    2 • g₀ = 0 := by
  have hp1_spec := pairSet_spec hp₁
  have hp2_spec := pairSet_spec hp₂
  have hdisj : Disjoint p₁ p₂ := pairSet_pairwiseDisjoint S 0 hp₁ hp₂ hne
  have hnot_sub : ∀ p ∈ pairSet S 0, g₀ ∉ (S \ p).val.subsumSet 2 := fun p hp h ↦ by
    have hp_spec := pairSet_spec hp
    obtain ⟨T, hT, hTc, hTs⟩ := mem_subsumSet_iff_exists_finset.mp h
    have hdisj_Tp : Disjoint T p := Finset.disjoint_left.mpr fun x hxT hxp ↦
      (Finset.mem_sdiff.mp (hT hxT)).2 hxp
    refine hnot (mem_subsumSet_iff_exists_finset.mpr ⟨T ∪ p,
      Finset.union_subset (hT.trans Finset.sdiff_subset) hp_spec.1, ?_, ?_⟩)
    · rw [Finset.card_union_of_disjoint hdisj_Tp, hTc, hp_spec.2.1]
    · rw [Finset.sum_union hdisj_Tp, hTs, hp_spec.2.2, add_zero]
  have hnot1 := hnot_sub p₁ hp₁
  have hnot2 := hnot_sub p₂ hp₂
  have hcard1 : (S \ p₁).card = S.card - 2 := by
    rw [Finset.card_sdiff_of_subset hp1_spec.1, hp1_spec.2.1]
  have hfc_eq : (Finset.univ.filter fun x : A ↦ 2 • x = g₀).card = t₂ := by
    have hle_t := (card_filter_two_nsmul_eq_le g₀).trans ht₂
    have hge_t := ((card_pairSet_bounds (U := S \ p₁) (c := g₀) ht₂).1 hnot1).2
    rw [hcard1] at hge_t
    omega
  have hempty1 : pairSet (S \ p₁) g₀ = ∅ := by
    by_contra hne_e
    obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp hne_e
    obtain ⟨hqU, hqc, hqs⟩ := pairSet_spec hq
    exact hnot1 (mem_subsumSet_iff_exists_finset.mpr ⟨q, hqU, hqc, hqs⟩)
  have hprop1 := (two_mul_card_pairSet_ge (S \ p₁) g₀).2 hempty1 (by rw [hcard1, hfc_eq, heq])
  have himg_sub : p₁.image (g₀ - ·) ⊆ p₂ := by
    intro y hy
    obtain ⟨x, hxp1, rfl⟩ := Finset.mem_image.mp hy
    have hx_not1 : x ∉ S \ p₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hxp1
    obtain ⟨hmem1, hnex⟩ := hprop1.2 x hx_not1
    have hmemS : g₀ - x ∈ S := Finset.sdiff_subset hmem1
    by_contra hnotp2
    have hmem2 : g₀ - x ∈ S \ p₂ := Finset.mem_sdiff.mpr ⟨hmemS, hnotp2⟩
    have hx2 : x ∈ S \ p₂ := Finset.mem_sdiff.mpr
      ⟨hp1_spec.1 hxp1, Finset.disjoint_left.mp hdisj hxp1⟩
    refine hnot2 (mem_subsumSet_iff_exists_finset.mpr ⟨{x, g₀ - x},
      Finset.insert_subset_iff.mpr ⟨hx2, Finset.singleton_subset_iff.mpr hmem2⟩,
      Finset.card_pair hnex.symm, ?_⟩)
    rw [Finset.sum_pair hnex.symm, id_eq, id_eq, add_sub_cancel]
  have himg_eq : p₁.image (g₀ - ·) = p₂ := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_inj.mp h), hp1_spec.2.1,
      hp2_spec.2.1]
  have hsum : p₂.sum id = ∑ x ∈ p₁, (g₀ - x) := by
    rw [← himg_eq, Finset.sum_image (fun _ _ _ _ h ↦ sub_right_inj.mp h)]
    rfl
  have hsum2 : ∑ x ∈ p₁, (g₀ - x) = 2 • g₀ := by
    have heq_sub : ∑ x ∈ p₁, (g₀ - x) = p₁.card • g₀ - p₁.sum id := by
      simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_neg_distrib]
      rfl
    rw [heq_sub, hp1_spec.2.1, hp1_spec.2.2, sub_zero]
  rw [hp2_spec.2.2] at hsum
  exact hsum2.symm.trans hsum.symm

private lemma zmod_two_eq_zero_or_one (w : ZMod 2) : w = 0 ∨ w = 1 := by
  fin_cases w
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [DecidableEq A] in
private lemma exists_surjective_zmod_two_of_two_dvd_card (h2N : 2 ∣ Fintype.card A) :
    ∃ π : A →+ ZMod 2, Function.Surjective π := by
  classical
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e, he⟩ := exists_prime_addOrderOf_dvd_card (G := A) 2 h2N
  have he2 : 2 • e = 0 := by rw [← he]; exact addOrderOf_nsmul_eq_zero e
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at he
    omega
  let φ : A →+ A := nsmulAddMonoidHom 2
  have hker : φ.ker = AddSubgroup.torsionBy A (2 : ℤ) := by
    ext x
    change 2 • x = 0 ↔ (2 : ℤ) • x = 0
    rw [two_zsmul, ← two_nsmul]
  have ht2_gt : 1 < Nat.card φ.ker := by
    rw [hker]
    have hfinT : Fintype (AddSubgroup.torsionBy A (2 : ℤ)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    refine ⟨0, ⟨e, by change (2 : ℤ) • e = 0; rwa [two_zsmul, ← two_nsmul]⟩, ?_⟩
    intro h
    exact he0 (congrArg Subtype.val h).symm
  have hcard_prod := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have hq_gt1 : 1 < Nat.card (A ⧸ φ.range) := by
    have heq := QuotientAddGroup.quotientKerEquivRange φ
    rw [Nat.card_congr heq.toEquiv] at hcard_prod
    have hpos_r : 0 < Nat.card φ.range := Nat.card_pos
    have hrange_lt : Nat.card φ.range < Nat.card A := by nlinarith
    have hq_ne : Nat.card (A ⧸ φ.range) ≠ 1 := by
      intro h1
      have hprod2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
      rw [h1, one_mul] at hprod2
      omega
    have hpos2 : 0 < Nat.card (A ⧸ φ.range) := Nat.card_pos
    omega
  let _ : Module (ZMod 2) (A ⧸ φ.range) :=
    QuotientAddGroup.zmodModule (G := A) (H := φ.range) fun x ↦ ⟨x, rfl⟩
  let _ := Fintype.ofFinite (A ⧸ φ.range)
  have hnt : Nontrivial (A ⧸ φ.range) := Fintype.one_lt_card_iff_nontrivial.mp
    (by simpa [Nat.card_eq_fintype_card] using hq_gt1)
  have hfinM : Module.Finite (ZMod 2) (A ⧸ φ.range) := inferInstance
  have hrank : 0 < Module.finrank (ZMod 2) (A ⧸ φ.range) := Module.finrank_pos
  let b := Module.finBasis (ZMod 2) (A ⧸ φ.range)
  let π : A →+ ZMod 2 := (b.coord ⟨0, hrank⟩).toAddMonoidHom.comp (QuotientAddGroup.mk' φ.range)
  refine ⟨π, fun z ↦ ?_⟩
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · exact ⟨0, map_zero π⟩
  · obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective φ.range (b ⟨0, hrank⟩)
    refine ⟨a, ?_⟩
    change (b.coord ⟨0, hrank⟩) ((QuotientAddGroup.mk' φ.range) a) = 1
    rw [ha, b.coord_apply, b.repr_self, Finsupp.single_eq_same]

/-- Index-`2` coset decomposition of `S` whenever `2 ∣ |A|` and `g₀ ∉ S.val.subsumSet k`. -/
theorem exists_coset_decomp_of_two_dvd_card {S : Finset A} {k : ℕ} {g₀ : A}
    (h2N : 2 ∣ Fintype.card A) (hnot : g₀ ∉ S.val.subsumSet k) :
    ∃ (H : AddSubgroup A) (_ : Fintype H) (_ : DecidableEq H) (π : A →+ ZMod 2)
      (S₀ S₁ : Finset H) (g₁ : A),
      Function.Surjective π ∧
      π.ker = H ∧
      Fintype.card H = Fintype.card A / 2 ∧
      Nat.card (AddSubgroup.torsionBy H (2 : ℤ)) ≤
        Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ∧
      S₁.card ≤ S₀.card ∧
      S₀.card + S₁.card = S.card ∧
      (∀ k₀ k₁ : ℕ, k₀ + k₁ = k → (k₁ : ZMod 2) = π g₁ →
        (S₀.val.subsumSet k₀).card + (S₁.val.subsumSet k₁).card ≤ Fintype.card H) := by
  classical
  obtain ⟨π, hsurj⟩ := exists_surjective_zmod_two_of_two_dvd_card h2N
  obtain ⟨x₁, hx₁⟩ := hsurj 1
  let H := π.ker
  let _ : Fintype H := Fintype.ofFinite H
  let _ : DecidableEq H := Classical.typeDecidableEq H
  have hH_card : Fintype.card H = Fintype.card A / 2 := by
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective π hsurj
    have hprod := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [Nat.card_congr heq.toEquiv, Nat.card_zmod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hprod
    omega
  have htor_le : Nat.card (AddSubgroup.torsionBy H (2 : ℤ)) ≤
      Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) := by
    refine Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.val.val, by
        have hx2 : (2 : ℤ) • x.val = 0 := x.property
        exact congrArg Subtype.val hx2⟩)
      fun a b h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : AddSubgroup.torsionBy A (2 : ℤ) ↦ z.val) h))
  let S_eff := if (S.filter fun x ↦ π x = 0).card < (S.filter fun x ↦ π x = 1).card
    then S.image (· - x₁) else S
  let g₁ := if (S.filter fun x ↦ π x = 0).card < (S.filter fun x ↦ π x = 1).card
    then g₀ - k • x₁ else g₀
  have hS_eff_card : S_eff.card = S.card := by
    dsimp only [S_eff]
    split_ifs
    · exact Finset.card_image_of_injective S fun _ _ h ↦ sub_left_inj.mp h
    · rfl
  have hnot_eff : g₁ ∉ S_eff.val.subsumSet k := by
    dsimp only [S_eff, g₁]
    split_ifs
    · intro hmem
      obtain ⟨T, hT, hTc, hTs⟩ := mem_subsumSet_iff_exists_finset.mp hmem
      have hT' : T.image (· + x₁) ⊆ S := fun y hy ↦ by
        obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (hT hzT)
        simpa using hwS
      refine hnot (mem_subsumSet_iff_exists_finset.mpr ⟨T.image (· + x₁), hT', ?_, ?_⟩)
      · rw [Finset.card_image_of_injective T fun _ _ h ↦ add_left_inj _ |>.mp h, hTc]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_inj _ |>.mp h)]
        simp_rw [id_eq, Finset.sum_add_distrib, Finset.sum_const, hTc]
        rw [show ∑ y ∈ T, y = T.sum id from rfl, hTs, sub_add_cancel]
    · exact hnot
  let F₀ := S_eff.filter fun x ↦ π x = 0
  let F₁ := S_eff.filter fun x ↦ π x = 1
  have hpart : F₀.card + F₁.card = S_eff.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S_eff) (fun x ↦ π x = 0)
    have hflt : (S_eff.filter fun x ↦ ¬ π x = 0) = F₁ := by
      ext x
      simp only [F₁, Finset.mem_filter, and_congr_right_iff]
      intro _
      rcases zmod_two_eq_zero_or_one (π x) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hflt] at h1
    exact h1
  have hF_le : F₁.card ≤ F₀.card := by
    dsimp only [F₀, F₁, S_eff]
    split_ifs with hlt
    · have h0_eq : (S.image (· - x₁)).filter (fun x ↦ π x = 0) =
          (S.filter fun x ↦ π x = 1).image (· - x₁) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hpi⟩
          refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
          rw [map_sub, hx₁, sub_eq_zero] at hpi
          exact hpi
        · rintro ⟨x, ⟨hxS, hpi⟩, rfl⟩
          exact ⟨⟨x, hxS, rfl⟩, by rw [map_sub, hpi, hx₁, sub_self]⟩
      have h1_eq : (S.image (· - x₁)).filter (fun x ↦ π x = 1) =
          (S.filter fun x ↦ π x = 0).image (· - x₁) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hpi⟩
          refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
          rw [map_sub, hx₁] at hpi
          rcases zmod_two_eq_zero_or_one (π x) with h0 | h1
          · exact h0
          · rw [h1, sub_self] at hpi; exact absurd hpi (by decide)
        · rintro ⟨x, ⟨hxS, hpi⟩, rfl⟩
          refine ⟨⟨x, hxS, rfl⟩, ?_⟩
          rw [map_sub, hpi, hx₁, zero_sub]
          decide
      rw [h0_eq, h1_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]
      exact hlt.le
    · exact not_lt.mp hlt
  let S₀ : Finset H := Finset.univ.filter fun y : H ↦ y.val ∈ F₀
  let S₁ : Finset H := Finset.univ.filter fun y : H ↦ y.val + x₁ ∈ F₁
  have hS₀_card : S₀.card = F₀.card := by
    refine Finset.card_bij (fun y _ ↦ y.val) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
    have hmemH : x ∈ H := (Finset.mem_filter.mp hx).2
    exact ⟨⟨x, hmemH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hS₁_card : S₁.card = F₁.card := by
    refine Finset.card_bij (fun y _ ↦ y.val + x₁) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h)) fun x hx ↦ ?_
    have hpi : π (x - x₁) = 0 := by
      rw [map_sub, (Finset.mem_filter.mp hx).2, hx₁, sub_self]
    exact ⟨⟨x - x₁, hpi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
      sub_add_cancel x x₁⟩
  refine ⟨H, inferInstance, inferInstance, π, S₀, S₁, g₁, hsurj, rfl, hH_card, htor_le,
    by omega, by omega, fun k₀ k₁ hkk hpi_g ↦ ?_⟩
  by_contra hgt
  have hpi_tar : g₁ - k₁ • x₁ ∈ H := by
    change π (g₁ - k₁ • x₁) = 0
    rw [map_sub, map_nsmul, hx₁, nsmul_eq_mul, mul_one, hpi_g, sub_self]
  let h_tar : H := ⟨g₁ - k₁ • x₁, hpi_tar⟩
  let X := S₀.val.subsumSet k₀
  let Y := (S₁.val.subsumSet k₁).image (h_tar - ·)
  have hY_card : Y.card = (S₁.val.subsumSet k₁).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ sub_right_inj.mp h
  have hnot_disj : ¬ Disjoint X Y := fun hdisj ↦ by
    have hle := Finset.card_le_univ (X ∪ Y)
    rw [Finset.card_union_of_disjoint hdisj, hY_card] at hle
    dsimp only [X] at hle
    omega
  obtain ⟨y₀, hy₀X, hy₀Y⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨y₁, hy₁, hy_eq⟩ := Finset.mem_image.mp hy₀Y
  have hy_sum : y₀.val + y₁.val = g₁ - k₁ • x₁ := by
    have hs : y₀ + y₁ = h_tar := (eq_add_of_sub_eq hy_eq).symm
    exact congrArg Subtype.val hs
  obtain ⟨T₀, hT₀, hT₀c, hT₀s⟩ := mem_subsumSet_iff_exists_finset.mp hy₀X
  obtain ⟨T₁, hT₁, hT₁c, hT₁s⟩ := mem_subsumSet_iff_exists_finset.mp hy₁
  let U₀ := T₀.image Subtype.val
  let U₁ := T₁.image fun y : H ↦ y.val + x₁
  have hU₀_sub : U₀ ⊆ S_eff := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hT₀ hy)).2).1
  have hU₁_sub : U₁ ⊆ S_eff := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hT₁ hy)).2).1
  have hU₀_pi : ∀ z ∈ U₀, π z = 0 := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hT₀ hy)).2).2
  have hU₁_pi : ∀ z ∈ U₁, π z = 1 := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hT₁ hy)).2).2
  have hU_disj : Disjoint U₀ U₁ := Finset.disjoint_left.mpr fun z hz₀ hz₁ ↦ by
    have h0 := hU₀_pi z hz₀
    have h1 := hU₁_pi z hz₁
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hU₀_card : U₀.card = k₀ := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hT₀c]
  have hU₁_card : U₁.card = k₁ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (add_right_cancel h)), hT₁c]
  have hU₀_sum : U₀.sum id = y₀.val := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h)]
    change ∑ y ∈ T₀, (H.subtype y) = y₀.val
    rw [← map_sum, ← hT₀s]
    rfl
  have hU₁_sum : U₁.sum id = y₁.val + k₁ • x₁ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h))]
    simp_rw [id_eq, Finset.sum_add_distrib, Finset.sum_const, hT₁c]
    have hT₁_coe : ∑ y ∈ T₁, y.val = (T₁.sum id).val := by
      change ∑ y ∈ T₁, (H.subtype y) = H.subtype (T₁.sum id)
      rw [map_sum]
      rfl
    rw [hT₁_coe, hT₁s]
  refine hnot_eff (mem_subsumSet_iff_exists_finset.mpr ⟨U₀ ∪ U₁,
    Finset.union_subset hU₀_sub hU₁_sub, ?_, ?_⟩)
  · rw [Finset.card_union_of_disjoint hU_disj, hU₀_card, hU₁_card, hkk]
  · rw [Finset.sum_union hU_disj, hU₀_sum, hU₁_sum]
    calc y₀.val + (y₁.val + k₁ • x₁) = (y₀.val + y₁.val) + k₁ • x₁ := by abel
      _ = g₁ := by rw [hy_sum, sub_add_cancel]

end SubsetSumLemmas

end PaperLib.AddCommGroup
