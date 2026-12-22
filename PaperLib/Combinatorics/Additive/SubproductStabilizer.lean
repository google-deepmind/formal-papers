module

public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Powerset

import PaperLib.Combinatorics.Additive.SubproductChain
import PaperLib.Combinatorics.Additive.TupleSubproduct

/-!
# Restricted Subproduct Sets and the DeVos–Goddyn–Mohar Theorem

This module defines the restricted `k`-fold subproduct set `Multiset.subprodSet k S` (additively
`Multiset.subsumSet k S`) of a finite multiset `S` in a commutative monoid, develops its algebraic
and combinatorial API, and proves the DeVos–Goddyn–Mohar theorem in arbitrary commutative groups.

For a multiset `S` in a commutative group `G` and `1 ≤ k ≤ S.card`, let
`H := MulAction.stabilizer G (S.subprodSet k)` (with computable finset carrier
`K := (S.subprodSet k).mulStabilizer`) and let `π := QuotientGroup.mk' H : G →* G ⧸ H`. The
DeVos–Goddyn–Mohar theorem establishes that
`((∑ q ∈ (S.map π).toFinset, min k ((S.map π).count q)) - k + 1) * #K ≤ #(S.subprodSet k)`,
generalizing both the Cauchy–Davenport–Chowla theorem and Kneser's theorem to restricted
subproducts of multisets with arbitrary multiplicities.

## Main declarations

- `Multiset.subprodSet`, `Multiset.subsumSet`: the finset of products (sums) of `k`-element
  submultisets of a multiset `S`.
- `Multiset.subprodSet_def`, `Multiset.subsumSet_def`, `Multiset.mem_subprodSet`,
  `Multiset.mem_subsumSet`, `Multiset.subprodSet_zero`, `Multiset.subsumSet_zero`,
  `Multiset.subprodSet_zero_right`, `Multiset.subsumSet_zero_right`,
  `Multiset.subprodSet_one`, `Multiset.subsumSet_one`, `Multiset.subprodSet_card`,
  `Multiset.subsumSet_card`, `Multiset.subprodSet_eq_empty_of_card_lt`,
  `Multiset.subsumSet_eq_empty_of_card_lt`, `Multiset.subprodSet_nonempty_iff`,
  `Multiset.subsumSet_nonempty_iff`, `Multiset.subprodSet_mono`, `Multiset.subsumSet_mono`,
  `Multiset.subprodSet_cons`, `Multiset.subsumSet_cons`, `Multiset.subprodSet_map`,
  `Multiset.subsumSet_map`, `Multiset.mul_subset_subprodSet_add`,
  `Multiset.add_subset_subsumSet_add`: core API for restricted subproduct and subsum sets.
- `Multiset.le_sum_min_count`, `Multiset.le_sum_min_count_univ`,
  `Multiset.le_sum_min_count_map_quotient`, `Multiset.le_sum_min_count_map_addQuotient`:
  exactness (non-clamping) bounds showing `k ≤ ∑ min k (count)`.
- `Multiset.card_subprodSet_ge_mul_stabilizer`, `Multiset.card_subsumSet_ge_add_stabilizer`:
  general DeVos–Goddyn–Mohar theorem in arbitrary commutative groups without finiteness of `G`.
- `Multiset.card_subprodSet_ge_devos_goddyn_mohar`,
  `Multiset.card_subsumSet_ge_devos_goddyn_mohar`,
  `Multiset.card_subprodSet_ge_devos_goddyn_mohar_of_eq`,
  `Multiset.card_subsumSet_ge_devos_goddyn_mohar_of_eq`: finite-group DeVos–Goddyn–Mohar theorem
  and explicit-stabilizer variant.
- `Multiset.exists_subsumSet_tight_nontrivial_stabilizer`,
  `Multiset.exists_subsumSet_tight_full_stabilizer`: concrete non-vacuity and sharpness witnesses
  in `ZMod 6` for both nontrivial proper stabilizer and full-group stabilizer.

## References

* Melvyn B. Nathanson, *Problems in additive number theory, VI: Sizes of sumsets*,
  arXiv:2411.02365 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

namespace Multiset

/-! ### Restricted `k`-subproduct and `k`-subsum sets -/

section CommMonoid

variable {G H : Type*} [CommMonoid G] [DecidableEq G] [CommMonoid H] [DecidableEq H]

/-- The finset of all products of `k`-element submultisets of `S`. -/
@[to_additive subsumSet /-- The finset of all sums of `k`-element submultisets of `S`. -/]
def subprodSet (k : ℕ) (S : Multiset G) : Finset G :=
  (S.powersetCard k).toFinset.image Multiset.prod

@[to_additive subsumSet_def]
lemma subprodSet_def (k : ℕ) (S : Multiset G) :
    S.subprodSet k = (S.powersetCard k).toFinset.image Multiset.prod :=
  rfl

@[to_additive (attr := simp, grind =) mem_subsumSet]
lemma mem_subprodSet {k : ℕ} {S : Multiset G} {g : G} :
    g ∈ S.subprodSet k ↔ ∃ T ≤ S, T.card = k ∧ T.prod = g := by
  simp only [subprodSet, Finset.mem_image, mem_toFinset, mem_powersetCard]
  exact ⟨fun ⟨T, ⟨hTS, hcard⟩, hprod⟩ ↦ ⟨T, hTS, hcard, hprod⟩,
    fun ⟨T, hTS, hcard, hprod⟩ ↦ ⟨T, ⟨hTS, hcard⟩, hprod⟩⟩

@[to_additive (attr := simp) subsumSet_zero]
lemma subprodSet_zero (S : Multiset G) : S.subprodSet 0 = {1} := by
  simp [subprodSet]

@[to_additive subsumSet_zero_right]
lemma subprodSet_zero_right {k : ℕ} (hk : k ≠ 0) : (0 : Multiset G).subprodSet k = ∅ := by
  cases k with
  | zero => exact absurd rfl hk
  | succ n => simp [subprodSet, powersetCard_zero_right]

@[to_additive (attr := simp) subsumSet_one]
lemma subprodSet_one (S : Multiset G) : S.subprodSet 1 = S.toFinset := by
  ext g
  simp [subprodSet, powersetCard_one]

@[to_additive subsumSet_card]
lemma subprodSet_card (S : Multiset G) : S.subprodSet S.card = {S.prod} := by
  simp [subprodSet]

@[to_additive subsumSet_eq_empty_of_card_lt]
lemma subprodSet_eq_empty_of_card_lt {k : ℕ} {S : Multiset G} (hk : S.card < k) :
    S.subprodSet k = ∅ := by
  simp [subprodSet, powersetCard_eq_empty k hk]

@[to_additive (attr := simp) subsumSet_nonempty_iff]
lemma subprodSet_nonempty_iff {k : ℕ} {S : Multiset G} :
    (S.subprodSet k).Nonempty ↔ k ≤ S.card := by
  simp only [subprodSet, Finset.image_nonempty, toFinset_nonempty, ← card_pos, card_powersetCard]
  exact ⟨fun h ↦ le_of_not_gt fun hlt ↦ (Nat.choose_eq_zero_of_lt hlt ▸ h).false, Nat.choose_pos⟩

@[to_additive subsumSet_mono]
lemma subprodSet_mono {k : ℕ} {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) :
    S₁.subprodSet k ⊆ S₂.subprodSet k := by
  intro g hg
  obtain ⟨T, hTS₁, hcard, hprod⟩ := mem_subprodSet.mp hg
  exact mem_subprodSet.mpr ⟨T, hTS₁.trans h, hcard, hprod⟩

@[to_additive subsumSet_cons]
lemma subprodSet_cons (k : ℕ) (a : G) (S : Multiset G) :
    (a ::ₘ S).subprodSet (k + 1) = ({a} : Finset G) * S.subprodSet k ∪ S.subprodSet (k + 1) := by
  ext g
  simp only [subprodSet, powersetCard_cons, toFinset_add, Finset.image_union, Finset.mem_union,
    Finset.mem_mul, Finset.mem_singleton, Finset.mem_image, mem_toFinset, mem_map]
  constructor
  · rintro (⟨T, hT, rfl⟩ | ⟨_, ⟨U, hU, rfl⟩, rfl⟩)
    · exact Or.inr ⟨T, hT, rfl⟩
    · exact Or.inl ⟨a, rfl, U.prod, ⟨U, hU, rfl⟩, (prod_cons a U).symm⟩
  · rintro (⟨x, rfl, _, ⟨U, hU, rfl⟩, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact Or.inr ⟨x ::ₘ U, ⟨U, hU, rfl⟩, prod_cons x U⟩
    · exact Or.inl ⟨T, hT, rfl⟩

/-- Applying a monoid homomorphism commutes with taking restricted `k`-subproduct sets. -/
@[to_additive subsumSet_map /-- Applying an additive monoid homomorphism commutes with taking
restricted `k`-subsum sets. -/]
lemma subprodSet_map {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (k : ℕ) (S : Multiset G) :
    (S.map f).subprodSet k = (S.subprodSet k).image f := by
  ext h
  simp only [subprodSet, powersetCard_map, Finset.mem_image, mem_toFinset, mem_map]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U.prod, ⟨U, hU, rfl⟩, (prod_hom U (MonoidHom.ofClass f)).symm⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U.map f, ⟨U, hU, rfl⟩, prod_hom U (MonoidHom.ofClass f)⟩

/-- Pointwise product of a `k₁`-subproduct set of `S₁` and a `k₂`-subproduct set of `S₂` lies in
the `(k₁ + k₂)`-subproduct set of `S₁ + S₂`. -/
@[to_additive add_subset_subsumSet_add /-- Pointwise sum of a `k₁`-subsum set of `S₁` and a
`k₂`-subsum set of `S₂` lies in the `(k₁ + k₂)`-subsum set of `S₁ + S₂`. -/]
lemma mul_subset_subprodSet_add (k₁ k₂ : ℕ) (S₁ S₂ : Multiset G) :
    S₁.subprodSet k₁ * S₂.subprodSet k₂ ⊆ (S₁ + S₂).subprodSet (k₁ + k₂) := by
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨T₁, hT₁, hc₁, rfl⟩ := mem_subprodSet.mp hg₁
  obtain ⟨T₂, hT₂, hc₂, rfl⟩ := mem_subprodSet.mp hg₂
  exact mem_subprodSet.mpr ⟨T₁ + T₂, add_le_add hT₁ hT₂,
    by rw [card_add, hc₁, hc₂], prod_add T₁ T₂⟩

end CommMonoid

/-! ### Non-clamping multiplicity bounds -/

section MinCount

/-- For any multiset `M` with `k ≤ M.card`, the sum of `k`-truncated multiplicities over
`M.toFinset` is at least `k`. -/
lemma le_sum_min_count {α : Type*} [DecidableEq α] {M : Multiset α} {k : ℕ} (hk : k ≤ M.card) :
    k ≤ ∑ x ∈ M.toFinset, min k (M.count x) := by
  by_cases hex : ∃ x ∈ M.toFinset, k ≤ M.count x
  · obtain ⟨x, hx, hkx⟩ := hex
    calc k = min k (M.count x) := (Nat.min_eq_left hkx).symm
      _ ≤ ∑ y ∈ M.toFinset, min k (M.count y) :=
        Finset.single_le_sum (f := fun y ↦ min k (M.count y)) (fun _ _ ↦ Nat.zero_le _) hx
  · push Not at hex
    have h_eq : ∑ x ∈ M.toFinset, min k (M.count x) = ∑ x ∈ M.toFinset, M.count x :=
      Finset.sum_congr rfl fun x hx ↦ Nat.min_eq_right (hex x hx).le
    rw [h_eq, toFinset_sum_count_eq]
    exact hk

/-- For any multiset `M` over a `Fintype` with `k ≤ M.card`, the sum of `k`-truncated
multiplicities over `Finset.univ` is at least `k`. -/
lemma le_sum_min_count_univ {α : Type*} [Fintype α] [DecidableEq α] {M : Multiset α} {k : ℕ}
    (hk : k ≤ M.card) :
    k ≤ ∑ x : α, min k (M.count x) :=
  (le_sum_min_count hk).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _)

/-- For any multiset `S` in a commutative group `G`, subgroup `H : Subgroup G` with finite quotient,
and `k ≤ S.card`, the sum of `k`-truncated coset multiplicities over `G ⧸ H` is at least `k`. -/
@[to_additive le_sum_min_count_map_addQuotient
/-- For any multiset `S` in an additive commutative group `G`, subgroup `H : AddSubgroup G` with
finite quotient, and `k ≤ S.card`, the sum of `k`-truncated coset multiplicities over `G ⧸ H` is
at least `k`. -/]
lemma le_sum_min_count_map_quotient {G : Type*} [CommGroup G] (H : Subgroup G)
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] {S : Multiset G} {k : ℕ} (hk : k ≤ S.card) :
    k ≤ ∑ q : G ⧸ H, min k ((S.map (QuotientGroup.mk' H)).count q) := by
  apply le_sum_min_count_univ
  rwa [card_map]

end MinCount

/-! ### DeVos–Goddyn–Mohar theorem -/

section DevosGoddynMohar

variable {G : Type*} [CommGroup G] [DecidableEq G]

@[to_additive]
private lemma tupleProd_map_singleton (l : List G) (k : ℕ) :
    Finset.tupleProd (l.map fun g ↦ ({g} : Finset G)) k = (Multiset.ofList l).subprodSet k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [Finset.singleton_one]
    | succ k => simp [subprodSet_zero_right (Nat.succ_ne_zero k)]
  | cons a l ih =>
    cases k with
    | zero => simp [Finset.singleton_one]
    | succ k =>
      simp only [List.map_cons, Finset.tupleProd_cons_succ, ih]
      change ({a} : Finset G) * (Multiset.ofList l).subprodSet k ∪
        (Multiset.ofList l).subprodSet (k + 1) = (a ::ₘ Multiset.ofList l).subprodSet (k + 1)
      exact (subprodSet_cons k a (Multiset.ofList l)).symm

/-- **DeVos–Goddyn–Mohar theorem** (general commutative-group form): for any multiset `S` in a
commutative group `G` and `1 ≤ k ≤ S.card`, let `X := S.subprodSet k`,
`H := MulAction.stabilizer G X`, and `π := QuotientGroup.mk' H`. Then
`((∑ q ∈ (S.map π).toFinset, min k ((S.map π).count q)) - k + 1) * #X.mulStabilizer ≤ #X`. -/
@[to_additive card_subsumSet_ge_add_stabilizer
/-- **DeVos–Goddyn–Mohar theorem** (general commutative-group form, additive): for any multiset
`S` in an additive commutative group `G` and `1 ≤ k ≤ S.card`, let `X := S.subsumSet k`,
`H := AddAction.stabilizer G X`, and `π := QuotientAddGroup.mk' H`. Then
`((∑ q ∈ (S.map π).toFinset, min k ((S.map π).count q)) - k + 1) * #X.addStabilizer ≤ #X`. -/]
theorem card_subprodSet_ge_mul_stabilizer (S : Multiset G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkS : k ≤ S.card) [DecidableEq (G ⧸ MulAction.stabilizer G (S.subprodSet k))] :
    ((∑ q ∈ (S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).toFinset,
        min k ((S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q)) -
      k + 1) * #(S.subprodSet k).mulStabilizer ≤ #(S.subprodSet k) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep S
  set X := S.subprodSet k
  set H := MulAction.stabilizer G X
  set π := QuotientGroup.mk' H
  set L := l.map fun g ↦ ({g} : Finset G)
  have hS_eq : Multiset.ofList l = S := hl
  have hX_ne : X.Nonempty := subprodSet_nonempty_iff.mpr hkS
  have hX_eq : Finset.tupleProd L k = X := by
    rw [tupleProd_map_singleton l k, hS_eq]
  have hL_len : k ≤ ([] ++ L).length := by
    have hl_len : l.length = S.card := by rw [← hS_eq, Multiset.coe_card]
    simpa [L] using hkS.trans_eq hl_len.symm
  have hbound := Finset.mulTuplePsi_chain_le_card_tupleProd_add k hk1 ([] : List (Finset G)) l
    (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (Nat.zero_le k) hL_len
  dsimp only [List.nil_append] at hbound
  rw [hX_eq] at hbound
  rw [Finset.mulTuplePsi_eq_quotient H (fun _ ↦ Finset.mem_mulStabilizer_iff_mem_stabilizer hX_ne)
    L k] at hbound
  have hL_map : (L.map fun A ↦ A.image π) = (l.map π).map fun q ↦ ({q} : Finset (G ⧸ H)) := by
    simp [L, List.map_map, Function.comp_def]
  rw [hL_map, Finset.tupleSupp_map_singleton] at hbound
  have hsupp_eq : (Multiset.ofList (l.map π)).toFinset = (S.map π).toFinset := by
    congr 1
    rw [← hS_eq]
    rfl
  have hsum_eq :
      (∑ q ∈ (Multiset.ofList (l.map π)).toFinset,
          min k (Finset.tupleMu ((l.map π).map fun q ↦ ({q} : Finset (G ⧸ H))) q)) =
        ∑ q ∈ (S.map π).toFinset, min k ((S.map π).count q) := by
    rw [hsupp_eq]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.tupleMu_map_singleton]
    congr 2
    rw [← hS_eq]
    rfl
  rw [hsum_eq] at hbound
  set K := (S.subprodSet k).mulStabilizer
  set T :=
    ∑ q ∈ (S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).toFinset,
      min k ((S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q)
  have hkT : k ≤ T := le_sum_min_count (by simpa using hkS)
  have hT_le : T * #K ≤ #(S.subprodSet k) + (k - 1) * #K := by
    convert hbound
  have hsplit : (T - k + 1) * #K + (k - 1) * #K = T * #K := by
    rw [← add_mul]
    congr 1
    omega
  have hgoal : (T - k + 1) * #K ≤ #(S.subprodSet k) := by omega
  convert hgoal

/-- **DeVos–Goddyn–Mohar theorem** (finite commutative group): for any multiset `S` in a finite
commutative group `G` and `1 ≤ k ≤ S.card`, letting `H := MulAction.stabilizer G (S.subprodSet k)`
and `π := QuotientGroup.mk' H`,
`min |G| (((∑ q : G ⧸ H, min k ((S.map π).count q)) - k + 1) * Nat.card H) ≤ #(S.subprodSet k)`. -/
@[to_additive card_subsumSet_ge_devos_goddyn_mohar
/-- **DeVos–Goddyn–Mohar theorem** (finite additive commutative group): for any multiset `S` in a
finite additive commutative group `G` and `1 ≤ k ≤ S.card`, letting
`H := AddAction.stabilizer G (S.subsumSet k)` and `π := QuotientAddGroup.mk' H`,
`min |G| (((∑ q : G ⧸ H, min k ((S.map π).count q)) - k + 1) * Nat.card H) ≤ #(S.subsumSet k)`. -/]
theorem card_subprodSet_ge_devos_goddyn_mohar (S : Multiset G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkS : k ≤ S.card) [Fintype G]
    [Fintype (G ⧸ MulAction.stabilizer G (S.subprodSet k))]
    [DecidableEq (G ⧸ MulAction.stabilizer G (S.subprodSet k))] :
    min (Fintype.card G)
        (((∑ q : G ⧸ MulAction.stabilizer G (S.subprodSet k),
            min k ((S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q)) -
          k + 1) *
          Nat.card (MulAction.stabilizer G (S.subprodSet k))) ≤
      #(S.subprodSet k) := by
  have hX_ne : (S.subprodSet k).Nonempty := subprodSet_nonempty_iff.mpr hkS
  have hgen := card_subprodSet_ge_mul_stabilizer S hk1 hkS
  rw [Finset.card_mulStabilizer_eq_natCard hX_ne] at hgen
  have hsum :
      (∑ q : G ⧸ MulAction.stabilizer G (S.subprodSet k),
          min k ((S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q)) =
        ∑ q ∈ (S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).toFinset,
          min k
            ((S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
    have hcnt :
        (S.map (QuotientGroup.mk' (MulAction.stabilizer G (S.subprodSet k)))).count q = 0 :=
      Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hq)
    rw [hcnt, Nat.min_zero]
  rw [hsum]
  exact (min_le_right _ _).trans hgen

/-- Explicit-stabilizer variant of the **DeVos–Goddyn–Mohar theorem**, accepting any subgroup `H`
proved equal to `MulAction.stabilizer G (S.subprodSet k)`. -/
@[to_additive card_subsumSet_ge_devos_goddyn_mohar_of_eq
/-- Explicit-stabilizer variant of the additive **DeVos–Goddyn–Mohar theorem**, accepting any
additive subgroup `H` proved equal to `AddAction.stabilizer G (S.subsumSet k)`. -/]
theorem card_subprodSet_ge_devos_goddyn_mohar_of_eq (S : Multiset G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkS : k ≤ S.card) [Fintype G] {H : Subgroup G} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (hH : H = MulAction.stabilizer G (S.subprodSet k)) :
    min (Fintype.card G)
        (((∑ q : G ⧸ H, min k ((S.map (QuotientGroup.mk' H)).count q)) - k + 1) * Nat.card H) ≤
      #(S.subprodSet k) := by
  subst hH
  exact card_subprodSet_ge_devos_goddyn_mohar S hk1 hkS

end DevosGoddynMohar

/-! ### Non-vacuity and sharpness witnesses -/

private lemma zmod6_cases :
    ∀ g : ZMod 6, g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by
  decide

private lemma subsumSet_witness_nontrivial_aux :
    1 ≤ 2 ∧ 2 ≤ ({0, 0, 3, 3, 1} : Multiset (ZMod 6)).card ∧
      ({0, 0, 3, 3, 1} : Multiset (ZMod 6)).subsumSet 2 = ({0, 1, 3, 4} : Finset (ZMod 6)) ∧
      ({0, 1, 3, 4} : Finset (ZMod 6)).addStabilizer = ({0, 3} : Finset (ZMod 6)) ∧
      #({0, 1, 3, 4} : Finset (ZMod 6)) = 4 ∧ #({0, 3} : Finset (ZMod 6)) = 2 ∧
      (3 : ZMod 6) ∈ ({0, 3} : Finset (ZMod 6)) ∧ (1 : ZMod 6) ∉ ({0, 3} : Finset (ZMod 6)) := by
  let S : Multiset (ZMod 6) := {0, 0, 3, 3, 1}
  let X := S.subsumSet 2
  have hX_eq : X = ({0, 1, 3, 4} : Finset (ZMod 6)) := by
    ext g
    rw [mem_subsumSet]
    constructor
    · rintro ⟨T, hTS, hT2, rfl⟩
      obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hT2
      have h1 : ¬(a = 1 ∧ b = 1) := by
        rintro ⟨rfl, rfl⟩
        have hc := Multiset.count_le_of_le (1 : ZMod 6) hTS
        have hcnt1 : ({1, 1} : Multiset (ZMod 6)).count 1 = 2 := by decide
        have hcntS : S.count 1 = 1 := by decide
        omega
      have ha : a = 0 ∨ a = 3 ∨ a = 1 := by
        have h := Multiset.mem_of_le hTS (Multiset.mem_cons_self a {b})
        simpa [S, or_assoc] using h
      have hb : b = 0 ∨ b = 3 ∨ b = 1 := by
        have h := Multiset.mem_of_le hTS (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
        simpa [S, or_assoc] using h
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact absurd ⟨rfl, rfl⟩ h1
    · intro hg
      rcases zmod6_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{0, 0}, by decide, by decide, by decide⟩
      · exact ⟨{0, 1}, by decide, by decide, by decide⟩
      · exfalso; revert hg; decide
      · exact ⟨{0, 3}, by decide, by decide, by decide⟩
      · exact ⟨{3, 1}, by decide, by decide, by decide⟩
      · exfalso; revert hg; decide
  have hX_ne : X.Nonempty := by rw [hX_eq]; exact ⟨0, by decide⟩
  have hK_eq : ({0, 1, 3, 4} : Finset (ZMod 6)).addStabilizer = ({0, 3} : Finset (ZMod 6)) := by
    ext g
    rw [Finset.mem_addStabilizer_iff (by decide : ({0, 1, 3, 4} : Finset (ZMod 6)).Nonempty)]
    rcases zmod6_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨by decide, by decide, hX_eq, hK_eq, by decide, by decide, by decide, by decide⟩

private lemma subsumSet_witness_full_aux :
    1 ≤ 2 ∧ 2 ≤ ({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).card ∧
      ({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).subsumSet 2 = (Finset.univ : Finset (ZMod 6)) ∧
      (Finset.univ : Finset (ZMod 6)).addStabilizer = (Finset.univ : Finset (ZMod 6)) := by
  have hX_eq : ({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).subsumSet 2 = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun g ↦ ?_
    rw [mem_subsumSet]
    rcases zmod6_cases g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{1, 5}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1}, by decide, by decide, by decide⟩
    · exact ⟨{0, 2}, by decide, by decide, by decide⟩
    · exact ⟨{0, 3}, by decide, by decide, by decide⟩
    · exact ⟨{0, 4}, by decide, by decide, by decide⟩
    · exact ⟨{0, 5}, by decide, by decide, by decide⟩
  have hK_eq : (Finset.univ : Finset (ZMod 6)).addStabilizer = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun g ↦ ?_
    rw [Finset.mem_addStabilizer_iff Finset.univ_nonempty]
    ext y
    simp only [Finset.mem_vadd_finset, Finset.mem_univ, vadd_eq_add, true_and, iff_true]
    exact ⟨-g + y, add_neg_cancel_left g y⟩
  exact ⟨by decide, by decide, hX_eq, hK_eq⟩

private lemma sum_min_count_nontrivial_zmod6 (H : AddSubgroup (ZMod 6))
    [DecidableEq (ZMod 6 ⧸ H)]
    (h3 : (3 : ZMod 6) ∈ H) (h1 : (1 : ZMod 6) ∉ H) :
    ∑ q ∈ (({0, 0, 3, 3, 1} : Multiset (ZMod 6)).map (QuotientAddGroup.mk' H)).toFinset,
      min 2 ((({0, 0, 3, 3, 1} : Multiset (ZMod 6)).map (QuotientAddGroup.mk' H)).count q) = 3 := by
  let π := QuotientAddGroup.mk' H
  have hπ3 : π 3 = 0 := (QuotientAddGroup.eq_zero_iff 3).mpr h3
  have hπ1 : π 1 ≠ 0 := fun h ↦ h1 ((QuotientAddGroup.eq_zero_iff 1).mp h)
  have hmap : ({0, 0, 3, 3, 1} : Multiset (ZMod 6)).map π = {0, 0, 0, 0, π 1} := by
    simp [map_cons, map_singleton, hπ3]
  have hfin : (({0, 0, 3, 3, 1} : Multiset (ZMod 6)).map π).toFinset = {0, π 1} := by
    rw [hmap]
    ext q
    simp
  change ∑ q ∈ (({0, 0, 3, 3, 1} : Multiset (ZMod 6)).map π).toFinset,
      min 2 ((({0, 0, 3, 3, 1} : Multiset (ZMod 6)).map π).count q) = 3
  rw [hfin, Finset.sum_pair hπ1.symm, hmap]
  have hc0 : ({0, 0, 0, 0, π 1} : Multiset (ZMod 6 ⧸ H)).count 0 = 4 := by
    simp [hπ1.symm]
  have hc1 : ({0, 0, 0, 0, π 1} : Multiset (ZMod 6 ⧸ H)).count (π 1) = 1 := by
    simp [hπ1]
  rw [hc0, hc1]
  decide

private lemma sum_min_count_full_zmod6 (H : AddSubgroup (ZMod 6))
    [DecidableEq (ZMod 6 ⧸ H)] (hH : ∀ g : ZMod 6, g ∈ H) :
    ∑ q ∈ (({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map (QuotientAddGroup.mk' H)).toFinset,
      min 2 ((({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map (QuotientAddGroup.mk' H)).count q) =
      2 := by
  let π := QuotientAddGroup.mk' H
  have hπ_zero : ∀ g : ZMod 6, π g = 0 := fun g ↦ (QuotientAddGroup.eq_zero_iff g).mpr (hH g)
  have hmap : ({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map π = {0, 0, 0, 0, 0, 0} := by
    simp [map_cons, map_singleton, hπ_zero]
  have hfin : (({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map π).toFinset = {0} := by
    rw [hmap]
    ext q
    simp
  change ∑ q ∈ (({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map π).toFinset,
      min 2 ((({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map π).count q) = 2
  rw [hfin, Finset.sum_singleton, hmap]
  simp

/-- Non-vacuity and sharpness witness for the additive DeVos–Goddyn–Mohar theorem in `ZMod 6` with
a nontrivial proper stabilizer `H = {0, 3}` of cardinality `2`: for `S = {0, 0, 3, 3, 1}` and
`k = 2`, `#(S.subsumSet 2) = 4`, `1 < Nat.card H < |ZMod 6|`, and equality holds in
`Multiset.card_subsumSet_ge_add_stabilizer` and `Multiset.card_subsumSet_ge_devos_goddyn_mohar`. -/
theorem exists_subsumSet_tight_nontrivial_stabilizer :
    ∃ (S : Multiset (ZMod 6)) (k : ℕ), 1 ≤ k ∧ k ≤ S.card ∧
      let X := S.subsumSet k
      let H := AddAction.stabilizer (ZMod 6) X
      1 < Nat.card H ∧ Nat.card H < Fintype.card (ZMod 6) ∧
      ∀ [DecidableEq (ZMod 6 ⧸ H)],
        ((∑ q ∈ (S.map (QuotientAddGroup.mk' H)).toFinset,
            min k ((S.map (QuotientAddGroup.mk' H)).count q)) - k + 1) * #X.addStabilizer = #X := by
  obtain ⟨h1k, hkS, hX_eq, hK_eq, hX_card, hK_card, h3K, h1K⟩ := subsumSet_witness_nontrivial_aux
  refine ⟨{0, 0, 3, 3, 1}, 2, h1k, hkS, ?_⟩
  dsimp only
  rw [hX_eq, hK_eq]
  have hX_ne : ({0, 1, 3, 4} : Finset (ZMod 6)).Nonempty := ⟨0, by simp⟩
  let H := AddAction.stabilizer (ZMod 6) ({0, 1, 3, 4} : Finset (ZMod 6))
  have hH_card : Nat.card H = 2 := by
    rw [← Finset.card_addStabilizer_eq_natCard hX_ne, hK_eq, hK_card]
  have h3H : (3 : ZMod 6) ∈ H :=
    (Finset.mem_addStabilizer_iff_mem_stabilizer hX_ne).mp (hK_eq ▸ h3K)
  have h1H : (1 : ZMod 6) ∉ H := fun h ↦
    h1K (hK_eq ▸ (Finset.mem_addStabilizer_iff_mem_stabilizer hX_ne).mpr h)
  refine ⟨by rw [hH_card]; decide, by rw [hH_card, ZMod.card]; decide, fun {_} ↦ ?_⟩
  rw [sum_min_count_nontrivial_zmod6 _ h3H h1H, hK_card, hX_card]

/-- Non-vacuity and sharpness witness for the additive DeVos–Goddyn–Mohar theorem in `ZMod 6` with
full-group stabilizer `H = ⊤`: for `S = {0, 1, 2, 3, 4, 5}` and `k = 2`, `#(S.subsumSet 2) = 6`,
`Nat.card H = |ZMod 6|`, and equality holds in `Multiset.card_subsumSet_ge_add_stabilizer` and
`Multiset.card_subsumSet_ge_devos_goddyn_mohar`. -/
theorem exists_subsumSet_tight_full_stabilizer :
    ∃ (S : Multiset (ZMod 6)) (k : ℕ), 1 ≤ k ∧ k ≤ S.card ∧
      let X := S.subsumSet k
      let H := AddAction.stabilizer (ZMod 6) X
      Nat.card H = Fintype.card (ZMod 6) ∧
      ∀ [DecidableEq (ZMod 6 ⧸ H)],
        ((∑ q ∈ (S.map (QuotientAddGroup.mk' H)).toFinset,
            min k ((S.map (QuotientAddGroup.mk' H)).count q)) - k + 1) * #X.addStabilizer = #X := by
  obtain ⟨h1k, hkS, hX_eq, hK_eq⟩ := subsumSet_witness_full_aux
  refine ⟨{0, 1, 2, 3, 4, 5}, 2, h1k, hkS, ?_⟩
  let X : Finset (ZMod 6) := ({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).subsumSet 2
  let H : AddSubgroup (ZMod 6) := AddAction.stabilizer (ZMod 6) X
  have hX_ne : X.Nonempty := by dsimp only [X]; rw [hX_eq]; exact Finset.univ_nonempty
  have hX_card : #X = 6 := by dsimp only [X]; rw [hX_eq, Finset.card_univ, ZMod.card]
  have hK_card : #X.addStabilizer = 6 := by
    dsimp only [X]; rw [hX_eq, hK_eq, Finset.card_univ, ZMod.card]
  have hH_card : Nat.card H = 6 := by
    rw [← Finset.card_addStabilizer_eq_natCard hX_ne, hK_card]
  have hallH : ∀ g : ZMod 6, g ∈ H := fun g ↦
    (Finset.mem_addStabilizer_iff_mem_stabilizer hX_ne).mp
      (by dsimp only [X]; rw [hX_eq, hK_eq]; exact Finset.mem_univ g)
  have hsum : ∀ [DecidableEq (ZMod 6 ⧸ H)],
      ∑ q ∈ (({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map (QuotientAddGroup.mk' H)).toFinset,
        min 2 ((({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map
          (QuotientAddGroup.mk' H)).count q) = 2 :=
    fun {_} ↦ sum_min_count_full_zmod6 H hallH
  refine ⟨by rw [hH_card, ZMod.card], fun {_} ↦ ?_⟩
  change ((∑ q ∈ (({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map
        (QuotientAddGroup.mk' H)).toFinset,
      min 2 ((({0, 1, 2, 3, 4, 5} : Multiset (ZMod 6)).map
        (QuotientAddGroup.mk' H)).count q)) - 2 + 1) *
    #X.addStabilizer = #X
  rw [hsum, hK_card, hX_card]

end Multiset
