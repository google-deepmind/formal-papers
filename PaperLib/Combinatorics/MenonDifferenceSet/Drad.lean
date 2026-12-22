module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# DRAD Difference Sets, Parameter Rigidity, and Character Obstructions

This module develops the theory of doubly regular asymmetric digraph (DRAD) difference sets:
nonempty multiplicative `(v, k, l)`-difference sets `D` in a finite group `G` equipped with a
nontrivial normal subgroup `H` such that `D` and `D⁻¹` are disjoint and partition `G \ H`.

## Main declarations

- `Finset.IsDradDifferenceSet`, `Group.IsDradGroup`, `MulEquiv.isDradDifferenceSet_map_iff`,
  `MulEquiv.isDradGroup_iff`: DRAD difference sets, DRAD groups, and isomorphism invariance.
- `Finset.IsDradDifferenceSet.sq_eq_one_mem_subgroup`,
  `Finset.IsDradDifferenceSet.orderOf_eq_two_mem_subgroup`,
  `Finset.IsDradDifferenceSet.closure_sq_eq_one_le`,
  `Finset.IsDradDifferenceSet.closure_involutions_le`: involution closure inside `H`.
- `Finset.IsDradDifferenceSet.index_eq_card_subgroup`,
  `Finset.IsDradDifferenceSet.even_card_subgroup`,
  `Finset.IsDradDifferenceSet.card_group_eq_sq`,
  `Finset.IsDradDifferenceSet.two_mul_card_eq`,
  `Finset.IsDradDifferenceSet.four_mul_mulDiff_eq`,
  `Finset.IsDradDifferenceSet.cast_card_eq`,
  `Finset.IsDradDifferenceSet.cast_mulDiff_eq`,
  `Finset.IsDradDifferenceSet.four_le_card_subgroup_of_one_lt_card`,
  `Finset.IsDradDifferenceSet.card_inter_rightCoset_eq`,
  `Finset.IsDradDifferenceSet.card_filter_mul_inv_mem_eq`: Hoagland–Humphries–Nicholson–Poulsen
  parameter rigidity and non-trivial coset equidistribution via quotient Cauchy–Schwarz.
- `Finset.IsDradDifferenceSet.sum_char_sq_eq`,
  `Finset.not_isDradDifferenceSet_of_not_isSquare_neg_one`,
  `Finset.not_isDradDifferenceSet_of_not_exists_sq_eq_neg_one`,
  `Finset.not_isDradDifferenceSet_of_subfield_complex`,
  `CyclotomicField.not_isSquare_neg_one_of_odd`,
  `Finset.IsDradDifferenceSet.isPGroup_two`,
  `Group.IsDradGroup.isPGroup_two`: linear character obstruction and the theorem that every finite
  abelian DRAD group is a `2`-group.
- `Finset.not_isDradDifferenceSet_of_abelian_index_two_inv_ext`,
  `Group.not_isDradGroup_of_abelian_index_two_inv_ext`: nonexistence of DRAD difference sets in
  groups of order `4 * p ^ 2` (`p` an odd prime) possessing an index-`2` abelian normal subgroup
  inverted under conjugation by a complement element `z` of order `4` with `z ^ 2 ∈ N \ {1}`.
- `Finset.isDradDifferenceSet_dradZModFourDiffSet`,
  `Group.isDradGroup_multiplicative_zmod_four`,
  `Finset.isDradDifferenceSet_dradZModFourProdDiffSet`,
  `Group.isDradGroup_multiplicative_zmod_four_prod`: concrete `(4, 1, 0)` and `(16, 6, 2)` DRAD
  witnesses in `Multiplicative (ZMod 4)` and `Multiplicative (ZMod 4 × ZMod 4)`.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

section Defs

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A finite subset `D` of a finite group `G` is a `(v, k, l)`-*DRAD difference set* relative to a
subgroup `H` if `D` is a nonempty `(v, k, l)`-difference set, `H` is a nontrivial normal subgroup,
`D` and `D⁻¹` are disjoint, and `G \ (D ∪ D⁻¹) = H`. -/
def IsDradDifferenceSet (v k l : ℕ) (H : Subgroup G) (D : Finset G) : Prop :=
  D.IsMulDifferenceSet v k l ∧ D.Nonempty ∧ H ≠ ⊥ ∧ H.Normal ∧ Disjoint D D⁻¹ ∧
    ∀ g : G, g ∈ (univ : Finset G) \ (D ∪ D⁻¹) ↔ g ∈ H

lemma isDradDifferenceSet_def (v k l : ℕ) (H : Subgroup G) (D : Finset G) :
    D.IsDradDifferenceSet v k l H =
      (D.IsMulDifferenceSet v k l ∧ D.Nonempty ∧ H ≠ ⊥ ∧ H.Normal ∧ Disjoint D D⁻¹ ∧
        ∀ g : G, g ∈ (univ : Finset G) \ (D ∪ D⁻¹) ↔ g ∈ H) := rfl

@[simp, grind =]
lemma isDradDifferenceSet_iff {v k l : ℕ} {H : Subgroup G} {D : Finset G} :
    D.IsDradDifferenceSet v k l H ↔
      D.IsMulDifferenceSet v k l ∧ D.Nonempty ∧ H ≠ ⊥ ∧ H.Normal ∧ Disjoint D D⁻¹ ∧
        ∀ g : G, g ∈ (univ : Finset G) \ (D ∪ D⁻¹) ↔ g ∈ H := Iff.rfl

namespace IsDradDifferenceSet

variable {v k l : ℕ} {H : Subgroup G} {D : Finset G}

lemma isMulDifferenceSet (hD : D.IsDradDifferenceSet v k l H) : D.IsMulDifferenceSet v k l :=
  hD.1

lemma nonempty (hD : D.IsDradDifferenceSet v k l H) : D.Nonempty :=
  hD.2.1

lemma subgroup_ne_bot (hD : D.IsDradDifferenceSet v k l H) : H ≠ ⊥ :=
  hD.2.2.1

lemma subgroup_normal (hD : D.IsDradDifferenceSet v k l H) : H.Normal :=
  hD.2.2.2.1

lemma disjoint_inv (hD : D.IsDradDifferenceSet v k l H) : Disjoint D D⁻¹ :=
  hD.2.2.2.2.1

lemma mem_sdiff_union_inv_iff (hD : D.IsDradDifferenceSet v k l H) (g : G) :
    g ∈ (univ : Finset G) \ (D ∪ D⁻¹) ↔ g ∈ H :=
  hD.2.2.2.2.2 g

/-- Every element of `H` is disjoint from a DRAD difference set `D`. -/
lemma notMem_of_mem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ∈ H) :
    g ∉ D := by
  have hs := (hD.mem_sdiff_union_inv_iff g).mpr hg
  rw [mem_sdiff, mem_union, not_or] at hs
  exact hs.2.1

/-- Every element of `H` is disjoint from `D⁻¹`. -/
lemma notMem_inv_of_mem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ∈ H) :
    g ∉ D⁻¹ := by
  have hs := (hD.mem_sdiff_union_inv_iff g).mpr hg
  rw [mem_sdiff, mem_union, not_or] at hs
  exact hs.2.2

/-- If `g ∈ H`, then `g⁻¹ ∉ D`. -/
lemma inv_notMem_of_mem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ∈ H) :
    g⁻¹ ∉ D := by
  rw [← mem_inv']
  exact hD.notMem_inv_of_mem_subgroup hg

/-- If `g ∈ D`, then `g⁻¹ ∉ D`. -/
lemma inv_notMem_of_mem (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ∈ D) :
    g⁻¹ ∉ D :=
  fun hgi ↦ Finset.disjoint_left.mp hD.disjoint_inv hg (mem_inv'.mpr hgi)

/-- Every element `g ∉ H` belongs to `D` or has `g ∈ D⁻¹`. -/
lemma mem_or_mem_inv_of_notMem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G}
    (hg : g ∉ H) : g ∈ D ∨ g ∈ D⁻¹ := by
  have hs := mt (hD.mem_sdiff_union_inv_iff g).mp hg
  rw [mem_sdiff, not_and_or, not_not] at hs
  exact mem_union.mp (hs.resolve_left (not_not.mpr (mem_univ g)))

/-- Every element `g ∉ H` satisfies `g ∈ D` or `g⁻¹ ∈ D`. -/
lemma mem_or_inv_mem_of_notMem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G}
    (hg : g ∉ H) : g ∈ D ∨ g⁻¹ ∈ D := by
  simpa only [mem_inv'] using hD.mem_or_mem_inv_of_notMem_subgroup hg

/-- For `g ∉ H`, `g ∈ D` if and only if `g⁻¹ ∉ D`. -/
lemma mem_iff_inv_notMem_of_notMem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G}
    (hg : g ∉ H) : g ∈ D ↔ g⁻¹ ∉ D :=
  ⟨hD.inv_notMem_of_mem, fun hni ↦ (hD.mem_or_inv_mem_of_notMem_subgroup hg).resolve_right hni⟩

/-- Because `D` is nonempty and disjoint from `H`, `H` is a proper subgroup of `G`. -/
theorem subgroup_ne_top (hD : D.IsDradDifferenceSet v k l H) : H ≠ ⊤ := by
  rcases hD.nonempty with ⟨x, hx⟩
  exact fun htop ↦ hD.notMem_of_mem_subgroup (htop ▸ Subgroup.mem_top x) hx

end IsDradDifferenceSet

end Defs

end Finset

namespace MulEquiv

/-- Transporting along a group isomorphism `e : G ≃* G'` preserves and reflects
`Finset.IsDradDifferenceSet`. -/
theorem isDradDifferenceSet_map_iff {G G' : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group G'] [Fintype G'] [DecidableEq G'] (e : G ≃* G') {v k l : ℕ} {H : Subgroup G}
    {D : Finset G} :
    (D.map e.toEmbedding).IsDradDifferenceSet v k l (H.map e.toMonoidHom) ↔
      D.IsDradDifferenceSet v k l H := by
  have hinv_map : (D.map e.toEmbedding)⁻¹ = D⁻¹.map e.toEmbedding := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp (Finset.mem_inv'.mp hy) with ⟨x, hx, hxe⟩
      exact Finset.mem_map.mpr ⟨x⁻¹, Finset.inv_mem_inv hx,
        inv_injective (by simpa [map_inv] using hxe)⟩
    · rintro hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_inv'] at hx ⊢
      change (e x)⁻¹ ∈ D.map e.toEmbedding
      rw [← map_inv]
      exact Finset.mem_map_of_mem _ hx
  have hne_bot : H.map e.toMonoidHom ≠ ⊥ ↔ H ≠ ⊥ :=
    not_congr (Subgroup.map_eq_bot_iff_of_injective H e.injective)
  have hnorm : (H.map e.toMonoidHom).Normal ↔ H.Normal := by
    refine ⟨fun hN ↦ ?_, fun hN ↦ Subgroup.Normal.map hN e.toMonoidHom e.surjective⟩
    have hpre : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hxy⟩ ↦ (by simpa using hxy : z = x) ▸ hz,
        fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    exact hpre ▸ Subgroup.Normal.map hN e.symm.toMonoidHom e.symm.surjective
  have hdisj : Disjoint (D.map e.toEmbedding) (D.map e.toEmbedding)⁻¹ ↔ Disjoint D D⁻¹ := by
    rw [hinv_map, Finset.disjoint_map]
  simp only [Finset.isDradDifferenceSet_iff, e.isMulDifferenceSet_map_iff, Finset.map_nonempty,
    hne_bot, hnorm, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h y ↦ ?_⟩
  · have hg := h (e g)
    rw [hinv_map, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map_equiv,
      Finset.mem_map_equiv] at hg
    simp only [MulEquiv.symm_apply_apply, Finset.mem_univ, true_and,
      Subgroup.mem_map_equiv] at hg
    simpa [Finset.mem_sdiff, Finset.mem_union] using hg
  · have hy := h (e.symm y)
    rw [hinv_map, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map_equiv,
      Finset.mem_map_equiv]
    simp only [Finset.mem_univ, true_and, Subgroup.mem_map_equiv]
    simpa [Finset.mem_sdiff, Finset.mem_union] using hy

end MulEquiv

namespace Group

section DradGroup

/-- A finite group `G` is a `(v, k, l)`-*DRAD group* if it admits a normal subgroup `H` and a
`(v, k, l)`-DRAD difference set `D` relative to `H`. -/
def IsDradGroup (v k l : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Prop :=
  ∃ (H : Subgroup G) (D : Finset G), D.IsDradDifferenceSet v k l H

lemma isDradGroup_def (v k l : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    IsDradGroup v k l G = ∃ (H : Subgroup G) (D : Finset G), D.IsDradDifferenceSet v k l H := rfl

@[simp, grind =]
lemma isDradGroup_iff {v k l : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    IsDradGroup v k l G ↔ ∃ (H : Subgroup G) (D : Finset G), D.IsDradDifferenceSet v k l H :=
  Iff.rfl

end DradGroup

end Group

namespace MulEquiv

/-- Isomorphic finite groups simultaneously admit or fail to admit `(v, k, l)`-DRAD difference
sets. -/
theorem isDradGroup_iff {G G' : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group G'] [Fintype G'] [DecidableEq G'] (e : G ≃* G') {v k l : ℕ} :
    Group.IsDradGroup v k l G ↔ Group.IsDradGroup v k l G' :=
  ⟨fun ⟨H, D, hD⟩ ↦ ⟨H.map e.toMonoidHom, D.map e.toEmbedding,
    e.isDradDifferenceSet_map_iff.mpr hD⟩,
   fun ⟨H', D', hD'⟩ ↦ ⟨H'.map e.symm.toMonoidHom, D'.map e.symm.toEmbedding,
    e.symm.isDradDifferenceSet_map_iff.mpr hD'⟩⟩

end MulEquiv

namespace Finset

namespace IsDradDifferenceSet

section StructureTheorem

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {v k l : ℕ} {H : Subgroup G} {D : Finset G}

/-- Every element `g : G` satisfying `g ^ 2 = 1` lies in the forbidden subgroup `H` of a DRAD
difference set. -/
theorem sq_eq_one_mem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ^ 2 = 1) :
    g ∈ H := by
  have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by simpa [sq] using hg)
  by_contra hgH
  have hmem : g ∈ D := by
    rcases hD.mem_or_inv_mem_of_notMem_subgroup hgH with h | h
    · exact h
    · rwa [hinv] at h
  exact hD.inv_notMem_of_mem hmem (hinv.symm ▸ hmem)

/-- Every involution (`orderOf g = 2`) in `G` belongs to `H`. -/
theorem orderOf_eq_two_mem_subgroup (hD : D.IsDradDifferenceSet v k l H) {g : G}
    (hg : orderOf g = 2) : g ∈ H :=
  hD.sq_eq_one_mem_subgroup (hg ▸ pow_orderOf_eq_one g)

/-- The subgroup generated by `{g : G | g ^ 2 = 1}` is contained in `H`. -/
theorem closure_sq_eq_one_le (hD : D.IsDradDifferenceSet v k l H) :
    Subgroup.closure {g : G | g ^ 2 = 1} ≤ H :=
  (Subgroup.closure_le H).mpr fun _ hg ↦ hD.sq_eq_one_mem_subgroup hg

/-- The subgroup generated by all involutions (`orderOf g = 2`) of `G` is contained in `H`. -/
theorem closure_involutions_le (hD : D.IsDradDifferenceSet v k l H) :
    Subgroup.closure {g : G | orderOf g = 2} ≤ H :=
  (Subgroup.closure_le H).mpr fun _ hg ↦ hD.orderOf_eq_two_mem_subgroup hg

/-- Because `H ≠ ⊥`, the subgroup `H` has at least `2` elements. -/
theorem two_le_card_subgroup (hD : D.IsDradDifferenceSet v k l H) : 2 ≤ Nat.card H := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hne1 : Nat.card H ≠ 1 := fun h1 ↦
    hD.subgroup_ne_bot (Subgroup.eq_bot_of_card_eq H h1)
  omega

/-- Because `H ≠ ⊤` in a finite group `G`, the index `H.index` is at least `2`. -/
theorem two_le_index (hD : D.IsDradDifferenceSet v k l H) : 2 ≤ H.index := by
  have hne0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hne1 : H.index ≠ 1 := mt Subgroup.index_eq_one.mp hD.subgroup_ne_top
  omega

private lemma card_sdiff_union_inv_eq (hD : D.IsDradDifferenceSet v k l H) :
    #((univ : Finset G) \ (D ∪ D⁻¹)) = Nat.card H := by
  classical
  let S := (univ : Finset G) \ (D ∪ D⁻¹)
  have hequiv : {g : G // g ∈ S} ≃ H :=
    { toFun := fun x ↦ ⟨x.val, (hD.mem_sdiff_union_inv_iff x.val).mp x.property⟩
      invFun := fun y ↦ ⟨y.val, (hD.mem_sdiff_union_inv_iff y.val).mpr y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr hequiv, Fintype.card_coe]

/-- Partitioning `G` into `H`, `D`, and `D⁻¹` yields `v = Nat.card H + 2 * k`. -/
theorem card_group_eq_add_two_mul (hD : D.IsDradDifferenceSet v k l H) :
    v = Nat.card H + 2 * k := by
  have hpart := card_sdiff_add_card_eq_card (subset_univ (D ∪ D⁻¹))
  rw [hD.card_sdiff_union_inv_eq, card_union_of_disjoint hD.disjoint_inv, card_inv,
    card_univ, (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1,
    (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1] at hpart
  omega

/-- Combining Lagrange's theorem with `v = Nat.card H + 2 * k` gives
`2 * k = Nat.card H * (H.index - 1)`. -/
theorem two_mul_card_eq_mul_index_sub_one (hD : D.IsDradDifferenceSet v k l H) :
    2 * k = Nat.card H * (H.index - 1) := by
  have hlag : H.index * Nat.card H = v := by
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card,
      (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1]
  have hv := hD.card_group_eq_add_two_mul
  calc
    2 * k = v - Nat.card H := by omega
    _ = H.index * Nat.card H - 1 * Nat.card H := by rw [hlag, one_mul]
    _ = (H.index - 1) * Nat.card H := (Nat.sub_mul H.index 1 (Nat.card H)).symm
    _ = Nat.card H * (H.index - 1) := Nat.mul_comm _ _

/-- Divisibility of `4 * k * (k - 1)` by `v - 1 = Nat.card H * H.index - 1` forces
`H.index ≤ Nat.card H`. -/
theorem index_le_card_subgroup (hD : D.IsDradDifferenceSet v k l H) :
    H.index ≤ Nat.card H := by
  set h := Nat.card H
  set u := H.index
  have hh : 2 ≤ h := hD.two_le_card_subgroup
  have hu : 2 ≤ u := hD.two_le_index
  have hk_pos : 1 ≤ k :=
    (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1 ▸ Finset.card_pos.mpr hD.nonempty
  have hv_eq : u * h = v := by
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card,
      (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1]
  have hk_int : 2 * (k : ℤ) = (h : ℤ) * ((u : ℤ) - 1) := by
    have h2k := hD.two_mul_card_eq_mul_index_sub_one
    change 2 * k = h * (u - 1) at h2k
    zify [show 1 ≤ u by omega] at h2k
    exact h2k
  have hmul_int : (k : ℤ) * ((k : ℤ) - 1) = (l : ℤ) * ((h : ℤ) * (u : ℤ) - 1) := by
    have hmul := hD.isMulDifferenceSet.mul_sub_one_eq
    rw [← hv_eq, Nat.mul_comm u h] at hmul
    zify [hk_pos, show 1 ≤ h * u by nlinarith] at hmul; exact hmul
  have hdvd : ((h : ℤ) * (u : ℤ) - 1) ∣ ((h : ℤ) ^ 2 - 1) :=
    ⟨4 * (l : ℤ) - ((h : ℤ) * (u : ℤ) - 2 * (h : ℤ) - 1), by
      linear_combination -(2 * (k : ℤ) + (h : ℤ) * ((u : ℤ) - 1) - 2) * hk_int + 4 * hmul_int⟩
  have hpos_rhs : 0 < (h : ℤ) ^ 2 - 1 := by
    have : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    nlinarith
  have hle_int := Int.le_of_dvd hpos_rhs hdvd
  have hmul_le : h * u ≤ h * h := by
    have : (h : ℤ) * (u : ℤ) ≤ (h : ℤ) * (h : ℤ) := by linarith
    exact_mod_cast this
  exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

private lemma sum_quotient_fiber_and_sq [H.Normal] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (hD : D.IsDradDifferenceSet v k l H) :
    let d : G ⧸ H → ℕ := fun q ↦ #(D.filter fun x ↦ QuotientGroup.mk (s := H) x = q)
    d 1 = 0 ∧ (∑ q ∈ (univ : Finset (G ⧸ H)).erase 1, d q = k) ∧
      (∑ q ∈ (univ : Finset (G ⧸ H)).erase 1, d q ^ 2 = k + l * (Nat.card H - 1)) := by
  classical
  let π : G →* G ⧸ H := QuotientGroup.mk' H
  let d : G ⧸ H → ℕ := fun q ↦ #(D.filter fun x ↦ π x = q)
  have hkD : #D = k := (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1
  have hd1 : d 1 = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx hπ ↦
      hD.notMem_of_mem_subgroup ((QuotientGroup.eq_one_iff x).mp hπ) hx)
  have hsum_univ : ∑ q : G ⧸ H, d q = k := by
    simpa [d, hkD] using (Finset.card_eq_sum_card_fiberwise (f := π) (s := D)
      (t := (univ : Finset (G ⧸ H))) (fun _ _ ↦ mem_univ _)).symm
  have hsumS : ∑ q ∈ (univ : Finset (G ⧸ H)).erase 1, d q = k := by
    have := add_sum_erase (univ : Finset (G ⧸ H)) d (mem_univ (1 : G ⧸ H))
    omega
  have hsum_sq_univ : ∑ q : G ⧸ H, d q ^ 2 =
      #((D ×ˢ D).filter fun p : G × G ↦ p.1 * p.2⁻¹ ∈ H) := by
    have hsq_term : ∀ q : G ⧸ H,
        d q ^ 2 = #(((D ×ˢ D).filter fun p : G × G ↦ p.1 * p.2⁻¹ ∈ H).filter
          fun p : G × G ↦ π p.1 = q) := by
      intro q
      rw [sq, ← Finset.card_product]
      refine Finset.card_nbij id ?_ (fun _ _ _ _ h ↦ h) ?_
      · rintro ⟨x, y⟩ hp
        rw [mem_coe, mem_product, mem_filter, mem_filter] at hp
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, hp.2.1⟩, ?_⟩,
          hp.1.2⟩)
        exact (QuotientGroup.eq_one_iff (x * y⁻¹)).mp
          (by change π (x * y⁻¹) = 1; simp [hp.1.2, hp.2.2])
      · rintro ⟨x, y⟩ hp
        rw [mem_coe, mem_filter, mem_filter, mem_product] at hp
        have hxy1 : π (x * y⁻¹) = 1 := (QuotientGroup.eq_one_iff (x * y⁻¹)).mpr hp.1.2
        rw [map_mul, map_inv, mul_inv_eq_one] at hxy1
        exact ⟨(x, y), mem_coe.mpr (mem_product.mpr
          ⟨mem_filter.mpr ⟨hp.1.1.1, hp.2⟩, mem_filter.mpr ⟨hp.1.1.2, hxy1.symm.trans hp.2⟩⟩), rfl⟩
    rw [Finset.sum_congr rfl fun q _ ↦ hsq_term q]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun p : G × G ↦ π p.1)
      (s := (D ×ˢ D).filter fun p : G × G ↦ p.1 * p.2⁻¹ ∈ H)
      (t := (univ : Finset (G ⧸ H))) (fun _ _ ↦ mem_univ _)).symm
  let Hfin : Finset G := (univ : Finset G) \ (D ∪ D⁻¹)
  have h1_Hfin : (1 : G) ∈ Hfin := (hD.mem_sdiff_union_inv_iff 1).mpr H.one_mem
  have hpair_H : #((D ×ˢ D).filter fun p : G × G ↦ p.1 * p.2⁻¹ ∈ H) =
      k + l * (Nat.card H - 1) := by
    have hf := Finset.card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 * p.2⁻¹)
      (s := (D ×ˢ D).filter fun p : G × G ↦ p.1 * p.2⁻¹ ∈ H)
      (t := Hfin) (fun p hp ↦ (hD.mem_sdiff_union_inv_iff _).mpr (mem_filter.mp hp).2)
    have hterm : ∀ g ∈ Hfin,
        #(((D ×ˢ D).filter fun p : G × G ↦ p.1 * p.2⁻¹ ∈ H).filter
          fun p : G × G ↦ p.1 * p.2⁻¹ = g) = mulDiffCount D D g := fun g hg ↦ by
      rw [mulDiffCount_def, Finset.filter_filter]
      exact congrArg Finset.card (Finset.filter_congr fun p _ ↦
        ⟨And.right, fun heq ↦ ⟨heq ▸ (hD.mem_sdiff_union_inv_iff g).mp hg, heq⟩⟩)
    rw [hf, Finset.sum_congr rfl hterm,
      ← add_sum_erase Hfin (fun g ↦ mulDiffCount D D g) h1_Hfin, mulDiffCount_self_one, hkD]
    have herase : ∑ g ∈ Hfin.erase 1, mulDiffCount D D g = (Nat.card H - 1) * l := by
      rw [Finset.sum_congr rfl fun g hg ↦
        (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.2 g (mem_erase.mp hg).1,
        Finset.sum_const, card_erase_of_mem h1_Hfin, hD.card_sdiff_union_inv_eq, smul_eq_mul]
    rw [herase, Nat.mul_comm]
  have hsumS_sq : ∑ q ∈ (univ : Finset (G ⧸ H)).erase 1, d q ^ 2 = k + l * (Nat.card H - 1) := by
    have := add_sum_erase (univ : Finset (G ⧸ H)) (fun q ↦ d q ^ 2) (mem_univ (1 : G ⧸ H))
    rw [hd1] at this; omega
  exact ⟨hd1, hsumS, hsumS_sq⟩

private theorem index_eq_and_quotient_fiber [H.Normal] (hD : D.IsDradDifferenceSet v k l H) :
    H.index = Nat.card H ∧
      ∀ q : G ⧸ H, q ≠ 1 →
        2 * Nat.card {x : G // x ∈ D ∧ QuotientGroup.mk (s := H) x = q} = Nat.card H := by
  classical
  set h := Nat.card H
  set u := H.index
  have hh : 2 ≤ h := hD.two_le_card_subgroup
  have hu : 2 ≤ u := hD.two_le_index
  have hul : u ≤ h := hD.index_le_card_subgroup
  have hk_pos : 1 ≤ k :=
    (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1 ▸ Finset.card_pos.mpr hD.nonempty
  have hv_eq : h * u = v := by
    rw [Nat.mul_comm, Subgroup.index_mul_card, Nat.card_eq_fintype_card,
      (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1]
  let d : G ⧸ H → ℕ := fun q ↦ #(D.filter fun x ↦ QuotientGroup.mk (s := H) x = q)
  obtain ⟨_, hsumS, hsumS_sq⟩ := hD.sum_quotient_fiber_and_sq
  let S : Finset (G ⧸ H) := (univ : Finset (G ⧸ H)).erase 1
  have hcardS : #S = u - 1 := by
    rw [card_erase_of_mem (mem_univ (1 : G ⧸ H)), card_univ, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]
  have hk_int : 2 * (k : ℤ) = (h : ℤ) * ((u : ℤ) - 1) := by
    have h2k := hD.two_mul_card_eq_mul_index_sub_one
    change 2 * k = h * (u - 1) at h2k
    zify [show 1 ≤ u by omega] at h2k
    exact h2k
  have hmul_int : (k : ℤ) * ((k : ℤ) - 1) = (l : ℤ) * ((h : ℤ) * (u : ℤ) - 1) := by
    have hmul := hD.isMulDifferenceSet.mul_sub_one_eq
    rw [← hv_eq] at hmul; zify [hk_pos, show 1 ≤ h * u by nlinarith] at hmul; exact hmul
  have hsum_quad : ∑ q ∈ S, (2 * (d q : ℤ) - (h : ℤ)) ^ 2 =
      4 * ((k : ℤ) + (l : ℤ) * ((h : ℤ) - 1)) - 4 * (h : ℤ) * (k : ℤ) +
        ((u : ℤ) - 1) * (h : ℤ) ^ 2 := by
    have hexp : ∀ q ∈ S, (2 * (d q : ℤ) - (h : ℤ)) ^ 2 =
        4 * ((d q : ℤ) ^ 2) - 4 * (h : ℤ) * (d q : ℤ) + (h : ℤ) ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, hcardS, nsmul_eq_mul]
    have h1 : ∑ x ∈ S, (d x : ℤ) = (k : ℤ) := by exact_mod_cast hsumS
    have h2 : ∑ x ∈ S, (d x : ℤ) ^ 2 = (k : ℤ) + (l : ℤ) * ((h : ℤ) - 1) := by
      change ∑ q ∈ S, d q ^ 2 = k + l * (h - 1) at hsumS_sq
      have hsq_cast := congrArg (Nat.cast (R := ℤ)) hsumS_sq
      push_cast [Nat.cast_sub (show 1 ≤ h by omega)] at hsq_cast
      exact hsq_cast
    have h3 : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by zify [show 1 ≤ u by omega]
    rw [h1, h2, h3]
  have hcs : ((h : ℤ) * (u : ℤ) - 1) * ∑ q ∈ S, (2 * (d q : ℤ) - (h : ℤ)) ^ 2 =
      (h : ℤ) ^ 2 * ((u : ℤ) - 1) * ((u : ℤ) - (h : ℤ)) := by
    rw [hsum_quad]
    linear_combination -4 * ((h : ℤ) - 1) * hmul_int +
      (((h : ℤ) - 1) * (2 * (k : ℤ) + (h : ℤ) * ((u : ℤ) - 1) - 2) -
        2 * ((h : ℤ) - 1) * ((h : ℤ) * (u : ℤ) - 1)) * hk_int
  have hhu_pos : 0 < (h : ℤ) * (u : ℤ) - 1 := by
    have : (4 : ℤ) ≤ (h : ℤ) * (u : ℤ) := by exact_mod_cast (show 4 ≤ h * u by nlinarith)
    linarith
  have hlhs_nn : 0 ≤ ((h : ℤ) * (u : ℤ) - 1) * ∑ q ∈ S, (2 * (d q : ℤ) - (h : ℤ)) ^ 2 :=
    mul_nonneg hhu_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrhs_np : (h : ℤ) ^ 2 * ((u : ℤ) - 1) * ((u : ℤ) - (h : ℤ)) ≤ 0 := by
    have hu0 : 0 ≤ (u : ℤ) - 1 := by
      have : (2 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
      linarith
    have huh : (u : ℤ) - (h : ℤ) ≤ 0 := by
      have : (u : ℤ) ≤ (h : ℤ) := by exact_mod_cast hul
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) hu0) huh
  have hrhs_zero : (h : ℤ) ^ 2 * ((u : ℤ) - 1) * ((u : ℤ) - (h : ℤ)) = 0 := by linarith
  have huh_eq : u = h := by
    have hh_ne : (h : ℤ) ^ 2 ≠ 0 := by
      have : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
      nlinarith
    have hu_ne : (u : ℤ) - 1 ≠ 0 := by
      have : (2 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
      linarith
    exact_mod_cast sub_eq_zero.mp
      ((mul_eq_zero.mp hrhs_zero).resolve_left (mul_ne_zero hh_ne hu_ne))
  have hsum_zero : ∑ q ∈ S, (2 * (d q : ℤ) - (h : ℤ)) ^ 2 = 0 :=
    (mul_eq_zero.mp (hcs.trans hrhs_zero)).resolve_left hhu_pos.ne'
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero
  refine ⟨huh_eq, fun q hq ↦ ?_⟩
  have hsq0 := sq_eq_zero_iff.mp (hterm_zero q (mem_erase.mpr ⟨hq, mem_univ q⟩))
  have hdq_eq : 2 * d q = h := by exact_mod_cast sub_eq_zero.mp hsq0
  have hcard_coe : Nat.card {x : G // x ∈ D ∧ QuotientGroup.mk (s := H) x = q} = d q := by
    rw [Nat.card_eq_fintype_card]
    simpa [d, mem_filter] using
      Fintype.card_coe (D.filter fun x ↦ QuotientGroup.mk (s := H) x = q)
  rw [hcard_coe, hdq_eq]

/-- **Hoagland–Humphries–Nicholson–Poulsen index equality**: for any DRAD difference set relative
to `H`, the index `H.index` equals `Nat.card H`. -/
theorem index_eq_card_subgroup (hD : D.IsDradDifferenceSet v k l H) :
    H.index = Nat.card H := by
  have := hD.subgroup_normal
  exact (hD.index_eq_and_quotient_fiber).1

/-- Every nontrivial quotient element `q : G ⧸ H` (`q ≠ 1`) has fiber size `Nat.card H / 2` in `D`
(stated as `2 * #(D.filter (mk · = q)) = Nat.card H`). -/
theorem two_mul_card_filter_quotient_eq [H.Normal] [DecidableEq (G ⧸ H)]
    (hD : D.IsDradDifferenceSet v k l H) {q : G ⧸ H} (hq : q ≠ 1) :
    2 * #(D.filter fun x ↦ QuotientGroup.mk (s := H) x = q) = Nat.card H := by
  have hfib := (hD.index_eq_and_quotient_fiber).2 q hq
  have hcard : Nat.card {x : G // x ∈ D ∧ QuotientGroup.mk (s := H) x = q} =
      #(D.filter fun x ↦ QuotientGroup.mk (s := H) x = q) := by
    rw [Nat.card_eq_fintype_card]
    simpa [mem_filter] using
      Fintype.card_coe (D.filter fun x ↦ QuotientGroup.mk (s := H) x = q)
  rwa [hcard] at hfib

/-- The order `Nat.card H` of the forbidden normal subgroup `H` in a DRAD difference set is
even. -/
theorem even_card_subgroup (hD : D.IsDradDifferenceSet v k l H) : Even (Nat.card H) := by
  have := hD.subgroup_normal
  rcases hD.nonempty with ⟨x, hx⟩
  have hq : (QuotientGroup.mk x : G ⧸ H) ≠ 1 :=
    mt (QuotientGroup.eq_one_iff x).mp fun hmem ↦ hD.notMem_of_mem_subgroup hmem hx
  have hfib := (hD.index_eq_and_quotient_fiber).2 (QuotientGroup.mk x) hq
  exact ⟨Nat.card {y : G // y ∈ D ∧ QuotientGroup.mk (s := H) y = QuotientGroup.mk x}, by omega⟩

/-- The ambient group order `v` satisfies `v = Nat.card H ^ 2`. -/
theorem card_group_eq_sq (hD : D.IsDradDifferenceSet v k l H) : v = Nat.card H ^ 2 := by
  rw [← (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_mul_card H, hD.index_eq_card_subgroup, sq]

/-- The block size `k` satisfies `2 * k = Nat.card H * (Nat.card H - 1)`. -/
theorem two_mul_card_eq (hD : D.IsDradDifferenceSet v k l H) :
    2 * k = Nat.card H * (Nat.card H - 1) := by
  rw [hD.two_mul_card_eq_mul_index_sub_one, hD.index_eq_card_subgroup]

/-- The difference multiplicity `l` satisfies `4 * l = Nat.card H * (Nat.card H - 2)`. -/
theorem four_mul_mulDiff_eq (hD : D.IsDradDifferenceSet v k l H) :
    4 * l = Nat.card H * (Nat.card H - 2) := by
  set h := Nat.card H
  have hh : 2 ≤ h := hD.two_le_card_subgroup
  have hk_pos : 1 ≤ k :=
    (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1 ▸ Finset.card_pos.mpr hD.nonempty
  have hk_int : 2 * (k : ℤ) = (h : ℤ) * ((h : ℤ) - 1) := by
    have h2k := hD.two_mul_card_eq
    change 2 * k = h * (h - 1) at h2k
    zify [show 1 ≤ h by omega] at h2k
    exact h2k
  have hmul_int : (k : ℤ) * ((k : ℤ) - 1) = (l : ℤ) * ((h : ℤ) ^ 2 - 1) := by
    have hmul := hD.isMulDifferenceSet.mul_sub_one_eq
    rw [hD.card_group_eq_sq] at hmul
    change k * (k - 1) = l * (h ^ 2 - 1) at hmul
    zify [hk_pos, show 1 ≤ h ^ 2 by nlinarith] at hmul
    exact hmul
  have hcancel : ((h : ℤ) ^ 2 - 1) * (4 * (l : ℤ) - (h : ℤ) * ((h : ℤ) - 2)) = 0 := by
    linear_combination -4 * hmul_int + (2 * (k : ℤ) + (h : ℤ) * ((h : ℤ) - 1) - 2) * hk_int
  have hne : (h : ℤ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    nlinarith
  have hl_int : 4 * (l : ℤ) = (h : ℤ) * ((h : ℤ) - 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hne)
  change 4 * l = h * (h - 2)
  zify [hh]
  exact hl_int

/-- Rational formula `(k : ℚ) = Nat.card H * (Nat.card H - 1) / 2` for a DRAD difference set. -/
theorem cast_card_eq (hD : D.IsDradDifferenceSet v k l H) :
    (k : ℚ) = (Nat.card H : ℚ) * ((Nat.card H : ℚ) - 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) hD.two_mul_card_eq
  push_cast [Nat.cast_sub (show 1 ≤ Nat.card H by have := hD.two_le_card_subgroup; omega)] at h
  linarith

/-- Rational formula `(l : ℚ) = Nat.card H * (Nat.card H - 2) / 4` for a DRAD difference set. -/
theorem cast_mulDiff_eq (hD : D.IsDradDifferenceSet v k l H) :
    (l : ℚ) = (Nat.card H : ℚ) * ((Nat.card H : ℚ) - 2) / 4 := by
  have h := congrArg (Nat.cast (R := ℚ)) hD.four_mul_mulDiff_eq
  push_cast [Nat.cast_sub hD.two_le_card_subgroup] at h
  linarith

/-- Exact natural-number relation `k = l + (Nat.card H / 2) ^ 2` (Menon order parameter). -/
theorem card_eq_add_half_card_subgroup_sq (hD : D.IsDradDifferenceSet v k l H) :
    k = l + (Nat.card H / 2) ^ 2 := by
  rcases hD.even_card_subgroup with ⟨m, hm⟩
  have hm2 : Nat.card H = 2 * m := by omega
  have hm_pos : 1 ≤ m := by have := hD.two_le_card_subgroup; omega
  have h2k := hD.two_mul_card_eq
  have h4l := hD.four_mul_mulDiff_eq
  rw [hm2] at h2k h4l
  rw [show Nat.card H / 2 = m by omega]
  have hk_m : k = m * (2 * m - 1) := by
    have : 2 * k = 2 * (m * (2 * m - 1)) := by linear_combination h2k
    omega
  have hl_m : l = m * (m - 1) := by
    rw [show 2 * m - 2 = 2 * (m - 1) by omega] at h4l
    have : 4 * l = 4 * (m * (m - 1)) := by linear_combination h4l
    omega
  rw [hk_m, hl_m]
  zify [hm_pos, show 1 ≤ 2 * m by omega]
  ring

/-- For any non-singleton DRAD difference set (`1 < k`), `4 ≤ Nat.card H`. -/
theorem four_le_card_subgroup_of_one_lt_card (hD : D.IsDradDifferenceSet v k l H) (hk : 1 < k) :
    4 ≤ Nat.card H := by
  rcases hD.even_card_subgroup with ⟨m, hm⟩
  have hh := hD.two_le_card_subgroup
  have h2k := hD.two_mul_card_eq
  by_contra hlt
  rw [show Nat.card H = 2 by omega] at h2k; omega

/-- For any DRAD difference set with `0 < l`, `4 ≤ Nat.card H`. -/
theorem four_le_card_subgroup_of_pos (hD : D.IsDradDifferenceSet v k l H) (hl : 0 < l) :
    4 ≤ Nat.card H := by
  rcases hD.even_card_subgroup with ⟨m, hm⟩
  have hh := hD.two_le_card_subgroup
  have h4l := hD.four_mul_mulDiff_eq
  by_contra hlt
  rw [show Nat.card H = 2 by omega] at h4l; omega

/-- For any DRAD difference set in a group of order `4 < v`, `4 ≤ Nat.card H`. -/
theorem four_le_card_subgroup_of_four_lt (hD : D.IsDradDifferenceSet v k l H) (hv : 4 < v) :
    4 ≤ Nat.card H := by
  rcases hD.even_card_subgroup with ⟨m, hm⟩
  have hh := hD.two_le_card_subgroup
  have hv_eq := hD.card_group_eq_sq
  by_contra hlt
  rw [show Nat.card H = 2 by omega] at hv_eq; omega

/-- **Right-coset equidistribution**: every nontrivial right coset `H g` (`g ∉ H`) intersects a
DRAD difference set `D` in `Nat.card H / 2` points. -/
theorem card_inter_rightCoset_eq (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ∉ H) :
    Nat.card {x : G // x ∈ D ∧ x ∈ MulOpposite.op g • (H : Set G)} = Nat.card H / 2 := by
  have := hD.subgroup_normal
  have hfib := (hD.index_eq_and_quotient_fiber).2 (QuotientGroup.mk g)
    (mt (QuotientGroup.eq_one_iff g).mp hg)
  have hequiv : {x : G // x ∈ D ∧ x ∈ MulOpposite.op g • (H : Set G)} ≃
      {x : G // x ∈ D ∧ QuotientGroup.mk (s := H) x = QuotientGroup.mk g} :=
    Equiv.subtypeEquivRight fun x ↦ and_congr_right fun _ ↦ by
      rw [mem_rightCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq_one_iff (x * g⁻¹)]
      change QuotientGroup.mk' H (x * g⁻¹) = 1 ↔ QuotientGroup.mk' H x = QuotientGroup.mk' H g
      rw [map_mul, map_inv, mul_inv_eq_one]
  rw [Nat.card_congr hequiv]; omega

/-- **Left-coset equidistribution**: every nontrivial left coset `g H` (`g ∉ H`) intersects a DRAD
difference set `D` in `Nat.card H / 2` points. -/
theorem card_inter_leftCoset_eq (hD : D.IsDradDifferenceSet v k l H) {g : G} (hg : g ∉ H) :
    Nat.card {x : G // x ∈ D ∧ x ∈ g • (H : Set G)} = Nat.card H / 2 := by
  have := hD.subgroup_normal
  have hfib := (hD.index_eq_and_quotient_fiber).2 (QuotientGroup.mk g)
    (mt (QuotientGroup.eq_one_iff g).mp hg)
  have hequiv : {x : G // x ∈ D ∧ x ∈ g • (H : Set G)} ≃
      {x : G // x ∈ D ∧ QuotientGroup.mk (s := H) x = QuotientGroup.mk g} :=
    Equiv.subtypeEquivRight fun x ↦ and_congr_right fun _ ↦ by
      rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq_one_iff (g⁻¹ * x)]
      change QuotientGroup.mk' H (g⁻¹ * x) = 1 ↔ QuotientGroup.mk' H x = QuotientGroup.mk' H g
      rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
  rw [Nat.card_congr hequiv]; omega

/-- `Finset.filter` form of right-coset equidistribution: for `g ∉ H`,
`#(D.filter (· * g⁻¹ ∈ H)) = Nat.card H / 2`. -/
theorem card_filter_mul_inv_mem_eq [DecidablePred (· ∈ H)] (hD : D.IsDradDifferenceSet v k l H)
    {g : G} (hg : g ∉ H) :
    #(D.filter fun x ↦ x * g⁻¹ ∈ H) = Nat.card H / 2 := by
  classical
  rw [← hD.card_inter_rightCoset_eq hg, Nat.card_eq_fintype_card,
    ← Fintype.card_coe (D.filter fun x ↦ x * g⁻¹ ∈ H)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [mem_filter, mem_rightCoset_iff, SetLike.mem_coe])

/-- `Finset.filter` form of left-coset equidistribution: for `g ∉ H`,
`#(D.filter (g⁻¹ * · ∈ H)) = Nat.card H / 2`. -/
theorem card_filter_inv_mul_mem_eq [DecidablePred (· ∈ H)] (hD : D.IsDradDifferenceSet v k l H)
    {g : G} (hg : g ∉ H) :
    #(D.filter fun x ↦ g⁻¹ * x ∈ H) = Nat.card H / 2 := by
  classical
  rw [← hD.card_inter_leftCoset_eq hg, Nat.card_eq_fintype_card,
    ← Fintype.card_coe (D.filter fun x ↦ g⁻¹ * x ∈ H)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [mem_filter, mem_leftCoset_iff, SetLike.mem_coe])

end StructureTheorem

end IsDradDifferenceSet

end Finset

section CharacterObstruction

private lemma sum_univ_char_eq_zero {M K : Type*} [Group M] [Fintype M] [CommRing K] [IsDomain K]
    {χ : M →* Kˣ} (hχ : ∃ m : M, χ m ≠ 1) :
    ∑ m : M, (χ m : K) = 0 := by
  rcases hχ with ⟨m₀, hm₀⟩
  have hmul : (χ m₀ : K) * ∑ m : M, (χ m : K) = ∑ m : M, (χ m : K) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft m₀) _ _ fun m ↦ by simp [map_mul]
  have hsub : ((χ m₀ : K) - 1) * ∑ m : M, (χ m : K) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hm₀ (Units.ext (sub_eq_zero.mp h0))

private lemma sum_erase_one_char {M K : Type*} [Group M] [Fintype M] [DecidableEq M]
    [CommRing K] [IsDomain K] {χ : M →* Kˣ} (hχ : ∃ m : M, χ m ≠ 1) :
    ∑ m ∈ (Finset.univ : Finset M).erase 1, (χ m : K) = -1 := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset M) (fun m ↦ (χ m : K))
    (Finset.mem_univ (1 : M))
  rw [map_one, Units.val_one, sum_univ_char_eq_zero hχ] at h1
  exact eq_neg_of_add_eq_zero_right h1

private lemma sum_mul_sum_inv_char {M K : Type*} [Group M] [Fintype M] [DecidableEq M]
    [CommSemiring K] (S : Finset M) (χ : M →* Kˣ) :
    (∑ x ∈ S, (χ x : K)) * (∑ y ∈ S, (χ y⁻¹ : K)) =
      ∑ m : M, (Finset.mulDiffCount S S m : K) * (χ m : K) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmul_p : ∀ p ∈ S ×ˢ S, (χ p.1 : K) * (χ p.2⁻¹ : K) = (χ (p.1 * p.2⁻¹) : K) :=
    fun p _ ↦ by rw [map_mul, Units.val_mul]
  rw [Finset.sum_congr rfl hmul_p,
    ← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := (Finset.univ : Finset M))
      (g := fun p : M × M ↦ p.1 * p.2⁻¹) (f := fun p : M × M ↦ (χ (p.1 * p.2⁻¹) : K))
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconst : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2⁻¹ = m), (χ (p.1 * p.2⁻¹) : K) =
      ∑ _p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2⁻¹ = m), (χ m : K) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.mulDiffCount_def]

namespace Finset

section LinearCharacter

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {v k l : ℕ} {H : Subgroup G} [Fintype H] {D : Finset G}

/-- **Linear character-sum square identity for DRAD difference sets**: if `χ : G →* Kˣ` is a
non-principal linear character into an integral domain `K` whose sum over `H` vanishes, then
`(∑ d ∈ D, (χ d : K)) ^ 2 = -((Nat.card H / 2 : ℕ) : K) ^ 2`. -/
theorem IsDradDifferenceSet.sum_char_sq_eq {K : Type*} [CommRing K] [IsDomain K]
    (hD : D.IsDradDifferenceSet v k l H) {χ : G →* Kˣ}
    (hχ : ∃ g : G, χ g ≠ 1) (hχH : ∑ x : H, (χ x : K) = 0) :
    (∑ d ∈ D, (χ d : K)) ^ 2 = -(((Nat.card H / 2 : ℕ) : K) ^ 2) := by
  let Hfin : Finset G := (univ : Finset G) \ (D ∪ D⁻¹)
  let hequivH : {g : G // g ∈ Hfin} ≃ H :=
    { toFun := fun x ↦ ⟨x.val, (hD.mem_sdiff_union_inv_iff x.val).mp x.property⟩
      invFun := fun y ↦ ⟨y.val, (hD.mem_sdiff_union_inv_iff y.val).mpr y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsumHfin : ∑ g ∈ Hfin, (χ g : K) = 0 := by
    rw [← Finset.sum_coe_sort Hfin, ← hχH]
    exact Fintype.sum_equiv hequivH _ _ fun _ ↦ rfl
  have hpart : ∑ g ∈ Hfin, (χ g : K) + (∑ g ∈ D, (χ g : K) + ∑ g ∈ D⁻¹, (χ g : K)) = 0 := by
    rw [← Finset.sum_union hD.disjoint_inv, sum_sdiff (subset_univ (D ∪ D⁻¹))]
    exact sum_univ_char_eq_zero hχ
  have hsumDinv : ∑ d ∈ D, (χ d⁻¹ : K) = -∑ d ∈ D, (χ d : K) := by
    have hbij : ∑ g ∈ D⁻¹, (χ g : K) = ∑ d ∈ D, (χ d⁻¹ : K) :=
      Finset.sum_bij (fun g _ ↦ g⁻¹) (fun _ hg ↦ mem_inv'.mp hg) (fun _ _ _ _ h ↦ inv_injective h)
        (fun d hd ↦ ⟨d⁻¹, inv_mem_inv hd, inv_inv d⟩) (fun g _ ↦ by rw [inv_inv])
    rw [hsumHfin, zero_add, hbij] at hpart
    exact eq_neg_of_add_eq_zero_right hpart
  have hprod := sum_mul_sum_inv_char D χ
  have hrhs : ∑ g : G, (mulDiffCount D D g : K) * (χ g : K) = (k : K) - (l : K) := by
    rw [← add_sum_erase (univ : Finset G) (fun g ↦ (mulDiffCount D D g : K) * (χ g : K))
      (mem_univ (1 : G)), mulDiffCount_self_one,
      (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1, map_one, Units.val_one, mul_one]
    have hrest : ∑ g ∈ (univ : Finset G).erase 1, (mulDiffCount D D g : K) * (χ g : K) =
        (l : K) * (-1) := by
      rw [← sum_erase_one_char hχ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g hg ↦ by
        rw [(isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.2 g (mem_erase.mp hg).1]
    rw [hrest]; ring
  have hkl : (k : K) - (l : K) = ((Nat.card H / 2 : ℕ) : K) ^ 2 := by
    have := congrArg (Nat.cast (R := K)) hD.card_eq_add_half_card_subgroup_sq
    push_cast at this; linear_combination this
  rw [hsumDinv, hrhs, hkl] at hprod
  linear_combination -hprod

/-- **Linear Character Obstruction**: if `G` admits a non-principal linear character `χ : G →* Kˣ`
into a characteristic-zero field `K` in which `-1` is not a square and `∑ x : H, (χ x : K) = 0`,
then no subset `D` is a DRAD difference set relative to `H`. -/
theorem not_isDradDifferenceSet_of_not_isSquare_neg_one {K : Type*} [Field K] [CharZero K]
    (hno : ¬ IsSquare (-1 : K)) {χ : G →* Kˣ} (hχ : ∃ g : G, χ g ≠ 1)
    (hχH : ∑ x : H, (χ x : K) = 0) :
    ¬ D.IsDradDifferenceSet v k l H := by
  intro hD
  have hsq := hD.sum_char_sq_eq hχ hχH
  have hc_ne : ((Nat.card H / 2 : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := hD.two_le_card_subgroup; omega)
  refine hno ⟨(∑ d ∈ D, (χ d : K)) / ((Nat.card H / 2 : ℕ) : K), ?_⟩
  rw [← sq, div_pow, hsq, neg_div, div_self (pow_ne_zero 2 hc_ne)]

/-- Variant of the linear character obstruction phrased with `¬ ∃ i : K, i ^ 2 = -1`. -/
theorem not_isDradDifferenceSet_of_not_exists_sq_eq_neg_one {K : Type*} [Field K] [CharZero K]
    (hno : ¬ ∃ i : K, i ^ 2 = -1) {χ : G →* Kˣ} (hχ : ∃ g : G, χ g ≠ 1)
    (hχH : ∑ x : H, (χ x : K) = 0) :
    ¬ D.IsDradDifferenceSet v k l H :=
  not_isDradDifferenceSet_of_not_isSquare_neg_one (fun ⟨i, hi⟩ ↦ hno ⟨i, by rw [sq, ← hi]⟩) hχ hχH

/-- Complex subfield specialization of the linear character obstruction: if `χ : G →* ℂˣ` is
non-principal, vanishes when summed over `H`, and takes values in `K : Subfield ℂ` with
`Complex.I ∉ K`, then no subset `D` is a DRAD difference set relative to `H`. -/
theorem not_isDradDifferenceSet_of_subfield_complex (K : Subfield ℂ) (hI : Complex.I ∉ K)
    {χ : G →* ℂˣ} (hval : ∀ g : G, (χ g : ℂ) ∈ K) (hχ : ∃ g : G, χ g ≠ 1)
    (hχH : ∑ x : H, (χ x : ℂ) = 0) :
    ¬ D.IsDradDifferenceSet v k l H := by
  let χK : G →* Kˣ :=
    { toFun := fun g ↦
        { val := ⟨(χ g : ℂ), hval g⟩
          inv := ⟨(χ g⁻¹ : ℂ), hval g⁻¹⟩
          val_inv := Subtype.ext (by rw [Subfield.coe_mul, ← Units.val_mul, ← map_mul,
            mul_inv_cancel, map_one, Units.val_one, Subfield.coe_one])
          inv_val := Subtype.ext (by rw [Subfield.coe_mul, ← Units.val_mul, ← map_mul,
            inv_mul_cancel, map_one, Units.val_one, Subfield.coe_one]) }
      map_one' := Units.ext (Subtype.ext (by simp))
      map_mul' := fun x y ↦ Units.ext (Subtype.ext (by simp [map_mul])) }
  have hno : ¬ IsSquare (-1 : K) := by
    rintro ⟨r, hr⟩
    have hrC : (r : ℂ) ^ 2 = Complex.I ^ 2 := by
      have h1 : (r : ℂ) * (r : ℂ) = -1 := by exact_mod_cast hr.symm
      rw [sq, h1, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrC with heq | heq
    · exact hI (heq ▸ r.property)
    · exact hI (neg_neg Complex.I ▸ K.neg_mem (heq ▸ r.property))
  have hχK : ∃ g : G, χK g ≠ 1 := by
    rcases hχ with ⟨g, hg⟩
    exact ⟨g, fun h1 ↦ hg (Units.ext (congrArg Subtype.val (congrArg Units.val h1)))⟩
  have hχKH : ∑ x : H, (χK x : K) = 0 := Subtype.ext (by simpa [χK] using hχH)
  exact not_isDradDifferenceSet_of_not_isSquare_neg_one hno hχK hχKH

end LinearCharacter

end Finset

end CharacterObstruction

private lemma orderOf_eq_four_of_pow_four {M : Type*} [Monoid M] {x : M} (hx4 : x ^ 4 = 1)
    (hx2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hx4
  have hndvd2 : ¬ orderOf x ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp hx2
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  rcases (by omega : orderOf x = 0 ∨ orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨
    orderOf x = 4) with h0 | h1 | h2 | h3 | h4
  · exact absurd (h0 ▸ hdvd) (by norm_num)
  · exact absurd (h1 ▸ (by decide : 1 ∣ 2)) hndvd2
  · rw [h2] at hndvd2
    exact absurd (dvd_refl 2) hndvd2
  · exact absurd (h3 ▸ hdvd) (by norm_num)
  · exact h4

namespace CyclotomicField

/-- For every odd natural number `m`, `-1` is not a square in `CyclotomicField m ℚ`. -/
theorem not_isSquare_neg_one_of_odd {m : ℕ} (hm : Odd m) :
    ¬ IsSquare (-1 : CyclotomicField m ℚ) := by
  have hm_pos : 0 < m := hm.pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  rintro ⟨i, hi⟩
  have hi_sq : i ^ 2 = -1 := by rw [sq, ← hi]
  have hi4 : i ^ 4 = 1 := by
    calc
      i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hi_sq]
      _ = 1 := by norm_num
  have hord : orderOf i = 4 := orderOf_eq_four_of_pow_four hi4 (by rw [hi_sq]; norm_num)
  have hi_prim : IsPrimitiveRoot i 4 := hord ▸ IsPrimitiveRoot.orderOf i
  have hζ_prim : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hcop : Nat.Coprime 4 m := Nat.Coprime.pow_left 2 hm.coprime_two_left
  have hlcm : Nat.lcm 4 m = 4 * m := hcop.lcm_eq_mul
  have hirr4m : Irreducible (Polynomial.cyclotomic (Nat.lcm 4 m) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by rw [hlcm]; positivity)
  have hirrm : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hm_pos
  have hle := IsPrimitiveRoot.lcm_totient_le_finrank hi_prim hζ_prim hirr4m
  rw [IsCyclotomicExtension.finrank (CyclotomicField m ℚ) hirrm, hlcm,
    Nat.totient_mul hcop, show Nat.totient 4 = 2 by decide] at hle
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
  omega

end CyclotomicField

section AbelianTwoGroup

private lemma hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd {A : Type*} [CommGroup A]
    {m : ℕ} (hm_pos : 0 < m) (hexp : ∀ a : A, a ^ m = 1) :
    HasEnoughRootsOfUnity (CyclotomicField m ℚ) (Monoid.exponent A) := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : HasEnoughRootsOfUnity (CyclotomicField m ℚ) m :=
    ⟨⟨IsCyclotomicExtension.zeta m ℚ _, IsCyclotomicExtension.zeta_spec m ℚ _⟩,
      rootsOfUnity.isCyclic _ m⟩
  exact HasEnoughRootsOfUnity.of_dvd (CyclotomicField m ℚ)
    (Monoid.exponent_dvd_of_forall_pow_eq_one hexp)

namespace Finset

/-- **Abelian DRAD `2`-Group Theorem**: if a finite abelian group `G` admits a `(v, k, l)`-DRAD
difference set `D` relative to `H`, then `G` is a `2`-group (`IsPGroup 2 G`). -/
theorem IsDradDifferenceSet.isPGroup_two {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {H : Subgroup G} {D : Finset G} (hD : D.IsDradDifferenceSet v k l H) :
    IsPGroup 2 G := by
  classical
  set n := Nat.card G
  have hn_ne : n ≠ 0 := Nat.card_pos.ne'
  set q := ordProj[2] n
  set m := ordCompl[2] n
  have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 hn_ne
  have hm_not2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn_ne
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  by_cases hm1 : m = 1
  · rw [hm1, mul_one] at hqm
    exact IsPGroup.of_card hqm.symm
  · exfalso
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp_ne2 : p ≠ 2 := fun h2 ↦ hm_not2 (h2 ▸ hpm)
    have hn_sq : n = Nat.card H ^ 2 := by
      change Nat.card G = Nat.card H ^ 2
      rw [Nat.card_eq_fintype_card (α := G), (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1,
        hD.card_group_eq_sq]
    have hpH : p ∣ Nat.card H := hp.dvd_of_dvd_pow (hn_sq ▸ hpm.trans (Nat.ordCompl_dvd n 2))
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x₀, hx₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) p hpH
    let π : G →* G := powMonoidHom q
    let M : Subgroup G := π.range
    have hexpM : ∀ a : M, a ^ m = 1 := by
      rintro ⟨_, g, rfl⟩
      refine Subtype.ext ?_
      change (g ^ q) ^ m = 1
      rw [← pow_mul, hqm]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard g)
    have hcop_qp : Nat.Coprime q p :=
      Nat.Coprime.pow_left _ ((Nat.prime_two.coprime_iff_not_dvd).mpr
        (fun h2p ↦ hp_ne2 ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by decide)).symm))
    have hx₀_pow_ne : (x₀ : G) ^ q ≠ 1 := fun hpow1 ↦ by
      have hdvd : p ∣ q :=
        ((Subgroup.orderOf_coe x₀).trans hx₀_ord) ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow1
      exact hp.ne_one (Nat.dvd_one.mp (hcop_qp.symm.dvd_of_dvd_mul_left (by simpa using hdvd)))
    have := hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd hm_pos hexpM
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity M
      (CyclotomicField m ℚ) (a := π.rangeRestrict (x₀ : G))
      (fun hy1 ↦ hx₀_pow_ne (congrArg Subtype.val hy1))
    let χ : G →* (CyclotomicField m ℚ)ˣ := ψ.comp π.rangeRestrict
    have hχH : ∑ x : H, (χ x : CyclotomicField m ℚ) = 0 :=
      sum_univ_char_eq_zero (χ := χ.comp H.subtype) ⟨x₀, hψ⟩
    exact not_isDradDifferenceSet_of_not_isSquare_neg_one
      (CyclotomicField.not_isSquare_neg_one_of_odd hm_odd) ⟨(x₀ : G), hψ⟩ hχH hD

end Finset

namespace Group

/-- Every finite abelian `(v, k, l)`-DRAD group is a `2`-group (`IsPGroup 2 G`). -/
theorem IsDradGroup.isPGroup_two {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} (hG : IsDradGroup v k l G) : IsPGroup 2 G := by
  rcases isDradGroup_iff.mp hG with ⟨H, D, hD⟩
  exact hD.isPGroup_two

end Group

end AbelianTwoGroup

section InversionExtension

private lemma inv_ext_coset_bijective {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN_idx : N.index = 2) {z : G} (hzN : z ∉ N) :
    Function.Bijective (Sum.elim (fun n : N ↦ (n : G)) (fun n : N ↦ (n : G) * z)) := by
  classical
  let _ := Fintype.ofFinite G
  let fG : N ⊕ N → G := Sum.elim (fun n ↦ (n : G)) (fun n ↦ (n : G) * z)
  have hfG_inj : Function.Injective fG := by
    rintro (n₁ | n₁) (n₂ | n₂) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · refine (hzN ?_).elim
      dsimp [fG] at heq
      have hmul : ((n₂⁻¹ * n₁ : N) : G) = z := by
        change (n₂ : G)⁻¹ * (n₁ : G) = z
        rw [heq, inv_mul_cancel_left]
      exact hmul ▸ (n₂⁻¹ * n₁).property
    · refine (hzN ?_).elim
      dsimp [fG] at heq
      have hmul : ((n₁⁻¹ * n₂ : N) : G) = z := by
        change (n₁ : G)⁻¹ * (n₂ : G) = z
        rw [← heq, inv_mul_cancel_left]
      exact hmul ▸ (n₁⁻¹ * n₂).property
    · exact congrArg Sum.inr (Subtype.ext (mul_right_cancel heq))
  have hfG_card : Fintype.card (N ⊕ N) = Fintype.card G := by
    have hlag := Subgroup.index_mul_card N
    rw [hN_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    rw [Fintype.card_sum]; omega
  exact (Fintype.bijective_iff_injective_and_card fG).mpr ⟨hfG_inj, hfG_card⟩

private lemma inv_ext_mul_z_inv {G : Type*} [Group G] {N : Subgroup G}
    (hN_comm : ∀ x y : N, x * y = y * x) {z : G} (hz2N : z ^ 2 ∈ N)
    (hz4 : (z ^ 2) ^ 2 = 1) (hconj : ∀ n ∈ N, z * n * z⁻¹ = n⁻¹) (n : N) :
    ((n : G) * z)⁻¹ = ((⟨z ^ 2, hz2N⟩ * n : N) : G) * z := by
  let s₀ : N := ⟨z ^ 2, hz2N⟩
  apply inv_eq_of_mul_eq_one_right
  have hconj_sn : z * (z ^ 2 * (n : G)) * z⁻¹ = (z ^ 2 * (n : G))⁻¹ := hconj _ (s₀ * n).property
  have hcomm_sn : z ^ 2 * (n : G) = (n : G) * z ^ 2 := congrArg Subtype.val (hN_comm s₀ n)
  have hcomm_sni : z ^ 2 * (n : G)⁻¹ = (n : G)⁻¹ * z ^ 2 := congrArg Subtype.val (hN_comm s₀ n⁻¹)
  have hz2_inv : (z ^ 2)⁻¹ = z ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz4)
  calc
    (n : G) * z * (((s₀ * n : N) : G) * z)
      = (n : G) * (z * (z ^ 2 * (n : G)) * z⁻¹) * z ^ 2 := by
          change (n : G) * z * (z ^ 2 * (n : G) * z) = _; group
    _ = (n : G) * (z ^ 2 * (n : G))⁻¹ * z ^ 2 := by rw [hconj_sn]
    _ = (n : G) * ((n : G) * z ^ 2)⁻¹ * z ^ 2 := by rw [hcomm_sn]
    _ = (n : G) * ((z ^ 2)⁻¹ * (n : G)⁻¹) * z ^ 2 := by rw [mul_inv_rev]
    _ = (n : G) * (z ^ 2 * (n : G)⁻¹) * z ^ 2 := by rw [hz2_inv]
    _ = (n : G) * ((n : G)⁻¹ * z ^ 2) * z ^ 2 := by rw [hcomm_sni]
    _ = (z ^ 2) ^ 2 := by group
    _ = 1 := hz4

private lemma exists_char_cyclotomic_sq_of_inv_ext {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hcardG : Fintype.card G = 4 * p ^ 2)
    {N : Subgroup G} (hN_norm : N.Normal) (hN_idx : N.index = 2)
    (hN_comm : ∀ x y : N, x * y = y * x) {z : G} (hz2N : z ^ 2 ∈ N) (hz4 : (z ^ 2) ^ 2 = 1)
    {H : Subgroup G} (hcardH : Nat.card H = 2 * p) (hH_le_N : H ≤ N) :
    ∃ ψ : N →* (CyclotomicField (p ^ 2) ℚ)ˣ,
      ψ ⟨z ^ 2, hz2N⟩ = 1 ∧ ∃ y₀ : H, ψ ⟨y₀.val, hH_le_N y₀.property⟩ ≠ 1 := by
  classical
  have := hN_norm
  have hcardN : Nat.card N = 2 * p ^ 2 := by
    have hlag : N.index * Nat.card N = 4 * p ^ 2 := by
      rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card, hcardG]
    rw [hN_idx] at hlag; omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y₀, hy₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) p
    (by rw [hcardH]; exact dvd_mul_left p 2)
  have hx₀N : (y₀ : G) ∈ N := by
    apply (QuotientGroup.eq_one_iff (y₀ : G)).mp
    set q₀ : G ⧸ N := QuotientGroup.mk' N y₀
    have hq2 : q₀ ^ 2 = 1 := by
      rw [← (Subgroup.index_eq_card N ▸ hN_idx : Nat.card (G ⧸ N) = 2)]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard q₀)
    have hqp : q₀ ^ p = 1 := by
      change (QuotientGroup.mk' N y₀) ^ p = 1
      rw [← map_pow, ← hy₀_ord, ← Subgroup.orderOf_coe, pow_orderOf_eq_one, map_one]
    rcases hp_odd with ⟨c, hc⟩
    rw [hc, pow_add, pow_mul, hq2, one_pow, one_mul, pow_one] at hqp
    exact hqp
  let _ : CommGroup N := { Subgroup.toGroup N with mul_comm := hN_comm }
  let sqHom : N →* N := powMonoidHom 2
  let P : Subgroup N := sqHom.range
  have hexpP : ∀ w : P, w ^ (p ^ 2) = 1 := by
    rintro ⟨_, u, rfl⟩
    refine Subtype.ext ?_
    change (u ^ 2) ^ (p ^ 2) = 1
    rw [← pow_mul, ← hcardN]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard u)
  let x₀ : N := ⟨y₀.val, hx₀N⟩
  have hx₀_ord : orderOf x₀ = p :=
    (Subgroup.orderOf_coe x₀).symm.trans ((Subgroup.orderOf_coe y₀).trans hy₀_ord)
  have hx₀_sq_ne : sqHom x₀ ≠ 1 := fun hsq1 ↦ by
    have hdvd2 : p ∣ 2 := hx₀_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hsq1
    rcases hp_odd with ⟨c, hc⟩
    have := Nat.le_of_dvd (by decide) hdvd2
    have := hp.two_le
    omega
  have := hasEnoughRootsOfUnity_cyclotomicField_of_exponent_dvd (sq_pos_of_pos hp.pos) hexpP
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity P
    (CyclotomicField (p ^ 2) ℚ) (a := sqHom.rangeRestrict x₀)
    (fun hw1 ↦ hx₀_sq_ne (congrArg Subtype.val hw1))
  refine ⟨φ.comp sqHom.rangeRestrict, ?_, ⟨y₀, hφ⟩⟩
  have hker : sqHom.rangeRestrict ⟨z ^ 2, hz2N⟩ = 1 := Subtype.ext (Subtype.ext hz4)
  simp [hker]

private lemma mulDiffCount_inv_ext_add {G : Type*} [Group G] [Finite G] [DecidableEq G]
    {N : Subgroup G} [Fintype N] (hN_idx : N.index = 2) {z : G} (hzN : z ∉ N)
    (D : Finset G) (u : N) :
    Finset.mulDiffCount (Finset.univ.filter fun n : N ↦ (n : G) ∈ D)
        (Finset.univ.filter fun n : N ↦ (n : G) ∈ D) u +
      Finset.mulDiffCount (Finset.univ.filter fun n : N ↦ (n : G) * z ∈ D)
        (Finset.univ.filter fun n : N ↦ (n : G) * z ∈ D) u =
      Finset.mulDiffCount D D (u : G) := by
  let A : Finset N := Finset.univ.filter fun n : N ↦ (n : G) ∈ D
  let B : Finset N := Finset.univ.filter fun n : N ↦ (n : G) * z ∈ D
  let fG : N ⊕ N → G := Sum.elim (fun n ↦ (n : G)) (fun n ↦ (n : G) * z)
  have hfG_bij := inv_ext_coset_bijective hN_idx hzN
  let eG : N ⊕ N ≃ G := Equiv.ofBijective fG hfG_bij
  rw [Finset.mulDiffCount_def, Finset.mulDiffCount_def, Finset.mulDiffCount_def]
  let SA := (A ×ˢ A).filter fun q : N × N ↦ q.1 * q.2⁻¹ = u
  let SB := (B ×ˢ B).filter fun q : N × N ↦ q.1 * q.2⁻¹ = u
  let embA : N × N ↪ G × G :=
    ⟨fun q ↦ ((q.1 : G), (q.2 : G)), fun _ _ h ↦
      Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)⟩
  let embB : N × N ↪ G × G :=
    ⟨fun q ↦ ((q.1 : G) * z, (q.2 : G) * z), fun _ _ h ↦
      Prod.ext (Subtype.ext (mul_right_cancel (Prod.mk.inj h).1))
        (Subtype.ext (mul_right_cancel (Prod.mk.inj h).2))⟩
  have hdisj_map : Disjoint (SA.map embA) (SB.map embB) := by
    rw [Finset.disjoint_left]
    rintro _ hpA hpB
    rcases Finset.mem_map.mp hpA with ⟨⟨a₁, _⟩, _, hAeq⟩
    rcases Finset.mem_map.mp hpB with ⟨⟨b₁, _⟩, _, hBeq⟩
    have heq1 : fG (Sum.inl a₁) = fG (Sum.inr b₁) := (Prod.mk.inj (hAeq.trans hBeq.symm)).1
    exact Sum.inl_ne_inr (hfG_bij.1 heq1)
  have hunion_eq : SA.map embA ∪ SB.map embB =
      (D ×ˢ D).filter fun q : G × G ↦ q.1 * q.2⁻¹ = (u : G) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_map]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro (⟨⟨a₁, a₂⟩, hp, hxy⟩ | ⟨⟨b₁, b₂⟩, hp, hxy⟩)
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.1.2, hp.1.2.2⟩,
          congrArg Subtype.val hp.2⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.1.2, hp.1.2.2⟩, ?_⟩
        calc
          (b₁ : G) * z * ((b₂ : G) * z)⁻¹ = (b₁ : G) * (b₂ : G)⁻¹ := by group
          _ = (u : G) := congrArg Subtype.val hp.2
    · rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases eG.surjective x with ⟨n₁ | n₁, rfl⟩ <;>
        rcases eG.surjective y with ⟨n₂ | n₂, rfl⟩
      · exact Or.inl ⟨(n₁, n₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩⟩, Subtype.ext hp.2⟩, rfl⟩
      · exfalso
        have hmem : (n₁ : G)⁻¹ * ((n₁ : G) * ((n₂ : G) * z)⁻¹) * (n₂ : G) ∈ N :=
          N.mul_mem (N.mul_mem (N.inv_mem n₁.property) (hp.2.symm ▸ u.property)) n₂.property
        exact hzN (N.inv_mem_iff.mp (by convert hmem using 1; group))
      · exfalso
        have hmem : (n₁ : G)⁻¹ * ((n₁ : G) * z * (n₂ : G)⁻¹) * (n₂ : G) ∈ N :=
          N.mul_mem (N.mul_mem (N.inv_mem n₁.property) (hp.2.symm ▸ u.property)) n₂.property
        exact hzN (by convert hmem using 1; group)
      · refine Or.inr ⟨(n₁, n₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩⟩, Subtype.ext ?_⟩, rfl⟩
        calc
          (n₁ : G) * (n₂ : G)⁻¹ = ((n₁ : G) * z) * ((n₂ : G) * z)⁻¹ := by group
          _ = (u : G) := hp.2
  rw [← hunion_eq, Finset.card_union_of_disjoint hdisj_map, Finset.card_map, Finset.card_map]

namespace Finset

/-- **Abelian Inversion-Extension Obstruction**: let `G` be a finite group of order `4 * p ^ 2`
for an odd prime `p`. Suppose `N` is an abelian normal subgroup of index `2` and `z ∈ G \ N`
satisfies `z ^ 2 ∈ N`, `z ^ 2 ≠ 1`, `(z ^ 2) ^ 2 = 1`, and `z * n * z⁻¹ = n⁻¹` for all `n ∈ N`.
Then `G` admits no `(v, k, l)`-DRAD difference set `D` relative to any subgroup `H`. -/
theorem not_isDradDifferenceSet_of_abelian_index_two_inv_ext {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {p v k l : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hcardG : Fintype.card G = 4 * p ^ 2) {N : Subgroup G} (hN_norm : N.Normal)
    (hN_idx : N.index = 2) (hN_comm : ∀ x y : N, x * y = y * x) {z : G} (hzN : z ∉ N)
    (hz2N : z ^ 2 ∈ N) (hz2_ne : z ^ 2 ≠ 1) (hz4 : (z ^ 2) ^ 2 = 1)
    (hconj : ∀ n ∈ N, z * n * z⁻¹ = n⁻¹) {H : Subgroup G} {D : Finset G} :
    ¬ D.IsDradDifferenceSet v k l H := by
  intro hD
  classical
  have hcardH : Nat.card H = 2 * p := by
    have hv : v = 4 * p ^ 2 := (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).1.symm.trans hcardG
    have hsq : Nat.card H ^ 2 = (2 * p) ^ 2 := by linear_combination -hD.card_group_eq_sq + hv
    nlinarith [hp.pos]
  let fG : N ⊕ N → G := Sum.elim (fun n ↦ (n : G)) (fun n ↦ (n : G) * z)
  have hfG_bij := inv_ext_coset_bijective hN_idx hzN
  let eG : N ⊕ N ≃ G := Equiv.ofBijective fG hfG_bij
  have hnz_sq : ∀ n : N, ((n : G) * z) ^ 2 = z ^ 2 := fun n ↦ by
    calc
      ((n : G) * z) ^ 2 = (n : G) * (z * (n : G) * z⁻¹) * z ^ 2 := by rw [sq, sq]; group
      _ = (n : G) * (n : G)⁻¹ * z ^ 2 := by rw [hconj n.val n.property]
      _ = z ^ 2 := by rw [mul_inv_cancel, one_mul]
  have hH_le_N : H ≤ N := by
    intro g hgH
    rcases eG.surjective g with ⟨n | n, rfl⟩
    · exact n.property
    · exfalso
      have hsq_ne : (⟨(n : G) * z, hgH⟩ : H) ^ 2 ≠ 1 := fun h1 ↦
        hz2_ne (hnz_sq n ▸ congrArg Subtype.val h1)
      have hpow4 : (⟨(n : G) * z, hgH⟩ : H) ^ 4 = 1 := Subtype.ext (by
        change ((n : G) * z) ^ 4 = 1
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnz_sq n, hz4])
      have hdvdH : 4 ∣ 2 * p :=
        orderOf_eq_four_of_pow_four hpow4 hsq_ne ▸ hcardH ▸
          orderOf_dvd_natCard (⟨(n : G) * z, hgH⟩ : H)
      rcases hp_odd with ⟨c, hc⟩; omega
  obtain ⟨ψ, hψ_s₀, ⟨y₀, hy₀_ne⟩⟩ := exists_char_cyclotomic_sq_of_inv_ext hp hp_odd hcardG
    hN_norm hN_idx hN_comm hz2N hz4 hcardH hH_le_N
  let s₀ : N := ⟨z ^ 2, hz2N⟩
  have hs₀_sq : s₀ ^ 2 = 1 := Subtype.ext hz4
  have hsum_ψ_N : ∑ n : N, (ψ n : CyclotomicField (p ^ 2) ℚ) = 0 :=
    sum_univ_char_eq_zero (χ := ψ) ⟨⟨y₀.val, hH_le_N y₀.property⟩, hy₀_ne⟩
  let A : Finset N := univ.filter fun n : N ↦ (n : G) ∈ D
  let B : Finset N := univ.filter fun n : N ↦ (n : G) * z ∈ D
  have hB_sdiff : ∀ n : N, n ∈ (univ : Finset N) \ B ↔ s₀ * n ∈ B := fun n ↦ by
    have hnz_notH : (n : G) * z ∉ H := fun hmem ↦
      hzN (by simpa using N.mul_mem n⁻¹.property (hH_le_N hmem))
    have hinv_eq := inv_ext_mul_z_inv hN_comm hz2N hz4 hconj n
    simp only [B, mem_sdiff, mem_univ, true_and, mem_filter]
    change ¬(n : G) * z ∈ D ↔ (((⟨z ^ 2, hz2N⟩ * n : N) : G) * z) ∈ D
    rw [← hinv_eq]
    exact ⟨fun hnB ↦ (hD.mem_or_inv_mem_of_notMem_subgroup hnz_notH).resolve_left hnB,
      fun hinv hnB ↦ hD.inv_notMem_of_mem hnB hinv⟩
  have hsum_B : ∑ b ∈ B, (ψ b : CyclotomicField (p ^ 2) ℚ) = 0 := by
    have hsum_sdiff : ∑ m ∈ (univ : Finset N) \ B, (ψ m : CyclotomicField (p ^ 2) ℚ) =
        ∑ b ∈ B, (ψ b : CyclotomicField (p ^ 2) ℚ) :=
      Finset.sum_bij (fun m _ ↦ s₀ * m) (fun m hm ↦ (hB_sdiff m).mp hm)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun b hb ↦ ⟨s₀ * b, (hB_sdiff (s₀ * b)).mpr (by rwa [← mul_assoc, ← sq, hs₀_sq, one_mul]),
          by rw [← mul_assoc, ← sq, hs₀_sq, one_mul]⟩)
        (fun m _ ↦ by rw [map_mul, hψ_s₀, one_mul])
    have hsplit := sum_sdiff (subset_univ B) (f := fun n : N ↦ (ψ n : CyclotomicField (p ^ 2) ℚ))
    rw [hsum_ψ_N, hsum_sdiff] at hsplit
    exact (mul_eq_zero.mp (show (2 : CyclotomicField (p ^ 2) ℚ) *
      ∑ b ∈ B, (ψ b : CyclotomicField (p ^ 2) ℚ) = 0 by linear_combination hsplit)).resolve_left
      (by norm_num)
  let HN : Finset N := univ.filter fun n : N ↦ (n : G) ∈ H
  have hsum_HN : ∑ n ∈ HN, (ψ n : CyclotomicField (p ^ 2) ℚ) = 0 := by
    let χH : H →* (CyclotomicField (p ^ 2) ℚ)ˣ :=
      { toFun := fun y ↦ ψ ⟨y.val, hH_le_N y.property⟩
        map_one' := map_one ψ
        map_mul' := fun u w ↦ map_mul ψ ⟨u.val, hH_le_N u.property⟩ ⟨w.val, hH_le_N w.property⟩ }
    have hsumH : ∑ y : H, (χH y : CyclotomicField (p ^ 2) ℚ) = 0 :=
      sum_univ_char_eq_zero (χ := χH) ⟨y₀, hy₀_ne⟩
    let heqH : {n : N // n ∈ HN} ≃ H :=
      { toFun := fun u ↦ ⟨u.val.val, (mem_filter.mp u.property).2⟩
        invFun := fun y ↦ ⟨⟨y.val, hH_le_N y.property⟩, mem_filter.mpr ⟨mem_univ _, y.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort HN, ← hsumH]
    exact Fintype.sum_equiv heqH _ _ fun _ ↦ rfl
  have hsum_Ainv : ∑ a ∈ A, (ψ a⁻¹ : CyclotomicField (p ^ 2) ℚ) =
      -∑ a ∈ A, (ψ a : CyclotomicField (p ^ 2) ℚ) := by
    have hHN_eq : HN = (univ : Finset N) \ (A ∪ A⁻¹) := by
      ext n
      simp only [HN, A, mem_filter, mem_sdiff, mem_union, mem_inv', mem_univ, true_and]
      simpa [mem_sdiff, mem_union, mem_inv'] using (hD.mem_sdiff_union_inv_iff (n : G)).symm
    have hdisj : Disjoint A A⁻¹ := Finset.disjoint_left.mpr fun n hnA hnAi ↦
      hD.inv_notMem_of_mem (mem_filter.mp hnA).2 (mem_filter.mp (mem_inv'.mp hnAi)).2
    have hbij : ∑ n ∈ A⁻¹, (ψ n : CyclotomicField (p ^ 2) ℚ) =
        ∑ a ∈ A, (ψ a⁻¹ : CyclotomicField (p ^ 2) ℚ) :=
      Finset.sum_bij (fun n _ ↦ n⁻¹) (fun _ hn ↦ mem_inv'.mp hn) (fun _ _ _ _ h ↦ inv_injective h)
        (fun a ha ↦ ⟨a⁻¹, inv_mem_inv ha, inv_inv a⟩) (fun n _ ↦ by rw [inv_inv])
    have hsplit := sum_sdiff (subset_univ (A ∪ A⁻¹))
      (f := fun n : N ↦ (ψ n : CyclotomicField (p ^ 2) ℚ))
    rw [← hHN_eq, hsum_HN, zero_add, Finset.sum_union hdisj, hbij, hsum_ψ_N] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hlhs_eval : ∑ u : N, (mulDiffCount D D (u : G) : CyclotomicField (p ^ 2) ℚ) *
      (ψ u : CyclotomicField (p ^ 2) ℚ) =
      -(∑ a ∈ A, (ψ a : CyclotomicField (p ^ 2) ℚ)) ^ 2 := by
    have hsplit_u : ∀ u : N, (mulDiffCount D D (u : G) : CyclotomicField (p ^ 2) ℚ) *
        (ψ u : CyclotomicField (p ^ 2) ℚ) =
        (mulDiffCount A A u : CyclotomicField (p ^ 2) ℚ) * (ψ u : CyclotomicField (p ^ 2) ℚ) +
        (mulDiffCount B B u : CyclotomicField (p ^ 2) ℚ) * (ψ u : CyclotomicField (p ^ 2) ℚ) :=
      fun u ↦ by rw [← mulDiffCount_inv_ext_add hN_idx hzN D u]; push_cast; ring
    rw [Finset.sum_congr rfl fun u _ ↦ hsplit_u u, Finset.sum_add_distrib,
      ← sum_mul_sum_inv_char A ψ, ← sum_mul_sum_inv_char B ψ, hsum_B, zero_mul, add_zero,
      hsum_Ainv]
    ring
  have hrhs_eval : ∑ u : N, (mulDiffCount D D (u : G) : CyclotomicField (p ^ 2) ℚ) *
      (ψ u : CyclotomicField (p ^ 2) ℚ) = (p : CyclotomicField (p ^ 2) ℚ) ^ 2 := by
    rw [← add_sum_erase (univ : Finset N)
      (fun u ↦ (mulDiffCount D D (u : G) : CyclotomicField (p ^ 2) ℚ) *
        (ψ u : CyclotomicField (p ^ 2) ℚ)) (mem_univ (1 : N))]
    have h1_val : (mulDiffCount D D ((1 : N) : G) : CyclotomicField (p ^ 2) ℚ) *
        (ψ 1 : CyclotomicField (p ^ 2) ℚ) = (k : CyclotomicField (p ^ 2) ℚ) := by
      rw [Subgroup.coe_one, mulDiffCount_self_one,
        (isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.1, map_one, Units.val_one, mul_one]
    have hrest : ∑ u ∈ (univ : Finset N).erase 1,
        (mulDiffCount D D (u : G) : CyclotomicField (p ^ 2) ℚ) *
          (ψ u : CyclotomicField (p ^ 2) ℚ) =
        (l : CyclotomicField (p ^ 2) ℚ) * (-1) := by
      rw [← sum_erase_one_char (χ := ψ) ⟨⟨y₀.val, hH_le_N y₀.property⟩, hy₀_ne⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(isMulDifferenceSet_iff.mp hD.isMulDifferenceSet).2.2 (u : G)
        (fun h1 ↦ (mem_erase.mp hu).1 (Subtype.ext h1))]
    have hkl : (k : CyclotomicField (p ^ 2) ℚ) - (l : CyclotomicField (p ^ 2) ℚ) =
        (p : CyclotomicField (p ^ 2) ℚ) ^ 2 := by
      have hk_eq := hD.card_eq_add_half_card_subgroup_sq
      rw [show Nat.card H / 2 = p by omega] at hk_eq
      have hcast := congrArg (Nat.cast (R := CyclotomicField (p ^ 2) ℚ)) hk_eq
      push_cast at hcast; linear_combination hcast
    rw [h1_val, hrest]; linear_combination hkl
  have hA_sq : (∑ a ∈ A, (ψ a : CyclotomicField (p ^ 2) ℚ)) ^ 2 =
      -(p : CyclotomicField (p ^ 2) ℚ) ^ 2 := by linear_combination hlhs_eval - hrhs_eval
  have hp_ne : (p : CyclotomicField (p ^ 2) ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine CyclotomicField.not_isSquare_neg_one_of_odd hp_odd.pow
    ⟨(∑ a ∈ A, (ψ a : CyclotomicField (p ^ 2) ℚ)) / (p : CyclotomicField (p ^ 2) ℚ), ?_⟩
  rw [← sq, div_pow, hA_sq, neg_div, div_self (pow_ne_zero 2 hp_ne)]

end Finset

namespace Group

/-- **Abelian Inversion-Extension Obstruction (`Group.IsDradGroup` form)**: if `G` has order
`4 * p ^ 2` for an odd prime `p`, `N` is an abelian normal subgroup of index `2`, and there exists
`z ∈ G \ N` with `z ^ 2 ∈ N`, `z ^ 2 ≠ 1`, `(z ^ 2) ^ 2 = 1`, and `z * n * z⁻¹ = n⁻¹` for all
`n ∈ N`, then `G` is not a `(v, k, l)`-DRAD group. -/
theorem not_isDradGroup_of_abelian_index_two_inv_ext {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hcardG : Fintype.card G = 4 * p ^ 2) {N : Subgroup G} (hN_norm : N.Normal)
    (hN_idx : N.index = 2) (hN_comm : ∀ x y : N, x * y = y * x)
    (hz : ∃ z : G, z ∉ N ∧ z ^ 2 ∈ N ∧ z ^ 2 ≠ 1 ∧ (z ^ 2) ^ 2 = 1 ∧
      ∀ n ∈ N, z * n * z⁻¹ = n⁻¹)
    (v k l : ℕ) :
    ¬ IsDradGroup v k l G := by
  rcases hz with ⟨z, hzN, hz2N, hz2_ne, hz4, hconj⟩
  rintro ⟨H, D, hD⟩
  exact Finset.not_isDradDifferenceSet_of_abelian_index_two_inv_ext hp hp_odd hcardG hN_norm
    hN_idx hN_comm hzN hz2N hz2_ne hz4 hconj hD

end Group

end InversionExtension

section ConcreteWitnesses

namespace Finset

/-- Order-`2` forbidden subgroup `{g | g ^ 2 = 1}` in `Multiplicative (ZMod 4)`. -/
def dradZModFourSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  (powMonoidHom 2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4)).ker

lemma dradZModFourSubgroup_def :
    dradZModFourSubgroup =
      (powMonoidHom 2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4)).ker := rfl

@[simp, grind =]
lemma mem_dradZModFourSubgroup_iff {g : Multiplicative (ZMod 4)} :
    g ∈ dradZModFourSubgroup ↔ g ^ 2 = 1 :=
  MonoidHom.mem_ker

/-- Singleton `(4, 1, 0)`-DRAD difference set `{ofAdd 1}` in `Multiplicative (ZMod 4)`. -/
def dradZModFourDiffSet : Finset (Multiplicative (ZMod 4)) :=
  {Multiplicative.ofAdd 1}

lemma dradZModFourDiffSet_def :
    dradZModFourDiffSet = ({Multiplicative.ofAdd 1} : Finset (Multiplicative (ZMod 4))) := rfl

/-- `dradZModFourDiffSet` is a `(4, 1, 0)`-DRAD difference set in `Multiplicative (ZMod 4)`
relative to `dradZModFourSubgroup`. -/
theorem isDradDifferenceSet_dradZModFourDiffSet :
    dradZModFourDiffSet.IsDradDifferenceSet 4 1 0 dradZModFourSubgroup := by
  rw [isDradDifferenceSet_iff]
  refine ⟨?_, singleton_nonempty _, ?_, MonoidHom.normal_ker _, by decide, ?_⟩
  · simpa [dradZModFourDiffSet] using
      isMulDifferenceSet_singleton (Multiplicative.ofAdd (1 : ZMod 4))
  · intro hbot
    have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ dradZModFourSubgroup := by
      rw [mem_dradZModFourSubgroup_iff]; decide
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) hmem
  · intro g
    rw [mem_dradZModFourSubgroup_iff]
    revert g; decide

/-- The forbidden subgroup `dradZModFourSubgroup` has cardinality `2`. -/
theorem card_dradZModFourSubgroup : Nat.card dradZModFourSubgroup = 2 := by
  have hsq := isDradDifferenceSet_dradZModFourDiffSet.card_group_eq_sq
  nlinarith

/-- Order-`4` forbidden subgroup `{g | g ^ 2 = 1}` in `Multiplicative (ZMod 4 × ZMod 4)`. -/
def dradZModFourProdSubgroup : Subgroup (Multiplicative (ZMod 4 × ZMod 4)) :=
  (powMonoidHom 2 :
    Multiplicative (ZMod 4 × ZMod 4) →* Multiplicative (ZMod 4 × ZMod 4)).ker

lemma dradZModFourProdSubgroup_def :
    dradZModFourProdSubgroup =
      (powMonoidHom 2 :
        Multiplicative (ZMod 4 × ZMod 4) →* Multiplicative (ZMod 4 × ZMod 4)).ker := rfl

@[simp, grind =]
lemma mem_dradZModFourProdSubgroup_iff {g : Multiplicative (ZMod 4 × ZMod 4)} :
    g ∈ dradZModFourProdSubgroup ↔ g ^ 2 = 1 :=
  MonoidHom.mem_ker

/-- Explicit `(16, 6, 2)`-DRAD difference set in `Multiplicative (ZMod 4 × ZMod 4)` corresponding
to `{(0, 1), (1, 0), (1, 1), (1, 2), (2, 3), (3, 1)}`. -/
def dradZModFourProdDiffSet : Finset (Multiplicative (ZMod 4 × ZMod 4)) :=
  {Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1),
   Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (3, 1)}

lemma dradZModFourProdDiffSet_def :
    dradZModFourProdDiffSet =
      ({Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1),
        Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (3, 1)} :
        Finset (Multiplicative (ZMod 4 × ZMod 4))) := rfl

/-- `dradZModFourProdDiffSet` is a `(16, 6, 2)`-DRAD difference set in
`Multiplicative (ZMod 4 × ZMod 4)` relative to `dradZModFourProdSubgroup`. -/
theorem isDradDifferenceSet_dradZModFourProdDiffSet :
    dradZModFourProdDiffSet.IsDradDifferenceSet 16 6 2 dradZModFourProdSubgroup := by
  rw [isDradDifferenceSet_iff, isMulDifferenceSet_iff]
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨Multiplicative.ofAdd (0, 1), by decide⟩, ?_,
    MonoidHom.normal_ker _, by decide, ?_⟩
  · intro d hd
    rw [mulDiffCount_def]
    revert d hd; decide
  · intro hbot
    have hmem : Multiplicative.ofAdd ((2, 0) : ZMod 4 × ZMod 4) ∈ dradZModFourProdSubgroup := by
      rw [mem_dradZModFourProdSubgroup_iff]; decide
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (by decide : Multiplicative.ofAdd ((2, 0) : ZMod 4 × ZMod 4) ≠ 1) hmem
  · intro g
    rw [mem_dradZModFourProdSubgroup_iff]
    revert g; decide

/-- The forbidden subgroup `dradZModFourProdSubgroup` has cardinality `4`. -/
theorem card_dradZModFourProdSubgroup : Nat.card dradZModFourProdSubgroup = 4 := by
  have hsq := isDradDifferenceSet_dradZModFourProdDiffSet.card_group_eq_sq
  nlinarith

end Finset

namespace Group

/-- `Multiplicative (ZMod 4)` is a `(4, 1, 0)`-DRAD group. -/
theorem isDradGroup_multiplicative_zmod_four :
    IsDradGroup 4 1 0 (Multiplicative (ZMod 4)) :=
  ⟨Finset.dradZModFourSubgroup, Finset.dradZModFourDiffSet,
    Finset.isDradDifferenceSet_dradZModFourDiffSet⟩

/-- `Multiplicative (ZMod 4 × ZMod 4)` is a `(16, 6, 2)`-DRAD group. -/
theorem isDradGroup_multiplicative_zmod_four_prod :
    IsDradGroup 16 6 2 (Multiplicative (ZMod 4 × ZMod 4)) :=
  ⟨Finset.dradZModFourProdSubgroup, Finset.dradZModFourProdDiffSet,
    Finset.isDradDifferenceSet_dradZModFourProdDiffSet⟩

end Group

end ConcreteWitnesses
