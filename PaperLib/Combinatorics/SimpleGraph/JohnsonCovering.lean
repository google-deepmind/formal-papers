module

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Intersection-Covering Families, Johnson-Ball Volumes, and Pair-Triple Coverings

This module develops intersection-covering set families in uniform powersets `U.powersetCard k`,
their metric equivalence with covering balls in the Johnson graph `SimpleGraph.johnsonGraph`,
exact sphere and ball volume formulas leading to the Delsarte–Schönheim ball-counting lower bound,
and the pigeonhole pair-triple covering construction for threshold `t = 3` and block size `k = 6`:

1. **Symmetric-difference adjacency and ball membership in Johnson graphs**:
   `SimpleGraph.johnsonGraph_adj_iff_card_sdiff` characterizes adjacency in `johnsonGraph V r` by
   unit set differences `#(s.1 \ t.1) = 1 ∧ #(t.1 \ s.1) = 1`, and
   `SimpleGraph.johnsonGraph_dist_le_iff_le_card_inter` characterizes closed Johnson balls of
   radius `m ≤ r` by intersection threshold `r - m ≤ #(s.1 ∩ t.1)`.
2. **Intersection-covering families and the Johnson covering-radius bridge**:
   `Finset.IsInterCovering U k t ℱ` asserts that `ℱ ⊆ U.powersetCard k` meets every `k`-subset of
   `U` in at least `t` elements; for `t ≤ k`, `Finset.isInterCovering_iff_johnsonGraph_dist`
   identifies `IsInterCovering U k t ℱ` with radius-`(k - t)` metric covering of
   `SimpleGraph.johnsonGraph (↥U) k`.
3. **Exact Johnson sphere/ball volumes and ball-counting lower bounds**:
   `Finset.card_powersetCard_filter_card_inter_eq` proves that for `B ∈ U.powersetCard k`, the
   number of `k`-subsets of `U` meeting `B` in `i` elements equals
   `k.choose i * (#U - k).choose (k - i)` (`Finset.sum_johnsonSphere_eq_choose` recovers
   Vandermonde's total `(#U).choose k`), `Finset.card_powersetCard_filter_le_card_inter` sums the
   closed ball volume for arbitrary `t : ℕ`, and `Finset.IsInterCovering.card_powersetCard_le_mul`
   together with `Finset.IsInterCovering.ceil_div_le_card` give the multiplicative and
   ceiling-division lower bounds on `#ℱ`.
4. **Pair-triple covering construction**:
   `Finset.pairTriples P` forms all unions of three distinct members from a family `P`;
   `Finset.card_pairTriples_eq`, `Finset.pairTriples_subset_powersetCard`,
   `Finset.exists_mem_pairTriples_inter_ge_three`, and `Finset.isInterCovering_pairTriples_union`
   establish its exact cardinality `(#P).choose 3` on pairwise disjoint pairs, `6`-uniformity,
   pigeonhole `3`-element intersection property on pairwise disjoint families, and two-part union
   covering of `U = A ∪ C` with parameters `(k, t) = (6, 3)`.
5. **Concrete witnesses**: explicit Johnson distance evaluations and optimal positive/negative
   covering witnesses on `Fin 4` and `Fin 6`.

## Main declarations

- `SimpleGraph.johnsonGraph_adj_iff_card_sdiff`,
  `SimpleGraph.johnsonGraph_dist_le_iff_le_card_inter`,
  `SimpleGraph.johnsonGraph_dist_le_sub_iff_le_card_inter`
- `Finset.IsInterCovering`, `Finset.isInterCovering_def`, `Finset.isInterCovering_iff`,
  `Finset.isInterCovering_iff_johnsonGraph_dist`
- `Finset.card_powersetCard_filter_card_inter_eq`, `Finset.sum_johnsonSphere_eq_choose`,
  `Finset.card_powersetCard_filter_le_card_inter`,
  `Finset.IsInterCovering.card_powersetCard_le_mul`,
  `Finset.IsInterCovering.ceil_div_le_card`
- `Finset.pairTriples`, `Finset.pairTriples_def`, `Finset.mem_pairTriples`,
  `Finset.card_pairTriples_eq`, `Finset.pairTriples_subset_powersetCard`,
  `Finset.exists_mem_pairTriples_inter_ge_three`, `Finset.isInterCovering_pairTriples_union`
- `SimpleGraph.dist_johnsonGraph_fin_four_two_disjoint`,
  `Finset.isInterCovering_fin_four_two_one_pair`,
  `Finset.not_isInterCovering_singleton_fin_four_two_one`,
  `Finset.isInterCovering_pairTriples_fin_six`

## References

* Paulo Henrique Cunha Gomes, *A 920-block explicit construction guaranteeing a triple
  intersection with every 6-subset of [60]*, arXiv:2601.06179 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset

/-! ### 1. Symmetric-Difference Adjacency and Ball Membership in Johnson Graphs -/

namespace SimpleGraph

section JohnsonBall

variable {V : Type*} [DecidableEq V]

/-- Two `r`-subsets `s` and `t` are adjacent in `johnsonGraph V r` if and only if both set
differences `s.1 \ t.1` and `t.1 \ s.1` have cardinality `1`. -/
theorem johnsonGraph_adj_iff_card_sdiff {r : ℕ} (s t : {s : Finset V // #s = r}) :
    (johnsonGraph V r).Adj s t ↔ #(s.val \ t.val) = 1 ∧ #(t.val \ s.val) = 1 := by
  have hs := Finset.card_sdiff_add_card_inter s.val t.val
  have ht := Finset.card_sdiff_add_card_inter t.val s.val
  rw [Finset.inter_comm t.val s.val] at ht
  rw [s.property] at hs
  rw [t.property] at ht
  rw [johnsonGraph_adj]
  omega

/-- When `m ≤ r`, two `r`-subsets `s` and `t` have distance at most `m` in `johnsonGraph V r`
if and only if their intersection has cardinality at least `r - m`. -/
theorem johnsonGraph_dist_le_iff_le_card_inter {r m : ℕ} (hm : m ≤ r)
    (s t : {s : Finset V // #s = r}) :
    (johnsonGraph V r).dist s t ≤ m ↔ r - m ≤ #(s.val ∩ t.val) := by
  rw [dist_johnsonGraph]
  have hle : #(s.val ∩ t.val) ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  omega

/-- When `t ≤ r`, distance at most `r - t` in `johnsonGraph V r` is equivalent to intersection
cardinality at least `t`. -/
theorem johnsonGraph_dist_le_sub_iff_le_card_inter {r t : ℕ} (ht : t ≤ r)
    (s b : {A : Finset V // #A = r}) :
    (johnsonGraph V r).dist s b ≤ r - t ↔ t ≤ #(s.val ∩ b.val) := by
  rw [johnsonGraph_dist_le_iff_le_card_inter (Nat.sub_le r t)]
  have hsub : r - (r - t) = t := by omega
  rw [hsub]

end JohnsonBall

end SimpleGraph

/-! ### 2. Intersection-Covering Families & Ball-Counting Lower Bound -/

namespace Finset

section InterCovering

variable {α : Type*} [DecidableEq α]

/-- A family `ℱ` of subsets of `U` is a `(k, t)`-**intersection-covering family** on `U` if every
member of `ℱ` is a `k`-element subset of `U` and every `k`-element subset `S` of `U` meets some
block `B ∈ ℱ` in at least `t` elements. -/
def IsInterCovering (U : Finset α) (k t : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ℱ ⊆ U.powersetCard k ∧ ∀ S ∈ U.powersetCard k, ∃ B ∈ ℱ, t ≤ #(S ∩ B)

/-- Definitional unfolding of `Finset.IsInterCovering`. -/
theorem isInterCovering_def (U : Finset α) (k t : ℕ) (ℱ : Finset (Finset α)) :
    IsInterCovering U k t ℱ =
      (ℱ ⊆ U.powersetCard k ∧ ∀ S ∈ U.powersetCard k, ∃ B ∈ ℱ, t ≤ #(S ∩ B)) := rfl

@[simp, grind =]
theorem isInterCovering_iff {U : Finset α} {k t : ℕ} {ℱ : Finset (Finset α)} :
    IsInterCovering U k t ℱ ↔
      ℱ ⊆ U.powersetCard k ∧ ∀ S ∈ U.powersetCard k, ∃ B ∈ ℱ, t ≤ #(S ∩ B) := Iff.rfl

private def subtypePowersetCardEquiv (U : Finset α) (k : ℕ) :
    {A : Finset ↥U // #A = k} ≃ {S : Finset α // S ∈ U.powersetCard k} where
  toFun A := ⟨A.val.map ⟨Subtype.val, Subtype.val_injective⟩, by
    rw [Finset.mem_powersetCard, Finset.card_map]
    refine ⟨fun x hx ↦ ?_, A.property⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.property⟩
  invFun S := ⟨U.attach.filter fun u ↦ u.val ∈ S.val, by
    have hsub := (Finset.mem_powersetCard.mp S.property).1
    have hcard := (Finset.mem_powersetCard.mp S.property).2
    have hmap : (U.attach.filter fun u ↦ u.val ∈ S.val).map ⟨Subtype.val, Subtype.val_injective⟩ =
        S.val := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, hxU, hxS, hEq⟩ ↦ hEq ▸ hxS, fun hxS ↦ ⟨x, hsub hxS, hxS, rfl⟩⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, hcard]⟩
  left_inv A := by
    ext ⟨x, hxU⟩
    simp
  right_inv S := by
    have hsub := (Finset.mem_powersetCard.mp S.property).1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨_, _, hxS, hEq⟩ ↦ hEq ▸ hxS, fun hxS ↦ ⟨x, hsub hxS, hxS, rfl⟩⟩

/-- **Johnson covering-radius characterization of `Finset.IsInterCovering`**: when `t ≤ k`, a
family `ℱ` is a `(k, t)`-intersection-covering family on `U` if and only if `ℱ ⊆ U.powersetCard k`
and the `k`-subsets of `↥U` whose pushforwards belong to `ℱ` form a metric covering code of radius
`k - t` in `SimpleGraph.johnsonGraph (↥U) k`. -/
theorem isInterCovering_iff_johnsonGraph_dist {U : Finset α} {k t : ℕ} (ht : t ≤ k)
    {ℱ : Finset (Finset α)} :
    IsInterCovering U k t ℱ ↔
      ℱ ⊆ U.powersetCard k ∧
      ∀ S : {A : Finset ↥U // #A = k}, ∃ B : {A : Finset ↥U // #A = k},
        B.val.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ ℱ ∧
        (SimpleGraph.johnsonGraph (↥U) k).dist S B ≤ k - t := by
  rw [isInterCovering_iff]
  refine and_congr_right fun hℱ ↦ ?_
  let e := subtypePowersetCardEquiv U k
  constructor
  · intro hcov S
    obtain ⟨B₀, hB₀_mem, hB₀_inter⟩ := hcov (e S).val (e S).property
    let B : {A : Finset ↥U // #A = k} := e.symm ⟨B₀, hℱ hB₀_mem⟩
    have hB_map : B.val.map ⟨Subtype.val, Subtype.val_injective⟩ = B₀ :=
      congrArg Subtype.val (e.apply_symm_apply ⟨B₀, hℱ hB₀_mem⟩)
    refine ⟨B, hB_map.symm ▸ hB₀_mem, ?_⟩
    rw [SimpleGraph.johnsonGraph_dist_le_sub_iff_le_card_inter ht]
    have hinter : ((S.val ∩ B.val).map ⟨Subtype.val, Subtype.val_injective⟩) = (e S).val ∩ B₀ := by
      rw [Finset.map_inter, hB_map]
      rfl
    rwa [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hinter]
  · intro hcov S₀ hS₀
    let S : {A : Finset ↥U // #A = k} := e.symm ⟨S₀, hS₀⟩
    have hS_map : S.val.map ⟨Subtype.val, Subtype.val_injective⟩ = S₀ :=
      congrArg Subtype.val (e.apply_symm_apply ⟨S₀, hS₀⟩)
    obtain ⟨B, hB_mem, hdist⟩ := hcov S
    rw [SimpleGraph.johnsonGraph_dist_le_sub_iff_le_card_inter ht] at hdist
    refine ⟨B.val.map ⟨Subtype.val, Subtype.val_injective⟩, hB_mem, ?_⟩
    have hinter : (S.val ∩ B.val).map ⟨Subtype.val, Subtype.val_injective⟩ =
        S₀ ∩ B.val.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rw [Finset.map_inter, hS_map]
    rwa [← hinter, Finset.card_map]

/-- **Exact Johnson sphere size**: for any `B ∈ U.powersetCard k` and any `i : ℕ`, the number of
`k`-subsets `S` of `U` satisfying `#(S ∩ B) = i` equals `k.choose i * (#U - k).choose (k - i)`. -/
theorem card_powersetCard_filter_card_inter_eq {U B : Finset α} {k : ℕ}
    (hB : B ∈ U.powersetCard k) (i : ℕ) :
    #((U.powersetCard k).filter fun S ↦ #(S ∩ B) = i) =
      k.choose i * (#U - k).choose (k - i) := by
  obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
  rcases lt_or_ge k i with hki | hik
  · rw [Nat.choose_eq_zero_of_lt hki, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hcard
    have hle : #(S ∩ B) ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans_eq hBcard
    omega
  · have hbij : #((U.powersetCard k).filter fun S ↦ #(S ∩ B) = i) =
        #(B.powersetCard i ×ˢ (U \ B).powersetCard (k - i)) := by
      refine Finset.card_bij (fun S _ ↦ (S ∩ B, S \ B)) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product] at hS ⊢
        refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨?_, ?_⟩⟩
        · exact Finset.sdiff_subset_sdiff hS.1.1 (Subset.refl B)
        · have hsdiff := Finset.card_sdiff_add_card_inter S B
          omega
      · intro S₁ hS₁ S₂ hS₂ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rw [← Finset.sdiff_union_inter S₁ B, ← Finset.sdiff_union_inter S₂ B, h1, h2]
      · rintro ⟨I, O⟩ hIO
        simp only [Finset.mem_product, Finset.mem_powersetCard] at hIO
        have hdisj : Disjoint I O := Finset.disjoint_left.mpr fun x hxI hxO ↦
          (Finset.mem_sdiff.mp (hIO.2.1 hxO)).2 (hIO.1.1 hxI)
        have hinter : (I ∪ O) ∩ B = I := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          refine ⟨?_, fun hxI ↦ ⟨Or.inl hxI, hIO.1.1 hxI⟩⟩
          rintro ⟨hxI | hxO, hxB⟩
          · exact hxI
          · exact ((Finset.mem_sdiff.mp (hIO.2.1 hxO)).2 hxB).elim
        have hsdiff : (I ∪ O) \ B = O := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          refine ⟨?_, fun hxO ↦ ⟨Or.inr hxO, (Finset.mem_sdiff.mp (hIO.2.1 hxO)).2⟩⟩
          rintro ⟨hxI | hxO, hnxB⟩
          · exact (hnxB (hIO.1.1 hxI)).elim
          · exact hxO
        refine ⟨I ∪ O, ?_, Prod.ext hinter hsdiff⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (hIO.1.1.trans hBU) (hIO.2.1.trans Finset.sdiff_subset), ?_⟩,
          by rw [hinter, hIO.1.2]⟩
        rw [Finset.card_union_of_disjoint hdisj, hIO.1.2, hIO.2.2]
        omega
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hBU, hBcard]

/-- **Exact Johnson ball volume**: for any `B ∈ U.powersetCard k` and any `t : ℕ`, the number of
`k`-subsets `S` of `U` satisfying `t ≤ #(S ∩ B)` equals
`∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)` (vanishing on both sides when
`k < t`). -/
theorem card_powersetCard_filter_le_card_inter {U B : Finset α} {k t : ℕ}
    (hB : B ∈ U.powersetCard k) :
    #((U.powersetCard k).filter fun S ↦ t ≤ #(S ∩ B)) =
      ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i) := by
  have hBcard : #B = k := (Finset.mem_powersetCard.mp hB).2
  have hpart : ((U.powersetCard k).filter fun S ↦ t ≤ #(S ∩ B)) =
      (Finset.Icc t k).biUnion fun i ↦ (U.powersetCard k).filter fun S ↦ #(S ∩ B) = i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨hS, hle⟩ ↦ ⟨#(S ∩ B), ⟨hle, ?_⟩, hS, rfl⟩, ?_⟩
    · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq hBcard
    · rintro ⟨i, ⟨hti, _⟩, hS, rfl⟩
      exact ⟨hS, hti⟩
  have hdisj : ((Finset.Icc t k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ (U.powersetCard k).filter fun S ↦ #(S ∩ B) = i) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj ↦ hij ?_
    rw [← (Finset.mem_filter.mp hSi).2, (Finset.mem_filter.mp hSj).2]
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ card_powersetCard_filter_card_inter_eq hB i

/-- **Ball-counting lower bound (multiplicative form)**: if `ℱ` is a `(k, t)`-intersection-covering
family on `U`, then
`(#U).choose k ≤ #ℱ * ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)`. -/
theorem IsInterCovering.card_powersetCard_le_mul {U : Finset α} {k t : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsInterCovering U k t ℱ) :
    (#U).choose k ≤ #ℱ * ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i) := by
  have hsub : U.powersetCard k ⊆
      ℱ.biUnion fun B ↦ (U.powersetCard k).filter fun S ↦ t ≤ #(S ∩ B) := by
    intro S hS
    obtain ⟨B, hB, hSB⟩ := hℱ.2 S hS
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨hS, hSB⟩⟩
  calc
    (#U).choose k = #(U.powersetCard k) := (Finset.card_powersetCard k U).symm
    _ ≤ #(ℱ.biUnion fun B ↦ (U.powersetCard k).filter fun S ↦ t ≤ #(S ∩ B)) :=
      Finset.card_le_card hsub
    _ ≤ ∑ B ∈ ℱ, #((U.powersetCard k).filter fun S ↦ t ≤ #(S ∩ B)) := Finset.card_biUnion_le
    _ = ∑ _B ∈ ℱ, ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i) :=
      Finset.sum_congr rfl fun B hB ↦ card_powersetCard_filter_le_card_inter (hℱ.1 hB)
    _ = #ℱ * ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i) := by
      rw [Finset.sum_const, smul_eq_mul]

/-- **Ball-counting lower bound (ceiling-division form)**: with ball volume
`N = ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)`, if `ℱ` is a
`(k, t)`-intersection-covering family on `U` and `0 < N`, then
`((#U).choose k + N - 1) / N ≤ #ℱ`. -/
theorem IsInterCovering.ceil_div_le_card {U : Finset α} {k t : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsInterCovering U k t ℱ)
    (hN : 0 < ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)) :
    ((#U).choose k + (∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)) - 1) /
      (∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)) ≤ #ℱ := by
  set N := ∑ i ∈ Finset.Icc t k, k.choose i * (#U - k).choose (k - i)
  have hmul : (#U).choose k ≤ #ℱ * N := hℱ.card_powersetCard_le_mul
  rw [Nat.div_le_iff_le_mul_add_pred hN, mul_comm]
  omega

end InterCovering

section VandermondeSphere

/-- Vandermonde consistency identity for Johnson sphere sizes: summing
`k.choose i * (#U - k).choose (k - i)` over `i ∈ Finset.range (k + 1)` recovers `(#U).choose k`. -/
theorem sum_johnsonSphere_eq_choose {α : Type*} (U : Finset α) {k : ℕ} (hk : k ≤ #U) :
    ∑ i ∈ Finset.range (k + 1), k.choose i * (#U - k).choose (k - i) = (#U).choose k := by
  have hv := Nat.add_choose_eq k (#U - k) k
  rw [Nat.add_sub_of_le hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  exact hv.symm

end VandermondeSphere

/-! ### 3. Pair-Triple Covering Construction -/

section PairTriples

variable {α : Type*} [DecidableEq α]

/-- Given a finite family `P` of subsets of `α`, `pairTriples P` is the family of unions
`T.biUnion id` over all `3`-element subfamilies `T ∈ P.powersetCard 3`. When `P` consists of
pairwise disjoint pairs, `pairTriples P` is a family of `6`-element blocks of size
`(#P).choose 3`. -/
def pairTriples (P : Finset (Finset α)) : Finset (Finset α) :=
  (P.powersetCard 3).image fun T ↦ T.biUnion id

/-- Definitional unfolding of `Finset.pairTriples`. -/
theorem pairTriples_def (P : Finset (Finset α)) :
    pairTriples P = (P.powersetCard 3).image fun T ↦ T.biUnion id := rfl

@[simp, grind =]
theorem mem_pairTriples {P : Finset (Finset α)} {B : Finset α} :
    B ∈ pairTriples P ↔ ∃ T ∈ P.powersetCard 3, T.biUnion id = B := by
  rw [pairTriples_def, Finset.mem_image]

private lemma biUnion_injOn_powersetCard_of_pairwiseDisjoint {P : Finset (Finset α)} {r : ℕ}
    (hne : ∀ Q ∈ P, Q.Nonempty) (hpw : (P : Set (Finset α)).PairwiseDisjoint id) :
    Set.InjOn (fun T : Finset (Finset α) ↦ T.biUnion id)
      (P.powersetCard r : Set (Finset (Finset α))) := by
  intro T₁ hT₁ T₂ hT₂ heq
  change T₁.biUnion id = T₂.biUnion id at heq
  have hsub₁ : T₁ ⊆ P := (Finset.mem_powersetCard.mp hT₁).1
  have hsub₂ : T₂ ⊆ P := (Finset.mem_powersetCard.mp hT₂).1
  ext Q
  constructor
  · intro hQ₁
    obtain ⟨x, hxQ⟩ := hne Q (hsub₁ hQ₁)
    have hxU : x ∈ T₂.biUnion id := heq ▸ Finset.mem_biUnion.mpr ⟨Q, hQ₁, hxQ⟩
    obtain ⟨R, hR₂, hxR⟩ := Finset.mem_biUnion.mp hxU
    have hQR : Q = R := by
      by_contra hneQR
      exact Finset.disjoint_left.mp (hpw (hsub₁ hQ₁) (hsub₂ hR₂) hneQR) hxQ hxR
    exact hQR ▸ hR₂
  · intro hQ₂
    obtain ⟨x, hxQ⟩ := hne Q (hsub₂ hQ₂)
    have hxU : x ∈ T₁.biUnion id := heq.symm ▸ Finset.mem_biUnion.mpr ⟨Q, hQ₂, hxQ⟩
    obtain ⟨R, hR₁, hxR⟩ := Finset.mem_biUnion.mp hxU
    have hQR : Q = R := by
      by_contra hneQR
      exact Finset.disjoint_left.mp (hpw (hsub₂ hQ₂) (hsub₁ hR₁) hneQR) hxQ hxR
    exact hQR ▸ hR₁

/-- When `P` is a family of pairwise disjoint `2`-element subsets, `pairTriples P` has exact
cardinality `(#P).choose 3`. -/
theorem card_pairTriples_eq {P : Finset (Finset α)} (hcard : ∀ Q ∈ P, #Q = 2)
    (hpw : (P : Set (Finset α)).PairwiseDisjoint id) :
    #(pairTriples P) = (#P).choose 3 := by
  have hne : ∀ Q ∈ P, Q.Nonempty := fun Q hQ ↦ Finset.card_pos.mp (by rw [hcard Q hQ]; decide)
  rw [pairTriples_def,
    Finset.card_image_of_injOn (biUnion_injOn_powersetCard_of_pairwiseDisjoint hne hpw),
    Finset.card_powersetCard]

/-- When every `Q ∈ P` satisfies `Q ⊆ A` and `#Q = 2`, and `P` is pairwise disjoint, every member
of `pairTriples P` is a `6`-element subset of `A`. -/
theorem pairTriples_subset_powersetCard {P : Finset (Finset α)} {A : Finset α}
    (hP : ∀ Q ∈ P, Q ⊆ A ∧ #Q = 2) (hpw : (P : Set (Finset α)).PairwiseDisjoint id) :
    pairTriples P ⊆ A.powersetCard 6 := by
  intro B hB
  obtain ⟨T, hT, rfl⟩ := mem_pairTriples.mp hB
  obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.biUnion_subset.mpr fun Q hQT ↦ (hP Q (hTsub hQT)).1, ?_⟩
  have hpwT : (T : Set (Finset α)).PairwiseDisjoint id := hpw.subset hTsub
  rw [Finset.card_biUnion hpwT]
  calc
    ∑ Q ∈ T, #Q = ∑ _Q ∈ T, 2 := Finset.sum_congr rfl fun Q hQT ↦ (hP Q (hTsub hQT)).2
    _ = #T * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 6 := by rw [hTcard]

/-- **Pigeonhole intersection property of `pairTriples`**: if `P` consists of at least `3`
pairwise disjoint sets and `S ⊆ P.biUnion id` has `#S ≥ 3`, then some block
`B ∈ pairTriples P` meets `S` in at least `3` elements. -/
theorem exists_mem_pairTriples_inter_ge_three {P : Finset (Finset α)} {S : Finset α}
    (hpw : (P : Set (Finset α)).PairwiseDisjoint id)
    (hP3 : 3 ≤ #P) (hSsub : S ⊆ P.biUnion id) (hS3 : 3 ≤ #S) :
    ∃ B ∈ pairTriples P, 3 ≤ #(S ∩ B) := by
  let hit : Finset (Finset α) := P.filter fun Q ↦ (S ∩ Q).Nonempty
  have hS_eq : S = hit.biUnion fun Q ↦ S ∩ Q := by
    ext x
    simp only [hit, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
    refine ⟨fun hxS ↦ ?_, fun ⟨_, _, hxS, _⟩ ↦ hxS⟩
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp (hSsub hxS)
    exact ⟨Q, ⟨hQ, ⟨x, Finset.mem_inter.mpr ⟨hxS, hxQ⟩⟩⟩, hxS, hxQ⟩
  by_cases hhit : 3 ≤ #hit
  · obtain ⟨T, hTsub, hTcard⟩ := hit.exists_subset_card_eq hhit
    have hTP : T ⊆ P := hTsub.trans (Finset.filter_subset _ _)
    refine ⟨T.biUnion id, mem_pairTriples.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTP, hTcard⟩, rfl⟩,
      ?_⟩
    have hinter_eq : S ∩ T.biUnion id = T.biUnion fun Q ↦ S ∩ Q := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨hxS, Q, hQT, hxQ⟩ ↦ ⟨Q, hQT, hxS, hxQ⟩,
        fun ⟨Q, hQT, hxS, hxQ⟩ ↦ ⟨hxS, Q, hQT, hxQ⟩⟩
    have hpw_inter : (T : Set (Finset α)).PairwiseDisjoint (fun Q ↦ S ∩ Q) := by
      intro Q hQ R hR hQR
      exact (hpw (hTP hQ) (hTP hR) hQR).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hinter_eq, Finset.card_biUnion hpw_inter]
    calc
      3 = ∑ _Q ∈ T, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hTcard]
      _ ≤ ∑ Q ∈ T, #(S ∩ Q) := Finset.sum_le_sum fun Q hQT ↦
        Finset.card_pos.mpr (Finset.mem_filter.mp (hTsub hQT)).2
  · have hhit_le : #hit ≤ 2 := by omega
    have hhit_sub : hit ⊆ P := Finset.filter_subset _ _
    have hrem : 3 - #hit ≤ #(P \ hit) := by
      rw [Finset.card_sdiff_of_subset hhit_sub]
      omega
    obtain ⟨R, hRsub, hRcard⟩ := (P \ hit).exists_subset_card_eq hrem
    have hdisj_hit_R : Disjoint hit R :=
      Finset.disjoint_left.mpr fun Q hQhit hQR ↦ (Finset.mem_sdiff.mp (hRsub hQR)).2 hQhit
    let T : Finset (Finset α) := hit ∪ R
    have hTsub : T ⊆ P := Finset.union_subset hhit_sub (hRsub.trans Finset.sdiff_subset)
    have hTcard : #T = 3 := by
      rw [Finset.card_union_of_disjoint hdisj_hit_R, hRcard]
      omega
    refine ⟨T.biUnion id,
      mem_pairTriples.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, rfl⟩, ?_⟩
    have hS_sub_B : S ⊆ T.biUnion id := by
      intro x hxS
      rw [hS_eq] at hxS
      obtain ⟨Q, hQhit, hxSQ⟩ := Finset.mem_biUnion.mp hxS
      exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_union_left R hQhit,
        (Finset.mem_inter.mp hxSQ).2⟩
    rw [Finset.inter_eq_left.mpr hS_sub_B]
    exact hS3

/-- **Two-part pair-triple `(6, 3)`-covering construction**: if `U = A ∪ C` is a disjoint union of
parts partitioned into pairwise disjoint pairs `PA` (`#PA ≥ 3`, `PA.biUnion id = A`) and `PC`
(`#PC ≥ 3`, `PC.biUnion id = C`), then `pairTriples PA ∪ pairTriples PC` is a `(6, 3)`-intersection
covering family on `U` of exact cardinality `(#PA).choose 3 + (#PC).choose 3`. -/
theorem isInterCovering_pairTriples_union {U A C : Finset α} {PA PC : Finset (Finset α)}
    (hdisj : Disjoint A C) (hU : U = A ∪ C)
    (hPA : ∀ Q ∈ PA, #Q = 2) (hpwA : (PA : Set (Finset α)).PairwiseDisjoint id)
    (hA_cov : PA.biUnion id = A) (hPA3 : 3 ≤ #PA)
    (hPC : ∀ Q ∈ PC, #Q = 2) (hpwC : (PC : Set (Finset α)).PairwiseDisjoint id)
    (hC_cov : PC.biUnion id = C) (hPC3 : 3 ≤ #PC) :
    IsInterCovering U 6 3 (pairTriples PA ∪ pairTriples PC) ∧
      #(pairTriples PA ∪ pairTriples PC) = (#PA).choose 3 + (#PC).choose 3 := by
  have hPA_full : ∀ Q ∈ PA, Q ⊆ A ∧ #Q = 2 := fun Q hQ ↦
    ⟨hA_cov ▸ Finset.subset_biUnion_of_mem id hQ, hPA Q hQ⟩
  have hPC_full : ∀ Q ∈ PC, Q ⊆ C ∧ #Q = 2 := fun Q hQ ↦
    ⟨hC_cov ▸ Finset.subset_biUnion_of_mem id hQ, hPC Q hQ⟩
  have hsubA : pairTriples PA ⊆ A.powersetCard 6 := pairTriples_subset_powersetCard hPA_full hpwA
  have hsubC : pairTriples PC ⊆ C.powersetCard 6 := pairTriples_subset_powersetCard hPC_full hpwC
  have hAU : A ⊆ U := hU ▸ Finset.subset_union_left
  have hCU : C ⊆ U := hU ▸ Finset.subset_union_right
  refine ⟨⟨Finset.union_subset (hsubA.trans (Finset.powersetCard_mono hAU))
      (hsubC.trans (Finset.powersetCard_mono hCU)), fun S hS ↦ ?_⟩, ?_⟩
  · obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hSAC : S = (S ∩ A) ∪ (S ∩ C) := by
      rw [← Finset.inter_union_distrib_left, ← hU, Finset.inter_eq_left.mpr hSU]
    have hdisj_SAC : Disjoint (S ∩ A) (S ∩ C) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : #(S ∩ A) + #(S ∩ C) = 6 := by
      rw [← Finset.card_union_of_disjoint hdisj_SAC, ← hSAC, hScard]
    by_cases hSA3 : 3 ≤ #(S ∩ A)
    · obtain ⟨B, hB, hSB⟩ := exists_mem_pairTriples_inter_ge_three hpwA hPA3
        (hA_cov ▸ Finset.inter_subset_right) hSA3
      have hBsubA : B ⊆ A := (Finset.mem_powersetCard.mp (hsubA hB)).1
      have hinter : (S ∩ A) ∩ B = S ∩ B := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hBsubA]
      exact ⟨B, Finset.mem_union_left _ hB, hinter ▸ hSB⟩
    · have hSC3 : 3 ≤ #(S ∩ C) := by omega
      obtain ⟨B, hB, hSB⟩ := exists_mem_pairTriples_inter_ge_three hpwC hPC3
        (hC_cov ▸ Finset.inter_subset_right) hSC3
      have hBsubC : B ⊆ C := (Finset.mem_powersetCard.mp (hsubC hB)).1
      have hinter : (S ∩ C) ∩ B = S ∩ B := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hBsubC]
      exact ⟨B, Finset.mem_union_right _ hB, hinter ▸ hSB⟩
  · have hdisj_Fam : Disjoint (pairTriples PA) (pairTriples PC) := by
      refine Finset.disjoint_left.mpr fun B hBA hBC ↦ ?_
      have hBA_sub : B ⊆ A := (Finset.mem_powersetCard.mp (hsubA hBA)).1
      have hBC_sub : B ⊆ C := (Finset.mem_powersetCard.mp (hsubC hBC)).1
      have hBcard : #B = 6 := (Finset.mem_powersetCard.mp (hsubA hBA)).2
      have hBemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
        (Finset.disjoint_left.mp hdisj (hBA_sub hx) (hBC_sub hx)).elim
      rw [hBemp, Finset.card_empty] at hBcard
      omega
    rw [Finset.card_union_of_disjoint hdisj_Fam, card_pairTriples_eq hPA hpwA,
      card_pairTriples_eq hPC hpwC]

end PairTriples

end Finset

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete metric witness on `Fin 4`: the disjoint `2`-subsets `{0, 1}` and `{2, 3}` have
exact distance `2` in `SimpleGraph.johnsonGraph (Fin 4) 2`. -/
theorem SimpleGraph.dist_johnsonGraph_fin_four_two_disjoint :
    (SimpleGraph.johnsonGraph (Fin 4) 2).dist
      ⟨{0, 1}, by decide⟩ ⟨{2, 3}, by decide⟩ = 2 := by
  rw [SimpleGraph.dist_johnsonGraph]
  decide

/-- Positive `(2, 1)`-intersection-covering witness on `Fin 4`: the two complementary pairs
`{{0, 1}, {2, 3}}` cover all `6` elements of `(Finset.univ : Finset (Fin 4)).powersetCard 2`
with intersection at least `1`, matching the ball-counting lower bound `⌈6 / 5⌉ = 2`. -/
theorem Finset.isInterCovering_fin_four_two_one_pair :
    Finset.IsInterCovering (Finset.univ : Finset (Fin 4)) 2 1
      ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
  rw [Finset.isInterCovering_iff]
  decide

/-- Negative `(2, 1)`-covering sharpness witness on `Fin 4`: no single `2`-subset `{{0, 1}}` can
form a `(2, 1)`-intersection-covering family on `Fin 4` because `{2, 3}` is disjoint from `{0, 1}`.
-/
theorem Finset.not_isInterCovering_singleton_fin_four_two_one :
    ¬ Finset.IsInterCovering (Finset.univ : Finset (Fin 4)) 2 1
      ({{0, 1}} : Finset (Finset (Fin 4))) := by
  rw [Finset.isInterCovering_iff]
  decide

/-- Concrete `pairTriples` witness on `Fin 6`: the three canonical disjoint pairs
`{{0, 1}, {2, 3}, {4, 5}}` generate a singleton `6`-uniform `pairTriples` family meeting every
`3`-subset `S ⊆ Finset.univ` in all `3` elements. -/
theorem Finset.isInterCovering_pairTriples_fin_six :
    #(Finset.pairTriples ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6)))) = 1 ∧
      ∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ∃ B ∈ Finset.pairTriples ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))),
          3 ≤ #(S ∩ B) := by
  decide

end Witnesses
