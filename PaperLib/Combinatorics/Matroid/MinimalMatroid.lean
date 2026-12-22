/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePolytope.MagicPositivity
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.Connectivity

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Matroids $T_{k,n}$ and Ferroni's Ehrhart Polynomial Formula

This module defines the minimal matroid `Matroid.minimalMatroid k n` ($T_{k,n}$) of rank `k` on
`Fin n` (the rank-`k` elementary split / cusp matroid minimizing the number of bases among
connected matroids), characterizes its independent sets, rank function, bases, connectedness, and
base polytope dimension, and proves Ferroni's explicit Ehrhart polynomial formula `D_{k,n}(x)`
together with Ehrhart positivity and the canonical open-conjecture predicate for its $m$-index
under standard Lean axioms.

## Main declarations

- `Matroid.minimalMatroid`: the minimal matroid $T_{k,n}$ on `Fin n`, whose independent sets are
  subsets of cardinality at most `k` meeting `{i : Fin n | k ≤ i.val}` in at most one element.
- `Matroid.minimalMatroid_rk_eq`, `Matroid.minimalMatroid_rank_eq`,
  `Matroid.minimalMatroid_isBase_iff`, `Matroid.minimalMatroid_card_bases`,
  `Matroid.minimalMatroid_connected`, `Matroid.minimalMatroid_basePolytopeDim`: rank, bases,
  exact basis count $1 + k(n - k)$, connectedness for $1 \le k < n$, and base-polytope dimension
  $n - 1$.
- `Matroid.ehrhartCount_minimalMatroid`, `Matroid.ferroniMinimalPoly`,
  `Matroid.isEhrhartPoly_ferroniMinimalPoly`, `Matroid.natDegree_ferroniMinimalPoly`,
  `Matroid.coeff_pos_ferroniMinimalPoly`, `Matroid.isEhrhartPositive_minimalMatroid`: lattice-point
  enumeration, Ferroni's Ehrhart polynomial $D_{k,n}$, strict coefficient positivity, and Ehrhart
  positivity.
- `Matroid.mIndex_pos_minimalMatroid`, `Matroid.isDilateMagicPositive_mIndex_minimalMatroid`,
  `Matroid.MinimalMatroidMIndexConjecture`: $m$-index well-definedness and Konoike's question
  asking whether $m\text{-index}(B(T_{k,n})) = n - k$ for all $1 \le k \le \lfloor n/2 \rfloor$.
- `Matroid.minimalMatroid_witnesses`: explicit non-vacuity and sharpness witnesses on $T_{1,3}$ and
  $T_{2,3}$.

## References

* Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, Julian Schennach, *On the magic
  positivity of the Ehrhart polynomials of dilated base polytope of minimal matroid*,
  arXiv:2610.32050 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Polynomial

namespace Matroid

/-! ### 1. Definition, Rank, Bases, and Connectedness of $T_{k,n}$ -/

section Basic

private lemma ncard_lt_eq_min (k n : ℕ) :
    ({i : Fin n | i.val < k} : Set (Fin n)).ncard = min k n := by
  let S : Set (Fin n) := {i : Fin n | i.val < k}
  let e : S ≃ Fin (min k n) :=
    { toFun := fun x ↦ ⟨x.val.val, lt_min x.property x.val.isLt⟩
      invFun := fun j ↦
        ⟨⟨j.val, lt_of_lt_of_le j.isLt (min_le_right k n)⟩, lt_of_lt_of_le j.isLt (min_le_left k n)⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun j ↦ Fin.ext rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_ge_eq_sub (k n : ℕ) :
    ({i : Fin n | k ≤ i.val} : Set (Fin n)).ncard = n - k := by
  let S : Set (Fin n) := {i : Fin n | k ≤ i.val}
  let e : S ≃ Fin (n - k) :=
    { toFun := fun x ↦ ⟨x.val.val - k, by
        have hx1 := x.val.isLt
        have hx2 : k ≤ x.val.val := x.property
        omega⟩
      invFun := fun j ↦ ⟨⟨k + j.val, by omega⟩, Nat.le_add_right k j.val⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have hx2 : k ≤ x.val.val := x.property
        simp; omega))
      right_inv := fun j ↦ Fin.ext (by simp) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The minimal matroid $T_{k,n}$ on `Fin n`, whose independent sets are the subsets
`I : Set (Fin n)` of cardinality at most `k` containing at most one element `i` with `k ≤ i.val`.
For $1 \le k < n$, this is the unique connected matroid of rank $k$ on $n$ elements with
$1 + k(n - k)$ bases. -/
def minimalMatroid (k n : ℕ) : Matroid (Fin n) :=
  (IndepMatroid.ofBddAugment (univ : Set (Fin n))
    (fun I ↦ I.encard ≤ k ∧ (I ∩ {i : Fin n | k ≤ i.val}).encard ≤ 1)
    ⟨by simp, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨(encard_mono hIJ).trans hJ.1,
      (encard_mono (inter_subset_inter_left _ hIJ)).trans hJ.2⟩)
    (fun {I J} hI hJ hIJ ↦ by
      let A₀ : Set (Fin n) := {i : Fin n | k ≤ i.val}
      let B₀ : Set (Fin n) := {i : Fin n | i.val < k}
      have hdisj : Disjoint B₀ A₀ := Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [B₀, A₀, mem_ofPred_eq] at hi1 hi2; omega
      have hpart : ∀ S : Set (Fin n), S = (S ∩ B₀) ∪ (S ∩ A₀) := fun S ↦ by
        ext i; simp only [B₀, A₀, mem_union, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro hi
          rcases lt_or_ge i.val k with h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩]
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      by_cases hIA : (I ∩ A₀).encard = 0
      · have hIAemp : I ∩ A₀ = ∅ := encard_eq_zero.mp hIA
        obtain ⟨e, heJ, heI⟩ := not_subset.mp fun hsub ↦ hIJ.not_ge (encard_mono hsub)
        refine ⟨e, heJ, heI, (encard_insert_of_notMem heI).trans_le (Order.add_one_le_of_lt
          (hIJ.trans_le hJ.1)), ?_⟩
        by_cases heA : e ∈ A₀
        · have hins : insert e I ∩ A₀ = {e} := by
            ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim (fun h ↦ h) (fun hxI ↦
                False.elim (notMem_empty x (hIAemp ▸ ⟨hxI, hxA⟩))),
              by rintro rfl; exact ⟨Or.inl rfl, heA⟩⟩
          rw [hins, encard_singleton]
        · rw [insert_inter_of_notMem heA, hIAemp, encard_empty]; exact zero_le_one
      · have hIA1 : (I ∩ A₀).encard = 1 := le_antisymm hI.2 (Order.one_le_iff_pos.mpr
          (pos_iff_ne_zero.mpr hIA))
        have hnot : ¬ (J ∩ B₀ ⊆ I ∩ B₀) := by
          intro hsub
          have hJB : (J ∩ B₀).encard ≤ (I ∩ B₀).encard := encard_mono hsub
          have hJA : (J ∩ A₀).encard ≤ (I ∩ A₀).encard := hJ.2.trans_eq hIA1.symm
          have hJeq : J.encard = (J ∩ B₀).encard + (J ∩ A₀).encard := by
            conv_lhs => rw [hpart J]
            exact encard_union_eq (hdisj.mono inter_subset_right inter_subset_right)
          have hIeq : I.encard = (I ∩ B₀).encard + (I ∩ A₀).encard := by
            conv_lhs => rw [hpart I]
            exact encard_union_eq (hdisj.mono inter_subset_right inter_subset_right)
          have := add_le_add hJB hJA
          rw [← hJeq, ← hIeq] at this
          exact hIJ.not_ge this
        obtain ⟨e, heJB, heIB⟩ := not_subset.mp hnot
        have heJ : e ∈ J := heJB.1
        have heB : e ∈ B₀ := heJB.2
        have heI : e ∉ I := fun h ↦ heIB ⟨h, heB⟩
        have heA : e ∉ A₀ := hdisj.notMem_of_mem_left heB
        refine ⟨e, heJ, heI, (encard_insert_of_notMem heI).trans_le (Order.add_one_le_of_lt
          (hIJ.trans_le hJ.1)), ?_⟩
        rw [insert_inter_of_notMem heA]
        exact hI.2)
    ⟨k, fun _ hI ↦ hI.1⟩
    (fun _ _ ↦ subset_univ _)).matroid

/-- The ground set of `minimalMatroid k n` is `Set.univ : Set (Fin n)`. -/
@[simp] lemma minimalMatroid_ground (k n : ℕ) : (minimalMatroid k n).E = univ := by rfl

/-- Characterization of independent sets in `minimalMatroid k n`. -/
@[simp] lemma minimalMatroid_indep_iff {k n : ℕ} {I : Set (Fin n)} :
    (minimalMatroid k n).Indep I ↔
      I.encard ≤ k ∧ (I ∩ {i : Fin n | k ≤ i.val}).encard ≤ 1 := by exact Iff.rfl

/-- Exact rank formula for any subset `X : Set (Fin n)` in `minimalMatroid k n`. -/
theorem minimalMatroid_rk_eq (k n : ℕ) (X : Set (Fin n)) :
    (minimalMatroid k n).rk X =
      min k ((X ∩ {i : Fin n | i.val < k}).ncard +
        min 1 (X ∩ {i : Fin n | k ≤ i.val}).ncard) := by
  let B₀ : Set (Fin n) := {i : Fin n | i.val < k}
  let A₀ : Set (Fin n) := {i : Fin n | k ≤ i.val}
  have hpart : ∀ S : Set (Fin n), S = (S ∩ B₀) ∪ (S ∩ A₀) := fun S ↦ by
    ext i; simp only [B₀, A₀, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hi
      rcases lt_or_ge i.val k with h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩]
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : ∀ S : Set (Fin n), Disjoint (S ∩ B₀) (S ∩ A₀) := fun S ↦
    Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [B₀, A₀, mem_inter_iff, mem_ofPred_eq] at hi1 hi2; omega
  obtain ⟨I, hI⟩ := (minimalMatroid k n).exists_isBasis' X
  have hIind := hI.indep
  have hIX := hI.subset
  have hI_le : I.ncard ≤ min k ((X ∩ B₀).ncard + min 1 (X ∩ A₀).ncard) := by
    have hIk : I.ncard ≤ k := by
      have h1 := (minimalMatroid_indep_iff.mp hIind).1
      rw [← I.toFinite.cast_ncard_eq] at h1
      exact Nat.cast_le.mp h1
    have hIA : (I ∩ A₀).ncard ≤ 1 := by
      have h1 := (minimalMatroid_indep_iff.mp hIind).2
      rw [← (I ∩ A₀).toFinite.cast_ncard_eq] at h1
      exact Nat.cast_le.mp h1
    have hIAX : (I ∩ A₀).ncard ≤ (X ∩ A₀).ncard :=
      ncard_le_ncard (inter_subset_inter_left A₀ hIX) (X ∩ A₀).toFinite
    have hIBX : (I ∩ B₀).ncard ≤ (X ∩ B₀).ncard :=
      ncard_le_ncard (inter_subset_inter_left B₀ hIX) (X ∩ B₀).toFinite
    have hIcard : I.ncard = (I ∩ B₀).ncard + (I ∩ A₀).ncard := by
      conv_lhs => rw [hpart I]
      exact ncard_union_eq (hdisj I) (I ∩ B₀).toFinite (I ∩ A₀).toFinite
    exact le_min hIk (hIcard ▸ add_le_add hIBX (le_min hIA hIAX))
  have hle_rk : min k ((X ∩ B₀).ncard + min 1 (X ∩ A₀).ncard) ≤ (minimalMatroid k n).rk X := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · by_cases hXA : (X ∩ A₀).Nonempty
      · obtain ⟨a, ha⟩ := hXA
        have hXA_pos : 1 ≤ (X ∩ A₀).ncard := (ncard_pos (X ∩ A₀).toFinite).mpr ⟨a, ha⟩
        rw [min_eq_left hXA_pos]
        by_cases hXB : (X ∩ B₀).ncard < k
        · let J : Set (Fin n) := insert a (X ∩ B₀)
          have haXB : a ∉ X ∩ B₀ := fun h ↦ by
            simp only [A₀, B₀, mem_inter_iff, mem_ofPred_eq] at ha h; omega
          have hJcard : J.ncard = (X ∩ B₀).ncard + 1 := by
            rw [ncard_insert_of_notMem haXB (X ∩ B₀).toFinite]
          have hJA : J ∩ A₀ = {a} := by
            ext i; simp only [J, mem_inter_iff, mem_insert_iff, mem_singleton_iff, A₀, B₀,
              mem_ofPred_eq]
            exact ⟨fun ⟨hi, hiA⟩ ↦ hi.elim (fun h ↦ h) (fun ⟨_, hiB⟩ ↦ by omega),
              by rintro rfl; exact ⟨Or.inl rfl, ha.2⟩⟩
          have hJind : (minimalMatroid k n).Indep J := by
            rw [minimalMatroid_indep_iff, ← J.toFinite.cast_ncard_eq, hJcard, hJA,
              encard_singleton]
            exact ⟨Nat.cast_le.mpr (by omega), le_rfl⟩
          have hJX : J ⊆ X := insert_subset ha.1 inter_subset_left
          have hJrk : J.ncard ≤ (minimalMatroid k n).rk X := by
            rw [← hJind.rk_eq_ncard]
            exact (minimalMatroid k n).rk_mono hJX
          rw [min_eq_right (by omega : (X ∩ B₀).ncard + 1 ≤ k)]
          rwa [← hJcard]
        · have hkle : k ≤ (X ∩ B₀).ncard := by omega
          have hkenc : (k : ℕ∞) ≤ (X ∩ B₀).encard := by
            rw [← (X ∩ B₀).toFinite.cast_ncard_eq]
            exact Nat.cast_le.mpr hkle
          obtain ⟨J, hJsub, hJenc⟩ := exists_subset_encard_eq hkenc
          have hJA : J ∩ A₀ = ∅ := by
            ext i; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            intro hiJ hiA
            have hiB := (hJsub hiJ).2
            simp only [B₀, A₀, mem_ofPred_eq] at hiB hiA; omega
          have hJind : (minimalMatroid k n).Indep J := by
            rw [minimalMatroid_indep_iff, hJenc, hJA, encard_empty]
            exact ⟨le_rfl, zero_le_one⟩
          have hJcard : J.ncard = k := by
            have h1 := J.toFinite.cast_ncard_eq
            rw [hJenc] at h1
            exact Nat.cast_injective h1
          have hJrk : J.ncard ≤ (minimalMatroid k n).rk X :=
            hJind.rk_eq_ncard ▸ (minimalMatroid k n).rk_mono (hJsub.trans inter_subset_left)
          rw [hJcard] at hJrk
          exact le_trans (min_le_left _ _) hJrk
      · rw [not_nonempty_iff_eq_empty] at hXA
        rw [hXA, ncard_empty, min_eq_right (Nat.zero_le 1), add_zero]
        have hXB_le : (X ∩ B₀).ncard ≤ k := by
          have hBsub : X ∩ B₀ ⊆ B₀ := inter_subset_right
          have hBk : B₀.ncard ≤ k := by
            rw [show B₀ = {i : Fin n | i.val < k} from rfl, ncard_lt_eq_min]
            exact min_le_left k n
          exact (ncard_le_ncard hBsub B₀.toFinite).trans hBk
        have hJA : (X ∩ B₀) ∩ A₀ = ∅ := by
          ext i; simp only [B₀, A₀, mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            mem_ofPred_eq]
          rintro ⟨_, h1⟩ h2; omega
        have hJind : (minimalMatroid k n).Indep (X ∩ B₀) := by
          rw [minimalMatroid_indep_iff, ← (X ∩ B₀).toFinite.cast_ncard_eq, hJA, encard_empty]
          exact ⟨Nat.cast_le.mpr hXB_le, zero_le_one⟩
        rw [min_eq_right hXB_le, ← hJind.rk_eq_ncard]
        exact (minimalMatroid k n).rk_mono inter_subset_left
  rw [hI.rk_eq_ncard] at hle_rk ⊢
  exact le_antisymm hI_le hle_rk

/-- Ambient rank of `minimalMatroid k n`: `min k n`. -/
@[simp] lemma minimalMatroid_rank_eq (k n : ℕ) : (minimalMatroid k n).rank = min k n := by
  rw [← rk_ground, minimalMatroid_ground, minimalMatroid_rk_eq, univ_inter, univ_inter,
    ncard_lt_eq_min, ncard_ge_eq_sub]
  rcases le_or_gt k n with hkn | hnk
  · rw [min_eq_left hkn]
    rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos <;> omega
  · have hsub : n - k = 0 := by omega
    rw [hsub, min_eq_right hnk.le]
    omega

/-- Basis characterization for `minimalMatroid k n` when `k ≤ n`. -/
lemma minimalMatroid_isBase_iff {k n : ℕ} (hk : k ≤ n) {B : Set (Fin n)} :
    (minimalMatroid k n).IsBase B ↔
      B.ncard = k ∧ (B ∩ {i : Fin n | k ≤ i.val}).ncard ≤ 1 := by
  constructor
  · intro hB
    have hcard : B.ncard = k := by
      simpa [minimalMatroid_rank_eq, min_eq_left hk] using hB.ncard_eq_rank
    have hind := minimalMatroid_indep_iff.mp hB.indep
    have hA : (B ∩ {i : Fin n | k ≤ i.val}).ncard ≤ 1 := by
      have h2 := hind.2
      rw [← (B ∩ {i : Fin n | k ≤ i.val}).toFinite.cast_ncard_eq] at h2
      exact Nat.cast_le.mp h2
    exact ⟨hcard, hA⟩
  · rintro ⟨hcard, hA⟩
    have hind : (minimalMatroid k n).Indep B := by
      rw [minimalMatroid_indep_iff, ← B.toFinite.cast_ncard_eq,
        ← (B ∩ {i : Fin n | k ≤ i.val}).toFinite.cast_ncard_eq]
      exact ⟨Nat.cast_le.mpr hcard.le, Nat.cast_le.mpr hA⟩
    obtain ⟨B', hB', hBB'⟩ := hind.exists_isBase_superset
    have hB'card : B'.ncard = k := by
      simpa [minimalMatroid_rank_eq, min_eq_left hk] using hB'.ncard_eq_rank
    exact eq_of_subset_of_ncard_le hBB' (by rw [hcard, hB'card]) B'.toFinite ▸ hB'

/-- Exact basis count of `minimalMatroid k n` for `k ≤ n`: $1 + k(n - k)$. -/
theorem minimalMatroid_card_bases {k n : ℕ} (hk : k ≤ n) :
    {B : Set (Fin n) | (minimalMatroid k n).IsBase B}.ncard = 1 + k * (n - k) := by
  let B₀ : Set (Fin n) := {i : Fin n | i.val < k}
  let A₀ : Set (Fin n) := {i : Fin n | k ≤ i.val}
  have hB₀card : B₀.ncard = k := by rw [show B₀ = {i : Fin n | i.val < k} from rfl,
    ncard_lt_eq_min, min_eq_left hk]
  have hA₀card : A₀.ncard = n - k := ncard_ge_eq_sub k n
  have hpart_bases :
      {B : Set (Fin n) | (minimalMatroid k n).IsBase B} =
        {B₀} ∪ {B : Set (Fin n) | (minimalMatroid k n).IsBase B ∧ (B ∩ A₀).ncard = 1} := by
    ext B
    simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, minimalMatroid_isBase_iff hk]
    constructor
    · rintro ⟨hBcard, hBA⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hBA with h0 | h1
      · left
        have hBAemp : B ∩ A₀ = ∅ := (ncard_eq_zero (B ∩ A₀).toFinite).mp h0
        have hBsub : B ⊆ B₀ := fun i hiB ↦ by
          by_contra hi
          have hiA : i ∈ A₀ := by simp only [B₀, A₀, mem_ofPred_eq] at hi ⊢; omega
          exact notMem_empty i (hBAemp ▸ ⟨hiB, hiA⟩)
        exact eq_of_subset_of_ncard_le hBsub (by rw [hBcard, hB₀card]) B₀.toFinite
      · right; exact ⟨⟨hBcard, hBA⟩, h1⟩
    · rintro (rfl | ⟨hB, _⟩)
      · have hBAemp : B₀ ∩ A₀ = ∅ := by
          ext i; simp only [B₀, A₀, mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
            mem_ofPred_eq]
          omega
        refine ⟨hB₀card, ?_⟩
        rw [show B₀ ∩ {i : Fin n | k ≤ i.val} = ∅ from hBAemp, ncard_empty]
        exact Nat.zero_le 1
      · exact hB
  have hdisj : Disjoint ({B₀} : Set (Set (Fin n)))
      {B : Set (Fin n) | (minimalMatroid k n).IsBase B ∧ (B ∩ A₀).ncard = 1} := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨_, h1⟩
    have hBAemp : B₀ ∩ A₀ = ∅ := by
      ext i; simp only [B₀, A₀, mem_inter_iff, mem_empty_iff_false, iff_false, not_and,
        mem_ofPred_eq]
      omega
    simp [hBAemp] at h1
  let S₁ : Set (Set (Fin n)) :=
    {B : Set (Fin n) | (minimalMatroid k n).IsBase B ∧ (B ∩ A₀).ncard = 1}
  let e : (B₀ × A₀) ≃ S₁ :=
    { toFun := fun p ↦
        ⟨insert p.2.val (B₀ \ {p.1.val}), by
          have hp2B : p.2.val ∉ B₀ := fun h ↦ by
            have h1 := h; have h2 := p.2.property
            simp only [B₀, A₀, mem_ofPred_eq] at h2 h1; omega
          have hp2not : p.2.val ∉ B₀ \ {p.1.val} := fun h ↦ hp2B h.1
          have hsubcard : (B₀ \ {p.1.val}).ncard = k - 1 := by
            rw [ncard_sdiff (singleton_subset_iff.mpr p.1.property), hB₀card, ncard_singleton]
          have hcard : (insert p.2.val (B₀ \ {p.1.val})).ncard = k := by
            rw [ncard_insert_of_notMem hp2not (B₀ \ {p.1.val}).toFinite, hsubcard]
            have h1k : 1 ≤ k := by
              have h1 := p.1.val.isLt; have h2 :=
                  p.1.property; simp only [B₀, mem_ofPred_eq] at *; omega
            omega
          have hA : insert p.2.val (B₀ \ {p.1.val}) ∩ A₀ = {p.2.val} := by
            ext i; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, B₀, A₀,
              mem_ofPred_eq]
            exact ⟨fun ⟨hi, hiA⟩ ↦ hi.elim (fun h ↦ h) (fun ⟨hiB, _⟩ ↦ by omega),
              by rintro rfl; exact ⟨Or.inl rfl, p.2.property⟩⟩
          refine ⟨(minimalMatroid_isBase_iff hk).mpr ⟨hcard, ?_⟩, ?_⟩
          · rw [show {i : Fin n | k ≤ i.val} = A₀ from rfl, hA, ncard_singleton]
          · rw [hA, ncard_singleton]⟩
      invFun := fun B ↦ by
        have hB := B.property
        have hB₀_sing : (B₀ \ B.val).ncard = 1 := by
          have h1 := (minimalMatroid_isBase_iff hk).mp hB.1
          have hpartB : B.val = (B.val ∩ B₀) ∪ (B.val ∩ A₀) := by
            ext i; simp only [B₀, A₀, mem_union, mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun hi ↦ (lt_or_ge i.val k).imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩),
              by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi⟩
          have hdisjB : Disjoint (B.val ∩ B₀) (B.val ∩ A₀) := Set.disjoint_left.mpr fun i h1 h2 ↦ by
            simp only [B₀, A₀, mem_inter_iff, mem_ofPred_eq] at h1 h2; omega
          have hBB₀ : (B.val ∩ B₀).ncard = k - 1 := by
            have := ncard_union_eq hdisjB (B.val ∩ B₀).toFinite (B.val ∩ A₀).toFinite
            rw [← hpartB, h1.1, hB.2] at this
            omega
          have hsub_eq : B₀ \ B.val = B₀ \ (B.val ∩ B₀) := by ext i; simp
          rw [hsub_eq, ncard_sdiff inter_subset_right, hB₀card, hBB₀]
          have hposk : 1 ≤ k := by
            have := h1.1; have := hB.2
            have hle : (B.val ∩ A₀).ncard ≤ B.val.ncard :=
                ncard_le_ncard inter_subset_left B.val.toFinite
            omega
          omega
        let a : Fin n := Classical.choose (ncard_eq_one.mp hB.2)
        have ha : B.val ∩ A₀ = {a} := Classical.choose_spec (ncard_eq_one.mp hB.2)
        let b : Fin n := Classical.choose (ncard_eq_one.mp hB₀_sing)
        have hb : B₀ \ B.val = {b} := Classical.choose_spec (ncard_eq_one.mp hB₀_sing)
        have hbB₀ : b ∈ B₀ := (show b ∈ B₀ \ B.val from hb ▸ mem_singleton b).1
        have haA₀ : a ∈ A₀ := (show a ∈ B.val ∩ A₀ from ha ▸ mem_singleton a).2
        exact (⟨b, hbB₀⟩, ⟨a, haA₀⟩)
      left_inv := fun p ↦ by
        ext1
        · apply Subtype.ext
          have hp2B : p.2.val ∉ B₀ := fun h ↦ by
            have h1 := h; have h2 := p.2.property; simp only [B₀, A₀, mem_ofPred_eq] at h2 h1; omega
          have hdiff : B₀ \ insert p.2.val (B₀ \ {p.1.val}) = {p.1.val} := by
            ext i; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨hiB₀, hnot⟩
              by_contra hip
              exact hnot (Or.inr ⟨hiB₀, hip⟩)
            · rintro rfl
              refine ⟨p.1.property, ?_⟩
              rintro (h21 | ⟨_, hnot⟩)
              · exact hp2B (h21 ▸ p.1.property)
              · exact hnot rfl
          set invB := Classical.choose
            (ncard_eq_one.mp (show (B₀ \ insert p.2.val (B₀ \ {p.1.val})).ncard = 1 by
              rw [hdiff, ncard_singleton]))
          have hspec : B₀ \ insert p.2.val (B₀ \ {p.1.val}) = {invB} :=
            Classical.choose_spec (ncard_eq_one.mp
              (show (B₀ \ insert p.2.val (B₀ \ {p.1.val})).ncard =
                  1 by rw [hdiff, ncard_singleton]))
          rw [hdiff] at hspec
          exact (singleton_eq_singleton_iff.mp hspec).symm
        · apply Subtype.ext
          have hinter : insert p.2.val (B₀ \ {p.1.val}) ∩ A₀ = {p.2.val} := by
            ext i; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, B₀, A₀,
              mem_ofPred_eq]
            exact ⟨fun ⟨hi, hiA⟩ ↦ hi.elim (fun h ↦ h) (fun ⟨hiB, _⟩ ↦ by omega),
              by rintro rfl; exact ⟨Or.inl rfl, p.2.property⟩⟩
          set invA := Classical.choose
            (ncard_eq_one.mp (show (insert p.2.val (B₀ \ {p.1.val}) ∩ A₀).ncard = 1 by
              rw [hinter, ncard_singleton]))
          have hspec : insert p.2.val (B₀ \ {p.1.val}) ∩ A₀ = {invA} :=
            Classical.choose_spec (ncard_eq_one.mp
              (show (insert p.2.val (B₀ \ {p.1.val}) ∩ A₀).ncard =
                  1 by rw [hinter, ncard_singleton]))
          rw [hinter] at hspec
          exact (singleton_eq_singleton_iff.mp hspec).symm
      right_inv := fun B ↦ by
        apply Subtype.ext
        have hB := B.property
        have hB₀_sing : (B₀ \ B.val).ncard = 1 := by
          have h1 := (minimalMatroid_isBase_iff hk).mp hB.1
          have hpartB : B.val = (B.val ∩ B₀) ∪ (B.val ∩ A₀) := by
            ext i; simp only [B₀, A₀, mem_union, mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun hi ↦ (lt_or_ge i.val k).imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩),
              by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi⟩
          have hdisjB : Disjoint (B.val ∩ B₀) (B.val ∩ A₀) := Set.disjoint_left.mpr fun i h1 h2 ↦ by
            simp only [B₀, A₀, mem_inter_iff, mem_ofPred_eq] at h1 h2; omega
          have hBB₀ : (B.val ∩ B₀).ncard = k - 1 := by
            have := ncard_union_eq hdisjB (B.val ∩ B₀).toFinite (B.val ∩ A₀).toFinite
            rw [← hpartB, h1.1, hB.2] at this
            omega
          have hsub_eq : B₀ \ B.val = B₀ \ (B.val ∩ B₀) := by ext i; simp
          rw [hsub_eq, ncard_sdiff inter_subset_right, hB₀card, hBB₀]
          have hposk : 1 ≤ k := by
            have := h1.1; have := hB.2
            have hle : (B.val ∩ A₀).ncard ≤ B.val.ncard :=
                ncard_le_ncard inter_subset_left B.val.toFinite
            omega
          omega
        set a := Classical.choose (ncard_eq_one.mp hB.2)
        have ha : B.val ∩ A₀ = {a} := Classical.choose_spec (ncard_eq_one.mp hB.2)
        set b := Classical.choose (ncard_eq_one.mp hB₀_sing)
        have hb : B₀ \ B.val = {b} := Classical.choose_spec (ncard_eq_one.mp hB₀_sing)
        ext i
        simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hiB₀, hib⟩)
          · exact (show a ∈ B.val ∩ A₀ from ha ▸ mem_singleton a).1
          · by_contra hiB
            have hmem : i ∈ B₀ \ B.val := ⟨hiB₀, hiB⟩
            rw [hb, mem_singleton_iff] at hmem
            exact hib hmem
        · intro hiB
          by_cases hiA : i ∈ A₀
          · left
            have hmem : i ∈ B.val ∩ A₀ := ⟨hiB, hiA⟩
            rw [ha, mem_singleton_iff] at hmem
            exact hmem
          · right
            have hiB₀ : i ∈ B₀ := by simp only [B₀, A₀, mem_ofPred_eq] at hiA ⊢; omega
            refine ⟨hiB₀, fun hib ↦ ?_⟩
            have hmem : i ∈ B₀ \ B.val := by
              rw [hb, mem_singleton_iff]
              exact hib
            exact hmem.2 hiB }
  have hS₁card : S₁.ncard = k * (n - k) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_prod,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hB₀card, hA₀card]
  rw [hpart_bases, ncard_union_eq hdisj (finite_singleton B₀) S₁.toFinite, ncard_singleton, hS₁card]

/-- For $1 \le k < n$, the minimal matroid `minimalMatroid k n` is connected. -/
theorem minimalMatroid_connected {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).Connected := by
  rw [connected_iff_forall_tutteConn_pos]
  intro X _ hXne hcompl
  rw [minimalMatroid_ground] at hcompl
  by_contra hle
  have hzero : (minimalMatroid k n).tutteConn X = 0 := by omega
  have hrk : (minimalMatroid k n).rk X + (minimalMatroid k n).rk (univ \ X) = k := by
    have h := (minimalMatroid k n).tutteConn_add_rank X
    rw [hzero, zero_add, minimalMatroid_ground, minimalMatroid_rank_eq, min_eq_left hkn.le] at h
    exact h.symm
  have hsing_rk : ∀ e : Fin n, (minimalMatroid k n).rk {e} = 1 := fun e ↦ by
    have hind : (minimalMatroid k n).Indep {e} := by
      rw [minimalMatroid_indep_iff, encard_singleton]
      exact ⟨Nat.cast_le.mpr hk, (encard_mono inter_subset_left).trans (by rw [encard_singleton])⟩
    rw [hind.rk_eq_ncard, ncard_singleton]
  have hXpos : 1 ≤ (minimalMatroid k n).rk X := by
    obtain ⟨e, heX⟩ := hXne
    rw [← hsing_rk e]
    exact (minimalMatroid k n).rk_mono (singleton_subset_iff.mpr heX)
  have hCpos : 1 ≤ (minimalMatroid k n).rk (univ \ X) := by
    obtain ⟨e, heC⟩ := hcompl
    rw [← hsing_rk e]
    exact (minimalMatroid k n).rk_mono (singleton_subset_iff.mpr heC)
  have hXlt : (minimalMatroid k n).rk X < k := by omega
  have hClt : (minimalMatroid k n).rk (univ \ X) < k := by omega
  let B₀ : Set (Fin n) := {i : Fin n | i.val < k}
  let A₀ : Set (Fin n) := {i : Fin n | k ≤ i.val}
  rw [minimalMatroid_rk_eq] at hXlt hClt
  have hXeq : (minimalMatroid k n).rk X = (X ∩ B₀).ncard + min 1 (X ∩ A₀).ncard := by
    rw [minimalMatroid_rk_eq]
    exact min_eq_right (by omega)
  have hCeq : (minimalMatroid k n).rk (univ \ X) =
      ((univ \ X) ∩ B₀).ncard + min 1 ((univ \ X) ∩ A₀).ncard := by
    rw [minimalMatroid_rk_eq]
    exact min_eq_right (by omega)
  have hB₀split : (X ∩ B₀).ncard + ((univ \ X) ∩ B₀).ncard = k := by
    have hunion : (X ∩ B₀) ∪ ((univ \ X) ∩ B₀) = B₀ := by
      ext i; simp only [mem_union, mem_inter_iff, mem_sdiff, mem_univ, true_and]; tauto
    have hdisj : Disjoint (X ∩ B₀) ((univ \ X) ∩ B₀) :=
      Set.disjoint_left.mpr fun i h1 h2 ↦ h2.1.2 h1.1
    rw [← ncard_union_eq hdisj (X ∩ B₀).toFinite ((univ \ X) ∩ B₀).toFinite, hunion,
      show B₀ = {i : Fin n | i.val < k} from rfl, ncard_lt_eq_min, min_eq_left hkn.le]
  have hXA0 : (X ∩ A₀).ncard = 0 := by omega
  have hCA0 : ((univ \ X) ∩ A₀).ncard = 0 := by omega
  have hXAemp : X ∩ A₀ = ∅ := (ncard_eq_zero (X ∩ A₀).toFinite).mp hXA0
  have hCAemp : (univ \ X) ∩ A₀ = ∅ := (ncard_eq_zero ((univ \ X) ∩ A₀).toFinite).mp hCA0
  let a₀ : Fin n := ⟨k, hkn⟩
  have ha₀ : a₀ ∈ A₀ := by simp [A₀, a₀]
  by_cases haX : a₀ ∈ X
  · exact notMem_empty a₀ (hXAemp ▸ ⟨haX, ha₀⟩)
  · exact notMem_empty a₀ (hCAemp ▸ ⟨⟨mem_univ a₀, haX⟩, ha₀⟩)

/-- For $1 \le k < n$, the base polytope $B(T_{k,n})$ has dimension $n - 1$. -/
theorem minimalMatroid_basePolytopeDim {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).basePolytopeDim = n - 1 := by
  have : (minimalMatroid k n).Connected := minimalMatroid_connected hk hkn
  rw [basePolytopeDim_eq_card_sub_one_of_connected, minimalMatroid_ground, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Basic

/-! ### 2. Ehrhart Lattice-Point Count and Ferroni's Polynomial $D_{k,n}(x)$ -/

section EhrhartFormula

private lemma prod_add_nat_eval (m t : ℕ) :
    (∏ i ∈ Finset.range m, ((t : ℝ) + ((i + 1 : ℕ) : ℝ))) =
      (m.factorial : ℝ) * (((t + m).choose m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have hch : (t + (m + 1)).choose (m + 1) * (m + 1) = (t + (m + 1)) * (t + m).choose m := by
      have := Nat.add_one_mul_choose_eq (t + m) m
      rw [show t + (m + 1) = t + m + 1 by omega]; linarith
    have hchR := congr_arg (Nat.cast (R := ℝ)) hch
    push_cast at hchR ⊢
    nlinarith

private lemma poly_mul_pos_coeffs {p q : ℝ[X]} {d₁ d₂ : ℕ}
    (hpdeg : p.natDegree = d₁) (hqdeg : q.natDegree = d₂)
    (hp : ∀ k ≤ d₁, 0 < p.coeff k) (hq : ∀ k ≤ d₂, 0 < q.coeff k) :
    (p * q).natDegree = d₁ + d₂ ∧ ∀ k ≤ d₁ + d₂, 0 < (p * q).coeff k := by
  have hp0 : p ≠ 0 := fun h0 ↦ by have := hp 0 (Nat.zero_le d₁); simp [h0] at this
  have hq0 : q ≠ 0 := fun h0 ↦ by have := hq 0 (Nat.zero_le d₂); simp [h0] at this
  refine ⟨by rw [Polynomial.natDegree_mul hp0 hq0, hpdeg, hqdeg], fun k hk ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  have hnonneg : ∀ x ∈ Finset.antidiagonal k, 0 ≤ p.coeff x.1 * q.coeff x.2 := fun x _ ↦
    mul_nonneg
      (if h : x.1 ≤ d₁ then (hp x.1 h).le
        else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
      (if h : x.2 ≤ d₂ then (hq x.2 h).le
        else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
  have hmem : (min k d₁, k - min k d₁) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]; exact Nat.add_sub_of_le (min_le_left k d₁)
  exact lt_of_lt_of_le (mul_pos (hp (min k d₁) (min_le_right k d₁)) (hq (k - min k d₁) (by omega)))
    (Finset.single_le_sum hnonneg hmem)

private lemma prod_add_nat_natDegree_and_coeff_pos (m : ℕ) :
    (∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).natDegree = m ∧
    ∀ r ≤ m,
      0 < (∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).coeff r := by
  induction m with
  | zero => exact ⟨by simp, fun r hr ↦ by rw [Nat.le_zero.mp hr]; simp⟩
  | succ m ih =>
    rw [Finset.prod_range_succ]
    refine poly_mul_pos_coeffs ih.1 (Polynomial.natDegree_X_add_C _) ih.2 fun r hr ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
      positivity
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero (by omega)]
      norm_num

private lemma sym_card_eq_choose_add (m s : ℕ) (hm : 1 ≤ m) :
    {u : Fin m → ℕ | ∑ i : Fin m, u i = s}.ncard = (s + (m - 1)).choose (m - 1) := by
  let S : Set (Fin m → ℕ) := {u | ∑ i : Fin m, u i = s}
  let e : Sym (Fin m) s ≃ S :=
    { toFun := fun σ ↦ ⟨fun i ↦ Multiset.count i σ.val, by
        change ∑ i : Fin m, Multiset.count i σ.val = s
        have hsub : σ.val.toFinset ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun x _ hx ↦ Multiset.count_eq_zero.mpr (by simpa using hx)),
          Multiset.toFinset_sum_count_eq, σ.property]⟩
      invFun := fun u ↦ ⟨Finset.univ.sum fun i : Fin m ↦ Multiset.replicate (u.val i) i, by
        rw [Multiset.card_sum]
        simp only [Multiset.card_replicate]
        exact u.property⟩
      left_inv := fun σ ↦ Subtype.ext <| by
        ext i; simp only [Multiset.count_sum', Multiset.count_replicate]
        rw [Finset.sum_eq_single i (fun _ _ hyi ↦ by simp [hyi])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]
        simp
      right_inv := fun u ↦ Subtype.ext <| funext fun i ↦ by
        simp only [Multiset.count_sum', Multiset.count_replicate]
        rw [Finset.sum_eq_single i (fun _ _ hyi ↦ by simp [hyi])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]
        simp }
  change S.ncard = (s + (m - 1)).choose (m - 1)
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin, add_comm m s,
    show s + m - 1 = s + (m - 1) by omega, Nat.choose_symm_add]

/-- Exact lattice-point count of the $t$-th dilate of `minimalMatroid k n` for $1 \le k < n$:
$\mathrm{ehr}(B(T_{k,n}), t) = \sum_{s=0}^{t} \binom{s + n - k - 1}{n - k - 1}
\binom{s + k - 1}{k - 1}$. -/
theorem ehrhartCount_minimalMatroid {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    (minimalMatroid k n).ehrhartCount t =
      ∑ s ∈ Finset.range (t + 1),
        (s + (n - k - 1)).choose (n - k - 1) * (s + (k - 1)).choose (k - 1) := by
  rw [ehrhartCount_eq_card_rankIneq]
  let B₀f : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  let A₀f : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val
  have hB₀card : B₀f.card = k := by
    have hcoe : (B₀f : Set (Fin n)) = {i : Fin n | i.val < k} := by ext i; simp [B₀f]
    rw [← Set.ncard_coe_finset, hcoe, ncard_lt_eq_min, min_eq_left hkn.le]
  let S : Set (Fin n → ℤ) :=
    {z | (∀ i, 0 ≤ z i) ∧ (∑ i : Fin n, z i = (t * (minimalMatroid k n).rank : ℤ)) ∧
      ∀ T : Finset (Fin n), ∑ i ∈ T, z i ≤ (t * (minimalMatroid k n).rk (T : Set (Fin n)) : ℤ)}
  let S' : Set (Fin n → ℤ) :=
    {z | (∀ i, 0 ≤ z i) ∧ (∀ i : Fin n, i.val < k → z i ≤ (t : ℤ)) ∧
      (∑ i : Fin n, z i = (t * k : ℤ)) ∧ (∑ i ∈ A₀f, z i ≤ (t : ℤ))}
  have hSS' : S = S' := by
    ext z
    simp only [S, S', mem_ofPred_eq, minimalMatroid_rank_eq, min_eq_left hkn.le]
    refine ⟨fun ⟨hz0, hsum, hrk⟩ ↦ ⟨hz0, fun i hi ↦ ?_, hsum, ?_⟩,
      fun ⟨hz0, hzle, hsum, hAsum⟩ ↦ ⟨hz0, hsum, fun T ↦ ?_⟩⟩
    · have h1 := hrk {i}
      have hrk1 : (minimalMatroid k n).rk ({i} : Set (Fin n)) = 1 := by
        rw [minimalMatroid_rk_eq]
        have hinterB : ({i} : Set (Fin n)) ∩ {j : Fin n | j.val < k} = {i} := by
          ext j; simp [hi]
        have hinterA : ({i} : Set (Fin n)) ∩ {j : Fin n | k ≤ j.val} = ∅ := by
          ext j; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
            iff_false, not_and]
          rintro rfl; omega
        rw [hinterB, hinterA, ncard_singleton, ncard_empty, min_eq_right (Nat.zero_le 1), add_zero,
          min_eq_right hk]
      simpa [hrk1] using h1
    · have hAne : (A₀f : Set (Fin n)).Nonempty := ⟨⟨k, hkn⟩, by simp [A₀f]⟩
      have hrkA : (minimalMatroid k n).rk (A₀f : Set (Fin n)) = 1 := by
        rw [minimalMatroid_rk_eq]
        have hinterB : (A₀f : Set (Fin n)) ∩ {j : Fin n | j.val < k} = ∅ := by
          ext j; simp only [A₀f, Finset.coe_filter, Finset.mem_univ, true_and, mem_inter_iff,
            mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          omega
        have hinterA : (A₀f : Set (Fin n)) ∩ {j : Fin n | k ≤ j.val} = (A₀f : Set (Fin n)) := by
          ext j; simp [A₀f]
        have hAnc : (A₀f : Set (Fin n)).ncard = n - k := by
          have : (A₀f : Set (Fin n)) = {j : Fin n | k ≤ j.val} := by ext j; simp [A₀f]
          rw [this, ncard_ge_eq_sub]
        rw [hinterB, hinterA, ncard_empty, zero_add, hAnc, min_eq_left (by omega : 1 ≤ n - k),
          min_eq_right hk]
      simpa [hrkA] using hrk A₀f
    · rw [minimalMatroid_rk_eq]
      let TB : Finset (Fin n) := T.filter fun i ↦ i.val < k
      let TA : Finset (Fin n) := T.filter fun i ↦ k ≤ i.val
      have hTsplit : ∑ i ∈ T, z i = ∑ i ∈ TB, z i + ∑ i ∈ TA, z i := by
        have hun : TB ∪ TA = T := by
          ext i; simp only [TB, TA, Finset.mem_union, Finset.mem_filter]
          rcases lt_or_ge i.val k with h | h <;> simp [h]
        have hdisj : Disjoint TB TA := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [TB, TA, Finset.mem_filter] at h1 h2; omega
        rw [← Finset.sum_union hdisj, hun]
      have hTB_nc : ((T : Set (Fin n)) ∩ {i : Fin n | i.val < k}).ncard = TB.card := by
        rw [← Set.ncard_coe_finset TB]
        congr 1; ext i; simp [TB]
      have hTA_nc : ((T : Set (Fin n)) ∩ {i : Fin n | k ≤ i.val}).ncard = TA.card := by
        rw [← Set.ncard_coe_finset TA]
        congr 1; ext i; simp [TA]
      rw [hTB_nc, hTA_nc]
      have hTB_le_k : TB.card ≤ k := by
        rw [← hB₀card]
        exact Finset.card_le_card fun i hi ↦ by
          simp only [TB, Finset.mem_filter, B₀f, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have hTB_sum : ∑ i ∈ TB, z i ≤ (TB.card : ℤ) * (t : ℤ) := by
        calc ∑ i ∈ TB, z i ≤ ∑ _ ∈ TB, (t : ℤ) :=
              Finset.sum_le_sum fun i hi ↦ hzle i (Finset.mem_filter.mp hi).2
          _ = (TB.card : ℤ) * (t : ℤ) := by simp
      by_cases hTA : TA.Nonempty
      · have hTA_pos : 1 ≤ TA.card := Finset.card_pos.mpr hTA
        rw [min_eq_left hTA_pos]
        by_cases hTBk : TB.card + 1 ≤ k
        · rw [min_eq_right hTBk]
          have hTA_sub : TA ⊆ A₀f := fun i hi ↦ by
            simp only [TA, Finset.mem_filter, A₀f, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
          have hTA_sum : ∑ i ∈ TA, z i ≤ (t : ℤ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hTA_sub fun i _ _ ↦ hz0 i).trans hAsum
          push_cast
          nlinarith
        · have hTB_eq : TB.card = k := by omega
          rw [hTB_eq, show min k (k + 1) = k by omega]
          calc ∑ i ∈ T, z i ≤ ∑ i : Fin n, z i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ ↦ hz0 i
            _ = (t * k : ℤ) := hsum
      · rw [Finset.not_nonempty_iff_eq_empty] at hTA
        have hTA0 : TA.card = 0 := by simp [hTA]
        rw [hTA0, min_eq_right (Nat.zero_le 1), add_zero, min_eq_right hTB_le_k, hTsplit, hTA,
          Finset.sum_empty, add_zero]
        nlinarith
  let Fib : Fin (t + 1) → Type := fun s ↦
    {u : Fin (n - k) → ℕ // ∑ j, u j = s.val} × {v : Fin k → ℕ // ∑ j, v j = s.val}
  have hsumA_bij : ∀ f : Fin n → ℤ,
      ∑ j : Fin (n - k), f ⟨k + j.val, by omega⟩ = ∑ i ∈ A₀f, f i := fun f ↦ by
    symm
    refine Finset.sum_nbij'
      (fun i : Fin n ↦ ⟨i.val - k, by have := i.isLt; omega⟩)
      (fun j : Fin (n - k) ↦ ⟨k + j.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by simp [A₀f])
      (fun i hi ↦ Fin.ext (by
        simp only [A₀f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        dsimp only; omega))
      (fun j _ ↦ Fin.ext (by simp))
      (fun i hi ↦ by
        simp only [A₀f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        congr 1; exact Fin.ext (by dsimp only; omega))
  have hsumB_bij : ∀ f : Fin n → ℤ,
      ∑ i ∈ B₀f, f i = ∑ j : Fin k, f ⟨j.val, by omega⟩ := fun f ↦
    Finset.sum_nbij'
      (fun i : Fin n ↦ if h : i.val < k then (⟨i.val, h⟩ : Fin k) else ⟨0, hk⟩)
      (fun j : Fin k ↦ ⟨j.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by simp [B₀f])
      (fun i hi ↦ Fin.ext (by
        simp only [B₀f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]))
      (fun j _ ↦ Fin.ext (by simp))
      (fun i hi ↦ by
        simp only [B₀f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi])
  have hpartBA : (Finset.univ : Finset (Fin n)) = B₀f ∪ A₀f := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, B₀f, A₀f, Finset.mem_filter,
      true_and, true_iff]
    omega
  have hdisjBA : Disjoint B₀f A₀f := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [B₀f, A₀f, Finset.mem_filter] at h1 h2; omega
  have hsigma_ext : ∀ {s₁ s₂ : Fin (t + 1)}
      {u₁ : {u : Fin (n - k) → ℕ // ∑ j, u j = s₁.val}}
      {v₁ : {v : Fin k → ℕ // ∑ j, v j = s₁.val}}
      {u₂ : {u : Fin (n - k) → ℕ // ∑ j, u j = s₂.val}}
      {v₂ : {v : Fin k → ℕ // ∑ j, v j = s₂.val}},
      s₁ = s₂ → (∀ j, u₁.val j = u₂.val j) → (∀ j, v₁.val j = v₂.val j) →
      (⟨s₁, u₁, v₁⟩ : (s : Fin (t + 1)) × Fib s) = ⟨s₂, u₂, v₂⟩ := by
    rintro s₁ s₂ ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩ ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩ rfl h1 h2
    congr 1
    exact Prod.ext (Subtype.ext (funext h1)) (Subtype.ext (funext h2))
  let e : S' ≃ (s : Fin (t + 1)) × Fib s :=
    { toFun := fun z ↦ by
        have hz := z.property
        have hAsum0 : 0 ≤ ∑ i ∈ A₀f, z.val i := Finset.sum_nonneg fun i _ ↦ hz.1 i
        let sNat : ℕ := (∑ i ∈ A₀f, z.val i).toNat
        have hs_le : sNat ≤ t := by
          have := hz.2.2.2
          omega
        refine ⟨⟨sNat, Nat.lt_succ_of_le hs_le⟩,
          ⟨fun j ↦ (z.val ⟨k + j.val, by omega⟩).toNat, ?_⟩,
          ⟨fun j ↦ (t : ℤ).toNat - (z.val ⟨j.val, by omega⟩).toNat, ?_⟩⟩
        · have hA_int : (∑ j : Fin (n - k), ((z.val ⟨k + j.val, by omega⟩).toNat : ℤ)) =
              ∑ i ∈ A₀f, z.val i := by
            rw [← hsumA_bij z.val]
            refine Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hz.1 _)
          exact Nat.cast_injective (R := ℤ) (by
            dsimp only [sNat]
            rw [Nat.cast_sum, hA_int, Int.toNat_of_nonneg hAsum0])
        · have hB_int : ∑ j : Fin k, z.val ⟨j.val, by omega⟩ =
            (k * t : ℤ) - ∑ i ∈ A₀f, z.val i := by
            have htot : ∑ i : Fin n, z.val i =
                ∑ j : Fin k, z.val ⟨j.val, by omega⟩ + ∑ i ∈ A₀f, z.val i := by
              rw [hpartBA, Finset.sum_union hdisjBA, hsumB_bij]
            have := hz.2.2.1
            linarith
          have hB_nat : ∑ j : Fin k, (t - (z.val ⟨j.val, by omega⟩).toNat) = sNat := by
            have hle_j : ∀ j : Fin k, (z.val ⟨j.val, by omega⟩).toNat ≤ t := fun j ↦ by
              have := hz.2.1 ⟨j.val, by omega⟩ j.isLt
              have := hz.1 ⟨j.val, by omega⟩
              omega
            have hcast : ∀ j : Fin k, ((t - (z.val ⟨j.val, by omega⟩).toNat : ℕ) : ℤ) =
                (t : ℤ) - z.val ⟨j.val, by omega⟩ := fun j ↦ by
              rw [Nat.cast_sub (hle_j j), Int.toNat_of_nonneg (hz.1 _)]
            exact Nat.cast_injective (R := ℤ) (by
              dsimp only [sNat]
              rw [Nat.cast_sum, Finset.sum_congr rfl fun j _ ↦ hcast j, Finset.sum_sub_distrib,
                Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hB_int,
                Int.toNat_of_nonneg hAsum0]
              ring)
          simpa using hB_nat
      invFun := fun ⟨s, u, v⟩ ↦
        ⟨fun i ↦ if hi : i.val < k then (t : ℤ) - (v.val ⟨i.val, hi⟩ : ℤ)
          else (u.val ⟨i.val - k, by have := i.isLt; omega⟩ : ℤ), by
          refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
          · by_cases hi : i.val < k
            · have hv : v.val ⟨i.val, hi⟩ ≤ s.val :=
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ _)).trans_eq v.property
              have hst : s.val ≤ t := Nat.lt_succ_iff.mp s.isLt
              simp only [hi, ↓reduceDIte]
              omega
            · simp [hi]
          · simp only [hi, ↓reduceDIte]
            omega
          · rw [hpartBA, Finset.sum_union hdisjBA]
            have hsumB : ∑ i ∈ B₀f, (if hi : i.val < k then (t : ℤ) - (v.val ⟨i.val, hi⟩ : ℤ)
                else (u.val ⟨i.val - k, by have := i.isLt; omega⟩ : ℤ)) =
                (k * t : ℤ) - (s.val : ℤ) := by
              rw [hsumB_bij]
              have hB1 : ∑ j : Fin k, (if hi : (⟨j.val, by omega⟩ : Fin n).val < k then
                  (t : ℤ) - (v.val ⟨(⟨j.val, by omega⟩ : Fin n).val, hi⟩ : ℤ)
                  else (u.val ⟨(⟨j.val, by omega⟩ : Fin n).val - k, by omega⟩ : ℤ)) =
                  ∑ j : Fin k, ((t : ℤ) - (v.val j : ℤ)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp [j.isLt]
              rw [hB1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                ← Nat.cast_sum, v.property]
            have hsumA : ∑ i ∈ A₀f, (if hi : i.val < k then (t : ℤ) - (v.val ⟨i.val, hi⟩ : ℤ)
                else (u.val ⟨i.val - k, by have := i.isLt; omega⟩ : ℤ)) = (s.val : ℤ) := by
              rw [← hsumA_bij]
              have hA1 : ∑ j : Fin (n - k), (if hi : (⟨k + j.val, by omega⟩ : Fin n).val < k then
                  (t : ℤ) - (v.val ⟨(⟨k + j.val, by omega⟩ : Fin n).val, hi⟩ : ℤ)
                  else (u.val ⟨(⟨k + j.val, by omega⟩ : Fin n).val - k, by omega⟩ : ℤ)) =
                  ∑ j : Fin (n - k), (u.val j : ℤ) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hnot : ¬ (k + j.val < k) := by omega
                simp [hnot]
              rw [hA1, ← Nat.cast_sum, u.property]
            rw [hsumB, hsumA]; ring
          · rw [← hsumA_bij]
            have hA1 : ∑ j : Fin (n - k), (if hi : (⟨k + j.val, by omega⟩ : Fin n).val < k then
                (t : ℤ) - (v.val ⟨(⟨k + j.val, by omega⟩ : Fin n).val, hi⟩ : ℤ)
                else (u.val ⟨(⟨k + j.val, by omega⟩ : Fin n).val - k, by omega⟩ : ℤ)) =
                ∑ j : Fin (n - k), (u.val j : ℤ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hnot : ¬ (k + j.val < k) := by omega
              simp [hnot]
            rw [hA1, ← Nat.cast_sum, u.property]
            exact_mod_cast Nat.lt_succ_iff.mp s.isLt⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
        have hz := z.property
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          have heq : (⟨(⟨i.val, hi⟩ : Fin k).val, by omega⟩ : Fin n) = i := Fin.ext rfl
          rw [heq]
          have hv : (t : ℤ) - z.val i ≥ 0 := by have := hz.2.1 i hi; omega
          have h1 := hz.1 i
          omega
        · simp only [hi, ↓reduceDIte]
          have heq : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
          rw [heq]
          exact Int.toNat_of_nonneg (hz.1 i)
      right_inv := fun ⟨s, u, v⟩ ↦ by
        have hAsum : ∑ i ∈ A₀f,
            (if hi : i.val < k then (t : ℤ) - (v.val ⟨i.val, hi⟩ : ℤ)
              else (u.val ⟨i.val - k, by have := i.isLt; omega⟩ : ℤ)) = (s.val : ℤ) := by
          rw [← hsumA_bij]
          have hA2 : ∑ j : Fin (n - k), (if hi : (⟨k + j.val, by omega⟩ : Fin n).val < k then
              (t : ℤ) - (v.val ⟨(⟨k + j.val, by omega⟩ : Fin n).val, hi⟩ : ℤ)
              else (u.val ⟨(⟨k + j.val, by omega⟩ : Fin n).val - k, by omega⟩ : ℤ)) =
              ∑ j : Fin (n - k), (u.val j : ℤ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hnot : ¬ (k + j.val < k) := by omega
            simp [hnot]
          rw [hA2, ← Nat.cast_sum, u.property]
        have hs_eq : (∑ i ∈ A₀f, (if hi : i.val < k then (t : ℤ) - (v.val ⟨i.val, hi⟩ : ℤ)
            else (u.val ⟨i.val - k, by have := i.isLt; omega⟩ : ℤ))).toNat = s.val := by
          rw [hAsum]; simp
        refine hsigma_ext (Fin.ext hs_eq) (fun j ↦ ?_) (fun j ↦ ?_)
        · have hnot : ¬ (k + j.val < k) := by omega
          simp [hnot, Int.toNat_natCast]
        · have hv : v.val j ≤ t :=
            ((Finset.single_le_sum (f := v.val) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ j)).trans_eq v.property).trans (Nat.lt_succ_iff.mp s.isLt)
          simp; omega }
  have hncard_S : S'.ncard =
      ∑ s ∈ Finset.range (t + 1),
        (s + (n - k - 1)).choose (n - k - 1) * (s + (k - 1)).choose (k - 1) := by
    have hfinU : ∀ s : ℕ, Finite {u : Fin (n - k) → ℕ // ∑ j, u j = s} := fun s ↦ by
      change Finite ({u : Fin (n - k) → ℕ | ∑ j, u j = s} : Set (Fin (n - k) → ℕ))
      refine Set.finite_of_ncard_ne_zero ?_
      rw [sym_card_eq_choose_add (n - k) s (by omega)]
      exact (Nat.choose_pos (by omega)).ne'
    have hfinV : ∀ s : ℕ, Finite {v : Fin k → ℕ // ∑ j, v j = s} := fun s ↦ by
      change Finite ({v : Fin k → ℕ | ∑ j, v j = s} : Set (Fin k → ℕ))
      refine Set.finite_of_ncard_ne_zero ?_
      rw [sym_card_eq_choose_add k s hk]
      exact (Nat.choose_pos (by omega)).ne'
    have hfinFib : ∀ s : Fin (t + 1), Finite (Fib s) := fun s ↦ by
      have : Finite {u : Fin (n - k) → ℕ // ∑ j, u j = s.val} := hfinU s.val
      have : Finite {v : Fin k → ℕ // ∑ j, v j = s.val} := hfinV s.val
      dsimp only [Fib]
      infer_instance
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, @Nat.card_sigma _ Fib _ hfinFib]
    have hprod_card : ∀ s : Fin (t + 1), Nat.card (Fib s) =
        Nat.card {u : Fin (n - k) → ℕ // ∑ j, u j = s.val} *
          Nat.card {v : Fin k → ℕ // ∑ j, v j = s.val} := fun s ↦ Nat.card_prod _ _
    simp_rw [hprod_card]
    rw [Fin.sum_univ_eq_sum_range (fun s ↦
      Nat.card {u : Fin (n - k) → ℕ // ∑ j, u j = s} *
        Nat.card {v : Fin k → ℕ // ∑ j, v j = s}) (t + 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hU : Nat.card {u : Fin (n - k) → ℕ // ∑ j, u j = s} =
        ({u : Fin (n - k) → ℕ | ∑ j, u j = s} : Set (Fin (n - k) → ℕ)).ncard :=
      Nat.card_coe_set_eq {u : Fin (n - k) → ℕ | ∑ j, u j = s}
    have hV : Nat.card {v : Fin k → ℕ // ∑ j, v j = s} =
        ({v : Fin k → ℕ | ∑ j, v j = s} : Set (Fin k → ℕ)).ncard :=
      Nat.card_coe_set_eq {v : Fin k → ℕ | ∑ j, v j = s}
    rw [hU, hV, sym_card_eq_choose_add (n - k) s (by omega), sym_card_eq_choose_add k s hk]
  change S.ncard = _
  rw [hSS', hncard_S]

private lemma sum_range_choose_add_left (m r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (m + j).choose j = (m + r + 1).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show m + (r + 1) = m + r + 1 by omega]
    rw [Nat.choose_succ_succ' (m + r + 1) r, add_comm]

private lemma binom_sum_ferroni_diff (t m r : ℕ) :
    (t + m + 2).choose (m + 1) *
        ∑ j ∈ Finset.range (r + 1), (m + j).choose j * (t + 1 + j).choose j =
      (t + m + 1).choose (m + 1) *
          ∑ j ∈ Finset.range (r + 1), (m + j).choose j * (t + j).choose j +
        (m + r + 1).choose r * (t + 1 + m).choose m * (t + 1 + r).choose r := by
  induction r with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.mul_one]
    rw [show t + m + 2 = (t + m + 1) + 1 by omega, show t + 1 + m = t + m + 1 by omega,
      Nat.choose_succ_succ' (t + m + 1) m]
    ring
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    conv_rhs => rw [Finset.sum_range_succ, mul_add]
    have hstep :
        (m + r + 1).choose r * (t + 1 + m).choose m * (t + 1 + r).choose r +
          (t + m + 2).choose (m + 1) *
            ((m + (r + 1)).choose (r + 1) * (t + 1 + (r + 1)).choose (r + 1)) =
        (t + m + 1).choose (m + 1) *
            ((m + (r + 1)).choose (r + 1) * (t + (r + 1)).choose (r + 1)) +
          (m + (r + 1) + 1).choose (r + 1) * (t + 1 + m).choose m *
            (t + 1 + (r + 1)).choose (r + 1) := by
      have hpos : 0 < (m + 1) * (r + 1) * (r + 1) := by positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have hA1 : (t + m + 1).choose (m + 1) * (m + 1) = (t + m + 1).choose m * (t + 1) := by
        simpa [show t + m + 1 - m = t + 1 by omega] using Nat.choose_succ_right_eq (t + m + 1) m
      have hA2 : (t + m + 2).choose (m + 1) * (m + 1) = (t + m + 2) * (t + m + 1).choose m := by
        simpa using (Nat.add_one_mul_choose_eq (t + m + 1) m).symm
      have hB1 : (m + r + 1).choose (r + 1) * (r + 1) = (m + r + 1).choose r * (m + 1) := by
        simpa [show m + r + 1 - r = m + 1 by omega] using Nat.choose_succ_right_eq (m + r + 1) r
      have hB2 : (m + r + 2).choose (r + 1) * (r + 1) = (m + r + 2) * (m + r + 1).choose r := by
        simpa using (Nat.add_one_mul_choose_eq (m + r + 1) r).symm
      have hC1 : (t + r + 2).choose (r + 1) = (t + r + 1).choose r + (t + r + 1).choose (r + 1) :=
        Nat.choose_succ_succ' (t + r + 1) r
      have hC2 : (t + r + 1).choose (r + 1) * (r + 1) = (t + r + 1).choose r * (t + 1) := by
        simpa [show t + r + 1 - r = t + 1 by omega] using Nat.choose_succ_right_eq (t + r + 1) r
      rw [show t + 1 + m = t + m + 1 by omega, show t + 1 + r = t + r + 1 by omega,
        show m + (r + 1) = m + r + 1 by omega, show t + 1 + (r + 1) = t + r + 2 by omega,
        show t + (r + 1) = t + r + 1 by omega, show m + r + 1 + 1 = m + r + 2 by omega]
      calc
        ((m + r + 1).choose r * (t + m + 1).choose m * (t + r + 1).choose r +
            (t + m + 2).choose (m + 1) *
              ((m + r + 1).choose (r + 1) * (t + r + 2).choose (r + 1))) *
              ((m + 1) * (r + 1) * (r + 1))
            = (m + r + 1).choose r * (t + m + 1).choose m * (t + r + 1).choose r *
                ((m + 1) * (r + 1) * (r + 1)) +
              ((t + m + 2).choose (m + 1) * (m + 1)) * ((m + r + 1).choose (r + 1) * (r + 1)) *
                (((t + r + 1).choose r + (t + r + 1).choose (r + 1)) * (r + 1)) := by
              rw [hC1]; ring
        _ = (m + r + 1).choose r * (t + m + 1).choose m * (t + r + 1).choose r *
              ((m + 1) * (r + 1) * (r + 1)) +
            ((t + m + 2) * (t + m + 1).choose m) * ((m + r + 1).choose r * (m + 1)) *
              ((t + r + 1).choose r * (r + 1) + (t + r + 1).choose r * (t + 1)) := by
            rw [hA2, hB1, add_mul ((t + r + 1).choose r) ((t + r + 1).choose (r + 1)) (r + 1), hC2]
        _ = ((t + m + 1).choose m * (t + 1)) * ((m + r + 1).choose r * (m + 1)) *
              ((t + r + 1).choose r * (t + 1)) +
            ((m + r + 2) * (m + r + 1).choose r) * ((t + m + 1).choose m * (m + 1)) *
              (((t + r + 1).choose r * (r + 1)) + ((t + r + 1).choose r * (t + 1))) := by ring
        _ = ((t + m + 1).choose (m + 1) * (m + 1)) * ((m + r + 1).choose (r + 1) * (r + 1)) *
              ((t + r + 1).choose (r + 1) * (r + 1)) +
            ((m + r + 2).choose (r + 1) * (r + 1)) * ((t + m + 1).choose m * (m + 1)) *
              (((t + r + 1).choose r + (t + r + 1).choose (r + 1)) * (r + 1)) := by
            rw [← hA1, ← hB1, ← hC2, ← hB2,
              add_mul ((t + r + 1).choose r) ((t + r + 1).choose (r + 1)) (r + 1), hC2]
        _ = ((t + m + 1).choose (m + 1) *
                ((m + r + 1).choose (r + 1) * (t + r + 1).choose (r + 1)) +
              (m + r + 2).choose (r + 1) * (t + m + 1).choose m * (t + r + 2).choose (r + 1)) *
                ((m + 1) * (r + 1) * (r + 1)) := by
            rw [← hC1]; ring
    linarith

private lemma binom_sum_ferroni_id (m r t : ℕ) :
    (m + r + 1).choose r * ∑ s ∈ Finset.range (t + 1), (s + m).choose m * (s + r).choose r =
      (t + m + 1).choose (m + 1) *
        ∑ j ∈ Finset.range (r + 1), (m + j).choose j * (t + j).choose j := by
  induction t with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add, Nat.choose_self, Nat.mul_one,
      Nat.one_mul]
    exact (sum_range_choose_add_left m r).symm
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      show (t + 1) + m + 1 = t + m + 2 by omega]
    have hdiff := (binom_sum_ferroni_diff t m r).symm
    linarith

/-- Ferroni's Ehrhart polynomial $D_{k,n}(x)$ of the base polytope of `minimalMatroid k n`:
$D_{k,n}(x) = \frac{1}{\binom{n-1}{k-1}} \binom{x + n - k}{n - k}
\sum_{j=0}^{k-1} \binom{n - k - 1 + j}{j} \binom{x + j}{j}$. -/
noncomputable def ferroniMinimalPoly (k n : ℕ) : ℝ[X] :=
  Polynomial.C (((n - 1).choose (k - 1) : ℝ)⁻¹) *
    ((Polynomial.C (((n - k).factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range (n - k), (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))) *
      ∑ j ∈ Finset.range k,
        Polynomial.C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
          ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ)))

/-- Definitional characterization of `Matroid.ferroniMinimalPoly`. -/
lemma ferroniMinimalPoly_def (k n : ℕ) :
    ferroniMinimalPoly k n =
      Polynomial.C (((n - 1).choose (k - 1) : ℝ)⁻¹) *
        ((Polynomial.C (((n - k).factorial : ℝ)⁻¹) *
            ∏ i ∈ Finset.range (n - k), (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))) *
          ∑ j ∈ Finset.range k,
            Polynomial.C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
              ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))) := by rfl

/-- Evaluation of `ferroniMinimalPoly k n` at `t : ℕ` equals `(minimalMatroid k n).ehrhartCount t`
for all $1 \le k < n$. -/
theorem isEhrhartPoly_ferroniMinimalPoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsEhrhartPoly (ferroniMinimalPoly k n) := by
  intro t
  rw [ferroniMinimalPoly_def, ehrhartCount_minimalMatroid hk hkn t]
  push_cast
  have hden1 : ((n - 1).choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k - 1 ≤ n - 1)).ne'
  have hden2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hid := congr_arg (Nat.cast (R := ℝ)) (binom_sum_ferroni_id (n - k - 1) (k - 1) t)
  push_cast at hid
  rw [show n - k - 1 + (k - 1) + 1 = n - 1 by omega,
    show t + (n - k - 1) + 1 = t + (n - k) by omega,
    show n - k - 1 + 1 = n - k by omega,
    show k - 1 + 1 = k by omega] at hid
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  have hprod_eval : ∀ m : ℕ, (∏ x ∈ Finset.range m, ((t : ℝ) + ((x : ℝ) + 1))) =
      (m.factorial : ℝ) * (((t + m).choose m : ℕ) : ℝ) := fun m ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using prod_add_nat_eval m t
  simp_rw [hprod_eval]
  have hsum : ∑ j ∈ Finset.range k,
      ((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹ *
        ((j.factorial : ℝ) * ((t + j).choose j : ℝ)) =
      ∑ j ∈ Finset.range k, ((n - k - 1 + j).choose j : ℝ) * ((t + j).choose j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hjf]
  rw [hsum]
  calc (((n - 1).choose (k - 1) : ℝ)⁻¹ *
        (((n - k).factorial : ℝ)⁻¹ *
            (((n - k).factorial : ℝ) * ((t + (n - k)).choose (n - k) : ℝ)) *
          ∑ j ∈ Finset.range k, ((n - k - 1 + j).choose j : ℝ) * ((t + j).choose j : ℝ)))
      = ((n - 1).choose (k - 1) : ℝ)⁻¹ *
          (((t + (n - k)).choose (n - k) : ℝ) *
            ∑ j ∈ Finset.range k, ((n - k - 1 + j).choose j : ℝ) * ((t + j).choose j : ℝ)) := by
          field_simp [hden2]
    _ = ((n - 1).choose (k - 1) : ℝ)⁻¹ *
          (((n - 1).choose (k - 1) : ℝ) *
            ∑ s ∈ Finset.range (t + 1),
              ((s + (n - k - 1)).choose (n - k - 1) : ℝ) * ((s + (k - 1)).choose (k - 1) : ℝ)) := by
          rw [hid]
    _ = ∑ s ∈ Finset.range (t + 1),
          ((s + (n - k - 1)).choose (n - k - 1) : ℝ) * ((s + (k - 1)).choose (k - 1) : ℝ) := by
          field_simp [hden1]

private lemma sum_ferroni_deg_and_pos {k n : ℕ} (hk : 1 ≤ k) :
    let S : ℝ[X] := ∑ j ∈ Finset.range k,
      Polynomial.C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))
    S.natDegree = k - 1 ∧ ∀ r ≤ k - 1, 0 < S.coeff r := by
  intro S
  have hterm_deg : ∀ j ∈ Finset.range k,
      (Polynomial.C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).natDegree ≤
          k - 1 := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((prod_add_nat_natDegree_and_coeff_pos j).1.le.trans (by omega))
  have hS_deg_le : S.natDegree ≤ k - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg
  have hcoeff_pos : ∀ r ≤ k - 1, 0 < S.coeff r := by
    intro r hr
    rw [Polynomial.finsetSum_coeff]
    have hnonneg : ∀ j ∈ Finset.range k, 0 ≤
        (Polynomial.C (((n - k - 1 + j).choose j : ℝ) * (j.factorial : ℝ)⁻¹) *
          ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).coeff r := by
      intro j _
      rw [Polynomial.coeff_C_mul]
      refine mul_nonneg (by positivity) ?_
      by_cases hrj : r ≤ j
      · exact ((prod_add_nat_natDegree_and_coeff_pos j).2 r hrj).le
      · have hdegj := (prod_add_nat_natDegree_and_coeff_pos j).1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have htop_mem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have htop_pos : 0 <
        (Polynomial.C (((n - k - 1 + (k - 1)).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)⁻¹) *
          ∏ i ∈ Finset.range (k - 1),
            (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).coeff r := by
      rw [Polynomial.coeff_C_mul]
      have hc1 : 0 < ((n - k - 1 + (k - 1)).choose (k - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hc2 : 0 < (((k - 1).factorial : ℝ)⁻¹) := by positivity
      exact mul_pos (mul_pos hc1 hc2) ((prod_add_nat_natDegree_and_coeff_pos (k - 1)).2 r hr)
    exact lt_of_lt_of_le htop_pos (Finset.single_le_sum hnonneg htop_mem)
  refine ⟨le_antisymm hS_deg_le (Polynomial.le_natDegree_of_ne_zero ?_), hcoeff_pos⟩
  exact (hcoeff_pos (k - 1) le_rfl).ne'

/-- Degree of `ferroniMinimalPoly k n` for $1 \le k < n$: `n - 1`. -/
theorem natDegree_ferroniMinimalPoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (ferroniMinimalPoly k n).natDegree = n - 1 := by
  have hc0 : (((n - 1).choose (k - 1) : ℝ)⁻¹) ≠ 0 := by
    have := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    positivity
  have hQdeg : (Polynomial.C (((n - k).factorial : ℝ)⁻¹) *
      ∏ i ∈ Finset.range (n - k), (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).natDegree =
      n - k := by
    have hqf : (((n - k).factorial : ℝ)⁻¹) ≠ 0 := by positivity
    rw [Polynomial.natDegree_C_mul hqf, (prod_add_nat_natDegree_and_coeff_pos (n - k)).1]
  have hQpos : ∀ r ≤ n - k,
      0 < (Polynomial.C (((n - k).factorial : ℝ)⁻¹) *
        ∏ i ∈ Finset.range (n - k), (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).coeff r := by
    intro r hr
    rw [Polynomial.coeff_C_mul]
    exact mul_pos (by positivity) ((prod_add_nat_natDegree_and_coeff_pos (n - k)).2 r hr)
  have hS := sum_ferroni_deg_and_pos (n := n) hk
  have hprod := poly_mul_pos_coeffs hQdeg hS.1 hQpos hS.2
  rw [ferroniMinimalPoly_def, Polynomial.natDegree_C_mul hc0, hprod.1]
  omega

/-- Strict positivity of every monomial coefficient of `ferroniMinimalPoly k n` up to `n - 1`. -/
theorem coeff_pos_ferroniMinimalPoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {r : ℕ} (hr : r ≤ n - 1) :
    0 < (ferroniMinimalPoly k n).coeff r := by
  have hcpos : 0 < (((n - 1).choose (k - 1) : ℝ)⁻¹) := by
    have := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    positivity
  have hQdeg : (Polynomial.C (((n - k).factorial : ℝ)⁻¹) *
      ∏ i ∈ Finset.range (n - k), (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))).natDegree =
      n - k := by
    have hqf : (((n - k).factorial : ℝ)⁻¹) ≠ 0 := by positivity
    rw [Polynomial.natDegree_C_mul hqf, (prod_add_nat_natDegree_and_coeff_pos (n - k)).1]
  have hQpos : ∀ i ≤ n - k,
      0 < (Polynomial.C (((n - k).factorial : ℝ)⁻¹) *
        ∏ j ∈ Finset.range (n - k), (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).coeff i := by
    intro i hi
    rw [Polynomial.coeff_C_mul]
    exact mul_pos (by positivity) ((prod_add_nat_natDegree_and_coeff_pos (n - k)).2 i hi)
  have hS := sum_ferroni_deg_and_pos (n := n) hk
  have hprod := poly_mul_pos_coeffs hQdeg hS.1 hQpos hS.2
  rw [ferroniMinimalPoly_def, Polynomial.coeff_C_mul]
  exact mul_pos hcpos (hprod.2 r (by omega))

/-- For all $1 \le k < n$, the minimal matroid `minimalMatroid k n` is Ehrhart positive. -/
theorem isEhrhartPositive_minimalMatroid {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsEhrhartPositive := by
  refine ⟨ferroniMinimalPoly k n, isEhrhartPoly_ferroniMinimalPoly hk hkn, ?_, fun r hr ↦ ?_⟩
  · rw [natDegree_ferroniMinimalPoly hk hkn, minimalMatroid_basePolytopeDim hk hkn]
  · rw [minimalMatroid_basePolytopeDim hk hkn] at hr
    exact coeff_pos_ferroniMinimalPoly hk hkn hr

/-- For all $1 \le k < n$, the $m$-index of `minimalMatroid k n` is strictly positive. -/
theorem mIndex_pos_minimalMatroid {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    0 < (minimalMatroid k n).mIndex :=
  mIndex_pos_of_isEhrhartPositive (isEhrhartPositive_minimalMatroid hk hkn)

/-- For all $1 \le k < n$, the `(minimalMatroid k n).mIndex`-th dilate of `minimalMatroid k n`
is magic positive. -/
theorem isDilateMagicPositive_mIndex_minimalMatroid {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsDilateMagicPositive (minimalMatroid k n).mIndex :=
  isDilateMagicPositive_mIndex (isEhrhartPositive_minimalMatroid hk hkn)

end EhrhartFormula

/-! ### 3. Konoike's Minimal Matroid $m$-Index Conjecture and Witnesses -/

section ConjectureAndWitnesses

/-- Konoike's minimal matroid $m$-index conjecture: for all $1 \le k \le \lfloor n / 2 \rfloor$,
$m\text{-index}(B(T_{k,n})) = n - k$. -/
def MinimalMatroidMIndexConjecture : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k ≤ n / 2 → (minimalMatroid k n).mIndex = n - k

/-- Definitional characterization of `Matroid.MinimalMatroidMIndexConjecture`. -/
lemma minimalMatroidMIndexConjecture_def :
    MinimalMatroidMIndexConjecture =
      (∀ k n : ℕ, 1 ≤ k → k ≤ n / 2 → (minimalMatroid k n).mIndex = n - k) := by rfl

lemma minimalMatroidMIndexConjecture_iff :
    MinimalMatroidMIndexConjecture ↔
      ∀ k n : ℕ, 1 ≤ k → k ≤ n / 2 → (minimalMatroid k n).mIndex = n - k := by exact Iff.rfl

/-- Non-vacuity and sharpness witnesses on $T_{1,3}$ and $T_{2,3}$:
both are connected $3$-element minimal matroids of base-polytope dimension $2$ with $3$ bases,
Ehrhart positivity, and $m$-index $2$ (confirming the conjecture at $(k, n) = (1, 3)$ and
witnessing sharpness at $(k, n) = (2, 3)$ where the $(n - k)$-th dilate $1$ fails). -/
theorem minimalMatroid_witnesses :
    (minimalMatroid 1 3).Connected ∧
    (minimalMatroid 1 3).rank = 1 ∧
    (minimalMatroid 1 3).basePolytopeDim = 2 ∧
    {B : Set (Fin 3) | (minimalMatroid 1 3).IsBase B}.ncard = 3 ∧
    (minimalMatroid 1 3).IsEhrhartPositive ∧
    (minimalMatroid 1 3).mIndex = 2 ∧
    (minimalMatroid 2 3).Connected ∧
    (minimalMatroid 2 3).rank = 2 ∧
    (minimalMatroid 2 3).basePolytopeDim = 2 ∧
    {B : Set (Fin 3) | (minimalMatroid 2 3).IsBase B}.ncard = 3 ∧
    ¬ (minimalMatroid 2 3).IsDilateMagicPositive 1 ∧
    (minimalMatroid 2 3).mIndex = 2 := by
  have h13_ehr := isEhrhartPoly_ferroniMinimalPoly (k := 1) (n := 3) le_rfl (by omega)
  have h23_ehr := isEhrhartPoly_ferroniMinimalPoly (k := 2) (n := 3) (by omega) (by omega)
  let p13 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * ((Polynomial.X + 1) * (Polynomial.X + 2))
  have hp13_magic : p13 =
      Polynomial.magicBasis ℝ 2 0 - Polynomial.C (1 / 2 : ℝ) * Polynomial.magicBasis ℝ 2 1 := by
    simp only [p13, Polynomial.magicBasis_def, pow_zero, one_mul, pow_one, Nat.sub_zero,
      show (2 : ℕ) - 1 = 1 by decide]
    have hfact : (Polynomial.X + 1 : ℝ[X]) * (Polynomial.X + 2) =
        Polynomial.C (2 : ℝ) * (Polynomial.X + 1) ^ 2 - Polynomial.X * (Polynomial.X + 1) := by
      rw [show (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 by rfl]
      ring
    rw [hfact, mul_sub, ← mul_assoc, ← Polynomial.C_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Polynomial.C_1, one_mul]
  have hp13_two_magic : p13.comp (Polynomial.C ((2 : ℕ) : ℝ) * Polynomial.X) =
      Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1 := by
    dsimp only [p13]
    rw [show (2 : ℝ[X]) = Polynomial.C 2 by rfl]
    simp only [Polynomial.magicBasis_def, pow_zero, one_mul, pow_one, Nat.sub_zero,
      show (2 : ℕ) - 1 = 1 by decide, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Nat.cast_ofNat]
    have hfact : (Polynomial.C (2 : ℝ) * Polynomial.X + 1) *
        (Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (2 : ℝ)) =
        Polynomial.C (2 : ℝ) * ((Polynomial.X + 1) ^ 2 + Polynomial.X * (Polynomial.X + 1)) := by
      rw [show (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 by rfl]
      ring
    rw [hfact, ← mul_assoc, ← Polynomial.C_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Polynomial.C_1, one_mul]
  have h13_eq_p13 : ferroniMinimalPoly 1 3 = p13 := by
    rw [ferroniMinimalPoly_def]
    simp only [show (3 : ℕ) - 1 = 2 by decide, show (1 : ℕ) - 1 = 0 by decide,
      Nat.choose_zero_right, Nat.cast_one, inv_one, Polynomial.C_1, one_mul,
      show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.sum_range_one, Nat.add_zero, Nat.factorial_zero, mul_one,
      Nat.zero_add, show (1 : ℕ) + 1 = 2 by decide, p13]
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
      show (Polynomial.C 2 : ℝ[X]) = 2 by rfl]
  have h23_eq_p13 : ferroniMinimalPoly 2 3 = p13 := by
    rw [ferroniMinimalPoly_def]
    simp only [show (3 : ℕ) - 2 = 1 by decide, show (3 : ℕ) - 1 = 2 by decide,
      show (2 : ℕ).choose 1 = 2 by decide,
      Nat.factorial_one, Nat.cast_one, inv_one, Polynomial.C_1, one_mul,
      Finset.prod_range_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (1 : ℕ) - 1 = 0 by decide, Nat.choose_self, Nat.factorial_zero, mul_one,
      Finset.prod_range_zero, Nat.cast_ofNat, p13]
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
    ring
  have h13_poly : ferroniMinimalPoly 1 3 =
      Polynomial.magicBasis ℝ 2 0 - Polynomial.C (1 / 2 : ℝ) * Polynomial.magicBasis ℝ 2 1 :=
    h13_eq_p13.trans hp13_magic
  have h23_poly : ferroniMinimalPoly 2 3 =
      Polynomial.magicBasis ℝ 2 0 - Polynomial.C (1 / 2 : ℝ) * Polynomial.magicBasis ℝ 2 1 :=
    h23_eq_p13.trans hp13_magic
  have h13_deg : (ferroniMinimalPoly 1 3).natDegree = 2 :=
    natDegree_ferroniMinimalPoly (k := 1) (n := 3) le_rfl (by omega)
  have h23_deg : (ferroniMinimalPoly 2 3).natDegree = 2 :=
    natDegree_ferroniMinimalPoly (k := 2) (n := 3) (by omega) (by omega)
  have hpos2 : (Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1).IsMagicPositiveAt 2 :=
    (Polynomial.isMagicPositiveAt_magicBasis (by omega)).add
      (Polynomial.isMagicPositiveAt_magicBasis (by omega))
  have hdeg2 : (Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1).natDegree = 2 := by
    have hpos2_deg :
        (Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1).natDegree ≤ 2 :=
      ((Polynomial.isMagicPositiveAt_def _ 2).mp hpos2).1
    refine le_antisymm hpos2_deg (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [show Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1 =
        2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1 from by
      simp [Polynomial.magicBasis_def]; ring]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1)]
  have hmag_sum : (Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1).IsMagicPositive :=
    (Polynomial.isMagicPositive_iff_of_natDegree_eq hdeg2).mpr hpos2
  have h13_one : ¬ (minimalMatroid 1 3).IsDilateMagicPositive 1 := by
    rw [isDilateMagicPositive_iff h13_ehr 1]
    have hcomp : (ferroniMinimalPoly 1 3).comp (Polynomial.C ((1 : ℕ) : ℝ) * Polynomial.X) =
        ferroniMinimalPoly 1 3 := by simp
    rw [hcomp]
    have hmc : (ferroniMinimalPoly 1 3).magicCoeff 2 1 = -(1 / 2 : ℝ) := by
      rw [h13_poly, Polynomial.magicCoeff_sub, Polynomial.magicCoeff_C_mul,
        Polynomial.magicCoeff_magicBasis (by omega), Polynomial.magicCoeff_magicBasis (by omega)]
      norm_num
    exact Polynomial.not_isMagicPositive_of_magicCoeff_neg (i := 1) h13_deg (by omega) (by linarith)
  have h23_one : ¬ (minimalMatroid 2 3).IsDilateMagicPositive 1 := by
    rw [isDilateMagicPositive_iff h23_ehr 1]
    have hcomp : (ferroniMinimalPoly 2 3).comp (Polynomial.C ((1 : ℕ) : ℝ) * Polynomial.X) =
        ferroniMinimalPoly 2 3 := by simp
    rw [hcomp]
    have hmc : (ferroniMinimalPoly 2 3).magicCoeff 2 1 = -(1 / 2 : ℝ) := by
      rw [h23_poly, Polynomial.magicCoeff_sub, Polynomial.magicCoeff_C_mul,
        Polynomial.magicCoeff_magicBasis (by omega), Polynomial.magicCoeff_magicBasis (by omega)]
      norm_num
    exact Polynomial.not_isMagicPositive_of_magicCoeff_neg (i := 1) h23_deg (by omega) (by linarith)
  have h13_two : (minimalMatroid 1 3).IsDilateMagicPositive 2 := by
    rw [isDilateMagicPositive_iff h13_ehr 2, h13_eq_p13, hp13_two_magic]
    exact hmag_sum
  have h23_two : (minimalMatroid 2 3).IsDilateMagicPositive 2 := by
    rw [isDilateMagicPositive_iff h23_ehr 2, h23_eq_p13, hp13_two_magic]
    exact hmag_sum
  exact ⟨minimalMatroid_connected le_rfl (by omega),
    by simp, minimalMatroid_basePolytopeDim le_rfl (by omega),
    by simpa using minimalMatroid_card_bases (k := 1) (n := 3) (by omega),
    isEhrhartPositive_minimalMatroid le_rfl (by omega),
    mIndex_eq_of_isDilateMagicPositive h13_ehr (by omega) h13_two fun _ ↦ h13_one,
    minimalMatroid_connected (by omega) (by omega),
    by simp, minimalMatroid_basePolytopeDim (by omega) (by omega),
    by simpa using minimalMatroid_card_bases (k := 2) (n := 3) (by omega),
    h23_one, mIndex_eq_of_isDilateMagicPositive h23_ehr (by omega) h23_two fun _ ↦ h23_one⟩

end ConjectureAndWitnesses

end Matroid
