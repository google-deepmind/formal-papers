/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Two-Row Young Permutation Modules, Tabloid-to-Subset Bijection, and Specht Filtrations

This module develops the characteristic-free foundations of two-row Young permutation modules
`M^{(m - i, i)}` and their descending Specht filtrations `S^{(μ, j)}` over an arbitrary
commutative ring `R`:

1. **Two-row partition geometry and tabloid-to-subset bijection**:
   Row and column length identities for `YoungDiagram.ofPartition (Nat.Partition.twoRow m i h)`,
   the canonical `i`-subset `SymmetricGroup.lastFinset m i h`, the permutation action
   `SymmetricGroup.instMulActionPermCardFinset`, the `Equiv.Perm (Fin m)`-equivariant bijection
   `SymmetricGroup.twoRowTabloidEquivFinset m i h` between `(m - i, i)`-tabloids and `i`-element
   subsets of `Fin m`, and the induced representation equivalences
   `SymmetricGroup.twoRowPermutationModuleEquiv` and
   `SymmetricGroup.permutationModuleShapePartitionEquiv`.
2. **Prefix column stabilizers, `j`-polytabloids, and the Specht filtration**:
   For any Young diagram `μ` and `j : ℕ`, the prefix column stabilizer
   `TauCeti.YoungTableau.prefixColSubgroup t j`, the signed antisymmetrizer
   `TauCeti.YoungTableau.prefixColAntisymmetrizer R t j`, the `j`-polytabloid
   `TauCeti.YoungTableau.prefixPolytabloid R t j`, the explicit product factorization
   `TauCeti.YoungTableau.prefixColAntisymmetrizer_eq_prod_of_twoRow` for two-row diagrams, and the
   descending subrepresentation filtration `SymmetricGroup.spechtFiltration R μ j`.

## Main declarations

- `Nat.Partition.twoRow_parts_of_pos`, `YoungDiagram.rowLen_ofPartition_twoRow_of_two_le`,
  `YoungDiagram.colLen_ofPartition_twoRow`, `YoungDiagram.card_ofPartition_twoRow`:
  geometry of two-row Young diagrams.
- `SymmetricGroup.lastFinset`, `SymmetricGroup.instMulActionPermCardFinset`,
  `SymmetricGroup.twoRowTabloidEquivFinset`, `SymmetricGroup.twoRowPermutationModuleEquiv`,
  `SymmetricGroup.permutationModuleShapePartitionEquiv`,
  `SymmetricGroup.finrank_permutationModule_twoRow`:
  equivariant identification of `(m - i, i)`-tabloids with `i`-subsets of `Fin m`.
- `TauCeti.YoungTableau.prefixColSubgroup`, `TauCeti.YoungTableau.prefixColAntisymmetrizer`,
  `TauCeti.YoungTableau.prefixPolytabloid`,
  `TauCeti.YoungTableau.prefixColAntisymmetrizer_succ_of_twoRow`,
  `TauCeti.YoungTableau.prefixColAntisymmetrizer_eq_prod_of_twoRow`,
  `SymmetricGroup.spechtFiltration`:
  prefix column stabilizers, `j`-polytabloids, and the descending Specht filtration.

## References

* Joshua E. Ducey, Colby J. Sherwood, *A representation-theoretic computation of the rank of
  $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*, arXiv:2205.04660 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise

/-! ## Section 1: Two-Row Partitions and Tabloid-to-Subset Bijection -/

namespace Nat.Partition

/-- For `0 < i` and `2 * i ≤ m`, the parts of `Nat.Partition.twoRow m i h` are `{m - i, i}`. -/
theorem twoRow_parts_of_pos {m i : ℕ} (hi : 0 < i) (h : 2 * i ≤ m) :
    (twoRow m i h).parts = ({m - i, i} : Multiset ℕ) := by
  rw [twoRow_parts, ite_eq_left hi]

end Nat.Partition

namespace YoungDiagram

/-- Every row of index `r ≥ 2` in `ofPartition (Nat.Partition.twoRow m i h)` is empty. -/
theorem rowLen_ofPartition_twoRow_of_two_le {m i r : ℕ} (h : 2 * i ≤ m) (hr : 2 ≤ r) :
    (ofPartition (Nat.Partition.twoRow m i h)).rowLen r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact rowLen_ofPartition_twoRow_add_two m i h k

/-- Column lengths of the two-row Young diagram `ofPartition (Nat.Partition.twoRow m i h)`:
`2` for `c < i`, `1` for `i ≤ c < m - i`, and `0` for `m - i ≤ c`. -/
theorem colLen_ofPartition_twoRow (m i : ℕ) (h : 2 * i ≤ m) (c : ℕ) :
    (ofPartition (Nat.Partition.twoRow m i h)).colLen c =
      if c < i then 2 else if c < m - i then 1 else 0 := by
  have hmem0 : ((0, c) ∈ ofPartition (Nat.Partition.twoRow m i h)) ↔ c < m - i := by
    rw [mem_iff_lt_rowLen, rowLen_ofPartition_twoRow_zero]
  have hmem1 : ((1, c) ∈ ofPartition (Nat.Partition.twoRow m i h)) ↔ c < i := by
    rw [mem_iff_lt_rowLen, rowLen_ofPartition_twoRow_one]
  have hmem2 : ((2, c) ∉ ofPartition (Nat.Partition.twoRow m i h)) := by
    rw [mem_iff_lt_rowLen, rowLen_ofPartition_twoRow_of_two_le h le_rfl]
    simp
  rw [eq_comm]
  split_ifs with hci hcm
  · have hlt2 : ¬ 2 < (ofPartition (Nat.Partition.twoRow m i h)).colLen c :=
      fun hlt ↦ hmem2 (mem_iff_lt_colLen.mpr hlt)
    have hgt1 : 1 < (ofPartition (Nat.Partition.twoRow m i h)).colLen c :=
      mem_iff_lt_colLen.mp (hmem1.mpr hci)
    omega
  · have hlt0 : 0 < (ofPartition (Nat.Partition.twoRow m i h)).colLen c :=
      mem_iff_lt_colLen.mp (hmem0.mpr hcm)
    have hnot1 : ¬ 1 < (ofPartition (Nat.Partition.twoRow m i h)).colLen c :=
      fun hlt ↦ hci (hmem1.mp (mem_iff_lt_colLen.mpr hlt))
    omega
  · have hnot0 : ¬ 0 < (ofPartition (Nat.Partition.twoRow m i h)).colLen c :=
      fun hlt ↦ hcm (hmem0.mp (mem_iff_lt_colLen.mpr hlt))
    omega

/-- The two-row Young diagram `ofPartition (Nat.Partition.twoRow m i h)` has `m` cells. -/
theorem card_ofPartition_twoRow (m i : ℕ) (h : 2 * i ≤ m) :
    (ofPartition (Nat.Partition.twoRow m i h)).card = m :=
  card_ofPartition (Nat.Partition.twoRow m i h)

end YoungDiagram

namespace SymmetricGroup

open TauCeti

/-- The canonical `i`-element subset of `Fin m` consisting of the last `i` labels
(indices `m - i, ..., m - 1`). -/
def lastFinset (m i : ℕ) (h : i ≤ m) : {S : Finset (Fin m) // S.card = i} :=
  ⟨Finset.univ.filter fun x : Fin m ↦ m - i ≤ (x : ℕ), by
    have hsub : (Finset.univ.filter fun x : Fin m ↦ m - i ≤ (x : ℕ)) =
        (Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < m - i)ᶜ := by
      ext x
      simp
    have hlt : (Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < m - i).card = m - i := by
      have himg : (Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < m - i).image Fin.val =
          Finset.range (m - i) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    rw [hsub, Finset.card_compl, Fintype.card_fin, hlt]
    omega⟩

theorem lastFinset_val (m i : ℕ) (h : i ≤ m) :
    (lastFinset m i h).val = Finset.univ.filter fun x : Fin m ↦ m - i ≤ (x : ℕ) :=
  (rfl)

/-- Natural permutation action of `Equiv.Perm α` on `k`-element subsets of `α`,
sending `S` to `S.map σ.toEmbedding`. -/
scoped instance instMulActionPermCardFinset (α : Type*) (k : ℕ) :
    MulAction (Equiv.Perm α) {S : Finset α // S.card = k} where
  smul σ S := ⟨S.val.map σ.toEmbedding, by simp [S.property]⟩
  one_smul S := by
    apply Subtype.ext
    ext x
    change x ∈ S.val.map (1 : Equiv.Perm α).toEmbedding ↔ x ∈ S.val
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right]
  mul_smul σ τ S := by
    apply Subtype.ext
    ext x
    change x ∈ S.val.map (σ * τ).toEmbedding ↔ x ∈ (S.val.map τ.toEmbedding).map σ.toEmbedding
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨τ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩

@[scoped simp]
theorem smul_cardFinset_val {α : Type*} {k : ℕ} (σ : Equiv.Perm α)
    (S : {S : Finset α // S.card = k}) :
    (σ • S).val = S.val.map σ.toEmbedding :=
  (rfl)

open scoped SymmetricGroup

/-- For `2 * i ≤ m` and `0 < i`, the block map `youngBlock (twoRow m i h)` takes value `0` on
labels `< m - i` and value `1` on labels `≥ m - i`. -/
private theorem youngBlock_twoRow_val {m i : ℕ} (hi : 0 < i) (h : 2 * i ≤ m) (x : Fin m) :
    (youngBlock (Nat.Partition.twoRow m i h) x : ℕ) = if m - i ≤ (x : ℕ) then 1 else 0 := by
  have hsort : ((Nat.Partition.twoRow m i h).parts.sort (· ≥ ·)) = [m - i, i] := by
    rw [Nat.Partition.sort_parts_twoRow, ite_eq_left hi]
  have hlen : ((Nat.Partition.twoRow m i h).parts.sort (· ≥ ·)).length = 2 := by
    rw [hsort]; rfl
  have hget : ∀ (k : ℕ) (hk : k < ((Nat.Partition.twoRow m i h).parts.sort (· ≥ ·)).length),
      ((Nat.Partition.twoRow m i h).parts.sort (· ≥ ·))[k] = [m - i, i].getD k 0 := by
    intro k hk
    rw [← List.getD_eq_getElem _ 0 hk, hsort]
  set y := (youngBlocksEquiv (Nat.Partition.twoRow m i h)).symm x with hy_def
  have hxy : youngBlocksEquiv (Nat.Partition.twoRow m i h) y = x := Equiv.apply_symm_apply _ x
  have hval := youngBlocksEquiv_apply (Nat.Partition.twoRow m i h) y
  rw [hxy] at hval
  have hblk : youngBlock (Nat.Partition.twoRow m i h) x = y.1 := by
    rw [← hxy, youngBlock_youngBlocksEquiv]
  rw [hblk]
  have hy1 : (y.1 : ℕ) < 2 := hlen ▸ y.1.isLt
  have hy2 : (y.2 : ℕ) < [m - i, i].getD (y.1 : ℕ) 0 := by
    simpa only [List.get_eq_getElem, hget] using y.2.isLt
  by_cases h0 : (y.1 : ℕ) = 0
  · have hsum0 : (∑ j : Fin y.1, ((Nat.Partition.twoRow m i h).parts.sort (· ≥ ·)).get
        (Fin.castLE y.1.isLt.le j)) = 0 := by
      have hemp : IsEmpty (Fin y.1) := by
        rw [Fin.isEmpty_iff]; exact h0
      exact Finset.sum_of_isEmpty _
    rw [hsum0, zero_add] at hval
    rw [h0] at hy2 ⊢
    simp only [List.getD_cons_zero] at hy2
    rw [ite_eq_right (by omega)]
  · have h1 : (y.1 : ℕ) = 1 := by omega
    have hsum1 : (∑ j : Fin y.1, ((Nat.Partition.twoRow m i h).parts.sort (· ≥ ·)).get
        (Fin.castLE y.1.isLt.le j)) = m - i := by
      have hcast : ∀ j : Fin y.1, (j : ℕ) = 0 := fun j ↦ by
        have := j.isLt; omega
      have huniq : (Finset.univ : Finset (Fin y.1)) = {⟨0, by omega⟩} := by
        ext j; simp [Fin.ext_iff, hcast j]
      rw [huniq, Finset.sum_singleton, List.get_eq_getElem, hget]
      simp
    rw [hsum1] at hval
    rw [h1, ite_eq_left (by omega)]

/-- The Young subgroup of `twoRow m i h` is the stabilizer of `lastFinset m i _` under the
permutation action on `i`-subsets of `Fin m`. -/
theorem youngSubgroup_twoRow_eq_stabilizer (m i : ℕ) (h : 2 * i ≤ m) :
    youngSubgroup (Nat.Partition.twoRow m i h) =
      MulAction.stabilizer (Equiv.Perm (Fin m)) (lastFinset m i (by omega)) := by
  ext σ
  rw [mem_youngSubgroup_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff, smul_cardFinset_val]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have htop : σ ∈ youngSubgroup (Nat.Partition.twoRow m 0 h) := by
      rw [Nat.Partition.twoRow_zero, youngSubgroup_indiscrete]
      exact Subgroup.mem_top σ
    rw [← mem_youngSubgroup_iff]
    simp only [htop, true_iff]
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, lastFinset_val, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.sub_zero]
    constructor
    · rintro ⟨y, hy, _⟩; exact absurd hy (Nat.not_le.mpr y.isLt)
    · intro hx; exact absurd hx (Nat.not_le.mpr x.isLt)
  · constructor
    · intro hσ
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, lastFinset_val, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hblk := congrArg Fin.val (congrFun hσ (σ⁻¹ x))
      have hinvx : σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ x
      simp only [Function.comp_apply, hinvx] at hblk
      rw [youngBlock_twoRow_val hi h, youngBlock_twoRow_val hi h] at hblk
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' := congrArg Fin.val (congrFun hσ y)
        simp only [Function.comp_apply] at hy'
        rw [youngBlock_twoRow_val hi h, youngBlock_twoRow_val hi h, ite_eq_left hy] at hy'
        by_contra hlt
        rw [ite_eq_right hlt] at hy'
        omega
      · intro hx
        refine ⟨σ⁻¹ x, ?_, hinvx⟩
        rw [ite_eq_left hx] at hblk
        by_contra hlt
        rw [ite_eq_right hlt] at hblk
        omega
    · intro hS
      funext x
      apply Fin.ext
      rw [Function.comp_apply, youngBlock_twoRow_val hi h, youngBlock_twoRow_val hi h]
      have hmem : σ x ∈ (lastFinset m i (by omega)).val ↔ x ∈ (lastFinset m i (by omega)).val := by
        constructor
        · intro hx
          rw [← hS] at hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
          exact (σ.injective hyx) ▸ hy
        · intro hx
          rw [← hS]
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      simp only [lastFinset_val, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hx : m - i ≤ (x : ℕ)
      · rw [ite_eq_left hx, ite_eq_left (hmem.mpr hx)]
      · rw [ite_eq_right hx, ite_eq_right (mt hmem.mp hx)]

/-- The permutation action of `Equiv.Perm (Fin m)` on `i`-element subsets of `Fin m` is
pretransitive. -/
theorem isPretransitive_perm_cardFinset (m i : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin m)) {S : Finset (Fin m) // S.card = i} := by
  classical
  refine ⟨fun S T ↦ ?_⟩
  have hS : Fintype.card {x : Fin m // x ∈ S.val} = i := by simp [S.property]
  have hT : Fintype.card {x : Fin m // x ∈ T.val} = i := by simp [T.property]
  have hSc : Fintype.card {x : Fin m // x ∉ S.val} = m - i := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
    simp [S.property]
  have hTc : Fintype.card {x : Fin m // x ∉ T.val} = m - i := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
    simp [T.property]
  let e₁ : {x : Fin m // x ∈ S.val} ≃ {x : Fin m // x ∈ T.val} :=
    Fintype.equivOfCardEq (hS.trans hT.symm)
  let e₂ : {x : Fin m // x ∉ S.val} ≃ {x : Fin m // x ∉ T.val} :=
    Fintype.equivOfCardEq (hSc.trans hTc.symm)
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ S.val)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl
        (· ∈ T.val)))
  refine ⟨σ, Subtype.ext ?_⟩
  ext y
  simp only [smul_cardFinset_val, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hσx : σ x = (e₁ ⟨x, hx⟩).val := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hσx]
    exact (e₁ ⟨x, hx⟩).property
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
    simp [σ, Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨y, hy⟩).property]

/-- The `Equiv.Perm (Fin m)`-equivariant bijection identifying `(m - i, i)`-tabloids with
`i`-element subsets of `Fin m`. -/
noncomputable def twoRowTabloidEquivFinset (m i : ℕ) (h : 2 * i ≤ m) :
    (Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m i h)) ≃
      {S : Finset (Fin m) // S.card = i} :=
  have : MulAction.IsPretransitive (Equiv.Perm (Fin m)) {S : Finset (Fin m) // S.card = i} :=
    isPretransitive_perm_cardFinset m i
  (Subgroup.quotientEquivOfEq (youngSubgroup_twoRow_eq_stabilizer m i h)).trans <|
    (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm (Fin m))
      (lastFinset m i (by omega))).symm.trans <|
      Equiv.subtypeUnivEquiv fun S ↦ MulAction.mem_orbit_iff.mpr
        (MulAction.exists_smul_eq (Equiv.Perm (Fin m)) (lastFinset m i (by omega)) S)

/-- Explicit evaluation of `twoRowTabloidEquivFinset` on a coset `QuotientGroup.mk σ`. -/
@[simp]
theorem twoRowTabloidEquivFinset_mk (m i : ℕ) (h : 2 * i ≤ m) (σ : Equiv.Perm (Fin m)) :
    twoRowTabloidEquivFinset m i h (QuotientGroup.mk σ) = σ • lastFinset m i (by omega) :=
  (rfl)

/-- `twoRowTabloidEquivFinset` is `Equiv.Perm (Fin m)`-equivariant. -/
@[simp]
theorem twoRowTabloidEquivFinset_smul (m i : ℕ) (h : 2 * i ≤ m)
    (σ : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m i h)) :
    twoRowTabloidEquivFinset m i h (σ • q) = σ • twoRowTabloidEquivFinset m i h q := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, twoRowTabloidEquivFinset_mk,
    twoRowTabloidEquivFinset_mk, mul_smul]

private theorem youngBlock_shapePartition_eq_aux {m n : ℕ}
    (D : YoungDiagram) (hD : D.card = n) (hn : n = m) (ν : m.Partition)
    (hsp : shapePartition D = Equiv.cast (congrArg Nat.Partition (hD.trans hn).symm) ν)
    (z : Fin m) :
    (youngBlock (shapePartition D) ((finCongr (hD.trans hn)).symm z) : ℕ) =
      (youngBlock ν z : ℕ) := by
  subst hn
  subst hD
  have heq : shapePartition D = ν := by simpa using hsp
  subst heq
  rfl

private theorem youngBlock_shapePartition_eq {m : ℕ} (ν : m.Partition) (z : Fin m) :
    (youngBlock (shapePartition (YoungDiagram.ofPartition ν))
      ((finCongr (YoungDiagram.card_ofPartition ν)).symm z) : ℕ) = (youngBlock ν z : ℕ) :=
  youngBlock_shapePartition_eq_aux (YoungDiagram.ofPartition ν) rfl
    (YoungDiagram.card_ofPartition ν) ν (by
      apply Nat.Partition.ext
      rw [shapePartition_parts, parts_equivCast (rfl.trans (YoungDiagram.card_ofPartition ν)).symm]
      exact (Multiset.sort_eq ν.parts (· ≥ ·)).symm ▸
        congrArg ((↑) : List ℕ → Multiset ℕ) (YoungDiagram.rowLens_ofPartition_eq_sort_parts ν)) z

/-- Transport of a `Fin (ofPartition (twoRow m i h)).card`-tabloid along `card_ofPartition`
maps under `twoRowTabloidEquivFinset` to the `Finset` of row-1 entries of the tableau `t`. -/
theorem twoRowTabloidEquivFinset_tabloid {m i : ℕ} (h : 2 * i ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m i h))) :
    let e := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m i h))
    let q : Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m i h) :=
      QuotientGroup.mk (e.permCongr (YoungTableau.rowYoungConjugator t))
    (twoRowTabloidEquivFinset m i h q).val =
      Finset.univ.filter fun x : Fin m ↦ YoungTableau.rowIndex t (e.symm x) = 1 := by
  intro e q
  rw [twoRowTabloidEquivFinset_mk, smul_cardFinset_val]
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, lastFinset_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · constructor
    · rintro ⟨y, hy, _⟩; omega
    · intro hrow
      have hlt : YoungTableau.rowIndex t (e.symm x) <
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m 0 h)).colLen 0 :=
        YoungTableau.rowIndex_lt_colLen_zero t (e.symm x)
      rw [YoungDiagram.colLen_ofPartition_twoRow] at hlt
      split_ifs at hlt <;> omega
  · have hrow_conj : ∀ y : Fin m,
        YoungTableau.rowIndex t (e.symm (e.permCongr (YoungTableau.rowYoungConjugator t) y)) =
          if m - i ≤ (y : ℕ) then 1 else 0 := by
      intro y
      have h1 : e.symm (e.permCongr (YoungTableau.rowYoungConjugator t) y) =
          YoungTableau.rowYoungConjugator t (e.symm y) := by
        simp [Equiv.permCongr_apply]
      rw [h1, YoungTableau.rowIndex_rowYoungConjugator]
      rw [youngBlock_shapePartition_eq (Nat.Partition.twoRow m i h) y]
      exact youngBlock_twoRow_val hi h y
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hrow_conj y, ite_eq_left hy]
    · intro hrow
      let σ := e.permCongr (YoungTableau.rowYoungConjugator t)
      have hinvx : σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ x
      refine ⟨σ⁻¹ x, ?_, hinvx⟩
      have h' := hrow_conj (σ⁻¹ x)
      change YoungTableau.rowIndex t (e.symm (σ (σ⁻¹ x))) = _ at h'
      rw [hinvx, hrow] at h'
      by_contra hlt
      rw [ite_eq_right hlt] at h'
      omega

/-- Representation equivalence identifying the two-row Young permutation module
`M^{(m-i, i)}` over `R` with the permutation representation on `i`-element subsets of `Fin m`. -/
noncomputable def twoRowPermutationModuleEquiv (R : Type*) [CommRing R] (m i : ℕ)
    (h : 2 * i ≤ m) :
    Representation.Equiv
      (permutationModule (R := R) (Nat.Partition.twoRow m i h)).ρ
      (Representation.ofMulAction R (Equiv.Perm (Fin m))
        {S : Finset (Fin m) // S.card = i}) :=
  ofMulActionEquivCongr R (twoRowTabloidEquivFinset m i h) (twoRowTabloidEquivFinset_smul m i h)

@[simp]
theorem twoRowPermutationModuleEquiv_single (R : Type*) [CommRing R] (m i : ℕ) (h : 2 * i ≤ m)
    (q : Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m i h)) (r : R) :
    twoRowPermutationModuleEquiv R m i h (MonoidAlgebra.single q r) =
      MonoidAlgebra.single (twoRowTabloidEquivFinset m i h q) r :=
  ofMulActionEquivCongr_apply_single R _ _ q r

@[simp]
theorem twoRowPermutationModuleEquiv_symm_single (R : Type*) [CommRing R] (m i : ℕ)
    (h : 2 * i ≤ m) (S : {S : Finset (Fin m) // S.card = i}) (r : R) :
    (twoRowPermutationModuleEquiv R m i h).symm (MonoidAlgebra.single S r) =
      MonoidAlgebra.single ((twoRowTabloidEquivFinset m i h).symm S) r :=
  ofMulActionEquivCongr_symm_apply_single R _ _ S r

private noncomputable def permutationModuleShapePartitionEquivAux (R : Type*) [CommRing R]
    {m n : ℕ} (D : YoungDiagram) (hcard : D.card = n) (hn : n = m) (ν : m.Partition)
    (hsp : shapePartition D = Equiv.cast (congrArg Nat.Partition (hcard.trans hn).symm) ν) :
    Representation.Equiv
      ((permutationModule (R := R) (shapePartition D)).ρ.comp
        (finCongr (hcard.trans hn).symm).permCongrHom.toMonoidHom)
      (permutationModule (R := R) ν).ρ := by
  subst hn
  subst hcard
  have hsp' : shapePartition D = ν := by simpa using hsp
  subst hsp'
  exact .refl _

private theorem permutationModuleShapePartitionEquivAux_single_tabloid (R : Type*) [CommRing R]
    {m n : ℕ} (D : YoungDiagram) (hcard : D.card = n) (hn : n = m) (ν : m.Partition)
    (hsp : shapePartition D = Equiv.cast (congrArg Nat.Partition (hcard.trans hn).symm) ν)
    (t : YoungTableau D) :
    permutationModuleShapePartitionEquivAux R D hcard hn ν hsp
        (MonoidAlgebra.single (YoungTableau.tabloid t) 1) =
      MonoidAlgebra.single
        (QuotientGroup.mk
          ((finCongr (hcard.trans hn)).permCongr (YoungTableau.rowYoungConjugator t)))
        (1 : R) := by
  subst hn
  subst hcard
  have hsp' : shapePartition D = ν := by simpa using hsp
  subst hsp'
  change MonoidAlgebra.single (YoungTableau.tabloid t) (1 : R) =
    MonoidAlgebra.single
      (QuotientGroup.mk ((finCongr rfl).permCongr (YoungTableau.rowYoungConjugator t)))
      (1 : R)
  rw [YoungTableau.tabloid_def]
  congr 2

/-- Canonical representation equivalence identifying the permutation module of
`shapePartition (ofPartition ν)` with `permutationModule ν` along `card_ofPartition ν`. -/
noncomputable def permutationModuleShapePartitionEquiv (R : Type*) [CommRing R] {m : ℕ}
    (ν : m.Partition) :
    Representation.Equiv
      ((permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition ν))).ρ.comp
        (finCongr (YoungDiagram.card_ofPartition ν).symm).permCongrHom.toMonoidHom)
      (permutationModule (R := R) ν).ρ :=
  permutationModuleShapePartitionEquivAux R (YoungDiagram.ofPartition ν) rfl
    (YoungDiagram.card_ofPartition ν) ν (by
      apply Nat.Partition.ext
      rw [shapePartition_parts, parts_equivCast (rfl.trans (YoungDiagram.card_ofPartition ν)).symm]
      exact (Multiset.sort_eq ν.parts (· ≥ ·)).symm ▸
        congrArg ((↑) : List ℕ → Multiset ℕ) (YoungDiagram.rowLens_ofPartition_eq_sort_parts ν))

@[simp]
theorem permutationModuleShapePartitionEquiv_single_tabloid (R : Type*) [CommRing R] {m : ℕ}
    (ν : m.Partition) (t : YoungTableau (YoungDiagram.ofPartition ν)) :
    permutationModuleShapePartitionEquiv R ν (MonoidAlgebra.single (YoungTableau.tabloid t) 1) =
      MonoidAlgebra.single
        (QuotientGroup.mk
          ((finCongr (YoungDiagram.card_ofPartition ν)).permCongr
            (YoungTableau.rowYoungConjugator t)))
        (1 : R) :=
  permutationModuleShapePartitionEquivAux_single_tabloid R (YoungDiagram.ofPartition ν) rfl
    (YoungDiagram.card_ofPartition ν) ν _ t

/-- Evaluation of `twoRowPermutationModuleEquiv ∘ permutationModuleShapePartitionEquiv` on the
tabloid of a two-row tableau `t`: it equals the single indicator of the `Finset` of row-1 entries
of `t`. -/
theorem twoRowEquiv_shapePartitionEquiv_tabloid (R : Type*) [CommRing R] {m k : ℕ}
    (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    let e := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
    twoRowPermutationModuleEquiv R m k hk
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (MonoidAlgebra.single (YoungTableau.tabloid t) 1)) =
      MonoidAlgebra.single
        ⟨Finset.univ.filter fun x : Fin m ↦ YoungTableau.rowIndex t (e.symm x) = 1, by
          have hcard := YoungTableau.card_filter_rowIndex_eq t 1
          rw [YoungDiagram.rowLen_ofPartition_twoRow_one] at hcard
          have hce : (Finset.univ.filter fun x : Fin m ↦
              YoungTableau.rowIndex t (e.symm x) = 1).card =
              (Finset.univ.filter fun y ↦ YoungTableau.rowIndex t y = 1).card :=
            Finset.card_equiv e.symm fun x ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hce.trans hcard⟩
        (1 : R) := by
  intro e
  rw [permutationModuleShapePartitionEquiv_single_tabloid, twoRowPermutationModuleEquiv_single]
  congr 1
  apply Subtype.ext
  exact twoRowTabloidEquivFinset_tabloid hk t

/-- Dimension of the two-row Young permutation module `M^{(m-i, i)}` over any nontrivial
commutative ring `R`: `dim_R M^{(m-i, i)} = m.choose i`. -/
theorem finrank_permutationModule_twoRow (R : Type*) [CommRing R] [Nontrivial R]
    (m i : ℕ) (h : 2 * i ≤ m) :
    Module.finrank R (permutationModule (R := R) (Nat.Partition.twoRow m i h)).V =
      Nat.choose m i := by
  classical
  rw [LinearEquiv.finrank_eq (twoRowPermutationModuleEquiv R m i h).toLinearEquiv]
  let b := MonoidAlgebra.basis {S : Finset (Fin m) // S.card = i} R
  rw [Module.finrank_eq_card_basis b, Fintype.card_subtype]
  have heq : (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = i) =
      Finset.powersetCard i (Finset.univ : Finset (Fin m)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Prefix Column Stabilizers, `j`-Polytabloids, and the Specht Filtration -/

end SymmetricGroup

namespace TauCeti.YoungTableau

open TauCeti

variable {μ : YoungDiagram}

/-- The **`j`-prefix column stabilizer** `C_t^j` of a `μ`-tableau `t`: permutations preserving the
columns of all entries in columns `< j` and fixing every entry in columns `≥ j`. -/
def prefixColSubgroup (t : YoungTableau μ) (j : ℕ) : Subgroup (Equiv.Perm (Fin μ.card)) where
  carrier := {σ | ∀ k, (colIndex t k < j → colIndex t (σ k) = colIndex t k) ∧
    (j ≤ colIndex t k → σ k = k)}
  mul_mem' {σ τ} hσ hτ k := by
    constructor
    · intro hk
      have hτk := (hτ k).1 hk
      rw [Equiv.Perm.mul_apply, (hσ (τ k)).1 (hτk.symm ▸ hk), hτk]
    · intro hk
      rw [Equiv.Perm.mul_apply, (hτ k).2 hk, (hσ k).2 hk]
  one_mem' k := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  inv_mem' {σ} hσ k := by
    have hinvk : σ (σ⁻¹ k) = k := Equiv.apply_symm_apply σ k
    constructor
    · intro hk
      by_cases hlt : colIndex t (σ⁻¹ k) < j
      · have h1 := (hσ (σ⁻¹ k)).1 hlt
        rw [hinvk] at h1
        exact h1.symm
      · have h2 := (hσ (σ⁻¹ k)).2 (Nat.le_of_not_lt hlt)
        rw [hinvk] at h2
        exact absurd (h2 ▸ hk) hlt
    · intro hk
      have h1 := (hσ k).2 hk
      exact σ.injective (by rw [hinvk, h1])

@[simp]
theorem mem_prefixColSubgroup {t : YoungTableau μ} {j : ℕ} {σ : Equiv.Perm (Fin μ.card)} :
    σ ∈ prefixColSubgroup t j ↔
      ∀ k, (colIndex t k < j → colIndex t (σ k) = colIndex t k) ∧
        (j ≤ colIndex t k → σ k = k) :=
  Iff.rfl

/-- At `j = 0`, the prefix column stabilizer is trivial. -/
@[simp]
theorem prefixColSubgroup_zero (t : YoungTableau μ) : prefixColSubgroup t 0 = ⊥ := by
  ext σ
  simp only [mem_prefixColSubgroup, Subgroup.mem_bot]
  constructor
  · intro h
    ext k
    exact congrArg Fin.val ((h k).2 (Nat.zero_le _))
  · rintro rfl k
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every prefix column stabilizer is contained in the full column stabilizer. -/
theorem prefixColSubgroup_le_colSubgroup (t : YoungTableau μ) (j : ℕ) :
    prefixColSubgroup t j ≤ colSubgroup t := by
  intro σ hσ
  rw [mem_colSubgroup]
  intro k
  by_cases hk : colIndex t k < j
  · exact (hσ k).1 hk
  · rw [(hσ k).2 (Nat.le_of_not_lt hk)]

/-- The prefix column stabilizers are monotone in `j`. -/
theorem prefixColSubgroup_mono (t : YoungTableau μ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    prefixColSubgroup t j₁ ≤ prefixColSubgroup t j₂ := by
  intro σ hσ k
  constructor
  · intro hk
    by_cases hk1 : colIndex t k < j₁
    · exact (hσ k).1 hk1
    · rw [(hσ k).2 (Nat.le_of_not_lt hk1)]
  · intro hk
    exact (hσ k).2 (h.trans hk)

/-- Once `j ≥ μ.rowLen 1`, every column `≥ j` has at most one cell, so the `j`-prefix column
stabilizer coincides with the full column stabilizer `colSubgroup t`. -/
theorem prefixColSubgroup_eq_colSubgroup_of_rowLen_one_le (t : YoungTableau μ) {j : ℕ}
    (h : μ.rowLen 1 ≤ j) : prefixColSubgroup t j = colSubgroup t := by
  refine le_antisymm (prefixColSubgroup_le_colSubgroup t j) fun σ hσ k ↦ ?_
  have hcol := mem_colSubgroup.mp hσ
  refine ⟨fun _ ↦ hcol k, fun hk ↦ ?_⟩
  have h1 : rowIndex t (σ k) = 0 := by
    by_contra hne
    have hmem : (1, colIndex t (σ k)) ∈ μ :=
      μ.up_left_mem (Nat.one_le_iff_ne_zero.mpr hne) le_rfl (rowIndex_colIndex_mem t (σ k))
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [hcol k] at hlt
    omega
  have h2 : rowIndex t k = 0 := by
    by_contra hne
    have hmem : (1, colIndex t k) ∈ μ :=
      μ.up_left_mem (Nat.one_le_iff_ne_zero.mpr hne) le_rfl (rowIndex_colIndex_mem t k)
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega
  exact rowIndex_colIndex_injective t (Prod.ext (h1.trans h2.symm) (hcol k))

/-- Relabeling by `σ` conjugates the prefix column stabilizer by `σ`. -/
theorem prefixColSubgroup_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (j : ℕ) :
    prefixColSubgroup (relabel σ t) j =
      (prefixColSubgroup t j).map (MulAut.conj σ).toMonoidHom := by
  ext τ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_prefixColSubgroup, mem_prefixColSubgroup]
  have hinv_self : ∀ k, σ⁻¹ (σ k) = k := Equiv.symm_apply_apply σ
  have hself_inv : ∀ k, σ (σ⁻¹ k) = k := Equiv.apply_symm_apply σ
  constructor
  · intro h k
    have hk := h (σ k)
    rw [colIndex_relabel, hinv_self] at hk
    refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · have h1 := hk.1 hlt
      rw [colIndex_relabel] at h1
      simpa only [Equiv.Perm.mul_apply, hinv_self] using h1
    · have h2 := hk.2 hle
      change σ⁻¹ (τ (σ k)) = k
      rw [h2, hinv_self]
  · intro h k
    have hk := h (σ⁻¹ k)
    rw [colIndex_relabel]
    refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · have h1 := hk.1 hlt
      rw [colIndex_relabel]
      change t.colIndex (σ⁻¹ (τ k)) = t.colIndex (σ⁻¹ k)
      change t.colIndex (σ⁻¹ (τ (σ (σ⁻¹ k)))) = t.colIndex (σ⁻¹ k) at h1
      rwa [hself_inv] at h1
    · have h2 := hk.2 hle
      change σ⁻¹ (τ (σ (σ⁻¹ k))) = σ⁻¹ k at h2
      rw [hself_inv] at h2
      exact σ⁻¹.injective h2

/-- The **`j`-prefix column antisymmetrizer** `b_t^j = ∑_{q ∈ C_t^j} sgn(q) q` in `R[S_m]`. -/
noncomputable def prefixColAntisymmetrizer (R : Type*) [CommRing R] (t : YoungTableau μ)
    (j : ℕ) : MonoidAlgebra R (Equiv.Perm (Fin μ.card)) :=
  have : DecidablePred (· ∈ prefixColSubgroup t j) := Classical.decPred _
  subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R (Fin μ.card)))
    (prefixColSubgroup t j)

theorem prefixColAntisymmetrizer_def (R : Type*) [CommRing R] (t : YoungTableau μ) (j : ℕ) :
    prefixColAntisymmetrizer R t j =
      have : DecidablePred (· ∈ prefixColSubgroup t j) := Classical.decPred _
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R (Fin μ.card)))
        (prefixColSubgroup t j) :=
  (rfl)

@[simp]
theorem prefixColAntisymmetrizer_coeff (R : Type*) [CommRing R] (t : YoungTableau μ) (j : ℕ)
    (σ : Equiv.Perm (Fin μ.card)) [Decidable (σ ∈ prefixColSubgroup t j)] :
    (prefixColAntisymmetrizer R t j).coeff σ =
      if σ ∈ prefixColSubgroup t j then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
  classical
  rw [prefixColAntisymmetrizer_def, subgroupCharSum_coeff]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply]
  by_cases h : σ ∈ prefixColSubgroup t j <;> simp [h]

@[simp]
theorem prefixColAntisymmetrizer_zero (R : Type*) [CommRing R] (t : YoungTableau μ) :
    prefixColAntisymmetrizer R t 0 = 1 := by
  classical
  rw [prefixColAntisymmetrizer_def]
  exact subgroupCharSum_eq_one _ _ (prefixColSubgroup_zero t)

theorem prefixColAntisymmetrizer_eq_columnAntisymmetrizer (R : Type*) [CommRing R]
    (t : YoungTableau μ) {j : ℕ} (h : μ.rowLen 1 ≤ j) :
    prefixColAntisymmetrizer R t j = columnAntisymmetrizer (R := R) t := by
  classical
  ext σ
  rw [prefixColAntisymmetrizer_coeff, columnAntisymmetrizer_coeff,
    prefixColSubgroup_eq_colSubgroup_of_rowLen_one_le t h]

@[simp]
theorem prefixColAntisymmetrizer_relabel (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (j : ℕ) :
    prefixColAntisymmetrizer R (relabel σ t) j =
      MonoidAlgebra.single σ 1 * prefixColAntisymmetrizer R t j *
        MonoidAlgebra.single σ⁻¹ 1 := by
  classical
  ext τ
  have hcoeff :
      (MonoidAlgebra.single σ (1 : R) * prefixColAntisymmetrizer R t j *
          MonoidAlgebra.single σ⁻¹ 1).coeff τ =
        (prefixColAntisymmetrizer R t j).coeff (σ⁻¹ * τ * σ) :=
    MonoidAlgebra.coeff_single_mul_mul_single_inv (prefixColAntisymmetrizer R t j) (toUnits σ) τ
  rw [hcoeff, prefixColAntisymmetrizer_coeff, prefixColAntisymmetrizer_coeff]
  have hmem : τ ∈ prefixColSubgroup (relabel σ t) j ↔
      σ⁻¹ * τ * σ ∈ prefixColSubgroup t j := by
    rw [prefixColSubgroup_relabel, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hsign : Equiv.Perm.sign (σ⁻¹ * τ * σ) = Equiv.Perm.sign τ := by
    rw [map_mul, map_mul, Equiv.Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul]
  by_cases h : σ⁻¹ * τ * σ ∈ prefixColSubgroup t j
  · rw [ite_eq_left h, ite_eq_left (hmem.mpr h), hsign]
  · rw [ite_eq_right h, ite_eq_right (mt hmem.mp h)]

theorem mul_prefixColAntisymmetrizer_left (R : Type*) [CommRing R] (t : YoungTableau μ) (j : ℕ)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ prefixColSubgroup t j) :
    MonoidAlgebra.single q (1 : R) * prefixColAntisymmetrizer R t j =
      ((Equiv.Perm.sign q : ℤ) : R) • prefixColAntisymmetrizer R t j := by
  classical
  rw [prefixColAntisymmetrizer_def,
    single_mul_subgroupCharSum _ _ ⟨q, hq⟩]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply, Equiv.Perm.sign_inv]

/-- The **`j`-polytabloid** `e_t^j = b_t^j · {t}` in the Young permutation module `M^μ`. -/
noncomputable def prefixPolytabloid (R : Type*) [CommRing R] (t : YoungTableau μ) (j : ℕ) :
    (permutationModule (R := R) (shapePartition μ)).V :=
  (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
    (prefixColAntisymmetrizer R t j) (MonoidAlgebra.single (tabloid t) 1)

theorem prefixPolytabloid_def (R : Type*) [CommRing R] (t : YoungTableau μ) (j : ℕ) :
    prefixPolytabloid R t j =
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (prefixColAntisymmetrizer R t j) (MonoidAlgebra.single (tabloid t) 1) :=
  (rfl)

/-- At `j = 0`, the `0`-polytabloid is the bare tabloid `{t}`. -/
@[simp]
theorem prefixPolytabloid_zero (R : Type*) [CommRing R] (t : YoungTableau μ) :
    prefixPolytabloid R t 0 = MonoidAlgebra.single (tabloid t) 1 := by
  rw [prefixPolytabloid_def, prefixColAntisymmetrizer_zero, map_one, one_apply_eq_self]

/-- For `j ≥ μ.rowLen 1`, the `j`-polytabloid equals the full polytabloid `e_t`. -/
theorem prefixPolytabloid_eq_polytabloid_of_rowLen_one_le (R : Type*) [CommRing R]
    (t : YoungTableau μ) {j : ℕ} (h : μ.rowLen 1 ≤ j) :
    prefixPolytabloid R t j = polytabloid (R := R) t := by
  rw [prefixPolytabloid_def, polytabloid_def,
    prefixColAntisymmetrizer_eq_columnAntisymmetrizer R t h]

/-- Relabeling a tableau translates its `j`-polytabloid: `e_{σt}^j = σ · e_t^j`. -/
@[simp]
theorem prefixPolytabloid_relabel (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (j : ℕ) :
    prefixPolytabloid R (relabel σ t) j =
      (permutationModule (R := R) (shapePartition μ)).ρ σ (prefixPolytabloid R t j) := by
  rw [prefixPolytabloid_def, prefixPolytabloid_def, prefixColAntisymmetrizer_relabel,
    map_mul, map_mul, Representation.asAlgebraHom_single_one,
    Representation.asAlgebraHom_single_one, tabloid_relabel]
  simp only [mul_apply_eq_comp, Representation.ofMulAction_single, smul_smul,
    inv_mul_cancel, one_smul]

/-- Relabeling by `q ∈ C_t^j` scales the `j`-polytabloid by `sgn(q)`. -/
theorem prefixPolytabloid_relabel_of_mem (R : Type*) [CommRing R] {t : YoungTableau μ} {j : ℕ}
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ prefixColSubgroup t j) :
    prefixPolytabloid R (relabel q t) j =
      ((Equiv.Perm.sign q : ℤ) : R) • prefixPolytabloid R t j := by
  rw [prefixPolytabloid_relabel, prefixPolytabloid_def, ← Representation.asAlgebraHom_single_one,
    ← mul_apply_eq_comp, ← map_mul, mul_prefixColAntisymmetrizer_left R t j hq, map_smul,
    LinearMap.smul_apply]

/-- For a general Young diagram, `prefixColAntisymmetrizer R t j₂` factors on the left through
`prefixColAntisymmetrizer R t j₁` whenever `j₁ ≤ j₂` (using coset representatives of
`C_t^{j₁}` in `C_t^{j₂}`). -/
theorem prefixPolytabloid_mem_span_of_le (R : Type*) [CommRing R] (t : YoungTableau μ)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    prefixPolytabloid R t j₂ ∈
      Submodule.span R (Set.range fun u : YoungTableau μ ↦ prefixPolytabloid R u j₁) := by
  classical
  let H₁ : Subgroup (prefixColSubgroup t j₂) :=
    (prefixColSubgroup t j₁).subgroupOf (prefixColSubgroup t j₂)
  let rep : (prefixColSubgroup t j₂) ⧸ H₁ → prefixColSubgroup t j₂ := Quotient.out
  have hfac : prefixColAntisymmetrizer R t j₂ =
      ∑ q : (prefixColSubgroup t j₂) ⧸ H₁,
        ((Equiv.Perm.sign ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
          (MonoidAlgebra.single ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card)) 1 *
            prefixColAntisymmetrizer R t j₁) := by
    ext σ
    rw [prefixColAntisymmetrizer_coeff, MonoidAlgebra.coeff_sum, sum_apply]
    have hcoeff : ∀ (q : (prefixColSubgroup t j₂) ⧸ H₁),
        (((Equiv.Perm.sign ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
          (MonoidAlgebra.single ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card)) 1 *
            prefixColAntisymmetrizer R t j₁)).coeff σ =
          ((Equiv.Perm.sign ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card)) : ℤ) : R) *
            if ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card))⁻¹ * σ ∈
                prefixColSubgroup t j₁ then
              ((Equiv.Perm.sign
                (((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card))⁻¹ * σ) : ℤ) : R)
            else 0 := by
      intro q
      rw [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
        MonoidAlgebra.coeff_single_mul_apply, one_mul, prefixColAntisymmetrizer_coeff]
    by_cases hσ : σ ∈ prefixColSubgroup t j₂
    · rw [ite_eq_left hσ]
      let q₀ : (prefixColSubgroup t j₂) ⧸ H₁ := QuotientGroup.mk ⟨σ, hσ⟩
      rw [Finset.sum_eq_single q₀]
      · rw [hcoeff q₀]
        have hmem : ((rep q₀ : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card))⁻¹ * σ ∈
            prefixColSubgroup t j₁ := by
          have hq : QuotientGroup.mk (rep q₀) =
              QuotientGroup.mk (⟨σ, hσ⟩ : prefixColSubgroup t j₂) :=
            Quotient.out_eq' q₀
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hq
          exact hq
        rw [ite_eq_left hmem, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul,
          ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one, one_mul]
      · intro q _ hqne
        rw [hcoeff q]
        have hnot : ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card))⁻¹ * σ ∉
            prefixColSubgroup t j₁ := by
          intro hmem
          apply hqne
          have hmem' : (rep q)⁻¹ * ⟨σ, hσ⟩ ∈ H₁ := by
            rw [Subgroup.mem_subgroupOf]
            exact hmem
          have heq : QuotientGroup.mk (rep q) =
              QuotientGroup.mk (⟨σ, hσ⟩ : prefixColSubgroup t j₂) :=
            QuotientGroup.eq.mpr hmem'
          exact (Quotient.out_eq' q).symm.trans heq
        rw [ite_eq_right hnot, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right hσ]
      refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
      rw [hcoeff q]
      have hnot : ((rep q : prefixColSubgroup t j₂) : Equiv.Perm (Fin μ.card))⁻¹ * σ ∉
          prefixColSubgroup t j₁ := by
        intro hmem
        apply hσ
        have hmem2 := prefixColSubgroup_mono t h hmem
        have hmul := mul_mem (rep q).property hmem2
        simpa using hmul
      rw [ite_eq_right hnot, mul_zero]
  rw [prefixPolytabloid_def, hfac, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_mul, mul_apply_eq_comp,
    Representation.asAlgebraHom_single_one]
  refine Submodule.smul_mem _ _ ?_
  rw [← prefixPolytabloid_def, ← prefixPolytabloid_relabel]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- For a two-row diagram (`μ.rowLen 2 = 0`) and `j < μ.rowLen 1`, the `(j + 1)`-prefix column
antisymmetrizer factors as `(1 - (t(0, j) t(1, j))) * b_t^j`. -/
theorem prefixColAntisymmetrizer_succ_of_twoRow (R : Type*) [CommRing R]
    (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) {j : ℕ} (hj : j < μ.rowLen 1) :
    let a := t ⟨(0, j), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr (hj.trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩
    let b := t ⟨(1, j), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj)⟩
    prefixColAntisymmetrizer R t (j + 1) =
      (1 - MonoidAlgebra.single (Equiv.swap a b) 1) * prefixColAntisymmetrizer R t j := by
  intro a b
  have ha_row : rowIndex t a = 0 := rowIndex_apply t _
  have ha_col : colIndex t a = j := colIndex_apply t _
  have hb_row : rowIndex t b = 1 := rowIndex_apply t _
  have hb_col : colIndex t b = j := colIndex_apply t _
  have hab : a ≠ b := fun h ↦ by
    have := congrArg (rowIndex t) h
    rw [ha_row, hb_row] at this
    omega
  have hcol_j : ∀ k : Fin μ.card, colIndex t k = j → k = a ∨ k = b := by
    intro k hk
    have hrow_lt : rowIndex t k < 2 := by
      by_contra hge
      have hmem : (2, colIndex t k) ∈ μ :=
        μ.up_left_mem (Nat.le_of_not_lt hge) le_rfl (rowIndex_colIndex_mem t k)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hrow_lt with h0 | h1
    · left
      have hr0 : rowIndex t k = 0 := by omega
      exact rowIndex_colIndex_injective t (Prod.ext (hr0.trans ha_row.symm) (hk.trans ha_col.symm))
    · right
      exact rowIndex_colIndex_injective t (Prod.ext (h1.trans hb_row.symm) (hk.trans hb_col.symm))
  have hswap_mem : Equiv.swap a b ∈ prefixColSubgroup t (j + 1) := by
    intro k
    refine ⟨fun _ ↦ ?_, fun hle ↦ ?_⟩
    · rcases eq_or_ne k a with rfl | hka
      · rw [Equiv.swap_apply_left, ha_col, hb_col]
      · rcases eq_or_ne k b with rfl | hkb
        · rw [Equiv.swap_apply_right, ha_col, hb_col]
        · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
    · exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)
  have hnot_swap : ∀ τ ∈ prefixColSubgroup t j, Equiv.swap a b * τ ∉ prefixColSubgroup t j := by
    intro τ hτ hmem
    have h1 := (hτ a).2 (by omega)
    have h2' := (hmem a).2 (by omega)
    rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_left] at h2'
    exact hab h2'.symm
  classical
  ext σ
  rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, sub_apply,
    prefixColAntisymmetrizer_coeff, prefixColAntisymmetrizer_coeff,
    MonoidAlgebra.coeff_single_mul_apply, prefixColAntisymmetrizer_coeff, one_mul]
  have hinv : (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.swap_inv a b
  rw [hinv]
  by_cases hσj : σ ∈ prefixColSubgroup t j
  · have hσj1 : σ ∈ prefixColSubgroup t (j + 1) :=
      prefixColSubgroup_mono t (Nat.le_succ j) hσj
    rw [ite_eq_left hσj1, ite_eq_left hσj, ite_eq_right (hnot_swap σ hσj), sub_zero]
  · by_cases hσs : Equiv.swap a b * σ ∈ prefixColSubgroup t j
    · have hσj1 : σ ∈ prefixColSubgroup t (j + 1) := by
        have hmul := mul_mem hswap_mem (prefixColSubgroup_mono t (Nat.le_succ j) hσs)
        rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at hmul
      rw [ite_eq_left hσj1, ite_eq_right hσj, ite_eq_left hσs, zero_sub, map_mul,
        Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
        Int.cast_neg, neg_neg]
    · have hσnot : σ ∉ prefixColSubgroup t (j + 1) := by
        intro hσj1
        have ha_eq : colIndex t (σ a) = j := by rw [(hσj1 a).1 (by omega), ha_col]
        rcases hcol_j (σ a) ha_eq with hσa | hσa
        · have hb_eq : colIndex t (σ b) = j := by rw [(hσj1 b).1 (by omega), hb_col]
          have hσb : σ b = b := by
            rcases hcol_j (σ b) hb_eq with hba | hbb
            · exact absurd (σ.injective (hba.trans hσa.symm)) hab.symm
            · exact hbb
          apply hσj
          intro k
          refine ⟨fun hk ↦ (hσj1 k).1 (Nat.lt_succ_of_lt hk), fun hk ↦ ?_⟩
          rcases eq_or_lt_of_le hk with hkj | hkj
          · rcases hcol_j k hkj.symm with rfl | rfl <;> assumption
          · exact (hσj1 k).2 hkj
        · have hb_eq : colIndex t (σ b) = j := by rw [(hσj1 b).1 (by omega), hb_col]
          have hσb : σ b = a := by
            rcases hcol_j (σ b) hb_eq with hba | hbb
            · exact hba
            · exact absurd (σ.injective (hbb.trans hσa.symm)) hab.symm
          apply hσs
          intro k
          have hmul_mem := mul_mem hswap_mem hσj1
          refine ⟨fun hk ↦ (hmul_mem k).1 (Nat.lt_succ_of_lt hk), fun hk ↦ ?_⟩
          rcases eq_or_lt_of_le hk with hkj | hkj
          · rcases hcol_j k hkj.symm with rfl | rfl
            · rw [Equiv.Perm.mul_apply, hσa, Equiv.swap_apply_right]
            · rw [Equiv.Perm.mul_apply, hσb, Equiv.swap_apply_left]
          · exact (hmul_mem k).2 hkj
      rw [ite_eq_right hσnot, ite_eq_right hσj, ite_eq_right hσs, sub_self]

/-- For a two-row diagram (`μ.rowLen 2 = 0`) and `j ≤ μ.rowLen 1`, the `j`-prefix column
antisymmetrizer is the ordered `List.prod` of `(1 - (t(0, r) t(1, r)))` for `r ∈ List.finRange j`
(pairwise commuting factors). -/
theorem prefixColAntisymmetrizer_eq_prod_of_twoRow (R : Type*) [CommRing R]
    (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) {j : ℕ} (hj : j ≤ μ.rowLen 1) :
    prefixColAntisymmetrizer R t j =
      ((List.finRange j).map fun r ↦
        1 - MonoidAlgebra.single
          (Equiv.swap
            (t ⟨(0, r.val), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_rowLen.mpr
                ((r.isLt.trans_le hj).trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩)
            (t ⟨(1, r.val), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_rowLen.mpr (r.isLt.trans_le hj))⟩))
          (1 : R)).prod := by
  let f : ℕ → MonoidAlgebra R (Equiv.Perm (Fin μ.card)) := fun r ↦
    if hr : r < μ.rowLen 1 then
      1 - MonoidAlgebra.single
        (Equiv.swap
          (t ⟨(0, r), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_rowLen.mpr
              (hr.trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩)
          (t ⟨(1, r), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_rowLen.mpr hr)⟩))
        (1 : R)
    else 1
  have hcomm : ∀ r s : ℕ, Commute (f r) (f s) := by
    intro r s
    by_cases hr : r < μ.rowLen 1 <;> by_cases hs : s < μ.rowLen 1
    · simp only [f, dite_eq_left hr, dite_eq_left hs]
      rcases eq_or_ne r s with rfl | hrs
      · exact Commute.refl _
      · have hdisj : Equiv.Perm.Disjoint
            (Equiv.swap
              (t ⟨(0, r), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  (hr.trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩)
              (t ⟨(1, r), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr hr)⟩))
            (Equiv.swap
              (t ⟨(0, s), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  (hs.trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩)
              (t ⟨(1, s), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr hs)⟩)) := by
          intro x
          by_cases hx : colIndex t x = s
          · left
            refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
            · intro h; have := congrArg (colIndex t) h; simp at this; omega
            · intro h; have := congrArg (colIndex t) h; simp at this; omega
          · right
            refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
            · intro h; subst h; simp at hx
            · intro h; subst h; simp at hx
        refine Commute.sub_left (Commute.one_left _) (Commute.sub_right (Commute.one_right _) ?_)
        change MonoidAlgebra.single _ (1 : R) * MonoidAlgebra.single _ (1 : R) =
          MonoidAlgebra.single _ (1 : R) * MonoidAlgebra.single _ (1 : R)
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hdisj.commute.eq]
    · simp only [f, dite_eq_right hs]; exact Commute.one_right _
    · simp only [f, dite_eq_right hr]; exact Commute.one_left _
    · simp only [f, dite_eq_right hr]; exact Commute.one_left _
  have hlist : ∀ k : ℕ, (hk : k ≤ μ.rowLen 1) →
      ((List.finRange k).map fun r ↦
        1 - MonoidAlgebra.single
          (Equiv.swap
            (t ⟨(0, r.val), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_rowLen.mpr
                ((r.isLt.trans_le hk).trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩)
            (t ⟨(1, r.val), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_rowLen.mpr (r.isLt.trans_le hk))⟩))
          (1 : R)) = (List.range k).map f := by
    intro k hk
    have hfr : (List.finRange k).map Fin.val = List.range k :=
      List.ext_getElem (by simp) (by simp)
    rw [← hfr, List.map_map]
    refine List.map_congr_left fun r _ ↦ ?_
    have hrk : (r : ℕ) < μ.rowLen 1 := r.isLt.trans_le hk
    simp only [Function.comp_apply, f, dite_eq_left hrk]
  have hmain : ∀ k : ℕ, k ≤ μ.rowLen 1 →
      prefixColAntisymmetrizer R t k = ((List.range k).map f).prod := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : k < μ.rowLen 1 := Nat.lt_of_succ_le hk
      rw [prefixColAntisymmetrizer_succ_of_twoRow R h2 t hk1, ih (Nat.le_of_succ_le hk),
        List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      have hf : f k =
          1 - MonoidAlgebra.single
            (Equiv.swap
              (t ⟨(0, k), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  (hk1.trans_le (μ.rowLen_anti 0 1 (Nat.zero_le 1))))⟩)
              (t ⟨(1, k), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr hk1)⟩))
            (1 : R) := by
        simp [f, hk1]
      rw [← hf]
      exact Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
        exact hcomm k r
  rw [hlist j hj]
  exact hmain j hj

end TauCeti.YoungTableau

namespace SymmetricGroup

open TauCeti

/-- The **`j`-th Specht filtration subrepresentation** `S^{(μ, j)}` of `M^μ`, spanned over `R` by
all `j`-polytabloids `e_t^j`. -/
noncomputable def spechtFiltration (R : Type*) [CommRing R] (μ : YoungDiagram) (j : ℕ) :
    Subrepresentation (permutationModule (R := R) (shapePartition μ)).ρ where
  toSubmodule :=
    Submodule.span R (Set.range fun t : YoungTableau μ ↦ YoungTableau.prefixPolytabloid R t j)
  apply_mem_toSubmodule σ _ hv := by
    have h : Submodule.span R
          (Set.range fun t : YoungTableau μ ↦ YoungTableau.prefixPolytabloid R t j) ≤
        (Submodule.span R
          (Set.range fun t : YoungTableau μ ↦ YoungTableau.prefixPolytabloid R t j)).comap
          ((permutationModule (R := R) (shapePartition μ)).ρ σ) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span
        ⟨YoungTableau.relabel σ t, YoungTableau.prefixPolytabloid_relabel R σ t j⟩
    exact h hv

@[simp]
theorem spechtFiltration_toSubmodule (R : Type*) [CommRing R] (μ : YoungDiagram) (j : ℕ) :
    (spechtFiltration R μ j).toSubmodule =
      Submodule.span R (Set.range fun t : YoungTableau μ ↦ YoungTableau.prefixPolytabloid R t j) :=
  (rfl)

theorem prefixPolytabloid_mem_spechtFiltration (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (j : ℕ) :
    YoungTableau.prefixPolytabloid R t j ∈ spechtFiltration R μ j :=
  Submodule.subset_span ⟨t, rfl⟩

/-- At `j = 0`, the Specht filtration is the entire Young permutation module `⊤`. -/
@[simp]
theorem spechtFiltration_zero (R : Type*) [CommRing R] (μ : YoungDiagram) :
    spechtFiltration R μ 0 = ⊤ := by
  apply Subrepresentation.toSubmodule_injective
  rw [spechtFiltration_toSubmodule, Subrepresentation.toSubmodule_top, eq_top_iff]
  intro v _
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
  | single q r =>
    obtain ⟨t, rfl⟩ := YoungTableau.tabloid_surjective (μ := μ) q
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
    refine Submodule.smul_mem _ r ?_
    rw [← YoungTableau.prefixPolytabloid_zero R t]
    exact Submodule.subset_span ⟨t, rfl⟩

/-- The Specht filtration is antitone in `j`: `j₁ ≤ j₂ → S^{(μ, j₂)} ≤ S^{(μ, j₁)}`. -/
theorem spechtFiltration_antitone (R : Type*) [CommRing R] (μ : YoungDiagram)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    spechtFiltration R μ j₂ ≤ spechtFiltration R μ j₁ := by
  change (spechtFiltration R μ j₂).toSubmodule ≤ (spechtFiltration R μ j₁).toSubmodule
  rw [spechtFiltration_toSubmodule, spechtFiltration_toSubmodule, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact YoungTableau.prefixPolytabloid_mem_span_of_le R t h

/-- For `j ≥ μ.rowLen 1`, the Specht filtration stabilizes at the Specht module `S^μ`. -/
theorem spechtFiltration_eq_spechtSubrepresentation (R : Type*) [CommRing R] (μ : YoungDiagram)
    {j : ℕ} (h : μ.rowLen 1 ≤ j) :
    spechtFiltration R μ j = spechtSubrepresentation (R := R) μ := by
  apply Subrepresentation.toSubmodule_injective
  rw [spechtFiltration_toSubmodule, spechtSubrepresentation_toSubmodule]
  congr 1
  ext v
  simp [YoungTableau.prefixPolytabloid_eq_polytabloid_of_rowLen_one_le R _ h]

end SymmetricGroup
