/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.StandardBasis

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Inclusion Maps and Exact Specht Series for Two-Row Permutation Modules

This module develops the downward and upward subset inclusion maps `ψ_{k, j}` and `ψ^↑_{j, k}`
between two-row Young permutation modules `M^{(m - k, k)}` and `M^{(m - j, j)}`, their exact
evaluations on `j`-polytabloids via tableau truncation, the exact dimensions of the Specht
filtration `S^{(m - k, j)(m - k, k)}`, and the resulting Specht series isomorphism over any field:
`S^{(m - k, j)(m - k, k)} / S^{(m - k, j + 1)(m - k, k)} ≃ S^{(m - j, j)}`.

## Main declarations

- `SymmetricGroup.twoRowInclusionHom`, `SymmetricGroup.twoRowInclusionHom_single`,
  `SymmetricGroup.twoRowUpInclusionHom`, `SymmetricGroup.twoRowUpInclusionHom_single`:
  downward and upward `Equiv.Perm (Fin m)`-intertwining inclusion maps.
- `TauCeti.YoungTableau.twoRowTruncate`, `TauCeti.YoungTableau.twoRowTruncate_apply_row_one`,
  `TauCeti.YoungTableau.twoRowTruncate_apply_row_zero_lt`,
  `TauCeti.YoungTableau.rowIndex_twoRowTruncate_eq_one_iff`,
  `TauCeti.YoungTableau.twoRowTruncate_surjective`:
  two-row tableau truncation moving row-1 entries in columns `j, ..., k - 1` to the end of row 0.
- `SymmetricGroup.twoRowInclusionHom_prefixPolytabloid`,
  `SymmetricGroup.twoRowInclusionHom_prefixPolytabloid_succ_eq_zero`:
  evaluation of `ψ_{k, j}` on `j`-polytabloids and vanishing on `(j + 1)`-polytabloids.
- `SymmetricGroup.twoRowSpechtFiltration`, `SymmetricGroup.twoRowSpechtSubrep`,
  `SymmetricGroup.twoRowSpechtFiltration_zero`, `SymmetricGroup.twoRowSpechtFiltration_antitone`,
  `SymmetricGroup.finrank_twoRowSpechtSubrep`,
  `SymmetricGroup.map_spechtFiltration_twoRowInclusionHom`,
  `SymmetricGroup.twoRowSpechtFiltration_succ_le_ker`,
  `SymmetricGroup.finrank_twoRowSpechtFiltration`,
  `SymmetricGroup.ker_twoRowInclusionHom_inf_spechtFiltration`,
  `SymmetricGroup.spechtFiltrationQuotientEquivSpecht`:
  transported Specht filtration in `M^{(m - k, k)}`, dimension formulas, and exact Specht series.

## References

* Joshua E. Ducey, Colby J. Sherwood, *A representation-theoretic computation of the rank of
  $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*, arXiv:2205.04660 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace SymmetricGroup

open TauCeti
open scoped SymmetricGroup

private def mapCardFinsetEmbedding {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Finset (Fin m) ↪ Finset (Fin m) where
  toFun T := T.map σ.toEmbedding
  inj' T₁ T₂ h := by
    ext x
    have hx := Finset.ext_iff.mp h (σ x)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
    constructor
    · intro h1
      obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h1, rfl⟩
      exact (σ.injective hyx) ▸ hy
    · intro h2
      obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h2, rfl⟩
      exact (σ.injective hyx) ▸ hy

@[simp]
private theorem mapCardFinsetEmbedding_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    mapCardFinsetEmbedding σ T = T.map σ.toEmbedding :=
  rfl

/-- The **downward inclusion intertwining map** `ψ_{k, j} : M^{(m-k, k)} → M^{(m-j, j)}`
sending a `k`-subset tabloid `{S}` to the sum of all `j`-subset tabloids `{T}` with `T ⊆ S`. -/
noncomputable def twoRowInclusionHom (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hj : 2 * j ≤ m) :
    Representation.IntertwiningMap
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ
      (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ := by
  classical
  let e_k := twoRowTabloidEquivFinset m k hk
  let e_j := twoRowTabloidEquivFinset m j hj
  let f' : (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).V →ₗ[R]
      (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).V :=
    (MonoidAlgebra.basis _ R).constr R fun q ↦
      ∑ T ∈ (Finset.powersetCard j (e_k q).val).attach,
        MonoidAlgebra.single (e_j.symm ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩) (1 : R)
  refine f'.intertwiningMap_of_isIntertwiningMap _ _ fun σ v ↦ ?_
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
    change f' ((permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ σ
        (r • MonoidAlgebra.single q (1 : R))) =
      (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ σ
        (f' (r • MonoidAlgebra.single q (1 : R)))
    rw [map_smul, LinearMap.map_smul, LinearMap.map_smul, map_smul]
    congr 1
    have hact : (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ σ
        (MonoidAlgebra.single q (1 : R)) = MonoidAlgebra.single (σ • q) (1 : R) :=
      Representation.ofMulAction_single σ q 1
    rw [hact]
    have hcon1 : f' (MonoidAlgebra.single (σ • q) (1 : R)) =
        ∑ T ∈ (Finset.powersetCard j (e_k (σ • q)).val).attach,
          MonoidAlgebra.single (e_j.symm ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩)
              (1 : R) := by
      change ((MonoidAlgebra.basis _ R).constr R _) (MonoidAlgebra.single (σ • q) (1 : R)) = _
      rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
    have hcon2 : f' (MonoidAlgebra.single q (1 : R)) =
        ∑ T ∈ (Finset.powersetCard j (e_k q).val).attach,
          MonoidAlgebra.single (e_j.symm ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩)
              (1 : R) := by
      change ((MonoidAlgebra.basis _ R).constr R _) (MonoidAlgebra.single q (1 : R)) = _
      rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
    rw [hcon1, hcon2, map_sum]
    have hattach1 :
        (∑ T ∈ (Finset.powersetCard j (e_k (σ • q)).val).attach,
          MonoidAlgebra.single (e_j.symm ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩)
              (1 : R)) =
        ∑ T ∈ Finset.powersetCard j (e_k (σ • q)).val,
          if hT : T.card = j then MonoidAlgebra.single (e_j.symm ⟨T, hT⟩) (1 : R) else 0 := by
      rw [← Finset.sum_attach (Finset.powersetCard j (e_k (σ • q)).val)
        (fun T ↦ if hT : T.card = j then MonoidAlgebra.single (e_j.symm ⟨T, hT⟩) (1 : R) else 0)]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [dite_eq_left (Finset.mem_powersetCard.mp T.property).2]
    have hattach2 :
        (∑ x ∈ (Finset.powersetCard j (e_k q).val).attach,
          (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ σ
            (MonoidAlgebra.single (e_j.symm ⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩)
                (1 : R))) =
        ∑ T ∈ Finset.powersetCard j (e_k q).val,
          if hT : T.card = j then
            (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ σ
              (MonoidAlgebra.single (e_j.symm ⟨T, hT⟩) (1 : R)) else 0 := by
      rw [← Finset.sum_attach (Finset.powersetCard j (e_k q).val)
        (fun T ↦ if hT : T.card = j then
          (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ σ
            (MonoidAlgebra.single (e_j.symm ⟨T, hT⟩) (1 : R)) else 0)]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [dite_eq_left (Finset.mem_powersetCard.mp T.property).2]
    rw [hattach1, hattach2]
    have hpow : Finset.powersetCard j (e_k (σ • q)).val =
        (Finset.powersetCard j (e_k q).val).map (mapCardFinsetEmbedding σ) := by
      ext U
      rw [Finset.mem_powersetCard, Finset.mem_map]
      simp only [e_k, twoRowTabloidEquivFinset_smul, smul_cardFinset_val,
        mapCardFinsetEmbedding_apply, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨U.map σ⁻¹.toEmbedding, ⟨?_, by simp [hcard]⟩, ?_⟩
        · intro x hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
          obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (hsub hy)
          have hzy' : σ z = y := hzy
          have hyx' : σ⁻¹ y = x := hyx
          have hzx : z = x := by
            rw [← hyx', ← hzy']
            exact (Equiv.symm_apply_apply σ z).symm
          exact hzx ▸ hz
        · ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, ⟨z, hz, hzx⟩, hxy⟩
            have hyz : y = z := by
              rw [← hxy, ← hzx]
              exact Equiv.apply_symm_apply σ z
            exact hyz ▸ hz
          · intro hy
            exact ⟨σ⁻¹ y, ⟨y, hy, rfl⟩, Equiv.apply_symm_apply σ y⟩
      · rintro ⟨T, ⟨hsub, hcard⟩, rfl⟩
        exact ⟨Finset.map_subset_map.mpr hsub, by simp [hcard]⟩
    rw [hpow, Finset.sum_map]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTc : T.card = j := (Finset.mem_powersetCard.mp hT).2
    have hTc' : (mapCardFinsetEmbedding σ T).card = j := by
      simp [mapCardFinsetEmbedding_apply, hTc]
    rw [dite_eq_left hTc', dite_eq_left hTc, Representation.ofMulAction_single]
    congr 1
    apply e_j.injective
    rw [Equiv.apply_symm_apply, twoRowTabloidEquivFinset_smul, Equiv.apply_symm_apply]
    rfl

/-- Evaluation of `twoRowInclusionHom` on a single tabloid basis vector, expressed via
`twoRowPermutationModuleEquiv`. -/
theorem twoRowInclusionHom_single (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hj : 2 * j ≤ m)
    (q : Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m k hk)) :
    twoRowPermutationModuleEquiv R m j hj
        (twoRowInclusionHom R hk hj (MonoidAlgebra.single q 1)) =
      ∑ T : {S : Finset (Fin m) // S.card = j},
        if T.val ⊆ (twoRowTabloidEquivFinset m k hk q).val then
          MonoidAlgebra.single T (1 : R)
        else 0 := by
  classical
  have hdef : twoRowInclusionHom R hk hj (MonoidAlgebra.single q 1) =
      ∑ T ∈ (Finset.powersetCard j (twoRowTabloidEquivFinset m k hk q).val).attach,
        MonoidAlgebra.single
          ((twoRowTabloidEquivFinset m j hj).symm ⟨T.val,
              (Finset.mem_powersetCard.mp T.property).2⟩)
          (1 : R) := by
    change ((MonoidAlgebra.basis _ R).constr R _) (MonoidAlgebra.single q 1) = _
    rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  rw [hdef, map_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ ↦ ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp T.property).1⟩
  · intro T₁ _ T₂ _ h
    exact Subtype.ext (congrArg (Subtype.val : {S : Finset (Fin m) // S.card = j} → _) h)
  · intro S hS
    have hsub : S.val ⊆ (twoRowTabloidEquivFinset m k hk q).val := (Finset.mem_filter.mp hS).2
    exact ⟨⟨S.val, Finset.mem_powersetCard.mpr ⟨hsub, S.property⟩⟩, Finset.mem_attach _ _, rfl⟩
  · intro T _
    exact (twoRowPermutationModuleEquiv_single R m j hj _ (1 : R)).trans
      (by rw [Equiv.apply_symm_apply])

/-- The **upward inclusion intertwining map** `ψ^↑_{j, k} : M^{(m-j, j)} → M^{(m-k, k)}`
sending a `j`-subset tabloid `{T}` to the sum of all `k`-subset tabloids `{S}` with `T ⊆ S`. -/
noncomputable def twoRowUpInclusionHom (R : Type*) [CommRing R] {m j k : ℕ}
    (hj : 2 * j ≤ m) (hk : 2 * k ≤ m) :
    Representation.IntertwiningMap
      (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ := by
  classical
  let e_j := twoRowTabloidEquivFinset m j hj
  let e_k := twoRowTabloidEquivFinset m k hk
  let f : (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).V →ₗ[R]
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).V :=
    (MonoidAlgebra.basis _ R).constr R fun q ↦
      ∑ S : {S : Finset (Fin m) // S.card = k},
        if (e_j q).val ⊆ S.val then MonoidAlgebra.single (e_k.symm S) (1 : R) else 0
  refine f.intertwiningMap_of_isIntertwiningMap _ _ fun σ v ↦ ?_
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
    change f ((permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ σ
        (r • MonoidAlgebra.single q (1 : R))) =
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ σ
        (f (r • MonoidAlgebra.single q (1 : R)))
    rw [map_smul, LinearMap.map_smul, LinearMap.map_smul, map_smul]
    congr 1
    have hact : (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ σ
        (MonoidAlgebra.single q (1 : R)) = MonoidAlgebra.single (σ • q) (1 : R) :=
      Representation.ofMulAction_single σ q 1
    rw [hact]
    have hcon1 : f (MonoidAlgebra.single (σ • q) (1 : R)) =
        ∑ S : {S : Finset (Fin m) // S.card = k},
          if (e_j (σ • q)).val ⊆ S.val then MonoidAlgebra.single (e_k.symm S) (1 : R) else 0 := by
      change ((MonoidAlgebra.basis _ R).constr R _) (MonoidAlgebra.single (σ • q) (1 : R)) = _
      rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
    have hcon2 : f (MonoidAlgebra.single q (1 : R)) =
        ∑ S : {S : Finset (Fin m) // S.card = k},
          if (e_j q).val ⊆ S.val then MonoidAlgebra.single (e_k.symm S) (1 : R) else 0 := by
      change ((MonoidAlgebra.basis _ R).constr R _) (MonoidAlgebra.single q (1 : R)) = _
      rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
    rw [hcon1, hcon2, map_sum]
    refine Fintype.sum_equiv
      (MulAction.toPerm σ : Equiv.Perm {S : Finset (Fin m) // S.card = k}).symm _ _ fun S ↦ ?_
    simp only [MulAction.toPerm_symm_apply, twoRowTabloidEquivFinset_smul,
      smul_cardFinset_val, e_j]
    have hsub_iff : (twoRowTabloidEquivFinset m j hj q).val.map σ.toEmbedding ⊆ S.val ↔
        (twoRowTabloidEquivFinset m j hj q).val ⊆ S.val.map σ⁻¹.toEmbedding := by
      constructor
      · intro h x hx
        have hx' : σ x ∈ S.val := h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        exact Finset.mem_map.mpr ⟨σ x, hx', Equiv.symm_apply_apply σ x⟩
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp (h hx)
        have hxz : z = σ x := by
          have := congrArg σ hzx
          simpa using this
        simpa [← hxz] using hz
    split_ifs with h1 h2 h2
    · rw [Representation.ofMulAction_single]
      congr 1
      apply e_k.injective
      rw [Equiv.apply_symm_apply, twoRowTabloidEquivFinset_smul, Equiv.apply_symm_apply]
      exact (smul_inv_smul σ S).symm
    · exact absurd (hsub_iff.mp h1) h2
    · exact absurd (hsub_iff.mpr h2) h1
    · rw [map_zero]

/-- Evaluation of `twoRowUpInclusionHom` on a single tabloid basis vector, expressed via
`twoRowPermutationModuleEquiv`. -/
theorem twoRowUpInclusionHom_single (R : Type*) [CommRing R] {m j k : ℕ}
    (hj : 2 * j ≤ m) (hk : 2 * k ≤ m)
    (q : Equiv.Perm (Fin m) ⧸ youngSubgroup (Nat.Partition.twoRow m j hj)) :
    twoRowPermutationModuleEquiv R m k hk
        (twoRowUpInclusionHom R hj hk (MonoidAlgebra.single q 1)) =
      ∑ S : {S : Finset (Fin m) // S.card = k},
        if (twoRowTabloidEquivFinset m j hj q).val ⊆ S.val then
          MonoidAlgebra.single S (1 : R)
        else 0 := by
  classical
  have hdef : twoRowUpInclusionHom R hj hk (MonoidAlgebra.single q 1) =
      ∑ S : {S : Finset (Fin m) // S.card = k},
        if (twoRowTabloidEquivFinset m j hj q).val ⊆ S.val then
          MonoidAlgebra.single ((twoRowTabloidEquivFinset m k hk).symm S) (1 : R)
        else 0 := by
    change ((MonoidAlgebra.basis _ R).constr R _) (MonoidAlgebra.single q 1) = _
    rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  rw [hdef, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with hsub
  · exact (twoRowPermutationModuleEquiv_single R m k hk _ (1 : R)).trans
      (by rw [Equiv.apply_symm_apply])
  · rw [map_zero]

end SymmetricGroup

namespace TauCeti.YoungTableau

open TauCeti SymmetricGroup

private def twoRowTruncatePair (m k j : ℕ) : ℕ × ℕ → ℕ × ℕ :=
  fun p ↦ if p.1 = 0 ∧ m - k ≤ p.2 then (1, j + (p.2 - (m - k))) else p

private def twoRowTruncateInvPair (m k j : ℕ) : ℕ × ℕ → ℕ × ℕ :=
  fun p ↦ if p.1 = 1 ∧ j ≤ p.2 then (0, (m - k) + (p.2 - j)) else p

private noncomputable def twoRowTruncateCellMap {m k j : ℕ} (hk : 2 * k ≤ m) (hjk : j ≤ k) :
    ↥(YoungDiagram.ofPartition (Nat.Partition.twoRow m j (by omega : 2 * j ≤ m))).cells ≃
      ↥(YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).cells where
  toFun c :=
    ⟨twoRowTruncatePair m k j c.val, by
      dsimp only [twoRowTruncatePair]
      by_cases h0 : c.val.1 = 0 ∧ m - k ≤ c.val.2
      · rw [ite_eq_left h0, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.rowLen_ofPartition_twoRow_one]
        have hc := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.property)
        rw [h0.1, YoungDiagram.rowLen_ofPartition_twoRow_zero] at hc
        change c.val.2 < m - j at hc
        omega
      · rw [ite_eq_right h0, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
        have hc := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.property)
        have hr : c.val.1 < 2 := by
          by_contra hge
          have hlen := YoungDiagram.rowLen_ofPartition_twoRow_of_two_le (m := m) (i := j)
            (by omega) (Nat.le_of_not_lt hge)
          change c.val.2 < (YoungDiagram.ofPartition (Nat.Partition.twoRow m j (by omega))).rowLen
            c.val.1 at hc
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr0 | hr1
        · have hcz : c.val.1 = 0 := by omega
          rw [hcz, YoungDiagram.rowLen_ofPartition_twoRow_zero]
          by_contra hge
          exact h0 ⟨hcz, Nat.le_of_not_lt hge⟩
        · rw [hr1, YoungDiagram.rowLen_ofPartition_twoRow_one] at hc ⊢
          omega⟩
  invFun c :=
    ⟨twoRowTruncateInvPair m k j c.val, by
      dsimp only [twoRowTruncateInvPair]
      by_cases h1 : c.val.1 = 1 ∧ j ≤ c.val.2
      · rw [ite_eq_left h1, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.rowLen_ofPartition_twoRow_zero]
        have hc := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.property)
        rw [h1.1, YoungDiagram.rowLen_ofPartition_twoRow_one] at hc
        change c.val.2 < k at hc
        omega
      · rw [ite_eq_right h1, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
        have hc := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.property)
        have hr : c.val.1 < 2 := by
          by_contra hge
          have hlen := YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hk (Nat.le_of_not_lt hge)
          change c.val.2 < (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).rowLen
            c.val.1 at hc
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr0 | hr1
        · have hcz : c.val.1 = 0 := by omega
          rw [hcz, YoungDiagram.rowLen_ofPartition_twoRow_zero] at hc ⊢
          omega
        · rw [hr1, YoungDiagram.rowLen_ofPartition_twoRow_one]
          by_contra hge
          exact h1 ⟨hr1, Nat.le_of_not_lt hge⟩⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only [twoRowTruncatePair, twoRowTruncateInvPair]
    by_cases h0 : c.val.1 = 0 ∧ m - k ≤ c.val.2
    · have h1 : ((if c.val.1 = 0 ∧
        m - k ≤ c.val.2 then (1, j + (c.val.2 - (m - k))) else c.val).1 = 1) ∧
          j ≤ (if c.val.1 = 0 ∧
              m - k ≤ c.val.2 then (1, j + (c.val.2 - (m - k))) else c.val).2 := by
        rw [ite_eq_left h0]
        exact ⟨rfl, Nat.le_add_right _ _⟩
      rw [ite_eq_left h1, ite_eq_left h0]
      ext <;> dsimp only <;> omega
    · have hc := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.property)
      have hnot1 : ¬ (((if c.val.1 = 0 ∧ m - k ≤ c.val.2 then
            (1, j + (c.val.2 - (m - k))) else c.val).1 = 1) ∧
          j ≤ (if c.val.1 = 0 ∧
              m - k ≤ c.val.2 then (1, j + (c.val.2 - (m - k))) else c.val).2) := by
        rw [ite_eq_right h0]
        rintro ⟨hr1, hjc⟩
        rw [hr1, YoungDiagram.rowLen_ofPartition_twoRow_one] at hc
        change c.val.2 < j at hc
        omega
      rw [ite_eq_right hnot1, ite_eq_right h0]
  right_inv c := by
    apply Subtype.ext
    dsimp only [twoRowTruncatePair, twoRowTruncateInvPair]
    by_cases h1 : c.val.1 = 1 ∧ j ≤ c.val.2
    · have h0 : ((if c.val.1 = 1 ∧
        j ≤ c.val.2 then (0, (m - k) + (c.val.2 - j)) else c.val).1 = 0) ∧
          m - k ≤ (if c.val.1 = 1 ∧
              j ≤ c.val.2 then (0, (m - k) + (c.val.2 - j)) else c.val).2 := by
        rw [ite_eq_left h1]
        exact ⟨rfl, Nat.le_add_right _ _⟩
      rw [ite_eq_left h0, ite_eq_left h1]
      ext <;> dsimp only <;> omega
    · have hc := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.property)
      have hnot0 : ¬ (((if c.val.1 = 1 ∧ j ≤ c.val.2 then
            (0, (m - k) + (c.val.2 - j)) else c.val).1 = 0) ∧
          m - k ≤ (if c.val.1 = 1 ∧
              j ≤ c.val.2 then (0, (m - k) + (c.val.2 - j)) else c.val).2) := by
        rw [ite_eq_right h1]
        rintro ⟨hr0, hkc⟩
        rw [hr0, YoungDiagram.rowLen_ofPartition_twoRow_zero] at hc
        change c.val.2 < m - k at hc
        omega
      rw [ite_eq_right hnot0, ite_eq_right h1]

/-- **Two-row tableau truncation**: given `j ≤ k` with `2 * k ≤ m` and a `(m - k, k)`-tableau `t`,
`twoRowTruncate hjk t` is the `(m - j, j)`-tableau keeping the first `j` columns' row-1 entries in
row 1 and moving the remaining `k - j` row-1 entries (columns `j, ..., k - 1`) to the end of row 0
(columns `m - k, ..., m - j - 1`). -/
noncomputable def twoRowTruncate {m k j : ℕ} {hk : 2 * k ≤ m} (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j (by omega))) :=
  (twoRowTruncateCellMap hk hjk).trans (t.trans (finCongr
    ((YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk)).trans
      (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j (by omega))).symm)))

/-- Unfolding the underlying bijection of `twoRowTruncate` on a cell `c`. -/
private theorem twoRowTruncate_apply_val {m k j : ℕ} {hk : 2 * k ≤ m} (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ↥(YoungDiagram.ofPartition (Nat.Partition.twoRow m j (by omega : 2 * j ≤ m))).cells) :
    (twoRowTruncate hjk t c : ℕ) = (t (twoRowTruncateCellMap hk hjk c) : ℕ) :=
  rfl

/-- On row 1 (columns `c < j`), `twoRowTruncate t hjk` carries the exact same label as `t`
(modulo `finCongr`). -/
theorem twoRowTruncate_apply_row_one {m k j : ℕ} {hk : 2 * k ≤ m} (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    {c : ℕ} (hc : c < j) :
    (twoRowTruncate hjk t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))⟩ : ℕ) =
      (t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩ : ℕ) := by
  rw [twoRowTruncate_apply_val]
  refine congrArg (fun x ↦ (t x : ℕ)) (Subtype.ext ?_)
  change twoRowTruncatePair m k j (1, c) = (1, c)
  simp [twoRowTruncatePair]

/-- On row 0 in columns `c < j`, `twoRowTruncate t hjk` carries the exact same label as `t`. -/
theorem twoRowTruncate_apply_row_zero_lt {m k j : ℕ} {hk : 2 * k ≤ m} (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    {c : ℕ} (hc : c < j) :
    (twoRowTruncate hjk t ⟨(0, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩ : ℕ) =
      (t ⟨(0, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩ : ℕ) := by
  rw [twoRowTruncate_apply_val]
  refine congrArg (fun x ↦ (t x : ℕ)) (Subtype.ext ?_)
  change twoRowTruncatePair m k j (0, c) = (0, c)
  rw [twoRowTruncatePair, ite_eq_right (fun h ↦ by exfalso; omega)]

/-- Row-1 entries of `twoRowTruncate t hjk` are exactly the row-1 entries of `t` in the first `j`
columns. -/
theorem rowIndex_twoRowTruncate_eq_one_iff {m k j : ℕ} {hk : 2 * k ≤ m} (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) (x : Fin m) :
    let ek := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
    let ej := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j (by omega)))
    rowIndex (twoRowTruncate hjk t) (ej.symm x) = 1 ↔
      rowIndex t (ek.symm x) = 1 ∧ colIndex t (ek.symm x) < j := by
  intro ek ej
  constructor
  · intro h1
    have hc : colIndex (twoRowTruncate hjk t) (ej.symm x) < j := by
      have := colIndex_lt_rowLen (twoRowTruncate hjk t) (ej.symm x)
      rwa [h1, YoungDiagram.rowLen_ofPartition_twoRow_one] at this
    set c := colIndex (twoRowTruncate hjk t) (ej.symm x)
    have hcell : (twoRowTruncate hjk t).symm (ej.symm x) =
        ⟨(1, c), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))⟩ := by
      apply Subtype.ext
      exact Prod.ext ((rowIndex_def _ _).symm.trans h1) (colIndex_def _ _).symm
    have hx : (twoRowTruncate hjk t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))⟩ : ℕ) = (x : ℕ) := by
      rw [← hcell, Equiv.apply_symm_apply]
      simp [ej]
    rw [twoRowTruncate_apply_row_one hjk t hc] at hx
    have htx : t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩ = ek.symm x := by
      apply Fin.ext
      simpa [ek] using hx
    rw [← htx, rowIndex_apply, colIndex_apply]
    exact ⟨rfl, hc⟩
  · rintro ⟨h1, hc⟩
    set c := colIndex t (ek.symm x)
    have hcell : t.symm (ek.symm x) =
        ⟨(1, c), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩ := by
      apply Subtype.ext
      exact Prod.ext ((rowIndex_def _ _).symm.trans h1) (colIndex_def _ _).symm
    have hx : (t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩ : ℕ) = (x : ℕ) := by
      rw [← hcell, Equiv.apply_symm_apply]
      simp [ek]
    have htr := twoRowTruncate_apply_row_one hjk t hc
    have htx : twoRowTruncate hjk t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))⟩ = ej.symm x := by
      apply Fin.ext
      rw [htr, hx]
      simp [ej]
    rw [← htx, rowIndex_apply]

/-- Every `(m - j, j)`-tableau arises as `twoRowTruncate t hjk` for some `(m - k, k)`-tableau `t`
whenever `j ≤ k` and `2 * k ≤ m`. -/
theorem twoRowTruncate_surjective {m k j : ℕ} {hk : 2 * k ≤ m} (hjk : j ≤ k) :
    Function.Surjective (twoRowTruncate (hk := hk) hjk) := by
  intro u
  obtain ⟨t₀⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))
  let ej := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j (by omega)))
  let ek := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  let σ : Equiv.Perm (Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow m j (by omega))).card) :=
    relabelPerm (twoRowTruncate hjk t₀) u
  let σ' : Equiv.Perm (Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).card) :=
    (ek.trans ej.symm).symm.permCongr σ
  refine ⟨relabel σ' t₀, ?_⟩
  ext c
  have htr : twoRowTruncate hjk (relabel σ' t₀) = relabel σ (twoRowTruncate hjk t₀) := by
    ext d
    have hL : (twoRowTruncate hjk (relabel σ' t₀) d : ℕ) =
        (σ' (t₀ (twoRowTruncateCellMap hk hjk d)) : ℕ) := by
      rw [twoRowTruncate_apply_val, relabel_apply]
    have hR : (relabel σ (twoRowTruncate hjk t₀) d : ℕ) =
        (σ (twoRowTruncate hjk t₀ d) : ℕ) := by
      rw [relabel_apply]
    rw [hL, hR]
    dsimp only [σ', Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, ek, ej, finCongr_apply, Fin.val_cast]
    rfl
  rw [htr, relabel_relabelPerm]

end TauCeti.YoungTableau

namespace SymmetricGroup

open TauCeti

private theorem asAlgebraHom_intertwining {R G V₁ V₂ : Type*} [CommRing R] [Group G]
    [AddCommMonoid V₁] [AddCommMonoid V₂] [Module R V₁] [Module R V₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (x : MonoidAlgebra R G) (v : V₁) :
    f (ρ₁.asAlgebraHom x v) = ρ₂.asAlgebraHom x (f v) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, hx₁, hx₂, map_add, LinearMap.add_apply]
  | single σ r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one,
      f.isIntertwining]

private theorem asAlgebraHom_permutationModuleShapePartitionEquiv (R : Type*) [CommRing R]
    {m : ℕ} (ν : m.Partition) (x : MonoidAlgebra R (Equiv.Perm (Fin m)))
    (v : (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition ν))).V) :
    let e := finCongr (YoungDiagram.card_ofPartition ν)
    permutationModuleShapePartitionEquiv R ν
      ((permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition ν))).ρ.asAlgebraHom
        (MonoidAlgebra.mapDomain e.symm.permCongr x) v) =
      (permutationModule (R := R) ν).ρ.asAlgebraHom x
        (permutationModuleShapePartitionEquiv R ν v) := by
  intro e
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, map_zero, LinearMap.zero_apply, map_zero,
      map_zero, LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, hx₁, hx₂]
  | single σ r =>
    rw [MonoidAlgebra.mapDomain_single, ← mul_one r, ← smul_eq_mul,
      ← MonoidAlgebra.smul_single, ← MonoidAlgebra.smul_single, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    congr 1
    exact LinearMap.congr_fun ((permutationModuleShapePartitionEquiv R ν).isIntertwining' σ) v

private theorem permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : β) :
    e.symm.permCongr (Equiv.swap a b) = Equiv.swap (e.symm a) (e.symm b) := by
  ext z
  rw [Equiv.permCongr_apply, Equiv.symm_symm]
  by_cases h1 : e z = a
  · have hz : z = e.symm a := (Equiv.eq_symm_apply e).mpr h1
    rw [h1, Equiv.swap_apply_left, hz, Equiv.swap_apply_left]
  · by_cases h2 : e z = b
    · have hz : z = e.symm b := (Equiv.eq_symm_apply e).mpr h2
      rw [h2, Equiv.swap_apply_right, hz, Equiv.swap_apply_right]
    · have hz1 : z ≠ e.symm a := fun h ↦ h1 (by rw [h, Equiv.apply_symm_apply])
      have hz2 : z ≠ e.symm b := fun h ↦ h2 (by rw [h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.symm_apply_apply,
        Equiv.swap_apply_of_ne_of_ne hz1 hz2]

private theorem mapDomain_permCongr_prod_swap (R : Type*) [CommRing R] {α β : Type*}
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {j : ℕ} (a b : Fin j → β) :
    MonoidAlgebra.mapDomain e.symm.permCongr
      ((List.finRange j).map fun r ↦
        1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)).prod =
      ((List.finRange j).map fun r ↦
        1 - MonoidAlgebra.single (Equiv.swap (e.symm (a r)) (e.symm (b r))) (1 : R)).prod := by
  change MonoidAlgebra.mapDomainAlgHom R R e.symm.permCongrHom.toMonoidHom _ = _
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  simp only [Function.comp_apply, map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]
  have hsw : e.symm.permCongrHom.toMonoidHom (Equiv.swap (a r) (b r)) =
      Equiv.swap (e.symm (a r)) (e.symm (b r)) := by
    change e.symm.permCongr (Equiv.swap (a r) (b r)) = _
    exact permCongr_swap_eq e (a r) (b r)
  rw [hsw]

private theorem single_sub_swap_apply_sum_subsets (R : Type*) [CommRing R] {m j : ℕ}
    (S : Finset (Fin m)) (a b : Fin j → Fin m)
    (ha_not : ∀ r, a r ∉ S) (hb_mem : ∀ r, b r ∈ S)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) :
    let ρ := Representation.ofMulAction R (Equiv.Perm (Fin m)) {T : Finset (Fin m) // T.card = j}
    let B : MonoidAlgebra R (Equiv.Perm (Fin m)) :=
      ((List.finRange j).map fun r ↦ 1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)).prod
    let T₀ : {T : Finset (Fin m) // T.card = j} :=
      ⟨Finset.univ.image b, by
        rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]⟩
    ρ.asAlgebraHom B
      (∑ T : {T : Finset (Fin m) // T.card = j},
        if T.val ⊆ S then MonoidAlgebra.single T (1 : R) else 0) =
      ρ.asAlgebraHom B (MonoidAlgebra.single T₀ (1 : R)) := by
  classical
  intro ρ B T₀
  have hT₀_sub : T₀.val ⊆ S := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact hb_mem r
  rw [map_sum, Finset.sum_eq_single T₀]
  · rw [ite_eq_left hT₀_sub]
  · intro T _ hTne
    by_cases hsub : T.val ⊆ S
    · rw [ite_eq_left hsub]
      have hex : ∃ r : Fin j, b r ∉ T.val := by
        by_contra hall
        push Not at hall
        apply hTne
        apply Subtype.ext
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [T.property, T₀.property])).symm
        intro x hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        exact hall r
      obtain ⟨r, hbr⟩ := hex
      have har : a r ∉ T.val := fun h ↦ ha_not r (hsub h)
      let g : Fin j → MonoidAlgebra R (Equiv.Perm (Fin m)) :=
        fun s ↦ 1 - MonoidAlgebra.single (Equiv.swap (a s) (b s)) (1 : R)
      have hcomm : ∀ s : Fin j, Commute (g s) (g r) := by
        intro s
        rcases eq_or_ne s r with rfl | hsr
        · exact Commute.refl _
        · have hdisj : Equiv.Perm.Disjoint (Equiv.swap (a s) (b s)) (Equiv.swap (a r) (b r)) := by
            intro x
            by_cases h1 : x = a r ∨ x = b r
            · left
              rcases h1 with rfl | rfl
              · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hsr (ha_inj h.symm))
                  (fun h ↦ hab_disj r s h)
              · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hab_disj s r h.symm)
                  (fun h ↦ hsr (hb_inj h.symm))
            · right
              push Not at h1
              exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2
          refine Commute.sub_left (Commute.one_left _) (Commute.sub_right (Commute.one_right _) ?_)
          change MonoidAlgebra.single _ (1 : R) * MonoidAlgebra.single _ (1 : R) =
            MonoidAlgebra.single _ (1 : R) * MonoidAlgebra.single _ (1 : R)
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hdisj.commute.eq]
      have hsplit : ((List.finRange j).map g).prod =
          ((((List.finRange j).take r.val).map g).prod *
            (((List.finRange j).drop (r.val + 1)).map g).prod) * g r := by
        have hdrop : (List.finRange j).drop r.val = r :: (List.finRange j).drop (r.val + 1) := by
          simpa using (List.getElem_cons_drop (as := List.finRange j) (i := r.val)
            (by rw [List.length_finRange]; exact r.isLt)).symm
        have htake : List.finRange j =
            (List.finRange j).take r.val ++ (List.finRange j).drop r.val :=
          (List.take_append_drop r.val (List.finRange j)).symm
        calc ((List.finRange j).map g).prod
            = (((List.finRange j).take r.val).map g).prod *
                (((List.finRange j).drop r.val).map g).prod := by
                  conv_lhs => rw [htake, List.map_append, List.prod_append]
          _ = (((List.finRange j).take r.val).map g).prod *
                (g r * (((List.finRange j).drop (r.val + 1)).map g).prod) := by
                  rw [hdrop, List.map_cons, List.prod_cons]
          _ = (((List.finRange j).take r.val).map g).prod *
                ((((List.finRange j).drop (r.val + 1)).map g).prod * g r) := by
                  congr 1
                  exact (Commute.list_prod_right _ _ fun y hy ↦ by
                    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
                    exact (hcomm s).symm).eq
          _ = ((((List.finRange j).take r.val).map g).prod *
                (((List.finRange j).drop (r.val + 1)).map g).prod) * g r := (mul_assoc _ _ _).symm
      change ρ.asAlgebraHom ((List.finRange j).map g).prod (MonoidAlgebra.single T (1 : R)) = 0
      rw [hsplit, map_mul, mul_apply_eq_comp]
      have hfix : Equiv.swap (a r) (b r) • T = T := by
        apply Subtype.ext
        ext x
        simp only [smul_cardFinset_val, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hya : y ≠ a r := ne_of_mem_of_not_mem hy har
          have hyb : y ≠ b r := ne_of_mem_of_not_mem hy hbr
          rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
        · intro hx
          have hxa : x ≠ a r := ne_of_mem_of_not_mem hx har
          have hxb : x ≠ b r := ne_of_mem_of_not_mem hx hbr
          exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
      have hkill : ρ.asAlgebraHom (g r) (MonoidAlgebra.single T (1 : R)) = 0 := by
        dsimp only [g]
        rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self,
          Representation.asAlgebraHom_single_one, Representation.ofMulAction_single, hfix, sub_self]
      rw [hkill, map_zero]
    · rw [ite_eq_right hsub, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Evaluating `ψ_{k, j}` on a `j`-polytabloid**: for `j ≤ k` with `2 * k ≤ m`,
`twoRowInclusionHom R hk hj` carries the `j`-polytabloid `e_t^j` to the full polytabloid
`e_{twoRowTruncate hjk t}` (transported along `permutationModuleShapePartitionEquiv`). -/
theorem twoRowInclusionHom_prefixPolytabloid (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    twoRowInclusionHom R hk (by omega : 2 * j ≤ m)
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (YoungTableau.prefixPolytabloid R t j)) =
      permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j (by omega))
        (YoungTableau.polytabloid (R := R) (YoungTableau.twoRowTruncate hjk t)) := by
  classical
  let hj : 2 * j ≤ m := by omega
  let ek := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  let ej := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j hj))
  apply (twoRowPermutationModuleEquiv R m j hj).injective
  let a : Fin j → Fin m := fun r ↦ ek (t ⟨(0, r.val), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩)
  let b : Fin j → Fin m := fun r ↦ ek (t ⟨(1, r.val), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩)
  let B : MonoidAlgebra R (Equiv.Perm (Fin m)) :=
    ((List.finRange j).map fun r ↦ 1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)).prod
  have hleft_B :
      permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
        (YoungTableau.prefixPolytabloid R t j) =
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ.asAlgebraHom B
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (MonoidAlgebra.single (YoungTableau.tabloid t) 1)) := by
    rw [YoungTableau.prefixPolytabloid_def,
      YoungTableau.prefixColAntisymmetrizer_eq_prod_of_twoRow R
        (YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hk le_rfl) t
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hjk)]
    have hmap : MonoidAlgebra.mapDomain ek.symm.permCongr B =
        ((List.finRange j).map fun r ↦
          1 - MonoidAlgebra.single
            (Equiv.swap
              (t ⟨(0, r.val), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  ((r.isLt.trans_le
                      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hjk)).trans_le
                    ((YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).rowLen_anti 0 1
                      (Nat.zero_le 1))))⟩)
              (t ⟨(1, r.val), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  (r.isLt.trans_le (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact
                      hjk)))⟩))
            (1 : R)).prod := by
      rw [show B = ((List.finRange j).map fun r ↦
          1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)).prod from rfl,
        mapDomain_permCongr_prod_swap R ek a b]
      rfl
    rw [← hmap]
    exact asAlgebraHom_permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk) B _
  have hright_B :
      permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj)
        (YoungTableau.polytabloid (R := R) (YoungTableau.twoRowTruncate hjk t)) =
      (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ.asAlgebraHom B
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj)
          (MonoidAlgebra.single (YoungTableau.tabloid (YoungTableau.twoRowTruncate hjk t)) 1)) := by
    rw [← YoungTableau.prefixPolytabloid_eq_polytabloid_of_rowLen_one_le R _
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]),
      YoungTableau.prefixPolytabloid_def,
      YoungTableau.prefixColAntisymmetrizer_eq_prod_of_twoRow R
        (YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hj le_rfl) _
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])]
    have hmap : MonoidAlgebra.mapDomain ej.symm.permCongr B =
        ((List.finRange j).map fun r ↦
          1 - MonoidAlgebra.single
            (Equiv.swap
              (YoungTableau.twoRowTruncate hjk t ⟨(0, r.val), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  ((r.isLt.trans_le (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])).trans_le
                    ((YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)).rowLen_anti 0 1
                      (Nat.zero_le 1))))⟩)
              (YoungTableau.twoRowTruncate hjk t ⟨(1, r.val), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_rowLen.mpr
                  (r.isLt.trans_le (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])))⟩))
            (1 : R)).prod := by
      rw [show B = ((List.finRange j).map fun r ↦
          1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)).prod from rfl,
        mapDomain_permCongr_prod_swap R ej a b]
      congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      have ha_eq : ej.symm (a r) = YoungTableau.twoRowTruncate hjk t ⟨(0, r.val),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
            ((r.isLt.trans_le (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])).trans_le
              ((YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)).rowLen_anti 0 1
                (Nat.zero_le 1))))⟩ := by
        apply Fin.ext
        rw [YoungTableau.twoRowTruncate_apply_row_zero_lt hjk t r.isLt]
        simp [a, ek, ej]
      have hb_eq : ej.symm (b r) = YoungTableau.twoRowTruncate hjk t ⟨(1, r.val),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
            (r.isLt.trans_le (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])))⟩ := by
        apply Fin.ext
        rw [YoungTableau.twoRowTruncate_apply_row_one hjk t r.isLt]
        simp [b, ek, ej]
      rw [ha_eq, hb_eq]
    rw [← hmap]
    exact asAlgebraHom_permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj) B _
  have h1_lhs :
      twoRowInclusionHom R hk hj
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (YoungTableau.prefixPolytabloid R t j)) =
      (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ.asAlgebraHom B
        (twoRowInclusionHom R hk hj
          (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
            (MonoidAlgebra.single (YoungTableau.tabloid t) 1))) := by
    rw [hleft_B]
    exact asAlgebraHom_intertwining (twoRowInclusionHom R hk hj) B _
  have h1_lhs' :
      twoRowPermutationModuleEquiv R m j hj
        (twoRowInclusionHom R hk hj
          (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
            (YoungTableau.prefixPolytabloid R t j))) =
      (Representation.ofMulAction R (Equiv.Perm (Fin m))
          {S : Finset (Fin m) // S.card = j}).asAlgebraHom B
        (twoRowPermutationModuleEquiv R m j hj
          (twoRowInclusionHom R hk hj
            (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
              (MonoidAlgebra.single (YoungTableau.tabloid t) 1)))) := by
    rw [h1_lhs]
    exact asAlgebraHom_intertwining (twoRowPermutationModuleEquiv R m j hj).toIntertwiningMap B _
  have h1_rhs' :
      twoRowPermutationModuleEquiv R m j hj
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj)
          (YoungTableau.polytabloid (R := R) (YoungTableau.twoRowTruncate hjk t))) =
      (Representation.ofMulAction R (Equiv.Perm (Fin m))
          {S : Finset (Fin m) // S.card = j}).asAlgebraHom B
        (twoRowPermutationModuleEquiv R m j hj
          (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj)
            (MonoidAlgebra.single
              (YoungTableau.tabloid (YoungTableau.twoRowTruncate hjk t)) 1))) := by
    rw [hright_B]
    exact asAlgebraHom_intertwining (twoRowPermutationModuleEquiv R m j hj).toIntertwiningMap B _
  change twoRowPermutationModuleEquiv R m j hj
      (twoRowInclusionHom R hk hj
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (YoungTableau.prefixPolytabloid R t j))) =
    twoRowPermutationModuleEquiv R m j hj
      (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj)
        (YoungTableau.polytabloid (R := R) (YoungTableau.twoRowTruncate hjk t)))
  rw [h1_lhs', h1_rhs']
  rw [permutationModuleShapePartitionEquiv_single_tabloid, twoRowInclusionHom_single,
    twoRowEquiv_shapePartitionEquiv_tabloid]
  let S : Finset (Fin m) :=
    (twoRowTabloidEquivFinset m k hk
      (QuotientGroup.mk (ek.permCongr (YoungTableau.rowYoungConjugator t)))).val
  have hS_eq : S = Finset.univ.filter fun x : Fin m ↦ YoungTableau.rowIndex t (ek.symm x) = 1 :=
    twoRowTabloidEquivFinset_tabloid hk t
  have ha_not : ∀ r, a r ∉ S := by
    intro r hr
    rw [hS_eq, Finset.mem_filter] at hr
    have h0 : YoungTableau.rowIndex t (ek.symm (a r)) = 0 := by simp [a]
    omega
  have hb_mem : ∀ r, b r ∈ S := by
    intro r
    rw [hS_eq, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [b]⟩
  have ha_inj : Function.Injective a := fun r₁ r₂ h ↦ by
    have := congrArg (YoungTableau.colIndex t) (ek.injective h)
    have h1 : YoungTableau.colIndex t (ek.symm (a r₁)) = r₁.val := by simp [a]
    have h2 : YoungTableau.colIndex t (ek.symm (a r₂)) = r₂.val := by simp [a]
    exact Fin.ext (h1.symm.trans (this.trans h2))
  have hb_inj : Function.Injective b := fun r₁ r₂ h ↦ by
    have := congrArg (YoungTableau.colIndex t) (ek.injective h)
    have h1 : YoungTableau.colIndex t (ek.symm (b r₁)) = r₁.val := by simp [b]
    have h2 : YoungTableau.colIndex t (ek.symm (b r₂)) = r₂.val := by simp [b]
    exact Fin.ext (h1.symm.trans (this.trans h2))
  have hab_disj : ∀ r s, a r ≠ b s := fun r s h ↦ by
    have this := congrArg (fun z ↦ YoungTableau.rowIndex t (ek.symm z)) h
    rw [show YoungTableau.rowIndex t (ek.symm (a r)) = 0 from by simp [a],
      show YoungTableau.rowIndex t (ek.symm (b s)) = 1 from by simp [b]] at this
    exact zero_ne_one this
  have hmain := single_sub_swap_apply_sum_subsets R S a b ha_not hb_mem ha_inj hb_inj hab_disj
  rw [hmain]
  congr 2
  apply Subtype.ext
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    YoungTableau.rowIndex_twoRowTruncate_eq_one_iff hjk t x]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨?_, ?_⟩
    · have hrow : YoungTableau.rowIndex t (ek.symm (b r)) = 1 := by simp [b]
      exact hrow
    · have hcol : YoungTableau.colIndex t (ek.symm (b r)) = r.val := by simp [b]
      rw [hcol]
      exact r.isLt
  · rintro ⟨h1, hc⟩
    refine ⟨⟨YoungTableau.colIndex t (ek.symm x), hc⟩, ?_⟩
    apply ek.symm.injective
    have hb_val : ek.symm (b ⟨YoungTableau.colIndex t (ek.symm x), hc⟩) =
        t ⟨(1, YoungTableau.colIndex t (ek.symm x)),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by
              have hc' : YoungTableau.colIndex t (ek.symm x) < j := hc
              rw [YoungDiagram.rowLen_ofPartition_twoRow_one]
              exact hc'.trans_le hjk))⟩ := by
      simp [b]
    rw [hb_val]
    apply t.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    have h1' : YoungTableau.rowIndex t (ek.symm x) = 1 := by simpa [ek] using h1
    apply Prod.ext
    · change 1 = (t.symm (ek.symm x)).val.1
      rw [← YoungTableau.rowIndex_def, h1']
    · change YoungTableau.colIndex t (ek.symm x) = (t.symm (ek.symm x)).val.2
      rw [← YoungTableau.colIndex_def]

/-- **Vanishing of `ψ_{k, j}` on `(j + 1)`-polytabloids**: for `j + 1 ≤ k` with `2 * k ≤ m`,
`twoRowInclusionHom R hk hj` annihilates `prefixPolytabloid R t (j + 1)`. -/
theorem twoRowInclusionHom_prefixPolytabloid_succ_eq_zero (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hj : j + 1 ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    twoRowInclusionHom R hk (by omega : 2 * j ≤ m)
      (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
        (YoungTableau.prefixPolytabloid R t (j + 1))) = 0 := by
  classical
  let hj2 : 2 * j ≤ m := by omega
  let ek := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  let a := ek (t ⟨(0, j), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩)
  let b := ek (t ⟨(1, j), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩)
  have hfac := YoungTableau.prefixColAntisymmetrizer_succ_of_twoRow R
    (YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hk le_rfl) t
    (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hj)
  have hstep : YoungTableau.prefixPolytabloid R t (j + 1) =
      YoungTableau.prefixPolytabloid R t j -
        (permutationModule (R := R)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))).ρ
            (Equiv.swap (ek.symm a) (ek.symm b))
            (YoungTableau.prefixPolytabloid R t j) := by
    rw [YoungTableau.prefixPolytabloid_def, YoungTableau.prefixPolytabloid_def, hfac, map_mul,
      mul_apply_eq_comp, map_sub, map_one, LinearMap.sub_apply,
      one_apply_eq_self, Representation.asAlgebraHom_single_one]
    simp [a, b]
  have hpush : permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
        (YoungTableau.prefixPolytabloid R t (j + 1)) =
      permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
        (YoungTableau.prefixPolytabloid R t j) -
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ (Equiv.swap a b)
        (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (YoungTableau.prefixPolytabloid R t j)) := by
    rw [hstep, map_sub]
    congr 1
    rw [← permCongr_swap_eq ek a b]
    exact LinearMap.congr_fun
      ((permutationModuleShapePartitionEquiv R
        (Nat.Partition.twoRow m k hk)).isIntertwining' (Equiv.swap a b)) _
  rw [hpush, map_sub, (twoRowInclusionHom R hk hj2).isIntertwining,
    twoRowInclusionHom_prefixPolytabloid R hk (Nat.le_of_succ_le hj) t]
  let u := YoungTableau.twoRowTruncate (Nat.le_of_succ_le hj) t
  let ej := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j hj2))
  have hrow_eka : YoungTableau.rowIndex t (ek.symm a) = 0 := by
    simp [a, ek]
  have hcol_ekb : YoungTableau.colIndex t (ek.symm b) = j := by
    simp [b, ek]
  have ha_row0 : YoungTableau.rowIndex u (ej.symm a) = 0 := by
    have hlt : YoungTableau.rowIndex u (ej.symm a) < 2 := by
      by_contra hge
      have hmem : (2, YoungTableau.colIndex u (ej.symm a)) ∈
          YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj2) :=
        (YoungDiagram.ofPartition _).up_left_mem (Nat.le_of_not_lt hge) le_rfl
          (YoungTableau.rowIndex_colIndex_mem u _)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hj2 le_rfl] at this
      omega
    have hne1 : YoungTableau.rowIndex u (ej.symm a) ≠ 1 := by
      intro h1
      have hcond :=
        (YoungTableau.rowIndex_twoRowTruncate_eq_one_iff (Nat.le_of_succ_le hj) t a).mp h1
      have h0 : YoungTableau.rowIndex t (ek.symm a) = 1 := by simpa [ek] using hcond.1
      omega
    omega
  have hb_row0 : YoungTableau.rowIndex u (ej.symm b) = 0 := by
    have hlt : YoungTableau.rowIndex u (ej.symm b) < 2 := by
      by_contra hge
      have hmem : (2, YoungTableau.colIndex u (ej.symm b)) ∈
          YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj2) :=
        (YoungDiagram.ofPartition _).up_left_mem (Nat.le_of_not_lt hge) le_rfl
          (YoungTableau.rowIndex_colIndex_mem u _)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hj2 le_rfl] at this
      omega
    have hne1 : YoungTableau.rowIndex u (ej.symm b) ≠ 1 := by
      intro h1
      have hcond :=
        (YoungTableau.rowIndex_twoRowTruncate_eq_one_iff (Nat.le_of_succ_le hj) t b).mp h1
      have hltj : YoungTableau.colIndex t (ek.symm b) < j := by simpa [ek] using hcond.2
      omega
    omega
  have ha_col_ge : j ≤ YoungTableau.colIndex u (ej.symm a) := by
    by_contra hlt
    have hlt' : YoungTableau.colIndex u (ej.symm a) < j := Nat.lt_of_not_le hlt
    set c := YoungTableau.colIndex u (ej.symm a)
    have hcell : u.symm (ej.symm a) =
        ⟨(0, c), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩ :=
      Subtype.ext (Prod.ext ((YoungTableau.rowIndex_def _ _).symm.trans ha_row0)
        ((YoungTableau.colIndex_def _ _).symm))
    have hval : (u ⟨(0, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩ : ℕ) = (a : ℕ) := by
      rw [← hcell, Equiv.apply_symm_apply]; simp [ej]
    rw [YoungTableau.twoRowTruncate_apply_row_zero_lt (Nat.le_of_succ_le hj) t hlt'] at hval
    have heq : t ⟨(0, c), _⟩ = t ⟨(0, j), _⟩ := Fin.ext (by simpa [a, ek] using hval)
    have hc_eq := congrArg
      (fun x : ↥(YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).cells ↦ (x : ℕ × ℕ).2)
      (t.injective heq)
    dsimp only at hc_eq
    omega
  have hb_col_ge : j ≤ YoungTableau.colIndex u (ej.symm b) := by
    by_contra hlt
    have hlt' : YoungTableau.colIndex u (ej.symm b) < j := Nat.lt_of_not_le hlt
    set c := YoungTableau.colIndex u (ej.symm b)
    have hcell : u.symm (ej.symm b) =
        ⟨(0, c), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩ :=
      Subtype.ext (Prod.ext ((YoungTableau.rowIndex_def _ _).symm.trans hb_row0)
        ((YoungTableau.colIndex_def _ _).symm))
    have hval : (u ⟨(0, c), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩ : ℕ) = (b : ℕ) := by
      rw [← hcell, Equiv.apply_symm_apply]; simp [ej]
    rw [YoungTableau.twoRowTruncate_apply_row_zero_lt (Nat.le_of_succ_le hj) t hlt'] at hval
    have heq : t ⟨(0, c), _⟩ = t ⟨(1, j), _⟩ := Fin.ext (by simpa [b, ek] using hval)
    have hr_eq := congrArg
      (fun x : ↥(YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).cells ↦ (x : ℕ × ℕ).1)
      (t.injective heq)
    dsimp only at hr_eq
    omega
  have hfix_u :
      (permutationModule (R := R)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj2)))).ρ
        (Equiv.swap (ej.symm a) (ej.symm b)) (YoungTableau.polytabloid (R := R) u) =
      YoungTableau.polytabloid (R := R) u := by
    have hswap_row : Equiv.swap (ej.symm a) (ej.symm b) ∈ YoungTableau.rowSubgroup u :=
      YoungTableau.swap_mem_rowSubgroup (ha_row0.trans hb_row0.symm)
    have hcomm : ∀ q ∈ YoungTableau.colSubgroup u,
        Equiv.swap (ej.symm a) (ej.symm b) * q = q * Equiv.swap (ej.symm a) (ej.symm b) := by
      intro q hq
      have hq' : q ∈ YoungTableau.prefixColSubgroup u j := by
        rwa [YoungTableau.prefixColSubgroup_eq_colSubgroup_of_rowLen_one_le u
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])]
      have hqa : q (ej.symm a) = ej.symm a :=
        (YoungTableau.mem_prefixColSubgroup.mp hq' (ej.symm a)).2 ha_col_ge
      have hqb : q (ej.symm b) = ej.symm b :=
        (YoungTableau.mem_prefixColSubgroup.mp hq' (ej.symm b)).2 hb_col_ge
      ext z
      by_cases hza : z = ej.symm a
      · subst hza; simp [Equiv.Perm.mul_apply, hqa, hqb]
      by_cases hzb : z = ej.symm b
      · subst hzb; simp [Equiv.Perm.mul_apply, hqa, hqb]
      have hqza : q z ≠ ej.symm a := fun h ↦ hza (q.injective (h.trans hqa.symm))
      have hqzb : q z ≠ ej.symm b := fun h ↦ hzb (q.injective (h.trans hqb.symm))
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb,
        Equiv.swap_apply_of_ne_of_ne hqza hqzb]
    rw [YoungTableau.polytabloid_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, Representation.ofMulAction_single, smul_smul, hcomm q q.property, mul_smul,
      YoungTableau.smul_tabloid_eq_self_iff.mpr hswap_row]
  have hint := LinearMap.congr_fun
    ((permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj2)).isIntertwining'
      (Equiv.swap a b)) (YoungTableau.polytabloid (R := R) u)
  change _ = (permutationModule (R := R) (Nat.Partition.twoRow m j hj2)).ρ (Equiv.swap a b)
      ((permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj2))
        (YoungTableau.polytabloid (R := R) u)) at hint
  change permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj2)
      (YoungTableau.polytabloid (R := R) u) -
    (permutationModule (R := R) (Nat.Partition.twoRow m j hj2)).ρ (Equiv.swap a b)
      (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj2)
        (YoungTableau.polytabloid (R := R) u)) = 0
  rw [← hint]
  change _ - (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj2))
    ((permutationModule (R := R)
      (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj2)))).ρ
        (ej.symm.permCongr (Equiv.swap a b)) (YoungTableau.polytabloid (R := R) u)) = 0
  rw [permCongr_swap_eq ej a b, hfix_u, sub_self]

/-- Transported Specht filtration inside `M^{(m-k, k)}`: the image of `spechtFiltration R μ_k j`
under `permutationModuleShapePartitionEquiv R (twoRow m k hk)`. -/
noncomputable def twoRowSpechtFiltration (R : Type*) [CommRing R] {m k : ℕ}
    (hk : 2 * k ≤ m) (j : ℕ) :
    Subrepresentation (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ where
  toSubmodule :=
    (spechtFiltration R (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)) j).toSubmodule.map
      (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)).toLinearMap
  apply_mem_toSubmodule σ _ hv := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr
      ⟨((permutationModule (R := R)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))).ρ.comp
          (finCongr (YoungDiagram.card_ofPartition _).symm).permCongrHom.toMonoidHom) σ w,
        (spechtFiltration R _ j).apply_mem_toSubmodule _ hw, ?_⟩
    exact LinearMap.congr_fun
      ((permutationModuleShapePartitionEquiv R
        (Nat.Partition.twoRow m k hk)).isIntertwining' σ) w

/-- Transported Specht subrepresentation inside `M^{(m-j, j)}`. -/
noncomputable def twoRowSpechtSubrep (R : Type*) [CommRing R] {m j : ℕ} (hj : 2 * j ≤ m) :
    Subrepresentation (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).ρ :=
  twoRowSpechtFiltration R hj j

theorem twoRowSpechtSubrep_def (R : Type*) [CommRing R] {m j : ℕ} (hj : 2 * j ≤ m) :
    twoRowSpechtSubrep R hj = twoRowSpechtFiltration R hj j := by
  rfl

@[simp]
theorem twoRowSpechtFiltration_zero (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m) :
    twoRowSpechtFiltration R hk 0 = ⊤ := by
  apply Subrepresentation.toSubmodule_injective
  change (spechtFiltration R _ 0).toSubmodule.map _ = ⊤
  rw [spechtFiltration_zero, Subrepresentation.toSubmodule_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr
    (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)).toLinearEquiv.surjective

theorem twoRowSpechtFiltration_antitone (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    twoRowSpechtFiltration R hk j₂ ≤ twoRowSpechtFiltration R hk j₁ :=
  Submodule.map_mono (spechtFiltration_antitone R _ h)

/-- Dimension of the transported Specht subrepresentation `twoRowSpechtSubrep F hj` over any
field `F`. -/
theorem finrank_twoRowSpechtSubrep (F : Type*) [Field F] {m j : ℕ} (hj : 2 * j ≤ m) :
    Module.finrank F (twoRowSpechtSubrep F hj).toSubmodule =
      Nat.choose m j - (if j = 0 then 0 else Nat.choose m (j - 1)) := by
  have heq : (twoRowSpechtSubrep F hj).toSubmodule =
      (spechtSubrepresentation (R := F)
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj))).toSubmodule.map
        (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m j hj)).toLinearMap := by
    change (spechtFiltration F _ j).toSubmodule.map _ = _
    rw [spechtFiltration_eq_spechtSubrepresentation F _
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])]
  rw [heq, LinearEquiv.finrank_map_eq
    (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m j hj)).toLinearEquiv]
  exact finrank_spechtSubrepresentation_twoRow F hj

/-- **Image of the `j`-th filtration step under `ψ_{k, j}`**: for `j ≤ k` with `2 * k ≤ m`,
`twoRowInclusionHom R hk hj` maps `twoRowSpechtFiltration R hk j` onto `twoRowSpechtSubrep R hj`. -/
theorem map_spechtFiltration_twoRowInclusionHom (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k) :
    (twoRowSpechtFiltration R hk j).toSubmodule.map
        (twoRowInclusionHom R hk (by omega : 2 * j ≤ m)).toLinearMap =
      (twoRowSpechtSubrep R (by omega : 2 * j ≤ m)).toSubmodule := by
  let hj : 2 * j ≤ m := by omega
  have hgen : (twoRowSpechtFiltration R hk j).toSubmodule =
      Submodule.span R (Set.range fun t : YoungTableau _ ↦
        permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (YoungTableau.prefixPolytabloid R t j)) := by
    change (spechtFiltration R _ j).toSubmodule.map _ = _
    rw [spechtFiltration_toSubmodule, Submodule.map_span, ← Set.range_comp]
    rfl
  have hgen_j : (twoRowSpechtSubrep R hj).toSubmodule =
      Submodule.span R (Set.range fun u : YoungTableau _ ↦
        permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m j hj)
          (YoungTableau.polytabloid (R := R) u)) := by
    change (spechtFiltration R _ j).toSubmodule.map _ = _
    rw [spechtFiltration_eq_spechtSubrepresentation R _
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]),
      spechtSubrepresentation_toSubmodule, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hgen, hgen_j, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨YoungTableau.twoRowTruncate hjk t,
      (twoRowInclusionHom_prefixPolytabloid R hk hjk t).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := YoungTableau.twoRowTruncate_surjective (hk := hk) hjk u
    exact ⟨t, twoRowInclusionHom_prefixPolytabloid R hk hjk t⟩

/-- For `j + 1 ≤ k`, the `(j + 1)`-th Specht filtration lies inside the kernel of `ψ_{k, j}`. -/
theorem twoRowSpechtFiltration_succ_le_ker (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hj : j + 1 ≤ k) :
    twoRowSpechtFiltration R hk (j + 1) ≤
      (twoRowInclusionHom R hk (by omega : 2 * j ≤ m)).ker := by
  change (twoRowSpechtFiltration R hk (j + 1)).toSubmodule ≤
    LinearMap.ker (twoRowInclusionHom R hk (by omega : 2 * j ≤ m)).toLinearMap
  have hgen : (twoRowSpechtFiltration R hk (j + 1)).toSubmodule =
      Submodule.span R (Set.range fun t : YoungTableau _ ↦
        permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m k hk)
          (YoungTableau.prefixPolytabloid R t (j + 1))) := by
    change (spechtFiltration R _ (j + 1)).toSubmodule.map _ = _
    rw [spechtFiltration_toSubmodule, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hgen, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact twoRowInclusionHom_prefixPolytabloid_succ_eq_zero R hk hj t

private theorem sum_choose_sub_choose_pred (m k : ℕ) (hk : 2 * k ≤ m) :
    ∑ r ∈ Finset.range (k + 1),
      (Nat.choose m r - (if r = 0 then 0 else Nat.choose m (r - 1))) = Nat.choose m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : Nat.choose m (k + 1) * ((k + 1)! * (m - (k + 1))!) = m ! := by
      simpa [mul_assoc] using
        Nat.choose_mul_factorial_mul_factorial (n := m) (k := k + 1) (by omega)
    have h2 : Nat.choose m k * (k ! * (m - k)!) = m ! := by
      simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (n := m) (k := k) (by omega)
    have hf1 : (k + 1) * k ! = (k + 1)! := Nat.factorial_succ k
    have hf2 : (m - k) * (m - (k + 1))! = (m - k)! := by
      have : m - k = (m - (k + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hpos : 0 < (k + 1)! * (m - k)! := by positivity
    have hl : Nat.choose m k * ((k + 1)! * (m - k)!) = m ! * (k + 1) := by
      calc Nat.choose m k * ((k + 1)! * (m - k)!)
          = Nat.choose m k * (k ! * (m - k)!) * (k + 1) := by rw [← hf1]; ring
        _ = m ! * (k + 1) := by rw [h2]
    have hr : Nat.choose m (k + 1) * ((k + 1)! * (m - k)!) = m ! * (m - k) := by
      calc Nat.choose m (k + 1) * ((k + 1)! * (m - k)!)
          = Nat.choose m (k + 1) * ((k + 1)! * (m - (k + 1))!) * (m - k) := by rw [← hf2]; ring
        _ = m ! * (m - k) := by rw [h1]
    have hle : Nat.choose m k ≤ Nat.choose m (k + 1) :=
      Nat.le_of_mul_le_mul_right (by rw [hl, hr]; exact Nat.mul_le_mul_left _ (by omega)) hpos
    omega

private theorem finrank_spechtFiltration_ge (F : Type*) [Field F] {m k : ℕ} (hk : 2 * k ≤ m) :
    ∀ j, (hjk : j ≤ k) →
      Module.finrank F (twoRowSpechtSubrep F (by omega : 2 * j ≤ m)).toSubmodule +
        (if j < k then Module.finrank F (twoRowSpechtFiltration F hk (j + 1)).toSubmodule else 0) ≤
      Module.finrank F (twoRowSpechtFiltration F hk j).toSubmodule := by
  intro j hjk
  let hj : 2 * j ≤ m := by omega
  let Wj := (twoRowSpechtFiltration F hk j).toSubmodule
  let ψ := (twoRowInclusionHom F hk hj).toLinearMap.domRestrict Wj
  have hrange : LinearMap.range ψ = (twoRowSpechtSubrep F hj).toSubmodule := by
    rw [LinearMap.range_domRestrict]
    exact map_spechtFiltration_twoRowInclusionHom F hk hjk
  have hrn : Module.finrank F (LinearMap.range ψ) + Module.finrank F (LinearMap.ker ψ) =
      Module.finrank F Wj := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange] at hrn
  split_ifs with hlt
  · have hle : (twoRowSpechtFiltration F hk (j + 1)).toSubmodule ≤
        (LinearMap.ker ψ).map Wj.subtype := by
      intro x hx
      have hxW : x ∈ Wj := twoRowSpechtFiltration_antitone F hk (Nat.le_succ j) hx
      refine Submodule.mem_map.mpr ⟨⟨x, hxW⟩, ?_, rfl⟩
      exact twoRowSpechtFiltration_succ_le_ker F hk hlt hx
    have hfin_le : Module.finrank F (twoRowSpechtFiltration F hk (j + 1)).toSubmodule ≤
        Module.finrank F (LinearMap.ker ψ) := by
      calc Module.finrank F (twoRowSpechtFiltration F hk (j + 1)).toSubmodule
          ≤ Module.finrank F ((LinearMap.ker ψ).map Wj.subtype) := Submodule.finrank_mono hle
        _ = Module.finrank F (LinearMap.ker ψ) :=
            Submodule.finrank_map_subtype_eq Wj (LinearMap.ker ψ)
    change _ + _ ≤ Module.finrank F Wj
    omega
  · change _ + 0 ≤ Module.finrank F Wj
    omega

/-- Exact dimension of every filtration step `S^{(m-k, j)(m-k, k)}` over any field `F`:
`dim_F S^{(m-k, j)(m-k, k)} = ∑_{r = j}^k (m.choose r - m.choose (r - 1))`. -/
theorem finrank_twoRowSpechtFiltration (F : Type*) [Field F] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k) :
    Module.finrank F (twoRowSpechtFiltration F hk j).toSubmodule =
      ∑ r ∈ Finset.Ico j (k + 1),
        (Nat.choose m r - (if r = 0 then 0 else Nat.choose m (r - 1))) := by
  have hlower : ∀ r ≤ k,
      ∑ t ∈ Finset.Ico r (k + 1),
        (Nat.choose m t - (if t = 0 then 0 else Nat.choose m (t - 1))) ≤
      Module.finrank F (twoRowSpechtFiltration F hk r).toSubmodule := by
    intro r hr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    induction d generalizing r with
    | zero =>
      have r_eq : r = k := by omega
      subst r_eq
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, ← finrank_twoRowSpechtSubrep F hk]
      exact le_rfl
    | succ d ih =>
      have hlt : r < k := by omega
      have hstep := finrank_spechtFiltration_ge F hk r hr
      rw [ite_eq_left hlt, finrank_twoRowSpechtSubrep F (by omega)] at hstep
      have hrec := ih (r + 1) (by omega) (by omega)
      have hico : Finset.Ico r (k + 1) = insert r (Finset.Ico (r + 1) (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      omega
  have hsum_le : ∀ r ≤ k,
      Module.finrank F (twoRowSpechtFiltration F hk r).toSubmodule +
        ∑ t ∈ Finset.range r,
          (Nat.choose m t - (if t = 0 then 0 else Nat.choose m (t - 1))) ≤
      Module.finrank F (twoRowSpechtFiltration F hk 0).toSubmodule := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : r < k := by omega
      have hstep := finrank_spechtFiltration_ge F hk r (Nat.le_of_succ_le hr)
      rw [ite_eq_left hlt, finrank_twoRowSpechtSubrep F (by omega)] at hstep
      rw [Finset.sum_range_succ]
      have := ih (Nat.le_of_succ_le hr)
      omega
  have htop : Module.finrank F (twoRowSpechtFiltration F hk 0).toSubmodule = Nat.choose m k := by
    rw [twoRowSpechtFiltration_zero]
    change Module.finrank F (⊤ : Submodule F _) = _
    rw [finrank_top]
    exact finrank_permutationModule_twoRow F m k hk
  have hsplit : (∑ t ∈ Finset.range j,
        (Nat.choose m t - (if t = 0 then 0 else Nat.choose m (t - 1)))) +
      (∑ t ∈ Finset.Ico j (k + 1),
        (Nat.choose m t - (if t = 0 then 0 else Nat.choose m (t - 1)))) = Nat.choose m k := by
    have h0 : Finset.range j = Finset.Ico 0 j := by ext x; simp
    rw [h0, Finset.sum_Ico_consecutive _ (Nat.zero_le j) (by omega)]
    have h1 : Finset.Ico 0 (k + 1) = Finset.range (k + 1) := by ext x; simp
    rw [h1]
    exact sum_choose_sub_choose_pred m k hk
  have h1 := hlower j hjk
  have h2 := hsum_le j hjk
  rw [htop] at h2
  omega

/-- **Exact kernel of `ψ_{k, j}` on the `j`-th Specht filtration**: over any field `F`, for
`j + 1 ≤ k` with `2 * k ≤ m`,
`ker ψ_{k, j} ⊓ S^{(m-k, j)(m-k, k)} = S^{(m-k, j+1)(m-k, k)}`. -/
theorem ker_twoRowInclusionHom_inf_spechtFiltration (F : Type*) [Field F] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hj : j + 1 ≤ k) :
    (twoRowInclusionHom F hk (by omega : 2 * j ≤ m)).ker ⊓ twoRowSpechtFiltration F hk j =
      twoRowSpechtFiltration F hk (j + 1) := by
  apply Subrepresentation.toSubmodule_injective
  have hle : (twoRowSpechtFiltration F hk (j + 1)).toSubmodule ≤
      ((twoRowInclusionHom F hk (by omega : 2 * j ≤ m)).ker ⊓
        twoRowSpechtFiltration F hk j).toSubmodule :=
    le_inf (twoRowSpechtFiltration_succ_le_ker F hk hj)
      (twoRowSpechtFiltration_antitone F hk (Nat.le_succ j))
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  let hj2 : 2 * j ≤ m := by omega
  let Wj := (twoRowSpechtFiltration F hk j).toSubmodule
  let ψ := (twoRowInclusionHom F hk hj2).toLinearMap.domRestrict Wj
  have hrange : LinearMap.range ψ = (twoRowSpechtSubrep F hj2).toSubmodule := by
    rw [LinearMap.range_domRestrict]
    exact map_spechtFiltration_twoRowInclusionHom F hk (Nat.le_of_succ_le hj)
  have hker_eq : (LinearMap.ker ψ).map Wj.subtype =
      ((twoRowInclusionHom F hk hj2).ker ⊓ twoRowSpechtFiltration F hk j).toSubmodule := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Subrepresentation.toSubmodule_inf, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨y, hy⟩, hψy, rfl⟩
      exact ⟨hψy, hy⟩
    · rintro ⟨hker, hy⟩
      exact ⟨⟨x, hy⟩, hker, rfl⟩
  have hrn : Module.finrank F (LinearMap.range ψ) + Module.finrank F (LinearMap.ker ψ) =
      Module.finrank F Wj := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_twoRowSpechtSubrep F hj2,
    ← Submodule.finrank_map_subtype_eq Wj (LinearMap.ker ψ), hker_eq] at hrn
  have hdim_j := finrank_twoRowSpechtFiltration F hk (Nat.le_of_succ_le hj)
  have hdim_j1 := finrank_twoRowSpechtFiltration F hk hj
  have hico : Finset.Ico j (k + 1) = insert j (Finset.Ico (j + 1) (k + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.sum_insert (by simp)] at hdim_j
  change _ = Module.finrank F
    ((twoRowInclusionHom F hk hj2).ker ⊓ twoRowSpechtFiltration F hk j).toSubmodule
  change Module.finrank F Wj = _ at hdim_j
  omega

/-- **The exact Specht series**: over any field `F`, for `j < k` with `2 * k ≤ m`, the inclusion
map `ψ_{k, j}` induces an `F[S_m]`-representation isomorphism
`S^{(m-k, j)(m-k, k)} / S^{(m-k, j+1)(m-k, k)} ≃ S^{(m-j, j)}`. -/
noncomputable def spechtFiltrationQuotientEquivSpecht (F : Type*) [Field F] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j < k) :
    let Wj := twoRowSpechtFiltration F hk j
    let sub : Subrepresentation Wj.toRepresentation :=
      { toSubmodule := (twoRowSpechtFiltration F hk (j + 1)).toSubmodule.comap
          Wj.toSubmodule.subtype
        apply_mem_toSubmodule := fun σ v hv ↦
          (twoRowSpechtFiltration F hk (j + 1)).apply_mem_toSubmodule σ hv }
    Representation.Equiv sub.quotient
      (twoRowSpechtSubrep F (by omega : 2 * j ≤ m)).toRepresentation := by
  intro Wj sub
  let hj2 : 2 * j ≤ m := by omega
  let ψ : Wj.toSubmodule →ₗ[F] (twoRowSpechtSubrep F hj2).toSubmodule :=
    LinearMap.codRestrict (twoRowSpechtSubrep F hj2).toSubmodule
      ((twoRowInclusionHom F hk hj2).toLinearMap.domRestrict Wj.toSubmodule) fun v ↦ by
        have h := map_spechtFiltration_twoRowInclusionHom F hk (Nat.le_of_lt hjk)
        change _ ∈ (twoRowSpechtSubrep F hj2).toSubmodule
        rw [← h]
        exact Submodule.mem_map_of_mem v.property
  have hker : LinearMap.ker ψ = sub.toSubmodule := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change (ψ ⟨x, hx⟩ : (permutationModule (R := F) (Nat.Partition.twoRow m j hj2)).V) = 0 ↔
      x ∈ (twoRowSpechtFiltration F hk (j + 1)).toSubmodule
    change (twoRowInclusionHom F hk hj2) x = 0 ↔
      x ∈ (twoRowSpechtFiltration F hk (j + 1)).toSubmodule
    have hinf := ker_twoRowInclusionHom_inf_spechtFiltration F hk hjk
    have hx_iff : x ∈ (twoRowSpechtFiltration F hk (j + 1)).toSubmodule ↔
        x ∈ ((twoRowInclusionHom F hk hj2).ker ⊓ Wj).toSubmodule := by
      rw [hinf]
    rw [hx_iff, Subrepresentation.toSubmodule_inf, Submodule.mem_inf]
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  have hsurj : Function.Surjective ψ := by
    intro ⟨y, hy⟩
    rw [← map_spechtFiltration_twoRowInclusionHom F hk (Nat.le_of_lt hjk)] at hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let qEquiv : (Wj.toSubmodule ⧸ sub.toSubmodule) ≃ₗ[F] (twoRowSpechtSubrep F hj2).toSubmodule :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (ψ.quotKerEquivOfSurjective hsurj)
  refine Representation.Equiv.mk qEquiv fun σ ↦ ?_
  apply LinearMap.ext
  intro v
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective (p := sub.toSubmodule) v
  apply Subtype.ext
  change (twoRowInclusionHom F hk hj2)
      ((permutationModule (R := F) (Nat.Partition.twoRow m k hk)).ρ σ x) =
    (permutationModule (R := F) (Nat.Partition.twoRow m j hj2)).ρ σ
      ((twoRowInclusionHom F hk hj2) x)
  exact LinearMap.congr_fun ((twoRowInclusionHom F hk hj2).isIntertwining' σ) x

end SymmetricGroup
