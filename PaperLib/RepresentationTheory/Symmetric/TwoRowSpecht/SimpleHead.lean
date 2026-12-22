/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.ModularAugmentation
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.StandardBasis
public import Mathlib.Order.JordanHolder
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Submodule Structure of `M^{(m-1, 1)}`

This module develops the all-ones invariant subrepresentation `⟨𝟏⟩` in two-row Young
permutation modules `M^{(m-k, k)}` and establishes the complete modular submodule classification
of `M^{(m-1, 1)}` over an arbitrary field `F` (`[James, Chapter 5, Example 1]`).

## Main declarations

- `SymmetricGroup.allOnesSubsetVec`, `SymmetricGroup.allOnesPermVec`,
  `SymmetricGroup.allOnesSubrep`:
  the `S_m`-invariant all-ones vector `𝟏` in `M^{(m-k, k)}` and the `1`-dimensional trivial
  subrepresentation `⟨𝟏⟩` it spans.
- `SymmetricGroup.finrank_allOnesSubrep`, `SymmetricGroup.allOnesSubrep_isIrreducible`,
  `SymmetricGroup.allOnesPermVec_mem_spechtSubrep_one_iff`,
  `SymmetricGroup.twoRowUpInclusionHom_one_two_allOnesPermVec`:
  dimension, irreducibility, membership of `𝟏` in `S^{(m-1, 1)}` iff `(m : F) = 0`, and
  `ψ^↑_{1, 2}(𝟏) = 2 • 𝟏`.
- `SymmetricGroup.subrep_le_allOnesSubrep_or_spechtSubrep_le`,
  `SymmetricGroup.spechtSubrep_one_isIrreducible_of_cast_ne_zero`,
  `SymmetricGroup.isCompl_allOnesSubrep_spechtSubrep_of_cast_ne_zero`,
  `SymmetricGroup.subrep_one_classification_of_cast_eq_zero`,
  `SymmetricGroup.finrank_and_isIrreducible_simpleHead_one_of_cast_eq_zero`:
  complete classification of `F[S_m]`-subrepresentations of `M^{(m-1, 1)}` for `m ≥ 3`:
  `M^{(m-1, 1)} = ⟨𝟏⟩ ⊕ S^{(m-1, 1)}` with `S^{(m-1, 1)}` irreducible when `(m : F) ≠ 0`, and
  uniseriality `⊥ < ⟨𝟏⟩ < S^{(m-1, 1)} < ⊤` with `S^{(m-1, 1)} / ⟨𝟏⟩` irreducible when
  `(m : F) = 0`.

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

/-! ## Section 1: The All-Ones Invariant Subrepresentation in `M^{(m-k, k)}` -/

section AllOnes

/-- The all-ones vector `∑_{|S| = k} single S 1` in
`MonoidAlgebra R {S : Finset (Fin m) // S.card = k}`. -/
noncomputable def allOnesSubsetVec (R : Type*) [Semiring R] (m k : ℕ) :
    MonoidAlgebra R {S : Finset (Fin m) // S.card = k} :=
  ∑ S : {S : Finset (Fin m) // S.card = k}, MonoidAlgebra.single S (1 : R)

/-- Unfolding identity for `allOnesSubsetVec`. -/
theorem allOnesSubsetVec_def (R : Type*) [Semiring R] (m k : ℕ) :
    allOnesSubsetVec R m k =
      ∑ S : {S : Finset (Fin m) // S.card = k}, MonoidAlgebra.single S (1 : R) :=
  (rfl)

@[simp]
theorem allOnesSubsetVec_coeff (R : Type*) [Semiring R] (m k : ℕ)
    (S : {S : Finset (Fin m) // S.card = k}) :
    (allOnesSubsetVec R m k).coeff S = 1 := by
  rw [allOnesSubsetVec_def, MonoidAlgebra.coeff_sum, sum_apply]
  simp [MonoidAlgebra.coeff_single]

/-- Every permutation `σ : Equiv.Perm (Fin m)` fixes `allOnesSubsetVec R m k`. -/
@[simp]
theorem perm_smul_allOnesSubsetVec (R : Type*) [CommSemiring R] (m k : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}) σ (allOnesSubsetVec R m k) =
      allOnesSubsetVec R m k := by
  rw [allOnesSubsetVec_def, map_sum]
  simp_rw [Representation.ofMulAction_single]
  refine Equiv.sum_comp (MulAction.toPerm σ)
    (fun S : {S : Finset (Fin m) // S.card = k} ↦ MonoidAlgebra.single S (1 : R))

/-- The all-ones vector `𝟏` transported into the Young permutation module `M^{(m-k, k)}`. -/
noncomputable def allOnesPermVec (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m) :
    (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).V :=
  (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.symm (allOnesSubsetVec R m k)

/-- Unfolding identity for `allOnesPermVec`. -/
theorem allOnesPermVec_def (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m) :
    allOnesPermVec R hk =
      (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.symm (allOnesSubsetVec R m k) :=
  (rfl)

/-- Every permutation `σ : Equiv.Perm (Fin m)` fixes `allOnesPermVec R hk`. -/
@[simp]
theorem perm_smul_allOnesPermVec (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m)
    (σ : Equiv.Perm (Fin m)) :
    (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ σ (allOnesPermVec R hk) =
      allOnesPermVec R hk := by
  rw [allOnesPermVec_def]
  have hcomm := LinearMap.congr_fun
    ((twoRowPermutationModuleEquiv R m k hk).symm.isIntertwining' σ)
    (allOnesSubsetVec R m k)
  exact (hcomm.symm.trans (congrArg
    (twoRowPermutationModuleEquiv R m k hk).symm (perm_smul_allOnesSubsetVec R m k σ)))

theorem allOnesPermVec_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {m k : ℕ}
    (hk : 2 * k ≤ m) :
    allOnesPermVec R hk ≠ 0 := by
  intro h
  have h0 : allOnesSubsetVec R m k = 0 := by
    have heq := congrArg (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv h
    rw [allOnesPermVec_def, LinearEquiv.apply_symm_apply, map_zero] at heq
    exact heq
  have hc := congrArg (fun v ↦ v.coeff (lastFinset m k (by omega))) h0
  simp at hc

/-- The `1`-dimensional `S_m`-invariant subrepresentation `⟨𝟏⟩ ≤ M^{(m-k, k)}`. -/
noncomputable def allOnesSubrep (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m) :
    Subrepresentation (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ where
  toSubmodule := Submodule.span R {allOnesPermVec R hk}
  apply_mem_toSubmodule σ v hv := by
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    exact ⟨c, by rw [map_smul, perm_smul_allOnesPermVec]⟩

@[simp]
theorem allOnesSubrep_toSubmodule (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m) :
    (allOnesSubrep R hk).toSubmodule = Submodule.span R {allOnesPermVec R hk} :=
  (rfl)

theorem allOnesPermVec_mem_allOnesSubrep (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m) :
    allOnesPermVec R hk ∈ allOnesSubrep R hk :=
  Submodule.subset_span (Set.mem_singleton _)

theorem finrank_allOnesSubrep (F : Type*) [Field F] {m k : ℕ} (hk : 2 * k ≤ m) :
    Module.finrank F (allOnesSubrep F hk).toSubmodule = 1 :=
  finrank_span_singleton (allOnesPermVec_ne_zero F hk)

instance allOnesSubrep_isIrreducible (F : Type*) [Field F] {m k : ℕ} (hk : 2 * k ≤ m) :
    Representation.IsIrreducible (allOnesSubrep F hk).toRepresentation :=
  Representation.isIrreducible_of_finrank_eq_one _ (finrank_allOnesSubrep F hk)

/-- Downward inclusion `ψ_{k, j}` maps `allOnesPermVec R hk` to
`Nat.choose (m - j) (k - j) • allOnesPermVec R hj` whenever `j ≤ k`. -/
theorem twoRowInclusionHom_allOnesPermVec (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k) :
    twoRowInclusionHom R hk (by omega : 2 * j ≤ m) (allOnesPermVec R hk) =
      (Nat.choose (m - j) (k - j) : R) • allOnesPermVec R (by omega : 2 * j ≤ m) := by
  classical
  have hj : 2 * j ≤ m := by omega
  apply (twoRowPermutationModuleEquiv R m j hj).toLinearEquiv.injective
  rw [map_smul, allOnesPermVec_def, allOnesPermVec_def, LinearEquiv.apply_symm_apply]
  apply MonoidAlgebra.coeff_injective
  ext T
  rw [MonoidAlgebra.coeff_smul, smul_apply, allOnesSubsetVec_coeff, smul_eq_mul, mul_one]
  rw [allOnesSubsetVec_def, map_sum, map_sum, map_sum,
    MonoidAlgebra.coeff_sum, sum_apply]
  have hterm : ∀ S : {S : Finset (Fin m) // S.card = k},
      ((twoRowPermutationModuleEquiv R m j hj).toLinearEquiv
        (twoRowInclusionHom R hk hj
          ((twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.symm
            (MonoidAlgebra.single S (1 : R))))).coeff T =
        if T.val ⊆ S.val then (1 : R) else 0 := by
    intro S
    have hsymm : (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.symm
        (MonoidAlgebra.single S (1 : R)) =
        MonoidAlgebra.single ((twoRowTabloidEquivFinset m k hk).symm S) (1 : R) :=
      twoRowPermutationModuleEquiv_symm_single R m k hk S (1 : R)
    rw [hsymm, show (twoRowPermutationModuleEquiv R m j hj).toLinearEquiv
        (twoRowInclusionHom R hk hj
          (MonoidAlgebra.single ((twoRowTabloidEquivFinset m k hk).symm S) (1 : R))) =
      twoRowPermutationModuleEquiv R m j hj
        (twoRowInclusionHom R hk hj
          (MonoidAlgebra.single ((twoRowTabloidEquivFinset m k hk).symm S) (1 : R))) from rfl,
      twoRowInclusionHom_single, Equiv.apply_symm_apply, MonoidAlgebra.coeff_sum,
      sum_apply]
    simp_rw [apply_ite (fun v : MonoidAlgebra R {U : Finset (Fin m) // U.card = j} ↦ v.coeff T),
      MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hsub : T.val ⊆ S.val
    · rw [ite_eq_left hsub]
      rw [Finset.sum_eq_single T (fun x _ hx ↦ by simp [hx.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ite_eq_left hsub]
    · rw [ite_eq_right hsub]
      refine Finset.sum_eq_zero fun U _ ↦ ?_
      split_ifs with hU heq
      · subst heq; exact absurd hU hsub
      · rfl
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 1
  have hbij :
      (Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦ T.val ⊆ S.val)).card =
        (Finset.powersetCard (k - j) (Finset.univ \ T.val)).card := by
    refine Finset.card_bij (fun S _ ↦ S.val \ T.val) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hS, S.property, T.property]
    · intro S₁ hS₁ S₂ hS₂ hdiff
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, hdiff]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint T.val U := Finset.disjoint_left.mpr fun x hxT hxU ↦
        (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxT
      have hcard : (T.val ∪ U).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, T.property, hU.2]
        omega
      refine ⟨⟨T.val ∪ U, hcard⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.subset_union_left
      · exact Finset.union_sdiff_cancel_left hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, T.property]

/-- In `M^{(m-1, 1)}` over a field `F` (`2 ≤ m`), the all-ones vector `𝟏` lies in `S^{(m-1, 1)}`
if and only if `(m : F) = 0`. -/
theorem allOnesPermVec_mem_spechtSubrep_one_iff (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m) :
    allOnesPermVec F (by omega : 2 * 1 ≤ m) ∈
      twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) ↔ (m : F) = 0 := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm0 : 2 * 0 ≤ m := by omega
  have hker := ker_twoRowInclusionHom_inf_spechtFiltration F hm1 (by omega : 0 + 1 ≤ 1)
  rw [twoRowSpechtFiltration_zero, inf_top_eq] at hker
  rw [twoRowSpechtSubrep_def F hm1, ← hker]
  change (twoRowInclusionHom F hm1 hm0) (allOnesPermVec F hm1) = 0 ↔ (m : F) = 0
  have hinc := twoRowInclusionHom_allOnesPermVec F hm1 (by omega : 0 ≤ 1)
  simp only [Nat.sub_zero, Nat.choose_one_right] at hinc
  rw [hinc, smul_eq_zero]
  simp [allOnesPermVec_ne_zero F hm0]

/-- Upward inclusion `ψ^↑_{1, 2}` maps `allOnesPermVec R hm1` to
`(2 : R) • allOnesPermVec R hm2`. -/
theorem twoRowUpInclusionHom_one_two_allOnesPermVec (R : Type*) [CommRing R] {m : ℕ} (hm : 4 ≤ m) :
    twoRowUpInclusionHom R (by omega : 2 * 1 ≤ m) (by omega : 2 * 2 ≤ m)
      (allOnesPermVec R (by omega : 2 * 1 ≤ m)) =
      (2 : R) • allOnesPermVec R (by omega : 2 * 2 ≤ m) := by
  classical
  have hm1 : 2 * 1 ≤ m := by omega
  have hm2 : 2 * 2 ≤ m := by omega
  apply (twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv.injective
  rw [map_smul, allOnesPermVec_def, allOnesPermVec_def, LinearEquiv.apply_symm_apply]
  apply MonoidAlgebra.coeff_injective
  ext S
  rw [MonoidAlgebra.coeff_smul, smul_apply, allOnesSubsetVec_coeff, smul_eq_mul, mul_one]
  rw [allOnesSubsetVec_def, map_sum, map_sum, map_sum,
    MonoidAlgebra.coeff_sum, sum_apply]
  have hterm : ∀ U : {U : Finset (Fin m) // U.card = 1},
      ((twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv
        (twoRowUpInclusionHom R hm1 hm2
          ((twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm
            (MonoidAlgebra.single U (1 : R))))).coeff S =
        if U.val ⊆ S.val then (1 : R) else 0 := by
    intro U
    have hsymm : (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm
        (MonoidAlgebra.single U (1 : R)) =
        MonoidAlgebra.single ((twoRowTabloidEquivFinset m 1 hm1).symm U) (1 : R) :=
      twoRowPermutationModuleEquiv_symm_single R m 1 hm1 U (1 : R)
    rw [hsymm, show (twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv
        (twoRowUpInclusionHom R hm1 hm2
          (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 1 hm1).symm U) (1 : R))) =
      twoRowPermutationModuleEquiv R m 2 hm2
        (twoRowUpInclusionHom R hm1 hm2
          (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 1 hm1).symm U) (1 : R))) from rfl,
      twoRowUpInclusionHom_single, Equiv.apply_symm_apply, MonoidAlgebra.coeff_sum,
      sum_apply]
    simp_rw [apply_ite (fun v : MonoidAlgebra R {T : Finset (Fin m) // T.card = 2} ↦ v.coeff S),
      MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hsub : U.val ⊆ S.val
    · rw [ite_eq_left hsub]
      rw [Finset.sum_eq_single S (fun x _ hx ↦ by simp [hx.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ite_eq_left hsub]
    · rw [ite_eq_right hsub]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      split_ifs with hT heq
      · subst heq; exact absurd hT hsub
      · rfl
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard :
      (Finset.univ.filter (fun U : {U : Finset (Fin m) // U.card = 1} ↦ U.val ⊆ S.val)).card =
          2 := by
    have hbij :
        (Finset.univ.filter (fun U : {U : Finset (Fin m) // U.card = 1} ↦ U.val ⊆ S.val)).card =
          S.val.card := by
      refine Finset.card_bij (fun U hU ↦
          (Finset.card_eq_one.mp U.property).choose) ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
        have hspec := (Finset.card_eq_one.mp U.property).choose_spec
        rw [hspec] at hU
        exact hU (Finset.mem_singleton_self _)
      · intro U₁ _ U₂ _ heq
        apply Subtype.ext
        rw [(Finset.card_eq_one.mp U₁.property).choose_spec,
            (Finset.card_eq_one.mp U₂.property).choose_spec, heq]
      · intro x hx
        refine ⟨⟨{x}, Finset.card_singleton x⟩, ?_, ?_⟩
        · simp [hx]
        · have hspec := (Finset.card_eq_one.mp (Finset.card_singleton x)).choose_spec
          exact Finset.singleton_injective hspec.symm
    rw [hbij, S.property]
  rw [hcard, Nat.cast_ofNat]

/-- When `(2 : R) = 0` (`4 ≤ m`), `allOnesPermVec R hm1` lies in the kernel of `ψ^↑_{1, 2}`. -/
theorem twoRowUpInclusionHom_one_two_allOnesPermVec_eq_zero_of_charTwo (R : Type*) [CommRing R]
    (h2 : (2 : R) = 0) {m : ℕ} (hm : 4 ≤ m) :
    twoRowUpInclusionHom R (by omega : 2 * 1 ≤ m) (by omega : 2 * 2 ≤ m)
      (allOnesPermVec R (by omega : 2 * 1 ≤ m)) = 0 := by
  rw [twoRowUpInclusionHom_one_two_allOnesPermVec R hm, h2, zero_smul]

end AllOnes

/-! ## Section 2: Submodule Lattice of `M^{(m-1, 1)}` (`[James, Chapter 5, Example 1]`) -/

section PermModuleOne

private noncomputable def singletonSub {m : ℕ} (x : Fin m) :
    {S : Finset (Fin m) // S.card = 1} :=
  ⟨{x}, Finset.card_singleton x⟩

private lemma singletonSub_eq {m : ℕ} (S : {S : Finset (Fin m) // S.card = 1}) :
    ∃ x : Fin m, S = singletonSub x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp S.property
  exact ⟨x, Subtype.ext hx⟩

private lemma map_singletonSub {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    σ • singletonSub x = singletonSub (σ x) := by
  apply Subtype.ext
  simp [singletonSub, smul_cardFinset_val]

private lemma singletonSub_inj {m : ℕ} {x y : Fin m} :
    singletonSub x = singletonSub y ↔ x = y :=
  ⟨fun h ↦ Finset.singleton_injective (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩

/-- Every `F[S_m]`-subrepresentation `W ≤ M^{(m-1, 1)}` (`m ≥ 3`) is either contained in `⟨𝟏⟩`
or contains the Specht module `S^{(m-1, 1)}`. -/
theorem subrep_le_allOnesSubrep_or_spechtSubrep_le (F : Type*) [Field F] {m : ℕ} (hm : 3 ≤ m)
    (W : Subrepresentation (permutationModule (R := F)
      (Nat.Partition.twoRow m 1 (by omega : 2 * 1 ≤ m))).ρ) :
    W ≤ allOnesSubrep F (by omega : 2 * 1 ≤ m) ∨
      twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) ≤ W := by
  classical
  let hm1 : 2 * 1 ≤ m := by omega
  let hm0 : 2 * 0 ≤ m := by omega
  let e := twoRowPermutationModuleEquiv F m 1 hm1
  by_cases hle : W ≤ allOnesSubrep F hm1
  · exact Or.inl hle
  · right
    rw [not_le_iff_exists_mem_notMem] at hle
    obtain ⟨v, hvW, hvNot⟩ := hle
    let u := e.toLinearEquiv v
    have hdiff_ex :
        ∃ a b : Fin m, a ≠ b ∧ u.coeff (singletonSub a) ≠ u.coeff (singletonSub b) := by
      by_contra hall
      push Not at hall
      let x₀ : Fin m := ⟨0, by omega⟩
      let c : F := u.coeff (singletonSub x₀)
      have hu_eq : u = c • allOnesSubsetVec F m 1 := by
        apply MonoidAlgebra.coeff_injective
        ext S
        obtain ⟨x, rfl⟩ := singletonSub_eq S
        rw [MonoidAlgebra.coeff_smul, smul_apply, allOnesSubsetVec_coeff,
          smul_eq_mul, mul_one]
        by_cases hx : x = x₀
        · subst hx; rfl
        · exact hall x x₀ hx
      have hv_eq : v = c • allOnesPermVec F hm1 := by
        apply e.toLinearEquiv.injective
        rw [map_smul, allOnesPermVec_def, LinearEquiv.apply_symm_apply]
        exact hu_eq
      exact hvNot (hv_eq ▸ Submodule.smul_mem _ c (allOnesPermVec_mem_allOnesSubrep F hm1))
    obtain ⟨a, b, hab, hcoeff_ne⟩ := hdiff_ex
    let σ := Equiv.swap a b
    have hv_sub : v - (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ v ∈ W :=
      Submodule.sub_mem _ hvW (W.apply_mem_toSubmodule σ hvW)
    have hu_sub : e.toLinearEquiv
        (v - (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ v) =
        (u.coeff (singletonSub a) - u.coeff (singletonSub b)) •
          (MonoidAlgebra.single (singletonSub a) (1 : F) -
            MonoidAlgebra.single (singletonSub b) (1 : F)) := by
      rw [map_sub]
      have hcomm := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' σ) v
      have hev : e.toLinearEquiv
          ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ v) =
          (Representation.ofMulAction F (Equiv.Perm (Fin m))
            {S : Finset (Fin m) // S.card = 1}) σ u := by
        change e.toIntertwiningMap
            ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ v) =
          (Representation.ofMulAction F (Equiv.Perm (Fin m))
            {S : Finset (Fin m) // S.card = 1}) σ (e.toIntertwiningMap v)
        exact hcomm
      change e.toLinearEquiv v - e.toLinearEquiv
          ((permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ v) = _
      rw [hev]
      apply MonoidAlgebra.coeff_injective
      ext S
      obtain ⟨x, rfl⟩ := singletonSub_eq S
      rw [MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_smul,
        smul_apply, MonoidAlgebra.coeff_sub, sub_apply,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      have hact : ((Representation.ofMulAction F (Equiv.Perm (Fin m))
          {S : Finset (Fin m) // S.card = 1}) σ u).coeff (singletonSub x) =
          u.coeff (singletonSub (σ x)) := by
        have hσ_inv : σ⁻¹ = σ := Equiv.swap_inv a b
        have hmap : singletonSub x = σ • singletonSub (σ x) := by
          rw [map_singletonSub, Equiv.swap_apply_self]
        rw [hmap]
        induction u using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | single T r =>
          rw [Representation.ofMulAction_single, MonoidAlgebra.coeff_single,
            MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
          congr 1
          exact propext (MulAction.injective σ).eq_iff
      have hLHS : (e.toLinearEquiv v).coeff (singletonSub x) = u.coeff (singletonSub x) := rfl
      rw [hact, hLHS]
      simp_rw [singletonSub_inj]
      by_cases hxa : x = a
      · subst hxa
        simp [σ, Equiv.swap_apply_left, hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [σ, Equiv.swap_apply_right, hxa]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]
    have hdiff_ab : e.toLinearEquiv.symm
        (MonoidAlgebra.single (singletonSub a) (1 : F) -
          MonoidAlgebra.single (singletonSub b) (1 : F)) ∈ W := by
      have hsmul := W.toSubmodule.smul_mem
        (u.coeff (singletonSub a) - u.coeff (singletonSub b))⁻¹ hv_sub
      have heq : (u.coeff (singletonSub a) - u.coeff (singletonSub b))⁻¹ •
          (v - (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ σ v) =
          e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub a) (1 : F) -
            MonoidAlgebra.single (singletonSub b) (1 : F)) := by
        apply e.toLinearEquiv.injective
        rw [map_smul, hu_sub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcoeff_ne),
          one_smul, LinearEquiv.apply_symm_apply]
      rwa [heq] at hsmul
    have hdiff_all : ∀ x y : Fin m,
        e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F) -
          MonoidAlgebra.single (singletonSub y) (1 : F)) ∈ W := by
      intro x y
      rcases eq_or_ne x y with rfl | hxy
      · rw [sub_self, map_zero]
        exact W.toSubmodule.zero_mem
      · obtain ⟨τ, hτa, hτb⟩ : ∃ τ : Equiv.Perm (Fin m), τ a = x ∧ τ b = y := by
          let τ₁ := Equiv.swap a x
          by_cases hy : τ₁ b = y
          · exact ⟨τ₁, Equiv.swap_apply_left a x, hy⟩
          · have hxa_ne : τ₁ b ≠ x := fun h ↦ by
              have hba : b = a := τ₁.injective (h.trans (Equiv.swap_apply_left a x).symm)
              exact hab hba.symm
            refine ⟨Equiv.swap (τ₁ b) y * τ₁, ?_, ?_⟩
            · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hxa_ne.symm hxy]
            · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hτ_mem := W.apply_mem_toSubmodule τ hdiff_ab
        have hcomm := LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' τ)
          (MonoidAlgebra.single (singletonSub a) (1 : F) -
            MonoidAlgebra.single (singletonSub b) (1 : F))
        have heq : (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ τ
            (e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub a) (1 : F) -
              MonoidAlgebra.single (singletonSub b) (1 : F))) =
            e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F) -
              MonoidAlgebra.single (singletonSub y) (1 : F)) := by
          have h1 : (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ τ
              (e.symm.toIntertwiningMap (MonoidAlgebra.single (singletonSub a) (1 : F) -
                MonoidAlgebra.single (singletonSub b) (1 : F))) =
              e.symm.toIntertwiningMap
                ((Representation.ofMulAction F (Equiv.Perm (Fin m))
                  {S : Finset (Fin m) // S.card = 1}) τ
                  (MonoidAlgebra.single (singletonSub a) (1 : F) -
                    MonoidAlgebra.single (singletonSub b) (1 : F))) := hcomm.symm
          change (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ τ
              (e.symm.toIntertwiningMap _) = _
          rw [h1, map_sub, Representation.ofMulAction_single,
            Representation.ofMulAction_single, map_singletonSub, map_singletonSub, hτa, hτb]
          rfl
        rwa [heq] at hτ_mem
    intro w hw
    have hker := ker_twoRowInclusionHom_inf_spechtFiltration F hm1 (by omega : 0 + 1 ≤ 1)
    rw [twoRowSpechtFiltration_zero, inf_top_eq] at hker
    have hw_ker : twoRowInclusionHom F hm1 hm0 w = 0 := by
      have hw' : w ∈ twoRowSpechtSubrep F hm1 := hw
      have hw1 : w ∈ twoRowSpechtFiltration F hm1 1 := by
        rwa [← twoRowSpechtSubrep_def F hm1]
      rw [← hker] at hw1
      exact hw1
    let x₀ : Fin m := ⟨0, by omega⟩
    have hsum_zero : ∑ x : Fin m, (e.toLinearEquiv w).coeff (singletonSub x) = 0 := by
      have h0 := congrArg (fun z ↦ ((twoRowPermutationModuleEquiv F m 0 hm0).toLinearEquiv z).coeff
        ⟨∅, Finset.card_empty⟩) hw_ker
      simp only [map_zero, MonoidAlgebra.coeff_zero, zero_apply] at h0
      have hw_expand : e.toLinearEquiv w =
          ∑ x : Fin m, MonoidAlgebra.single (singletonSub x)
            ((e.toLinearEquiv w).coeff (singletonSub x)) := by
        apply MonoidAlgebra.coeff_injective
        ext S
        obtain ⟨x, rfl⟩ := singletonSub_eq S
        rw [MonoidAlgebra.coeff_sum, sum_apply]
        simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, singletonSub_inj]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hw_symm : w = ∑ x : Fin m, (e.toLinearEquiv w).coeff (singletonSub x) •
          e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F)) := by
        apply e.toLinearEquiv.injective
        rw [map_sum]
        simp_rw [map_smul, LinearEquiv.apply_symm_apply, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
        exact hw_expand
      rw [hw_symm, map_sum, map_sum, MonoidAlgebra.coeff_sum, sum_apply] at h0
      have hterm0 : ∀ x : Fin m,
          ((twoRowPermutationModuleEquiv F m 0 hm0).toLinearEquiv
            (twoRowInclusionHom F hm1 hm0 ((e.toLinearEquiv w).coeff (singletonSub x) •
              e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F))))).coeff
            ⟨∅, Finset.card_empty⟩ = (e.toLinearEquiv w).coeff (singletonSub x) := by
        intro x
        rw [map_smul, map_smul, MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        have hinc1 : twoRowInclusionHom F hm1 hm0
            (e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F))) =
            MonoidAlgebra.single ((twoRowTabloidEquivFinset m 0 hm0).symm ⟨∅, Finset.card_empty⟩)
              (1 : F) := by
          rw [show e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F)) =
              MonoidAlgebra.single ((twoRowTabloidEquivFinset m 1 hm1).symm (singletonSub x))
                (1 : F) from twoRowPermutationModuleEquiv_symm_single F m 1 hm1 _ _]
          apply (twoRowPermutationModuleEquiv F m 0 hm0).toLinearEquiv.injective
          rw [show (twoRowPermutationModuleEquiv F m 0 hm0).toLinearEquiv
              (twoRowInclusionHom F hm1 hm0
                (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 1 hm1).symm (singletonSub x))
                  (1 : F))) =
            twoRowPermutationModuleEquiv F m 0 hm0
              (twoRowInclusionHom F hm1 hm0
                (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 1 hm1).symm (singletonSub x))
                  (1 : F))) from rfl,
            twoRowInclusionHom_single, Equiv.apply_symm_apply]
          change _ = twoRowPermutationModuleEquiv F m 0 hm0
            (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 0 hm0).symm ⟨∅, Finset.card_empty⟩)
              (1 : F))
          rw [twoRowPermutationModuleEquiv_single, Equiv.apply_symm_apply]
          rw [Fintype.sum_eq_single ⟨∅, Finset.card_empty⟩]
          · simp
          · intro T hTne
            exact absurd (Subtype.ext (Finset.card_eq_zero.mp T.property)) hTne
        rw [hinc1]
        have hfwd0 : (twoRowPermutationModuleEquiv F m 0 hm0).toLinearEquiv
            (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 0 hm0).symm ⟨∅, Finset.card_empty⟩)
              (1 : F)) = MonoidAlgebra.single ⟨∅, Finset.card_empty⟩ (1 : F) := by
          change twoRowPermutationModuleEquiv F m 0 hm0
            (MonoidAlgebra.single ((twoRowTabloidEquivFinset m 0 hm0).symm ⟨∅, Finset.card_empty⟩)
              (1 : F)) = _
          rw [twoRowPermutationModuleEquiv_single, Equiv.apply_symm_apply]
        rw [hfwd0, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl, mul_one]
      simp_rw [hterm0] at h0
      exact h0
    have hw_comb : w = ∑ x : Fin m, (e.toLinearEquiv w).coeff (singletonSub x) •
        e.toLinearEquiv.symm (MonoidAlgebra.single (singletonSub x) (1 : F) -
          MonoidAlgebra.single (singletonSub x₀) (1 : F)) := by
      simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_zero,
        zero_smul, sub_zero]
      apply e.toLinearEquiv.injective
      rw [map_sum]
      simp_rw [map_smul, LinearEquiv.apply_symm_apply, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
      apply MonoidAlgebra.coeff_injective
      ext S
      obtain ⟨x, rfl⟩ := singletonSub_eq S
      rw [MonoidAlgebra.coeff_sum, sum_apply]
      simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, singletonSub_inj]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hw_comb]
    exact W.toSubmodule.sum_mem fun x _ ↦
      W.toSubmodule.smul_mem _ (hdiff_all x x₀)

/-- When `(m : F) ≠ 0` and `m ≥ 3`, the Specht module `S^{(m-1, 1)}` is irreducible. -/
theorem spechtSubrep_one_isIrreducible_of_cast_ne_zero (F : Type*) [Field F] {m : ℕ}
    (hm : 3 ≤ m) (hcast : (m : F) ≠ 0) :
    Representation.IsIrreducible
      (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toRepresentation := by
  let hm1 : 2 * 1 ≤ m := by omega
  have hnot_mem : allOnesPermVec F hm1 ∉ twoRowSpechtSubrep F hm1 := by
    rw [allOnesPermVec_mem_spechtSubrep_one_iff F (by omega)]
    exact hcast
  have hdisj : Disjoint (allOnesSubrep F hm1) (twoRowSpechtSubrep F hm1) := by
    rw [disjoint_iff_inf_le]
    intro v hv
    rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_inf,
      Submodule.mem_inf, allOnesSubrep_toSubmodule, Submodule.mem_span_singleton] at hv
    obtain ⟨⟨c, rfl⟩, hsp⟩ := hv
    rcases eq_or_ne c 0 with rfl | hc
    · rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_bot, zero_smul]
      exact Submodule.zero_mem _
    · exfalso
      apply hnot_mem
      have h1 := (twoRowSpechtSubrep F hm1).toSubmodule.smul_mem c⁻¹ hsp
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  refine Representation.isIrreducible_toRepresentation_of_isAtom ?_
  refine ⟨?_, fun W hW ↦ ?_⟩
  · intro hbot
    have hbot' : (twoRowSpechtSubrep F hm1).toSubmodule = ⊥ :=
      (congrArg Subrepresentation.toSubmodule hbot).trans Subrepresentation.toSubmodule_bot
    have hdim := finrank_twoRowSpechtSubrep F hm1
    rw [hbot', finrank_bot] at hdim
    simp at hdim
    omega
  · rcases subrep_le_allOnesSubrep_or_spechtSubrep_le F hm W with h1 | h2
    · apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_bot]
      exact eq_bot_iff.mpr (le_inf h1 hW.le |>.trans hdisj.le_bot)
    · exact absurd h2 (not_le_of_gt hW)

/-- When `(m : F) ≠ 0` and `m ≥ 3`, `M^{(m-1, 1)} = ⟨𝟏⟩ ⊕ S^{(m-1, 1)}`. -/
theorem isCompl_allOnesSubrep_spechtSubrep_of_cast_ne_zero (F : Type*) [Field F] {m : ℕ}
    (hm : 3 ≤ m) (hcast : (m : F) ≠ 0) :
    IsCompl (allOnesSubrep F (by omega : 2 * 1 ≤ m))
      (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)) := by
  let hm1 : 2 * 1 ≤ m := by omega
  have hnot_mem : allOnesPermVec F hm1 ∉ twoRowSpechtSubrep F hm1 := by
    rw [allOnesPermVec_mem_spechtSubrep_one_iff F (by omega)]
    exact hcast
  have hdisj : Disjoint (allOnesSubrep F hm1) (twoRowSpechtSubrep F hm1) := by
    rw [disjoint_iff_inf_le]
    intro v hv
    rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_inf,
      Submodule.mem_inf, allOnesSubrep_toSubmodule, Submodule.mem_span_singleton] at hv
    obtain ⟨⟨c, rfl⟩, hsp⟩ := hv
    rcases eq_or_ne c 0 with rfl | hc
    · rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_bot, zero_smul]
      exact Submodule.zero_mem _
    · exfalso; apply hnot_mem
      have h1 := (twoRowSpechtSubrep F hm1).toSubmodule.smul_mem c⁻¹ hsp
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
    Subrepresentation.toSubmodule_sup, Subrepresentation.toSubmodule_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (allOnesSubrep F hm1).toSubmodule (twoRowSpechtSubrep F hm1).toSubmodule
  have hinf0 : (allOnesSubrep F hm1).toSubmodule ⊓ (twoRowSpechtSubrep F hm1).toSubmodule = ⊥ := by
    rw [← Subrepresentation.toSubmodule_inf, hdisj.eq_bot, Subrepresentation.toSubmodule_bot]
  rw [hinf0, finrank_bot, add_zero, finrank_allOnesSubrep F hm1,
    finrank_twoRowSpechtSubrep F hm1] at hsum
  have htop_dim := finrank_permutationModule_twoRow F m 1 hm1
  simp only [Nat.choose_one_right, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right]
    at hsum htop_dim
  have htop' : Module.finrank F
      (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V = m := htop_dim
  have hsup_eq : Module.finrank F
      ↥((allOnesSubrep F hm1).toSubmodule ⊔ (twoRowSpechtSubrep F hm1).toSubmodule) = m := by
    rw [hsum]
    omega
  exact hsup_eq.trans htop'.symm

/-- When `(m : F) = 0` and `m ≥ 3`, `⟨𝟏⟩ < S^{(m-1, 1)}` and every subrepresentation of
`M^{(m-1, 1)}` is one of `⊥`, `⟨𝟏⟩`, `S^{(m-1, 1)}`, or `⊤`, so `M^{(m-1, 1)}` is uniserial
with unique chain `⊥ < ⟨𝟏⟩ < S^{(m-1, 1)} < ⊤`. -/
theorem subrep_one_classification_of_cast_eq_zero (F : Type*) [Field F] {m : ℕ}
    (hm : 3 ≤ m) (hcast : (m : F) = 0)
    (W : Subrepresentation (permutationModule (R := F)
      (Nat.Partition.twoRow m 1 (by omega : 2 * 1 ≤ m))).ρ) :
    allOnesSubrep F (by omega : 2 * 1 ≤ m) < twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) ∧
      (W = ⊥ ∨ W = allOnesSubrep F (by omega : 2 * 1 ≤ m) ∨
        W = twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) ∨ W = ⊤) := by
  let hm1 : 2 * 1 ≤ m := by omega
  refine ⟨?_, ?_⟩
  · rw [← Subrepresentation.toSubmodule_lt_toSubmodule, lt_iff_le_and_ne]
    refine ⟨?_, ?_⟩
    · rw [allOnesSubrep_toSubmodule, Submodule.span_singleton_le_iff_mem]
      exact (allOnesPermVec_mem_spechtSubrep_one_iff F (by omega : 2 ≤ m)).mpr hcast
    · intro heq
      have hdim := congrArg (fun S : Submodule F _ ↦ Module.finrank F S) heq
      rw [finrank_allOnesSubrep F hm1, finrank_twoRowSpechtSubrep F hm1] at hdim
      simp at hdim
      omega
  · rcases subrep_le_allOnesSubrep_or_spechtSubrep_le F hm W with h1 | h2
    · have hdim_le : Module.finrank F W.toSubmodule ≤ 1 := by
        calc Module.finrank F W.toSubmodule
            ≤ Module.finrank F (allOnesSubrep F hm1).toSubmodule := Submodule.finrank_mono h1
          _ = 1 := finrank_allOnesSubrep F hm1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim_le with h0 | h1d
      · left
        apply Subrepresentation.toSubmodule_injective
        rw [Subrepresentation.toSubmodule_bot]
        exact Submodule.finrank_eq_zero.mp h0
      · right; left
        apply Subrepresentation.toSubmodule_injective
        refine Submodule.eq_of_le_of_finrank_eq h1 ?_
        rw [h1d, finrank_allOnesSubrep F hm1]
    · have hdim_ge : m - 1 ≤ Module.finrank F W.toSubmodule := by
        calc m - 1 = Module.finrank F (twoRowSpechtSubrep F hm1).toSubmodule := by
              rw [finrank_twoRowSpechtSubrep F hm1]; simp
          _ ≤ Module.finrank F W.toSubmodule := Submodule.finrank_mono h2
      have hdim_le : Module.finrank F W.toSubmodule ≤ m := by
        calc Module.finrank F W.toSubmodule
            ≤ Module.finrank F (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V :=
              Submodule.finrank_le _
          _ = m := by rw [finrank_permutationModule_twoRow F m 1 hm1, Nat.choose_one_right]
      rcases Nat.eq_or_lt_of_le hdim_ge with heq1 | hgt1
      · right; right; left
        apply Subrepresentation.toSubmodule_injective
        refine (Submodule.eq_of_le_of_finrank_eq h2 ?_).symm
        rw [← heq1, finrank_twoRowSpechtSubrep F hm1]; simp
      · right; right; right
        apply Subrepresentation.toSubmodule_injective
        rw [Subrepresentation.toSubmodule_top]
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_permutationModule_twoRow F m 1 hm1, Nat.choose_one_right]
        omega

/-- Irreducibility and dimension `m - 2` of `D^{(m-1, 1)} := S^{(m-1, 1)} / ⟨𝟏⟩` when
`(m : F) = 0` (`m ≥ 3`). -/
theorem finrank_and_isIrreducible_simpleHead_one_of_cast_eq_zero (F : Type*) [Field F] {m : ℕ}
    (hm : 3 ≤ m) (hcast : (m : F) = 0) :
    let hm1 : 2 * 1 ≤ m := by omega
    let onesInSpecht : Subrepresentation (twoRowSpechtSubrep F hm1).toRepresentation :=
      { toSubmodule := (allOnesSubrep F hm1).toSubmodule.comap
          (twoRowSpechtSubrep F hm1).toSubmodule.subtype
        apply_mem_toSubmodule := fun σ _ hv ↦ (allOnesSubrep F hm1).apply_mem_toSubmodule σ hv }
    Module.finrank F ((twoRowSpechtSubrep F hm1).toSubmodule ⧸ onesInSpecht.toSubmodule) = m - 2 ∧
      Representation.IsIrreducible onesInSpecht.quotient := by
  intro hm1 onesInSpecht
  have hsub : (allOnesSubrep F hm1).toSubmodule ≤ (twoRowSpechtSubrep F hm1).toSubmodule := by
    rw [allOnesSubrep_toSubmodule, Submodule.span_singleton_le_iff_mem]
    exact (allOnesPermVec_mem_spechtSubrep_one_iff F (by omega)).mpr hcast
  have hmap : onesInSpecht.toSubmodule.map (twoRowSpechtSubrep F hm1).toSubmodule.subtype =
      (allOnesSubrep F hm1).toSubmodule :=
    Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hsub)
  have hfin1 : Module.finrank F onesInSpecht.toSubmodule = 1 := by
    rw [← Submodule.finrank_map_subtype_eq, hmap, finrank_allOnesSubrep F hm1]
  have hquot_dim :
      Module.finrank F ((twoRowSpechtSubrep F hm1).toSubmodule ⧸ onesInSpecht.toSubmodule) =
        m - 2 := by
    have h := Submodule.finrank_quotient_add_finrank onesInSpecht.toSubmodule
    rw [hfin1, finrank_twoRowSpechtSubrep F hm1] at h
    simp only [Nat.choose_one_right, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right]
      at h
    change Module.finrank F ((twoRowSpechtSubrep F hm1).toSubmodule ⧸ onesInSpecht.toSubmodule) +
      1 = m - 1 at h
    omega
  refine ⟨hquot_dim, (Subrepresentation.isIrreducible_quotient_iff_isCoatom onesInSpecht).mpr ?_⟩
  refine ⟨?_, fun K hK ↦ ?_⟩
  · intro htop
    have h1 := congrArg (fun S : Subrepresentation (twoRowSpechtSubrep F hm1).toRepresentation ↦
      Module.finrank F S.toSubmodule) htop
    rw [Subrepresentation.toSubmodule_top, finrank_top, hfin1, finrank_twoRowSpechtSubrep F hm1]
      at h1
    simp only [Nat.choose_one_right, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right]
      at h1
    omega
  · let W : Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).ρ :=
      { toSubmodule := K.toSubmodule.map (twoRowSpechtSubrep F hm1).toSubmodule.subtype
        apply_mem_toSubmodule := fun σ _ hv ↦ by
          obtain ⟨⟨x, hx⟩, hxK, rfl⟩ := Submodule.mem_map.mp hv
          exact ⟨⟨_, (twoRowSpechtSubrep F hm1).apply_mem_toSubmodule σ hx⟩,
            K.apply_mem_toSubmodule σ hxK, rfl⟩ }
    have hWle : W ≤ twoRowSpechtSubrep F hm1 := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
      exact y.property
    have hW_lt : allOnesSubrep F hm1 < W := by
      rw [← Subrepresentation.toSubmodule_lt_toSubmodule, ← hmap]
      exact Submodule.map_strictMono_of_injective Subtype.val_injective hK
    rcases (subrep_one_classification_of_cast_eq_zero F hm hcast W).2 with
      hbot | h1 | h2 | htop
    · have : allOnesSubrep F hm1 < ⊥ := hbot ▸ hW_lt
      exact absurd this not_lt_bot
    · exact absurd h1 hW_lt.ne'
    · apply Subrepresentation.toSubmodule_injective
      ext ⟨x, hx⟩
      simp only [Subrepresentation.toSubmodule_top, Submodule.mem_top, iff_true]
      have hxW : x ∈ W := h2 ▸ hx
      obtain ⟨⟨y, hy⟩, hyK, hyx⟩ := hxW
      have : y = x := hyx
      subst this
      exact hyK
    · have hall : (⊤ : Subrepresentation (permutationModule (R := F)
          (Nat.Partition.twoRow m 1 hm1)).ρ) ≤ twoRowSpechtSubrep F hm1 := htop ▸ hWle
      have hdim := Submodule.finrank_mono hall
      rw [Subrepresentation.toSubmodule_top, finrank_top,
        finrank_permutationModule_twoRow F m 1 hm1, finrank_twoRowSpechtSubrep F hm1] at hdim
      simp only [Nat.choose_one_right, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right]
        at hdim
      omega

end PermModuleOne

end SymmetricGroup
