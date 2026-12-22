/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatroidColoring.GraphicReduction

import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Rank-Preserving Reductions, Lucas's Theorem, and Partition Basis Exchange

Rank-preserving reductions (rank-preserving weak maps) on Mathlib's `Matroid α`, linear
representability and binarity of unit-capacity partition matroids, Lucas's proper-flat theorem for
rank-preserving reductions of finite binary matroids, the Greene–Magnanti partition basis exchange
theorem, and the Bérczi–Schwarcz–Yamaguchi partition-reduction conjecture.

## Main declarations

- `Matroid.IsRankPreservingReduction`, `Matroid.isRankPreservingReduction_iff_forall_isBase`,
  `Matroid.disjointSum_restrict_contract_isRankPreservingReduction`,
  `Matroid.isRankPreservingReduction_disjointSum_restrict_contract_iff`, and
  `Matroid.exists_rankInfinite_isRankPreservingReduction_not_isBase`.
- `Matroid.partitionMatroid_one_isRepresentableOver`, `Matroid.partitionMatroid_one_isBinary`,
  `Matroid.IsUnitPartitionMatroid.isRepresentableOver`, `Matroid.IsUnitPartitionMatroid.isBinary`.
- `Matroid.IsBinary.exists_proper_isFlat_isRankPreservingReduction`,
  `Matroid.IsBinary.exists_nonempty_isFlat_isRankPreservingReduction`, and
  `Matroid.exists_isBinary_isRankPreservingReduction_not_loopless_no_proper_isFlat`.
- `Matroid.IsBase.exists_partition_exchange` and `Matroid.IsBase.exists_subset_exchange`.
- `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`, unit-capacity equivalence,
  conditional common list-chromatic bounds, and
  `Matroid.IsGraphic.exists_isPartitionMatroid_reduction_two_mul`.

## References

* Kristóf Bérczi, Tamás Schwarcz, *Rainbow and monochromatic circuits and cuts in binary
  matroids*, arXiv:2012.05037 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule
open scoped Function Matroid

namespace Matroid

/-! ### 1. Rank-Preserving Reductions and Direct-Sum Flat Splits -/

section RankPreservingReduction

variable {α : Type*} {N M M₁ M₂ M₃ : Matroid α}

/-- A matroid `N` is a *rank-preserving reduction* (or *rank-preserving weak map*) of `M` if `N`
is a reduction of `M` (`N.E = M.E` and `∀ I, N.Indep I → M.Indep I`) and `N.eRank = M.eRank`. -/
def IsRankPreservingReduction {α : Type*} (N M : Matroid α) : Prop :=
  N.IsReduction M ∧ N.eRank = M.eRank

/-- Unfolded definition of `Matroid.IsRankPreservingReduction`. -/
lemma isRankPreservingReduction_def {α : Type*} (N M : Matroid α) :
    N.IsRankPreservingReduction M ↔ N.IsReduction M ∧ N.eRank = M.eRank := Iff.rfl

/-- Characterization of `Matroid.IsRankPreservingReduction` via `IsReduction` and `eRank`. -/
@[simp, grind =] theorem isRankPreservingReduction_iff {α : Type*} {N M : Matroid α} :
    N.IsRankPreservingReduction M ↔ N.IsReduction M ∧ N.eRank = M.eRank := Iff.rfl

/-- Every rank-preserving reduction is a matroid reduction. -/
theorem IsRankPreservingReduction.isReduction (h : N.IsRankPreservingReduction M) :
    N.IsReduction M := h.1

/-- A rank-preserving reduction preserves the ground set. -/
theorem IsRankPreservingReduction.ground_eq (h : N.IsRankPreservingReduction M) : N.E = M.E := h.1.1

/-- Every independent set of a rank-preserving reduction `N` of `M` is independent in `M`. -/
theorem IsRankPreservingReduction.indep (h : N.IsRankPreservingReduction M) {I : Set α}
    (hI : N.Indep I) : M.Indep I := h.1.2 I hI

/-- A rank-preserving reduction preserves extended rank `eRank`. -/
theorem IsRankPreservingReduction.eRank_eq (h : N.IsRankPreservingReduction M) :
    N.eRank = M.eRank := h.2

/-- A rank-preserving reduction preserves natural-number rank `rank`. -/
theorem IsRankPreservingReduction.rank_eq (h : N.IsRankPreservingReduction M) :
    N.rank = M.rank := by rw [rank_def, h.2, rank_def]

/-- Any reduction of a finite-rank matroid has finite rank. -/
theorem IsReduction.rankFinite [M.RankFinite] (h : N.IsReduction M) : N.RankFinite := by
  obtain ⟨B, hB⟩ := N.exists_isBase
  obtain ⟨B', hB', hBB'⟩ := (h.2 B hB.indep).exists_isBase_superset
  exact hB.rankFinite_of_finite (hB'.finite.subset hBB')

/-- Any rank-preserving reduction of a finite-rank matroid has finite rank. -/
theorem IsRankPreservingReduction.rankFinite [M.RankFinite]
    (h : N.IsRankPreservingReduction M) : N.RankFinite := h.isReduction.rankFinite

/-- Any rank-preserving reduction of a finite matroid is finite. -/
theorem IsRankPreservingReduction.finite [M.Finite] (h : N.IsRankPreservingReduction M) :
    N.Finite := ⟨h.ground_eq ▸ M.ground_finite⟩

/-- When `M` has finite rank, `N.IsRankPreservingReduction M` holds iff `N` is a reduction of `M`
with `N.rank = M.rank`. -/
theorem isRankPreservingReduction_iff_rank_eq [M.RankFinite] :
    N.IsRankPreservingReduction M ↔ N.IsReduction M ∧ N.rank = M.rank := by
  refine ⟨fun h ↦ ⟨h.isReduction, h.rank_eq⟩, fun ⟨hr, hrank⟩ ↦ ⟨hr, ?_⟩⟩
  have : N.RankFinite := hr.rankFinite; rw [← cast_rank_eq N, ← cast_rank_eq M, hrank]

/-- Unconditional base sufficiency for `IsRankPreservingReduction`. -/
theorem IsRankPreservingReduction.of_forall_isBase (hE : N.E = M.E)
    (hB : ∀ ⦃B : Set α⦄, N.IsBase B → M.IsBase B) : N.IsRankPreservingReduction M := by
  refine ⟨⟨hE, fun I hI ↦ ?_⟩, ?_⟩
  · obtain ⟨B, hBN, hIB⟩ := hI.exists_isBase_superset; exact (hB hBN).indep.subset hIB
  · obtain ⟨B₀, hB₀⟩ := N.exists_isBase; rw [← hB₀.encard_eq_eRank, ← (hB hB₀).encard_eq_eRank]

private lemma isBase_of_indep_of_rank_le {P : Matroid α} [P.RankFinite] {I : Set α}
    (hI : P.Indep I) (hr : P.rank ≤ I.ncard) : P.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  exact (eq_of_subset_of_ncard_le hIB (hB.ncard_eq_rank ▸ hr) hB.finite) ▸ hB

/-- When `M` has finite rank, every base of `N` is a base of `M`. -/
theorem IsRankPreservingReduction.isBase [M.RankFinite] (h : N.IsRankPreservingReduction M)
    {B : Set α} (hB : N.IsBase B) : M.IsBase B :=
  isBase_of_indep_of_rank_le (h.indep hB.indep) (by rw [hB.ncard_eq_rank, h.rank_eq])

/-- Base characterization of `IsRankPreservingReduction` for finite-rank matroids. -/
theorem isRankPreservingReduction_iff_forall_isBase [M.RankFinite] :
    N.IsRankPreservingReduction M ↔ N.E = M.E ∧ ∀ ⦃B : Set α⦄, N.IsBase B → M.IsBase B :=
  ⟨fun h ↦ ⟨h.ground_eq, fun _ hB ↦ h.isBase hB⟩,
    fun ⟨hE, hB⟩ ↦ IsRankPreservingReduction.of_forall_isBase hE hB⟩

/-- Every matroid is a rank-preserving reduction of itself. -/
@[refl] theorem IsRankPreservingReduction.refl (M : Matroid α) : M.IsRankPreservingReduction M :=
  ⟨isReduction_refl M, rfl⟩

/-- Rank-preserving reduction of matroids is transitive. -/
@[trans] theorem IsRankPreservingReduction.trans (h₁ : M₁.IsRankPreservingReduction M₂)
    (h₂ : M₂.IsRankPreservingReduction M₃) : M₁.IsRankPreservingReduction M₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Antisymmetry of matroid reduction: mutual reductions are equal. -/
theorem IsReduction.antisymm (h₁ : N.IsReduction M) (h₂ : M.IsReduction N) : N = M :=
  ext_indep h₁.1 fun I _ ↦ ⟨h₁.2 I, h₂.2 I⟩

/-- Antisymmetry of rank-preserving reduction: mutual rank-preserving reductions are equal. -/
theorem IsRankPreservingReduction.antisymm (h₁ : N.IsRankPreservingReduction M)
    (h₂ : M.IsRankPreservingReduction N) : N = M := h₁.isReduction.antisymm h₂.isReduction

/-- When `M` has finite rank, matroid duality preserves rank-preserving reductions. -/
theorem IsRankPreservingReduction.dual [M.RankFinite] (h : N.IsRankPreservingReduction M) :
    N✶.IsRankPreservingReduction M✶ := by
  refine IsRankPreservingReduction.of_forall_isBase (by simp [h.ground_eq]) fun B hBN ↦ ?_
  rw [dual_isBase_iff'] at hBN ⊢; exact ⟨h.isBase (h.ground_eq ▸ hBN.1), h.ground_eq ▸ hBN.2⟩

/-- On finite matroids, `N✶` is a rank-preserving reduction of `M✶` iff `N` is of `M`. -/
theorem dual_isRankPreservingReduction_iff [M.Finite] :
    N✶.IsRankPreservingReduction M✶ ↔ N.IsRankPreservingReduction M :=
  ⟨fun h ↦ by simpa using h.dual, fun h ↦ h.dual⟩

private lemma IsBasis.contract_isBase_iff {I F J : Set α} (hI : M.IsBasis I F) :
    (M ／ F).IsBase J ↔ M.IsBase (J ∪ I) ∧ Disjoint F J := by
  rw [isBase_iff_maximal_indep, isBase_iff_maximal_indep]
  simp only [maximal_subset_iff, hI.contract_indep_iff]
  refine ⟨fun ⟨⟨hJI, hdisj⟩, hmax⟩ ↦ ⟨⟨hJI, fun K hK hJIK ↦ ?_⟩, hdisj⟩,
    fun ⟨⟨hJI, hmax⟩, hdisj⟩ ↦ ⟨⟨hJI, hdisj⟩, fun K ⟨hKI, hdisjK⟩ hJK ↦ ?_⟩⟩
  · have hKF : K ∩ F = I := (hI.eq_of_subset_indep (hK.inter_right F)
      (subset_inter (subset_union_right.trans hJIK) hI.subset) inter_subset_right).symm
    have hKI_disj : Disjoint F (K \ I) := disjoint_left.mpr fun x hxF ⟨hxK, hxI⟩ ↦
      hxI (hKF ▸ ⟨hxK, hxF⟩)
    have hKI_eq : (K \ I) ∪ I = K := sdiff_union_of_subset (subset_union_right.trans hJIK)
    have hJK_sub : J ⊆ K \ I :=
      subset_sdiff.mpr ⟨subset_union_left.trans hJIK, hdisj.symm.mono_right hI.subset⟩
    rw [← hKI_eq, ← hmax ⟨hKI_eq.symm ▸ hK, hKI_disj⟩ hJK_sub]
  · refine subset_antisymm hJK fun x hxK ↦ ?_
    have hu : x ∈ J ∪ I := (hmax hKI (union_subset_union_left I hJK)).symm ▸ Or.inl hxK
    exact hu.resolve_right fun hxI ↦ hdisjK.le_bot ⟨hI.subset hxI, hxK⟩

private lemma disjointSum_restrict_contract_ground {F : Set α} (hF : F ⊆ M.E) :
    ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).E = M.E := by
  generalize_proofs hd
  rw [disjointSum_ground_eq, restrict_ground_eq, contract_ground, union_sdiff_cancel hF]

private lemma disjointSum_restrict_contract_indep_iff {F I : Set α} :
    ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).Indep I ↔
      (M ↾ F).Indep (I ∩ F) ∧ (M ／ F).Indep (I ∩ (M.E \ F)) ∧ I ⊆ F ∪ (M.E \ F) := by
  generalize_proofs hd; rw [disjointSum_indep_iff, restrict_ground_eq, contract_ground]

private lemma disjointSum_restrict_contract_isBase_iff {F B : Set α} :
    ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).IsBase B ↔
      (M ↾ F).IsBase (B ∩ F) ∧ (M ／ F).IsBase (B ∩ (M.E \ F)) ∧ B ⊆ F ∪ (M.E \ F) := by
  generalize_proofs hd; rw [disjointSum_isBase_iff, restrict_ground_eq, contract_ground]

/-- Unconditional direct-sum split: for any subset `F ⊆ M.E`,
`(M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right` is a rank-preserving reduction of `M`. -/
theorem disjointSum_restrict_contract_isRankPreservingReduction {F : Set α} (hF : F ⊆ M.E) :
    ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).IsRankPreservingReduction M := by
  refine IsRankPreservingReduction.of_forall_isBase
    (disjointSum_restrict_contract_ground hF) fun B hB ↦ ?_
  rw [disjointSum_restrict_contract_isBase_iff, isBase_restrict_iff hF] at hB
  obtain ⟨hBF, hBC, hBsub⟩ := hB
  have hBE : B ⊆ M.E := hBsub.trans_eq (union_sdiff_cancel hF)
  have hB_eq : (B ∩ (M.E \ F)) ∪ (B ∩ F) = B := by
    rw [← inter_union_distrib_left, union_comm, union_sdiff_cancel hF,
      inter_eq_self_of_subset_left hBE]
  exact hB_eq ▸ (hBF.contract_isBase_iff.mp hBC).1

/-- Factorization of rank-preserving reductions across `(M ↾ F) ⊕ (M ／ F)` when `M` has finite
rank and `F ⊆ M.E`. -/
theorem isRankPreservingReduction_disjointSum_restrict_contract_iff [M.RankFinite]
    {F : Set α} (hF : F ⊆ M.E) :
    N.IsRankPreservingReduction ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right) ↔
      N.IsRankPreservingReduction M ∧ (N ↾ F).IsRankPreservingReduction (M ↾ F) ∧
        (N ↾ (M.E \ F)).IsRankPreservingReduction (M ／ F) := by
  let S := (M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right
  have hSM : S.IsRankPreservingReduction M :=
    disjointSum_restrict_contract_isRankPreservingReduction hF
  have : S.RankFinite := hSM.rankFinite
  refine ⟨fun hNS ↦ ⟨hNS.trans hSM, ?_, ?_⟩, fun ⟨hNM, hNF, hNC⟩ ↦ ?_⟩
  · have hred : (N ↾ F).IsReduction (M ↾ F) := ⟨rfl, fun I hI ↦ by
      rw [restrict_indep_iff] at hI ⊢
      have hIF := (restrict_indep_iff.mp
        (disjointSum_restrict_contract_indep_iff.mp (hNS.indep hI.1)).1).1
      rw [inter_eq_self_of_subset_left hI.2] at hIF; exact ⟨hIF, hI.2⟩⟩
    refine ⟨hred, le_antisymm (by
      obtain ⟨I, hI⟩ := (N ↾ F).exists_isBase
      exact hI.encard_eq_eRank ▸ (hred.2 I hI.indep).encard_le_eRank) ?_⟩
    obtain ⟨B, hBN⟩ := N.exists_isBase
    exact (disjointSum_restrict_contract_isBase_iff.mp (hNS.isBase hBN)).1.encard_eq_eRank ▸
      (restrict_indep_iff.mpr ⟨hBN.indep.inter_right F, inter_subset_right⟩).encard_le_eRank
  · have hred : (N ↾ (M.E \ F)).IsReduction (M ／ F) := ⟨rfl, fun I hI ↦ by
      rw [restrict_indep_iff] at hI
      have hIC := (disjointSum_restrict_contract_indep_iff.mp (hNS.indep hI.1)).2.1
      rwa [inter_eq_self_of_subset_left hI.2] at hIC⟩
    refine ⟨hred, le_antisymm (by
      obtain ⟨I, hI⟩ := (N ↾ (M.E \ F)).exists_isBase
      exact hI.encard_eq_eRank ▸ (hred.2 I hI.indep).encard_le_eRank) ?_⟩
    obtain ⟨B, hBN⟩ := N.exists_isBase
    exact (disjointSum_restrict_contract_isBase_iff.mp (hNS.isBase hBN)).2.1.encard_eq_eRank ▸
      (restrict_indep_iff.mpr ⟨hBN.indep.inter_right _, inter_subset_right⟩).encard_le_eRank
  · refine IsRankPreservingReduction.of_forall_isBase
      (hNM.ground_eq.trans hSM.ground_eq.symm) fun B hBN ↦ ?_
    have hBM : M.IsBase B := hNM.isBase hBN
    have hBE : B ⊆ M.E := hBM.subset_ground
    rw [disjointSum_restrict_contract_isBase_iff]
    have hIF : (M ↾ F).Indep (B ∩ F) :=
      hNF.indep (restrict_indep_iff.mpr ⟨hBN.indep.inter_right F, inter_subset_right⟩)
    have hIC : (M ／ F).Indep (B ∩ (M.E \ F)) :=
      hNC.indep (restrict_indep_iff.mpr ⟨hBN.indep.inter_right _, inter_subset_right⟩)
    have hsdiff_eq : B \ F = B ∩ (M.E \ F) := by
      ext x; simp only [mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨hxB, hxF⟩ ↦ ⟨hxB, hBE hxB, hxF⟩, fun ⟨hxB, _, hxF⟩ ↦ ⟨hxB, hxF⟩⟩
    have hcardB : (B ∩ F).ncard + (B ∩ (M.E \ F)).ncard = M.rank := by
      rw [← hsdiff_eq, ncard_inter_add_ncard_sdiff_eq_ncard B F hBM.finite, hBM.ncard_eq_rank]
    have hleF : (B ∩ F).ncard ≤ (M ↾ F).rank := hIF.rk_eq_ncard ▸ (M ↾ F).rk_le_rank (B ∩ F)
    have hleC : (B ∩ (M.E \ F)).ncard ≤ (M ／ F).rank :=
      hIC.rk_eq_ncard ▸ (M ／ F).rk_le_rank (B ∩ (M.E \ F))
    have hsum_rk : (M ↾ F).rank + (M ／ F).rank = M.rank := by
      have hc := M.contract_rk_add_rk_eq F (M.E \ F); rw [sdiff_union_of_subset hF, rk_ground] at hc
      have hrF : (M ↾ F).rank = M.rk F := by rw [rank_def, eRank_restrict, rk_def]
      have hrC : (M ／ F).rank = (M ／ F).rk (M.E \ F) := by rw [← rk_ground, contract_ground]
      omega
    exact ⟨isBase_of_indep_of_rank_le hIF (by omega),
      isBase_of_indep_of_rank_le hIC (by omega), hBE.trans_eq (union_sdiff_cancel hF).symm⟩

/-- Sharpness witness for `[M.RankFinite]` in `isRankPreservingReduction_iff_forall_isBase` and
`[M.Finite]` in `dual_isRankPreservingReduction_iff` on `ℕ`. -/
theorem exists_rankInfinite_isRankPreservingReduction_not_isBase :
    ∃ N M : Matroid ℕ, M.RankInfinite ∧ N.IsRankPreservingReduction M ∧
      (∃ B, N.IsBase B ∧ ¬ M.IsBase B) ∧ ¬ N✶.IsRankPreservingReduction M✶ := by
  let S : Set ℕ := (univ : Set ℕ) \ {0}
  have hdisjE : Disjoint (freeOn S).E (loopyOn {0}).E := by
    rw [freeOn_ground, loopyOn_ground]; exact disjoint_sdiff_left
  let N : Matroid ℕ := (freeOn S).disjointSum (loopyOn {0}) hdisjE
  let M : Matroid ℕ := freeOn (univ : Set ℕ)
  have hNE : N.E = univ := by
    dsimp only [N]
    rw [disjointSum_ground_eq, freeOn_ground, loopyOn_ground, sdiff_union_of_subset (by simp)]
  have hBM_univ : M.IsBase univ := freeOn_isBase_iff.mpr rfl
  have hBN : N.IsBase S := by
    dsimp only [N]; rw [disjointSum_isBase_iff, freeOn_ground, loopyOn_ground, inter_self,
      disjoint_sdiff_left.inter_eq]
    exact ⟨freeOn_isBase_iff.mpr rfl, loopyOn_isBase_iff.mpr rfl, subset_union_left⟩
  have hred : N.IsRankPreservingReduction M := ⟨⟨hNE, fun I _ ↦ freeOn_indep (subset_univ I)⟩, by
    rw [← hBN.encard_eq_eRank, ← hBM_univ.encard_eq_eRank,
      (infinite_univ.sdiff (finite_singleton 0)).encard_eq, infinite_univ.encard_eq]⟩
  have hnot_BM : ¬ M.IsBase S := by
    dsimp only [M]; rw [freeOn_isBase_iff]; intro hS_eq
    exact (hS_eq ▸ mem_univ 0 : (0 : ℕ) ∈ S).2 rfl
  have hnot_dual : ¬ N✶.IsRankPreservingReduction M✶ := fun hd ↦ by
    have h0_M : M✶.Indep {0} :=
      hd.indep ((dual_indep_iff_exists (by simp [hNE])).mpr ⟨S, hBN, disjoint_sdiff_left.symm⟩)
    obtain ⟨B, hBM, hdisjB⟩ := (dual_indep_iff_exists (by simp [M])).mp h0_M
    dsimp only [M] at hBM; rw [freeOn_isBase_iff] at hBM; subst hBM
    exact disjoint_left.mp hdisjB (mem_singleton 0) (mem_univ 0)
  exact ⟨N, M, hBM_univ.rankInfinite_of_infinite infinite_univ, hred, ⟨S, hBN, hnot_BM⟩, hnot_dual⟩

end RankPreservingReduction

/-! ### 2. Linear Representability and Binarity of Unit-Capacity Partition Matroids -/

section UnitPartitionBinary

variable {α ι : Type*}

/-- Every unit-capacity partition matroid `partitionMatroid E P (fun _ ↦ 1) hP` is linearly
representable over every division ring `K`. -/
theorem partitionMatroid_one_isRepresentableOver (K : Type*) [DivisionRing K]
    (E : Set α) (P : ι → Set α) (hP : Pairwise (Disjoint on P)) :
    (partitionMatroid E P (fun _ ↦ 1) hP).IsRepresentableOver K := by
  classical
  let v : α → (ι →₀ K) := fun e ↦
    if he : e ∈ ⋃ i, P i then Finsupp.single (Classical.choose (mem_iUnion.mp he)) 1 else 0
  have hv_apply {e : α} {i : ι} (he : e ∈ P i) : v e = Finsupp.single i 1 := by
    have heU : e ∈ ⋃ j, P j := mem_iUnion.mpr ⟨i, he⟩
    dsimp only [v]; split_ifs
    congr 1; by_contra hne; exact (hP hne).le_bot ⟨Classical.choose_spec (mem_iUnion.mp heU), he⟩
  refine IsRepresentableOver.of_vectorMatroid (v := v) (ext_indep rfl fun I hIE ↦ ?_)
  rw [partitionMatroid_ground] at hIE
  rw [partitionMatroid_indep_iff, vectorMatroid_indep_iff, partitionMatroid_ground,
    and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun ⟨hIU, hcap⟩ ↦ ?_, fun hli ↦ ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩⟩
  · let idx : I → ι := fun x ↦ Classical.choose (mem_iUnion.mp (hIU x.property))
    have hidx_mem (x : I) : x.val ∈ P (idx x) :=
      Classical.choose_spec (mem_iUnion.mp (hIU x.property))
    have hidx_inj : Injective idx := fun x y hxy ↦ by
      have hle : (I ∩ P (idx x)).encard ≤ 1 := by simpa using hcap (idx x)
      exact Subtype.ext (encard_le_one_iff.mp hle x.val y.val
        ⟨x.property, hidx_mem x⟩ ⟨y.property, hxy ▸ hidx_mem y⟩)
    have hv_eq : (fun x : I ↦ v x.val) =
        (Finsupp.basisSingleOne : Module.Basis ι K (ι →₀ K)) ∘ idx :=
      funext fun x ↦ by simp [hv_apply (hidx_mem x)]
    rw [hv_eq]; exact (Finsupp.basisSingleOne (R := K) (ι := ι)).linearIndependent.comp idx hidx_inj
  · by_contra hxU
    have hv0 : v x = 0 := by dsimp only [v]; split_ifs; rfl
    exact hli.ne_zero ⟨x, hx⟩ hv0
  · rw [Nat.cast_one, encard_le_one_iff]; rintro x y ⟨hxI, hxP⟩ ⟨hyI, hyP⟩
    have hvxy : (fun z : I ↦ v z.val) ⟨x, hxI⟩ = (fun z : I ↦ v z.val) ⟨y, hyI⟩ := by
      dsimp; rw [hv_apply hxP, hv_apply hyP]
    exact congrArg Subtype.val (hli.injective hvxy)

/-- Every unit-capacity partition matroid `partitionMatroid E P (fun _ ↦ 1) hP` is binary. -/
theorem partitionMatroid_one_isBinary (E : Set α) (P : ι → Set α)
    (hP : Pairwise (Disjoint on P)) : (partitionMatroid E P (fun _ ↦ 1) hP).IsBinary :=
  isBinary_iff.mpr (partitionMatroid_one_isRepresentableOver (ZMod 2) E P hP)

/-- Every unit-capacity partition matroid is linearly representable over `K`. -/
theorem IsUnitPartitionMatroid.isRepresentableOver (K : Type*) [DivisionRing K] {M : Matroid α}
    (hM : M.IsUnitPartitionMatroid) : M.IsRepresentableOver K := by
  obtain ⟨S, hS, _, _, hMeq⟩ := (isUnitPartitionMatroid_def M).mp hM; rw [hMeq]
  exact partitionMatroid_one_isRepresentableOver K M.E (fun B : S ↦ B.val)
    (pairwiseDisjoint_coe_of_pairwiseDisjoint hS)

/-- Every unit-capacity partition matroid (`IsUnitPartitionMatroid`) is binary. -/
theorem IsUnitPartitionMatroid.isBinary {M : Matroid α} (hM : M.IsUnitPartitionMatroid) :
    M.IsBinary := isBinary_iff.mpr (hM.isRepresentableOver (ZMod 2))

end UnitPartitionBinary

/-! ### 3. Lucas's Theorem on Rank-Preserving Reductions of Binary Matroids -/

section LucasTheorem

variable {α : Type*}

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private lemma zmod_two_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> (dsimp; decide)

private lemma eval_finset_sum_finsupp {ι β : Type*} {s : Finset ι} (f : ι → β →₀ ZMod 2) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b :=
  map_sum (FunLike.evalLinearMap (ZMod 2) (β →₀ ZMod 2) b) f s

private lemma exists_standard_vectorMatroid {K : Type*} [DivisionRing K] {P : Matroid α}
    {B : Set α} (hP : P.IsRepresentableOver K) (hB : P.IsBase B) :
    ∃ v : α → (B →₀ K), P = vectorMatroid K v P.E ∧ ∀ b : B, v b.val = Finsupp.single b 1 := by
  classical
  obtain ⟨w, hw⟩ := (isRepresentableOver_def K P).mp hP
  have hBw : (vectorMatroid K w P.E).IsBase B := hw ▸ hB
  have hBE : B ⊆ P.E := hB.subset_ground
  let S := span K (w '' P.E)
  have hspan : span K (w '' B) = S := by
    refine le_antisymm (span_mono (image_mono hBE)) (span_le.mpr ?_); rintro _ ⟨x, hxE, rfl⟩
    have hx_cl : x ∈ (vectorMatroid K w P.E).closure B := by
      rw [hBw.closure_eq, vectorMatroid_ground]; exact hxE
    rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hBE] at hx_cl; exact hx_cl.2
  let bvec : B → S := fun b ↦ ⟨w b.val, subset_span (mem_image_of_mem w (hBE b.property))⟩
  have hli : LinearIndependent K bvec := LinearIndependent.of_comp S.subtype hBw.indep.2
  have htop : ⊤ ≤ span K (range bvec) := fun ⟨u, hu⟩ _ ↦ by
    have hmap : Submodule.map S.subtype (span K (range bvec)) = span K (w '' B) := by
      rw [LinearMap.map_span, ← image_univ, ← image_comp]; congr 1; ext z; simp [bvec]
    obtain ⟨y, hy, hy_eq⟩ := (hmap.symm ▸ hspan.symm ▸ hu :
      u ∈ Submodule.map S.subtype (span K (range bvec)))
    exact (Subtype.ext hy_eq : y = ⟨u, hu⟩) ▸ hy
  let bBasis : Module.Basis B K S := Module.Basis.mk hli htop
  let v : α → (B →₀ K) := fun a ↦
    if ha : a ∈ P.E then bBasis.repr ⟨w a, subset_span (mem_image_of_mem w ha)⟩ else 0
  refine ⟨v, hw.trans (ext_indep rfl fun I hIE ↦ ?_), fun b ↦ ?_⟩
  · rw [vectorMatroid_ground] at hIE
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
    let fI : I → S := fun x ↦ ⟨w x.val, subset_span (mem_image_of_mem w (hIE x.property))⟩
    have hwI : (fun x : I ↦ w x.val) = S.subtype ∘ fI := rfl
    have hvI : (fun x : I ↦ v x.val) = bBasis.repr.toLinearMap ∘ fI := funext fun x ↦ by
      simp [v, hIE x.property, fI]
    rw [hwI, hvI, LinearMap.linearIndependent_iff S.subtype S.ker_subtype,
      LinearMap.linearIndependent_iff bBasis.repr.toLinearMap
        (LinearMap.ker_eq_bot.mpr bBasis.repr.injective)]
  · have hbE : b.val ∈ P.E := hBE b.property
    have hmk : (⟨w b.val, subset_span (mem_image_of_mem w hbE)⟩ : S) = bBasis b := by
      simp [bBasis, bvec]
    simp [v, hbE, hmk]

private lemma mem_span_standard_image_iff {K : Type*} [DivisionRing K] {B : Set α}
    {v : α → (B →₀ K)} (hvB : ∀ b : B, v b.val = Finsupp.single b 1) (U : Set B) (f : B →₀ K) :
    f ∈ span K (v '' (Subtype.val '' U)) ↔ (f.support : Set B) ⊆ U := by
  classical
  refine ⟨fun hf ↦ ?_, fun hsupp ↦ ?_⟩
  · let S_U : Submodule K (B →₀ K) :=
      { carrier := {g | (g.support : Set B) ⊆ U}
        add_mem' := fun h₁ h₂ _ hx ↦
          (Finset.mem_union.mp (Finsupp.support_add hx)).elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)
        zero_mem' := by simp
        smul_mem' := fun _ {_} hg _ hx ↦ hg (Finsupp.support_smul hx) }
    change f ∈ S_U; refine span_le.mpr ?_ hf
    rintro _ ⟨_, ⟨b, hbU, rfl⟩, rfl⟩ x hx; rw [hvB b] at hx; by_contra hxU
    exact (Finsupp.mem_support_iff.mp hx) (Finsupp.single_eq_of_ne fun h ↦ hxU (h ▸ hbU))
  · have hf_eq : f.sum (fun b r ↦ r • Finsupp.single b (1 : K)) = f := by
      conv_rhs => rw [← Finsupp.sum_single f]
      exact Finsupp.sum_congr fun b _ ↦ by rw [Finsupp.smul_single', mul_one]
    rw [← hf_eq, Finsupp.sum]
    exact sum_mem fun b hb ↦ smul_mem _ _ (subset_span ⟨b.val, ⟨b, hsupp hb, rfl⟩, hvB b⟩)

private lemma standard_vectorMatroid_isBase_insert_sdiff_iff {K : Type*} [DivisionRing K]
    {E B : Set α} (hEfin : E.Finite) (hBE : B ⊆ E) {v : α → (B →₀ K)}
    (hB : (vectorMatroid K v E).IsBase B) (hvB : ∀ b : B, v b.val = Finsupp.single b 1)
    {e : α} (he : e ∈ E \ B) (b : B) :
    (vectorMatroid K v E).IsBase (insert e (B \ {b.val})) ↔ v e b ≠ 0 := by
  have hU_eq : B \ {b.val} = Subtype.val '' ({b}ᶜ : Set B) := by
    ext x; simp only [mem_sdiff, mem_singleton_iff, mem_image, mem_compl_iff, Subtype.exists]
    refine ⟨fun ⟨hxB, hne⟩ ↦ ⟨x, hxB, fun h ↦ hne (congrArg Subtype.val h), rfl⟩, ?_⟩
    rintro ⟨y, hyB, hne, rfl⟩; exact ⟨hyB, fun h ↦ hne (Subtype.ext h)⟩
  have he_not : e ∉ B \ {b.val} := fun h ↦ he.2 h.1
  have hins_E : insert e (B \ {b.val}) ⊆ E := insert_subset he.1 (sdiff_subset.trans hBE)
  have hBfin : B.Finite := hEfin.subset hBE
  have hcard : (insert e (B \ {b.val})).ncard = B.ncard := by
    rw [ncard_insert_of_notMem he_not hBfin.sdiff]
    have := ncard_sdiff_singleton_add_one b.property hBfin; omega
  have : (vectorMatroid K v E).Finite := ⟨hEfin⟩
  refine ⟨fun hBins hv0 ↦ ?_, fun hne0 ↦ ?_⟩
  · have hnot_span : v e ∉ span K (v '' (B \ {b.val})) :=
      ((linearIndepOn_insert he_not).mp hBins.indep.2).2
    rw [hU_eq, mem_span_standard_image_iff hvB] at hnot_span
    exact hnot_span fun c hc hcb ↦
      (Finsupp.mem_support_iff.mp hc) ((mem_singleton_iff.mp hcb) ▸ hv0)
  · have hnot_span : v e ∉ span K (v '' (B \ {b.val})) := by
      rw [hU_eq, mem_span_standard_image_iff hvB]
      exact fun hsub ↦ hsub (Finsupp.mem_support_iff.mpr hne0) rfl
    exact isBase_of_indep_of_rank_le
      ⟨hins_E, (linearIndepOn_insert he_not).mpr ⟨hB.indep.2.mono sdiff_subset, hnot_span⟩⟩
      (by rw [hcard, hB.ncard_eq_rank])

private lemma exists_proper_flat_of_outClosed {M N : Matroid α} [M.Finite]
    (hr : N.IsRankPreservingReduction M) {B : Set α} (hBM : M.IsBase B) [Fintype B]
    {vM vN : α → (B →₀ ZMod 2)}
    (hMeq : M = vectorMatroid (ZMod 2) vM M.E) (hNeq : N = vectorMatroid (ZMod 2) vN M.E)
    (hvMB : ∀ b : B, vM b.val = Finsupp.single b 1)
    (hvNB : ∀ b : B, vN b.val = Finsupp.single b 1)
    (U : Finset B) (hUne : U.Nonempty) (hUproper : U ≠ Finset.univ)
    (hout : ∀ e ∈ M.E \ B, (∃ b ∈ U, vN e b = 1) → ∀ y : B, vM e y = 1 → y ∈ U) :
    ∃ F : Set α, M.IsFlat F ∧ F.Nonempty ∧ F ⊂ M.E ∧
      N.IsRankPreservingReduction ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right) ∧
      ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).IsRankPreservingReduction M := by
  classical
  have : N.Finite := hr.finite
  have hBE : B ⊆ M.E := hBM.subset_ground
  let X : Set α := Subtype.val '' (U : Set B)
  have hXB : X ⊆ B := by rintro _ ⟨b, _, rfl⟩; exact b.property
  have hXE : X ⊆ M.E := hXB.trans hBE
  let F : Set α := M.closure X
  have hFE : F ⊆ M.E := M.closure_subset_ground X
  have hmemF {e : α} (heE : e ∈ M.E) : e ∈ F ↔ ((vM e).support : Set B) ⊆ (U : Set B) := by
    change e ∈ M.closure X ↔ _
    rw [hMeq, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hXE,
      and_iff_right heE, mem_span_standard_image_iff hvMB]
  have hFne : F.Nonempty :=
    let ⟨b₀, hb₀⟩ := hUne
    ⟨b₀.val, (M.subset_closure X hXE) ⟨b₀, hb₀, rfl⟩⟩
  have hFssub : F ⊂ M.E := ssubset_iff_subset_ne.mpr ⟨hFE, fun hEq ↦ hUproper <|
    Finset.eq_univ_iff_forall.mpr fun b ↦
      (hmemF (hBE b.property)).mp (hEq ▸ hBE b.property)
        (Finsupp.mem_support_iff.mpr (by rw [hvMB b, Finsupp.single_eq_same]; decide))⟩
  have hrkF : M.rk F = U.card := by
    rw [((hBM.indep.subset hXB).isBasis_closure).rk_eq_ncard,
      ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
  let Y : Set α := Subtype.val '' ((Finset.univ \ U : Finset B) : Set B)
  have hYE : Y ⊆ M.E := (by rintro _ ⟨b, _, rfl⟩; exact b.property : Y ⊆ B).trans hBE
  have hYcard : Y.ncard = (Finset.univ \ U).card := by
    rw [ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
  have hNS : N.IsRankPreservingReduction ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right) := by
    refine IsRankPreservingReduction.of_forall_isBase
      (hr.ground_eq.trans (disjointSum_restrict_contract_ground hFE).symm) fun B' hB'N ↦ ?_
    have hB'M : M.IsBase B' := hr.isBase hB'N
    have hB'E : B' ⊆ M.E := hB'M.subset_ground
    have hsdiff_cl : B' \ F ⊆ N.closure Y := fun e ⟨heB', heF⟩ ↦ by
      have heE : e ∈ M.E := hB'E heB'
      rw [hNeq, mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hYE,
        and_iff_right heE, mem_span_standard_image_iff hvNB]
      intro b hb_supp
      rw [Finset.mem_coe, Finset.mem_sdiff, and_iff_right (Finset.mem_univ b)]; intro hbU
      by_cases heB : e ∈ B
      · have hbe : b = ⟨e, heB⟩ := by
          have hne0 := Finsupp.mem_support_iff.mp hb_supp; rw [hvNB ⟨e, heB⟩] at hne0
          by_contra hne; exact hne0 (Finsupp.single_eq_of_ne hne)
        exact heF ((M.subset_closure X hXE) ⟨b, hbU, congrArg Subtype.val hbe⟩)
      · exact heF ((hmemF heE).mpr fun y hy ↦ hout e ⟨heE, heB⟩
          ⟨b, hbU, (zmod_two_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hb_supp)⟩ y
          ((zmod_two_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hy)))
    have hsdiff_le : (B' \ F).ncard ≤ (Finset.univ \ U).card := by
      have h1 := (hB'N.indep.sdiff F).rk_eq_ncard.symm
      have h2 := N.rk_mono hsdiff_cl; rw [rk_closure_eq] at h2
      have h3 := N.rk_le_ncard (M.set_finite Y hYE); omega
    have hB_card : B.ncard = U.card + (Finset.univ \ U).card := by
      have hcardB : B.ncard = Fintype.card B := by rw [ncard_eq_toFinset_card' B, toFinset_card]
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      rw [Finset.card_univ] at hpart; omega
    have hB'_split := ncard_inter_add_ncard_sdiff_eq_ncard B' F hB'M.finite
    have hB'_eq_B := hB'M.ncard_eq_ncard_of_isBase hBM
    have hinter_le : (B' ∩ F).ncard ≤ M.rk F :=
      (hB'M.indep.inter_right F).rk_eq_ncard ▸ M.rk_mono inter_subset_right
    have hBF_base : (M ↾ F).IsBase (B' ∩ F) := isBase_of_indep_of_rank_le
      (restrict_indep_iff.mpr ⟨hB'M.indep.inter_right F, inter_subset_right⟩)
      (by rw [rank_def, eRank_restrict, ← rk_def]; omega)
    have hBC_base : (M ／ F).IsBase (B' ∩ (M.E \ F)) := by
      rw [((isBase_restrict_iff hFE).mp hBF_base).contract_isBase_iff]
      have hunion : (B' ∩ (M.E \ F)) ∪ (B' ∩ F) = B' := by
        rw [← inter_union_distrib_left, union_comm, union_sdiff_cancel hFE,
          inter_eq_self_of_subset_left hB'E]
      exact ⟨by rwa [hunion], disjoint_sdiff_right.mono_right inter_subset_right⟩
    rw [disjointSum_restrict_contract_isBase_iff]
    exact ⟨hBF_base, hBC_base, hB'E.trans_eq (union_sdiff_cancel hFE).symm⟩
  exact ⟨F, M.isFlat_closure X, hFne, hFssub, hNS,
    disjointSum_restrict_contract_isRankPreservingReduction hFE⟩

private def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

private def cycPrev {k : ℕ} (hk : 0 < k) (j : Fin k) : Fin k :=
  ⟨(j.val + k - 1) % k, Nat.mod_lt _ hk⟩

private lemma cycNext_lt {k : ℕ} (hk : 0 < k) {i : Fin k} (hi : i.val + 1 < k) :
    (cycNext hk i).val = i.val + 1 := Nat.mod_eq_of_lt hi

private lemma cycNext_last {k : ℕ} (hk : 0 < k) :
    cycNext hk ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = ⟨0, hk⟩ := by
  ext; dsimp [cycNext]; have h1 : k - 1 + 1 = k := by omega
  rw [h1, Nat.mod_self]

private lemma cycNext_cycPrev {k : ℕ} (hk : 0 < k) (j : Fin k) :
    cycNext hk (cycPrev hk j) = j := by
  ext; dsimp [cycNext, cycPrev]
  by_cases hj0 : j.val = 0
  · have h1 : k - 1 + 1 = k := by omega
    rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (a := k - 1) (b := k) (by omega), h1, Nat.mod_self]
  · have h1 : j.val + k - 1 = (j.val - 1) + k := by omega
    have h2 : j.val - 1 + 1 = j.val := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (a := j.val - 1) (b := k) (by omega), h2,
      Nat.mod_eq_of_lt j.isLt]

private lemma cycPrev_cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycPrev hk (cycNext hk i) = i := by
  ext; dsimp [cycNext, cycPrev]
  by_cases hlt : i.val + 1 < k
  · have h1 : i.val + 1 + k - 1 = i.val + k := by omega
    rw [Nat.mod_eq_of_lt hlt, h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = k := by omega
    rw [hi, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycNext_injective {k : ℕ} (hk : 0 < k) : Injective (cycNext hk) :=
  fun _ _ h ↦ by simpa [cycPrev_cycNext] using congrArg (cycPrev hk) h

private lemma cycNext_ne_self {k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k) (i : Fin k) :
    cycNext hk i ≠ i := fun h ↦ by
  have hval := congrArg Fin.val h; dsimp [cycNext] at hval
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hi : i.val + 1 = k := by omega
    rw [hi, Nat.mod_self] at hval; omega

private def cycShift {k : ℕ} (hk : 0 < k) (s : ℕ) (t : Fin k) : Fin k :=
  ⟨(t.val + s % k) % k, Nat.mod_lt _ hk⟩

private def cycUnshift {k : ℕ} (hk : 0 < k) (s : ℕ) (j : Fin k) : Fin k :=
  ⟨(j.val + k - s % k) % k, Nat.mod_lt _ hk⟩

private lemma cycShift_cycUnshift {k : ℕ} (hk : 0 < k) (s : ℕ) (j : Fin k) :
    cycShift hk s (cycUnshift hk s j) = j := by
  ext; dsimp [cycShift, cycUnshift]; have := Nat.mod_lt s hk
  have h1 : (j.val + k - s % k) + s % k = j.val + k := by omega
  rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma cycShift_last {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycShift hk (i.val + 1) ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = i := by
  ext; dsimp [cycShift]
  by_cases hlt : i.val + 1 < k
  · have h1 : k - 1 + (i.val + 1) = i.val + k := by omega
    rw [Nat.mod_eq_of_lt hlt, h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = k := by omega
    rw [hi, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycShift_zero {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycShift hk (i.val + 1) ⟨0, hk⟩ = cycNext hk i := by
  ext; dsimp [cycShift, cycNext]; rw [Nat.zero_add, Nat.mod_mod]

private lemma cycNext_cycShift {k : ℕ} (hk : 0 < k) (s : ℕ) (t : Fin k) :
    cycNext hk (cycShift hk s t) = cycShift hk s (cycNext hk t) := by
  ext; dsimp [cycNext, cycShift]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega

private structure StrictWalk {B : Set α} (E : Set α) (vM vN : α → (B →₀ ZMod 2)) (k : ℕ) :
    Prop where
  pos : 0 < k
  ex_walk : ∃ (bs : Fin k → B) (es : Fin k → α), (∀ i, es i ∈ E \ B) ∧
    (∀ i, vN (es i) (bs i) = 1) ∧ (∀ i, vM (es i) (bs (cycNext pos i)) = 1) ∧
    (∃ i, vN (es i) (bs (cycNext pos i)) = 0)

private lemma exists_path_of_reflTransGen {B : Set α} {E : Set α} {vM vN : α → (B →₀ ZMod 2)}
    {x y : B}
    (h : Relation.ReflTransGen (fun a b : B ↦ ∃ e ∈ E \ B, vN e a = 1 ∧ vM e b = 1) x y) :
    ∃ (m : ℕ) (p : Fin (m + 1) → B) (ep : Fin m → α),
      p 0 = x ∧ p ⟨m, Nat.lt_succ_self m⟩ = y ∧ (∀ t : Fin m, ep t ∈ E \ B) ∧
      (∀ t : Fin m, vN (ep t) (p t.castSucc) = 1) ∧ (∀ t : Fin m, vM (ep t) (p t.succ) = 1) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ x, Fin.elim0, rfl, rfl, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | @tail b c _ hstep ih =>
    obtain ⟨m, p, ep, hp0, hpm, hepE, hepN, hepM⟩ := ih
    obtain ⟨e, heE, heN, heM⟩ := hstep
    let p' : Fin (m + 2) → B := fun i ↦ if hi : i.val < m + 1 then p ⟨i.val, hi⟩ else c
    let ep' : Fin (m + 1) → α := fun t ↦ if ht : t.val < m then ep ⟨t.val, ht⟩ else e
    refine ⟨m + 1, p', ep', by simp [p', hp0], by simp [p'], fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [ep']; split_ifs with ht; exacts [hepE ⟨t.val, ht⟩, heE]
    · dsimp only [ep', p']; rw [Fin.val_castSucc]; split_ifs with ht h1 h1
      · exact hepN ⟨t.val, ht⟩
      · omega
      · have hfin : (⟨t.val, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
          ext; dsimp; have := t.isLt; omega
        rwa [hfin, hpm]
      · have := t.isLt; omega
    · dsimp only [ep', p']; split_ifs with ht h1 h1
      · exact hepM ⟨t.val, ht⟩
      · have := Fin.val_succ t; omega
      · have := Fin.val_succ t; omega
      · exact heM

private lemma minimal_strictWalk_chord_free {B : Set α} {E : Set α}
    {vM vN : α → (B →₀ ZMod 2)} {k : ℕ} (hk : 0 < k)
    (hmin : ∀ k' < k, ¬ StrictWalk E vM vN k') {bs : Fin k → B} {es : Fin k → α}
    (hes : ∀ i, es i ∈ E \ B) (hvN : ∀ i, vN (es i) (bs i) = 1)
    (hvM : ∀ i, vM (es i) (bs (cycNext hk i)) = 1)
    (hstrict : ∃ i, vN (es i) (bs (cycNext hk i)) = 0) :
    2 ≤ k ∧ ∀ i j : Fin k, j ≠ i → j ≠ cycNext hk i → vM (es i) (bs j) = 0 := by
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    subst hk1; obtain ⟨i, hi0⟩ := hstrict
    have hnext : cycNext hk i = i := by ext; dsimp [cycNext]; have := i.isLt; omega
    rw [hnext, hvN i] at hi0; exact (by decide : (1 : ZMod 2) ≠ 0) hi0
  refine ⟨hk2, fun i j hji hjnext ↦ ?_⟩
  rcases zmod_two_eq_zero_or_one (vM (es i) (bs j)) with h0 | h1
  · exact h0
  exfalso
  let bs' := bs ∘ cycShift hk (i.val + 1)
  let es' := es ∘ cycShift hk (i.val + 1)
  have hes' (t : Fin k) : es' t ∈ E \ B := hes _
  have hvN' (t : Fin k) : vN (es' t) (bs' t) = 1 := hvN _
  have hvM' (t : Fin k) : vM (es' t) (bs' (cycNext hk t)) = 1 := by
    dsimp only [es', bs', Function.comp_apply]
    rw [← cycNext_cycShift hk (i.val + 1) t]; exact hvM _
  let m : Fin k := cycUnshift hk (i.val + 1) j
  have hsh_m : cycShift hk (i.val + 1) m = j := cycShift_cycUnshift hk (i.val + 1) j
  have hm_ne_last : m ≠ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := fun h ↦
    hji (by rw [← hsh_m, h, cycShift_last hk i])
  have hm_ne_zero : m ≠ ⟨0, hk⟩ := fun h ↦ hjnext (by rw [← hsh_m, h, cycShift_zero hk i])
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hm_ne_zero (Fin.ext h0)
  have hm_lt : m.val < k - 1 := by
    have : m.val ≠ k - 1 := fun h ↦ hm_ne_last (Fin.ext h)
    have := m.isLt; omega
  have hvM_chord : vM (es' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (bs' m) = 1 := by
    dsimp only [es', bs', Function.comp_apply]; rwa [cycShift_last hk i, hsh_m]
  obtain ⟨r₀, hr₀⟩ := hstrict
  let r : Fin k := cycUnshift hk (i.val + 1) r₀
  have hr_strict : vN (es' r) (bs' (cycNext hk r)) = 0 := by
    dsimp only [es', bs', Function.comp_apply]
    rw [← cycNext_cycShift hk (i.val + 1) r, cycShift_cycUnshift hk (i.val + 1) r₀]; exact hr₀
  have hk₂_pos : 0 < k - m.val := by omega
  let bs₂ : Fin (k - m.val) → B := fun t ↦ bs' ⟨m.val + t.val, by have := t.isLt; omega⟩
  let es₂ : Fin (k - m.val) → α := fun t ↦ es' ⟨m.val + t.val, by have := t.isLt; omega⟩
  have hW₂_base : (∀ t, es₂ t ∈ E \ B) ∧ (∀ t, vN (es₂ t) (bs₂ t) = 1) ∧
      (∀ t, vM (es₂ t) (bs₂ (cycNext hk₂_pos t)) = 1) := by
    refine ⟨fun _ ↦ hes' _, fun _ ↦ hvN' _, fun t ↦ ?_⟩
    by_cases ht : t.val + 1 < k - m.val
    · have hnext₂ : cycNext hk₂_pos t = ⟨t.val + 1, ht⟩ := Fin.ext (cycNext_lt hk₂_pos ht)
      have hnext' : cycNext hk ⟨m.val + t.val, by have := t.isLt; omega⟩ =
          ⟨m.val + (t.val + 1), by omega⟩ := by
        ext; dsimp [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnext₂]; dsimp only [es₂, bs₂]; rw [← hnext']; exact hvM' _
    · have ht_last : t = ⟨k - m.val - 1, Nat.sub_lt hk₂_pos zero_lt_one⟩ := by
        ext; dsimp; have := t.isLt; omega
      subst ht_last; rw [cycNext_last hk₂_pos]
      have hidx : (⟨m.val + (k - m.val - 1), by omega⟩ : Fin k) =
          ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by ext; dsimp; omega
      have hm0 : bs₂ ⟨0, hk₂_pos⟩ = bs' m := congrArg bs' (by ext; simp)
      dsimp only [es₂]; rw [hidx, hm0]; exact hvM_chord
  rcases zmod_two_eq_zero_or_one (vN (es' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (bs' m)) with
    hN_zero | hN_one
  · refine hmin (k - m.val) (by omega)
      ⟨hk₂_pos, bs₂, es₂, hW₂_base.1, hW₂_base.2.1, hW₂_base.2.2,
        ⟨⟨k - m.val - 1, Nat.sub_lt hk₂_pos zero_lt_one⟩, ?_⟩⟩
    rw [cycNext_last hk₂_pos]
    have hidx : (⟨m.val + (k - m.val - 1), by omega⟩ : Fin k) =
        ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by ext; dsimp; omega
    have hm0 : bs₂ ⟨0, hk₂_pos⟩ = bs' m := congrArg bs' (by ext; simp)
    dsimp only [es₂]; rw [hidx, hm0]; exact hN_zero
  · by_cases hr_mid : m.val ≤ r.val ∧ r.val < k - 1
    · refine hmin (k - m.val) (by omega)
        ⟨hk₂_pos, bs₂, es₂, hW₂_base.1, hW₂_base.2.1, hW₂_base.2.2, ?_⟩
      let t : Fin (k - m.val) := ⟨r.val - m.val, by omega⟩
      have ht_lt : t.val + 1 < k - m.val := by dsimp [t]; omega
      have hnext₂ : cycNext hk₂_pos t = ⟨t.val + 1, ht_lt⟩ := Fin.ext (cycNext_lt hk₂_pos ht_lt)
      have hidx₁ : (⟨m.val + t.val, by omega⟩ : Fin k) = r := by ext; dsimp [t]; omega
      have hidx₂ : (⟨m.val + (t.val + 1), by omega⟩ : Fin k) = cycNext hk r := by
        ext; dsimp [t, cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨t, by rw [hnext₂]; dsimp only [es₂, bs₂]; rw [hidx₁, hidx₂]; exact hr_strict⟩
    · have hk₁_pos : 0 < m.val + 1 := Nat.succ_pos _
      let bs₁ : Fin (m.val + 1) → B := fun t ↦ bs' ⟨t.val, by have := t.isLt; omega⟩
      let es₁ : Fin (m.val + 1) → α := fun t ↦
        if ht : t.val < m.val then es' ⟨t.val, by omega⟩
        else es' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      refine hmin (m.val + 1) (by omega)
        ⟨hk₁_pos, bs₁, es₁, fun _ ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
      · dsimp only [es₁]; split_ifs <;> exact hes' _
      · dsimp only [es₁, bs₁]; split_ifs with ht
        · exact hvN' _
        · have htm : (⟨t.val, by have := t.isLt; omega⟩ : Fin k) = m := by
            ext; dsimp; have := t.isLt; omega
          rw [htm]; exact hN_one
      · dsimp only [es₁, bs₁]; split_ifs with ht
        · have hnext₁ : cycNext hk₁_pos t = ⟨t.val + 1, Nat.succ_lt_succ ht⟩ :=
            Fin.ext (cycNext_lt hk₁_pos (Nat.succ_lt_succ ht))
          have hnext' : cycNext hk ⟨t.val, by omega⟩ = ⟨t.val + 1, by omega⟩ := by
            ext; dsimp [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]
          rw [hnext₁, ← hnext']; exact hvM' _
        · have ht_last : t = ⟨m.val + 1 - 1, Nat.sub_lt hk₁_pos zero_lt_one⟩ := by
            ext; dsimp; have := t.isLt; omega
          rw [ht_last, cycNext_last hk₁_pos]
          have h0 : (⟨(⟨0, hk₁_pos⟩ : Fin (m.val + 1)).val, by omega⟩ : Fin k) =
              cycNext hk ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by rw [cycNext_last hk]
          rw [h0]; exact hvM' _
      · by_cases hrl : r.val < m.val
        · let t : Fin (m.val + 1) := ⟨r.val, by omega⟩
          refine ⟨t, ?_⟩
          have hnext₁ : cycNext hk₁_pos t = ⟨r.val + 1, Nat.succ_lt_succ hrl⟩ :=
            Fin.ext (cycNext_lt hk₁_pos (by dsimp [t]; omega))
          have hnext' : cycNext hk r = ⟨r.val + 1, by omega⟩ := by
            ext; dsimp [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]
          rw [hnext₁]; dsimp only [es₁, bs₁]; split_ifs with hcond
          · have hr_eq : (⟨t.val, by omega⟩ : Fin k) = r := Fin.ext rfl
            rw [hr_eq, ← hnext']; exact hr_strict
          · exact (hcond hrl).elim
        · have hr_last : r = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
            ext; dsimp; have := r.isLt; omega
          let t_last : Fin (m.val + 1) := ⟨m.val + 1 - 1, Nat.sub_lt hk₁_pos zero_lt_one⟩
          refine ⟨t_last, ?_⟩
          rw [cycNext_last hk₁_pos]; dsimp only [es₁, bs₁]; split_ifs with hcond
          · dsimp [t_last] at hcond; omega
          · rw [hr_last, cycNext_last hk] at hr_strict; exact hr_strict

private lemma minimal_strictWalk_injective {B : Set α} {E : Set α}
    {vM vN : α → (B →₀ ZMod 2)} {k : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    (hsupp : ∀ e ∈ E \ B, ∀ b : B, vN e b = 1 → vM e b = 1)
    {bs : Fin k → B} {es : Fin k → α}
    (hes : ∀ i, es i ∈ E \ B) (hvN : ∀ i, vN (es i) (bs i) = 1)
    (hvM : ∀ i, vM (es i) (bs (cycNext hk i)) = 1)
    (hstrict : ∃ i, vN (es i) (bs (cycNext hk i)) = 0)
    (hchord : ∀ i j : Fin k, j ≠ i → j ≠ cycNext hk i → vM (es i) (bs j) = 0) :
    Injective bs ∧ Injective es := by
  have hadj_ne : ∀ i : Fin k, bs i ≠ bs (cycNext hk i) := fun i hEq ↦ by
    by_cases hk_eq2 : k = 2
    · subst hk_eq2; obtain ⟨r, hr0⟩ := hstrict
      fin_cases i <;> fin_cases r
      · change bs 0 = bs 1 at hEq; change vN (es 0) (bs 1) = 0 at hr0
        rw [← hEq, hvN 0] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
      · change bs 0 = bs 1 at hEq; change vN (es 1) (bs 0) = 0 at hr0
        rw [hEq, hvN 1] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
      · change bs 1 = bs 0 at hEq; change vN (es 0) (bs 1) = 0 at hr0
        rw [hEq, hvN 0] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
      · change bs 1 = bs 0 at hEq; change vN (es 1) (bs 0) = 0 at hr0
        rw [← hEq, hvN 1] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
    · let p : Fin k := cycPrev hk i
      have hp_next : cycNext hk p = i := cycNext_cycPrev hk i
      have hne_next : cycNext hk i ≠ cycNext hk p := by rw [hp_next]; exact cycNext_ne_self hk hk2 i
      have hne_p : cycNext hk i ≠ p := fun hnp ↦ by
        have h1 : (p.val + 1) % k = i.val := congrArg Fin.val hp_next
        have h2 : (i.val + 1) % k = p.val := congrArg Fin.val hnp
        have := p.isLt; have := i.isLt
        by_cases hlt1 : p.val + 1 < k <;> by_cases hlt2 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt1] at h1; rw [Nat.mod_eq_of_lt hlt2] at h2; omega
        · rw [Nat.mod_eq_of_lt hlt1] at h1
          have hi_k : i.val + 1 = k := by omega
          rw [hi_k, Nat.mod_self] at h2; omega
        · rw [Nat.mod_eq_of_lt hlt2] at h2
          have hp_k : p.val + 1 = k := by omega
          rw [hp_k, Nat.mod_self] at h1; omega
        · omega
      have h0 := hchord p (cycNext hk i) hne_p hne_next
      rw [← hEq, ← hp_next, hvM p] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
  have hbs_inj : Injective bs := fun j₁ j₂ hEq ↦ by
    by_contra hne
    let p : Fin k := cycPrev hk j₁
    have hp_next : cycNext hk p = j₁ := cycNext_cycPrev hk j₁
    have hvM_p : vM (es p) (bs j₂) = 1 := by rw [← hEq, ← hp_next]; exact hvM p
    by_cases hj₂p : j₂ = p
    · subst hj₂p; exact hadj_ne p (by rw [hp_next, hEq])
    · have h0 := hchord p j₂ hj₂p (by rwa [hp_next, ne_comm])
      rw [hvM_p] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
  have hes_inj : Injective es := fun i₁ i₂ hEq ↦ by
    by_contra hne
    have hM₁₂ : vM (es i₁) (bs i₂) = 1 := hsupp (es i₁) (hes i₁) (bs i₂) (by rw [hEq]; exact hvN i₂)
    have hM₂₁ : vM (es i₂) (bs i₁) = 1 :=
      hsupp (es i₂) (hes i₂) (bs i₁) (by rw [← hEq]; exact hvN i₁)
    have hi₂_next : i₂ = cycNext hk i₁ := by
      by_contra hnot; have h0 := hchord i₁ i₂ (Ne.symm hne) hnot
      rw [hM₁₂] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
    have hi₁_next : i₁ = cycNext hk i₂ := by
      by_contra hnot; have h0 := hchord i₂ i₁ hne hnot
      rw [hM₂₁] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
    have hk_eq_two : k = 2 := by
      have h1 : (i₁.val + 1) % k = i₂.val := congrArg Fin.val hi₂_next.symm
      have h2 : (i₂.val + 1) % k = i₁.val := congrArg Fin.val hi₁_next.symm
      have : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
      have := i₁.isLt; have := i₂.isLt
      by_cases hlt1 : i₁.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt1] at h1
        by_cases hlt2 : i₂.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
        · have hi₂_k : i₂.val + 1 = k := by omega
          rw [hi₂_k, Nat.mod_self] at h2; omega
      · have hi₁_k : i₁.val + 1 = k := by omega
        rw [hi₁_k, Nat.mod_self] at h1
        rw [← h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h2; omega
    subst hk_eq_two; obtain ⟨r, hr0⟩ := hstrict
    fin_cases i₁ <;> fin_cases i₂
    · exact hne rfl
    · dsimp at hEq; fin_cases r
      · change vN (es 0) (bs 1) = 0 at hr0
        rw [hEq, hvN 1] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
      · change vN (es 1) (bs 0) = 0 at hr0
        rw [← hEq, hvN 0] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
    · dsimp at hEq; fin_cases r
      · change vN (es 0) (bs 1) = 0 at hr0
        rw [← hEq, hvN 1] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
      · change vN (es 1) (bs 0) = 0 at hr0
        rw [hEq, hvN 0] at hr0; exact (by decide : (1 : ZMod 2) ≠ 0) hr0
    · exact hne rfl
  exact ⟨hbs_inj, hes_inj⟩

/-- **Lucas's Theorem on Rank-Preserving Reductions of Binary Matroids** (Lucas, 1974/1975):
if `M` and `N` are finite binary matroids with `N` loopless, `N.IsRankPreservingReduction M`, and
`N ≠ M`, then `M` contains a nonempty proper flat `F ⊂ M.E` such that `N` factors through the
rank-preserving direct-sum reduction `(M ↾ F) ⊕ (M ／ F)` of `M`. -/
theorem IsBinary.exists_proper_isFlat_isRankPreservingReduction
    {M N : Matroid α} [M.Finite] [N.Loopless] (hM : M.IsBinary) (hN : N.IsBinary)
    (hr : N.IsRankPreservingReduction M) (hne : N ≠ M) :
    ∃ F : Set α, M.IsFlat F ∧ F.Nonempty ∧ F ⊂ M.E ∧
      N.IsRankPreservingReduction ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right) ∧
      ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).IsRankPreservingReduction M := by
  classical
  have : N.Finite := hr.finite
  obtain ⟨B, hBN⟩ := N.exists_isBase
  have hBM : M.IsBase B := hr.isBase hBN
  have hBE : B ⊆ M.E := hBM.subset_ground
  let _ : Fintype B := (M.set_finite B hBE).fintype
  obtain ⟨vM, hMeq, hvMB⟩ := exists_standard_vectorMatroid (isBinary_iff.mp hM) hBM
  obtain ⟨vN, hNeq0, hvNB⟩ := exists_standard_vectorMatroid (isBinary_iff.mp hN) hBN
  have hNeq : N = vectorMatroid (ZMod 2) vN M.E := hr.ground_eq ▸ hNeq0
  have hsupp : ∀ e ∈ M.E \ B, ∀ b : B, vN e b = 1 → vM e b = 1 := fun e he b hv1 ↦ by
    have hBinsN : N.IsBase (insert e (B \ {b.val})) := hNeq ▸
      (standard_vectorMatroid_isBase_insert_sdiff_iff M.ground_finite hBE
        (hNeq ▸ hBN) hvNB he b).mpr (by rw [hv1]; decide)
    exact (zmod_two_ne_zero_iff _).mp
      ((standard_vectorMatroid_isBase_insert_sdiff_iff M.ground_finite hBE
        (hMeq ▸ hBM) hvMB he b).mp (hMeq ▸ hr.isBase hBinsN))
  have hex_diff : ∃ e₀ ∈ M.E \ B, ∃ bStar : B, vM e₀ bStar = 1 ∧ vN e₀ bStar = 0 := by
    by_contra! hall; apply hne; rw [hNeq, hMeq]
    refine vectorMatroid_congr fun e heE ↦ ?_
    by_cases heB : e ∈ B
    · rw [hvNB ⟨e, heB⟩, hvMB ⟨e, heB⟩]
    · ext b
      rcases zmod_two_eq_zero_or_one (vN e b) with hN0 | hN1
      · rcases zmod_two_eq_zero_or_one (vM e b) with hM0 | hM1
        · rw [hN0, hM0]
        · exact absurd (hall e ⟨heE, heB⟩ b hM1) (by rw [hN0]; decide)
      · rw [hN1, hsupp e ⟨heE, heB⟩ b hN1]
  obtain ⟨e₀, he₀, bStar, hvMe₀, hvNe₀_star⟩ := hex_diff
  have hvNe₀_ne : vN e₀ ≠ 0 := by
    have hnl : N.Indep {e₀} := indep_singleton.mpr (N.isNonloop_of_loopless (hr.ground_eq ▸ he₀.1))
    rw [hNeq, vectorMatroid_indep_iff] at hnl
    exact fun h0 ↦ hnl.2.ne_zero ⟨e₀, mem_singleton e₀⟩ h0
  obtain ⟨b₀, hb₀_supp⟩ := Finsupp.support_nonempty_iff.mpr hvNe₀_ne
  have hvNe₀_b₀ : vN e₀ b₀ = 1 :=
    (zmod_two_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hb₀_supp)
  let step : B → B → Prop := fun x y ↦ ∃ e ∈ M.E \ B, vN e x = 1 ∧ vM e y = 1
  by_cases hsc : ∀ x y : B, Relation.ReflTransGen step x y
  · exfalso
    obtain ⟨m, p, ep, hp0, hpm, hepE, hepN, hepM⟩ := exists_path_of_reflTransGen (hsc bStar b₀)
    have hex_sw : ∃ k, StrictWalk M.E vM vN k := by
      have hk₀ : 0 < m + 1 := Nat.succ_pos m
      let es₀ : Fin (m + 1) → α := fun i ↦ if hi : i.val < m then ep ⟨i.val, hi⟩ else e₀
      refine ⟨m + 1, hk₀, p, es₀, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
        ⟨⟨m + 1 - 1, Nat.sub_lt hk₀ zero_lt_one⟩, ?_⟩⟩
      · dsimp only [es₀]; split_ifs with hi; exacts [hepE ⟨i.val, hi⟩, he₀]
      · dsimp only [es₀]; split_ifs with hi
        · exact hepN ⟨i.val, hi⟩
        · have him : i = ⟨m, Nat.lt_succ_self m⟩ := by ext; dsimp; have := i.isLt; omega
          rw [him, hpm]; exact hvNe₀_b₀
      · dsimp only [es₀]; split_ifs with hi
        · have hn : cycNext hk₀ i = ⟨i.val + 1, Nat.succ_lt_succ hi⟩ :=
            Fin.ext (cycNext_lt hk₀ (Nat.succ_lt_succ hi))
          rw [hn]; exact hepM ⟨i.val, hi⟩
        · have him : i = ⟨m + 1 - 1, Nat.sub_lt hk₀ zero_lt_one⟩ := by
            ext; dsimp; have := i.isLt; omega
          rw [him, cycNext_last hk₀]; change vM e₀ (p 0) = 1; rwa [hp0]
      · rw [cycNext_last hk₀]; dsimp only [es₀]; split_ifs with hcond
        · omega
        · change vN e₀ (p 0) = 0; rwa [hp0]
    let k : ℕ := Nat.find hex_sw
    have hsw : StrictWalk M.E vM vN k := Nat.find_spec hex_sw
    have hmin : ∀ k' < k, ¬ StrictWalk M.E vM vN k' := fun k' hk' ↦ Nat.find_min hex_sw hk'
    have hk : 0 < k := hsw.pos
    obtain ⟨bs₁, es₁, hes₁, hvN₁, hvM₁, ⟨i₀, hi₀⟩⟩ := hsw.ex_walk
    let bs := bs₁ ∘ cycShift hk (i₀.val + 1)
    let es := es₁ ∘ cycShift hk (i₀.val + 1)
    have hes (t : Fin k) : es t ∈ M.E \ B := hes₁ _
    have hvN (t : Fin k) : vN (es t) (bs t) = 1 := hvN₁ _
    have hvM (t : Fin k) : vM (es t) (bs (cycNext hk t)) = 1 := by
      dsimp only [es, bs, Function.comp_apply]
      rw [← cycNext_cycShift hk (i₀.val + 1) t]; exact hvM₁ _
    have hstrict_last : vN (es ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (bs ⟨0, hk⟩) = 0 := by
      dsimp only [es, bs, Function.comp_apply]
      rw [cycShift_last hk i₀, cycShift_zero hk i₀]; exact hi₀
    have hstrict : ∃ i, vN (es i) (bs (cycNext hk i)) = 0 :=
      ⟨⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, by rwa [cycNext_last hk]⟩
    obtain ⟨hk2, hchord⟩ := minimal_strictWalk_chord_free hk hmin hes hvN hvM hstrict
    obtain ⟨hbs_inj, hes_inj⟩ :=
      minimal_strictWalk_injective hk hk2 hsupp hes hvN hvM hstrict hchord
    let R_B : Set α := range (Subtype.val ∘ bs)
    let R_E : Set α := range es
    let B' : Set α := (B \ R_B) ∪ R_E
    have hR_B_sub : R_B ⊆ B := by rintro _ ⟨i, rfl⟩; exact (bs i).property
    have hR_E_sub : R_E ⊆ M.E \ B := by rintro _ ⟨i, rfl⟩; exact hes i
    have hB'E : B' ⊆ M.E := union_subset (sdiff_subset.trans hBE) (hR_E_sub.trans sdiff_subset)
    have hdisj_B' : Disjoint (B \ R_B) R_E :=
      disjoint_left.mpr fun x hxB hxE ↦ (hR_E_sub hxE).2 hxB.1
    let _ : Fintype B' := (M.set_finite B' hB'E).fintype
    have hsum_RE (f : B' → ZMod 2) :
        ∑ x ∈ Finset.univ.filter (fun x : B' ↦ x.val ∈ R_E), f x =
          ∑ i : Fin k, f ⟨es i, Or.inr ⟨i, rfl⟩⟩ :=
      (Finset.sum_bij (fun i _ ↦ (⟨es i, Or.inr ⟨i, rfl⟩⟩ : B'))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
        (fun _ _ _ _ h ↦ hes_inj (Subtype.mk.inj h))
        (fun x hx ↦ let ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
          ⟨i, Finset.mem_univ i, Subtype.ext hi⟩) (fun _ _ ↦ rfl)).symm
    have hB'_card : B'.ncard = B.ncard := by
      have hRB_card : R_B.ncard = k := by
        rw [ncard_range_of_injective (Subtype.val_injective.comp hbs_inj), Nat.card_fin]
      have hRE_card : R_E.ncard = k := by rw [ncard_range_of_injective hes_inj, Nat.card_fin]
      rw [ncard_union_eq hdisj_B' (M.set_finite B hBE).sdiff
        (M.set_finite R_E (hR_E_sub.trans sdiff_subset)), hRE_card]
      have := ncard_sdiff_add_ncard_of_subset hR_B_sub (M.set_finite B hBE); omega
    have hB'_indN : N.Indep B' := by
      rw [hNeq, vectorMatroid_indep_iff, and_iff_right hB'E, Fintype.linearIndependent_iff]
      intro g hg
      have heval (b : B) : ∑ x : B', g x * vN x.val b = 0 := by
        simpa [map_sum, map_smul, smul_eq_mul] using
          congrArg (FunLike.evalLinearMap (ZMod 2) (B →₀ ZMod 2) b) hg
      have heval_bs (j : Fin k) :
          ∑ i : Fin k, g ⟨es i, Or.inr ⟨i, rfl⟩⟩ * vN (es i) (bs j) = 0 := by
        have h0 := heval (bs j)
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun x : B' ↦ x.val ∈ R_E), hsum_RE] at h0
        have hnot_RE : ∑ x ∈ Finset.univ.filter (fun x : B' ↦ x.val ∉ R_E),
            g x * vN x.val (bs j) = 0 := Finset.sum_eq_zero fun x hx ↦ by
          have hxB : x.val ∈ B \ R_B := x.property.resolve_right (Finset.mem_filter.mp hx).2
          have hne_bs : (⟨x.val, hxB.1⟩ : B) ≠ bs j :=
            fun h ↦ hxB.2 ⟨j, congrArg Subtype.val h.symm⟩
          rw [hvNB ⟨x.val, hxB.1⟩, Finsupp.single_eq_of_ne hne_bs.symm, mul_zero]
        rwa [hnot_RE, add_zero] at h0
      have hg_es (m_idx : ℕ) : (hm : m_idx < k) →
          g ⟨es ⟨m_idx, hm⟩, Or.inr ⟨⟨m_idx, hm⟩, rfl⟩⟩ = 0 := by
        induction m_idx using Nat.strongRecOn with
        | ind t ih =>
          intro hm; have h0 := heval_bs ⟨t, hm⟩
          have hother (i : Fin k) (hit : i ≠ ⟨t, hm⟩) :
              g ⟨es i, Or.inr ⟨i, rfl⟩⟩ * vN (es i) (bs ⟨t, hm⟩) = 0 := by
            by_cases hinext : cycNext hk i = ⟨t, hm⟩
            · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
              · rw [cycNext_injective hk (hinext.trans (cycNext_last hk).symm), hstrict_last,
                  mul_zero]
              · have hi_eq : i = ⟨t - 1, by omega⟩ := cycNext_injective hk <| by
                  rw [hinext]; ext; dsimp [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [hi_eq, ih (t - 1) (by omega) (by omega), zero_mul]
            · have hvM0 := hchord i ⟨t, hm⟩ hit.symm (Ne.symm hinext)
              rcases zmod_two_eq_zero_or_one (vN (es i) (bs ⟨t, hm⟩)) with h | h
              · rw [h, mul_zero]
              · exact absurd (hsupp (es i) (hes i) (bs ⟨t, hm⟩) h) (by rw [hvM0]; decide)
          rw [Finset.sum_eq_single ⟨t, hm⟩ (fun i _ hi ↦ hother i hi)
            (fun h ↦ (h (Finset.mem_univ _)).elim), hvN ⟨t, hm⟩, mul_one] at h0; exact h0
      intro x; rcases x.property with hxB | ⟨i, hxi⟩
      · have h0 := heval ⟨x.val, hxB.1⟩
        have hother (y : B') (hyx : y ≠ x) : g y * vN y.val ⟨x.val, hxB.1⟩ = 0 := by
          rcases y.property with hyB | ⟨i, hyi⟩
          · have hne_b : (⟨y.val, hyB.1⟩ : B) ≠ ⟨x.val, hxB.1⟩ :=
              fun h ↦ hyx (Subtype.ext (Subtype.mk.inj h))
            rw [hvNB ⟨y.val, hyB.1⟩, Finsupp.single_eq_of_ne hne_b.symm, mul_zero]
          · have hy_eq : y = ⟨es i, Or.inr ⟨i, rfl⟩⟩ := Subtype.ext hyi.symm
            rw [hy_eq, hg_es i.val i.isLt, zero_mul]
        rw [Finset.sum_eq_single x (fun y _ hy ↦ hother y hy)
          (fun h ↦ (h (Finset.mem_univ _)).elim), hvNB ⟨x.val, hxB.1⟩,
          Finsupp.single_eq_same, mul_one] at h0; exact h0
      · have hx_eq : x = ⟨es i, Or.inr ⟨i, rfl⟩⟩ := Subtype.ext hxi.symm
        rw [hx_eq]; exact hg_es i.val i.isLt
    have hB'_baseM : M.IsBase B' := hr.isBase <|
      isBase_of_indep_of_rank_le hB'_indN (by rw [hB'_card, hBN.ncard_eq_rank])
    let u : B →₀ ZMod 2 := ∑ i : Fin k, vM (es i)
    have hu_bs (j : Fin k) : u (bs j) = 0 := by
      dsimp only [u]; rw [eval_finset_sum_finsupp]
      let p : Fin k := cycPrev hk j
      have hp_next : cycNext hk p = j := cycNext_cycPrev hk j
      have hp_ne_j : p ≠ j := fun h ↦ by rw [h] at hp_next; exact cycNext_ne_self hk hk2 j hp_next
      have hother (i : Fin k) (hij : i ≠ j) (hip : i ≠ p) : vM (es i) (bs j) = 0 :=
        hchord i j hij.symm fun hnext ↦ hip (cycNext_injective hk (hnext.symm.trans hp_next.symm))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne_j, Finset.mem_univ p⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase j).erase p, vM (es i) (bs j) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          hother i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
      rw [hrest, add_zero, hsupp (es j) (hes j) (bs j) (hvN j), ← hp_next, hvM p]; decide
    let gM : B' → ZMod 2 := fun x ↦
      if x.val ∈ R_E then 1 else if hxB : x.val ∈ B then u ⟨x.val, hxB⟩ else 0
    have hgM_sum : ∑ x : B', gM x • vM x.val = 0 := by
      ext b; change (∑ x : B', gM x • vM x.val) b = 0
      rw [eval_finset_sum_finsupp]; simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun x : B' ↦ x.val ∈ R_E), hsum_RE]
      have hsum_RE' : ∑ i : Fin k, gM ⟨es i, Or.inr ⟨i, rfl⟩⟩ * vM (es i) b = u b := by
        dsimp only [u]; rw [eval_finset_sum_finsupp]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hmem : (es i : α) ∈ R_E := ⟨i, rfl⟩; simp [gM, hmem]
      have hsum_B : ∑ x ∈ Finset.univ.filter (fun x : B' ↦ x.val ∉ R_E),
          gM x * vM x.val b = u b := by
        by_cases hb_range : b ∈ range bs
        · obtain ⟨j, rfl⟩ := hb_range; rw [hu_bs j]; refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxB : x.val ∈ B \ R_B := x.property.resolve_right (Finset.mem_filter.mp hx).2
          have hne_b : (⟨x.val, hxB.1⟩ : B) ≠ bs j :=
            fun h ↦ hxB.2 ⟨j, congrArg Subtype.val h.symm⟩
          rw [hvMB ⟨x.val, hxB.1⟩, Finsupp.single_eq_of_ne hne_b.symm, mul_zero]
        · have hb_B' : b.val ∈ B' :=
            Or.inl ⟨b.property, fun ⟨j, hj⟩ ↦ hb_range ⟨j, Subtype.ext hj⟩⟩
          let xb : B' := ⟨b.val, hb_B'⟩
          have hxb_not_RE : xb.val ∉ R_E := fun h ↦ (hR_E_sub h).2 b.property
          rw [Finset.sum_eq_single xb (fun y hy hyx ↦ ?_)
            (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb_not_RE⟩)).elim)]
          · simp [gM, xb, hxb_not_RE, b.property, hvMB b]
          · have hyB : y.val ∈ B \ R_B := y.property.resolve_right (Finset.mem_filter.mp hy).2
            have hne_b : (⟨y.val, hyB.1⟩ : B) ≠ b :=
              fun h ↦ hyx (Subtype.ext (Subtype.mk.inj h))
            rw [hvMB ⟨y.val, hyB.1⟩, Finsupp.single_eq_of_ne hne_b.symm, mul_zero]
      rw [hsum_RE', hsum_B, zmod_two_add_self]
    have hB'_indM : M.Indep B' := hB'_baseM.indep
    rw [hMeq, vectorMatroid_indep_iff] at hB'_indM
    have hliM := Fintype.linearIndependent_iff.mp hB'_indM.2 gM hgM_sum
      ⟨es ⟨0, hk⟩, Or.inr ⟨⟨0, hk⟩, rfl⟩⟩
    have hmem0 : es ⟨0, hk⟩ ∈ R_E := ⟨⟨0, hk⟩, rfl⟩
    simp only [gM, hmem0, ↓reduceIte] at hliM; exact (by decide : (1 : ZMod 2) ≠ 0) hliM
  · push Not at hsc; obtain ⟨x₀, y₀, hnot_reach⟩ := hsc
    let U : Finset B := Finset.univ.filter (fun z ↦ Relation.ReflTransGen step x₀ z)
    exact exists_proper_flat_of_outClosed hr hBM hMeq hNeq hvMB hvNB U
      ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Relation.ReflTransGen.refl⟩⟩
      (fun hEq ↦ hnot_reach (Finset.mem_filter.mp (hEq ▸ Finset.mem_univ y₀)).2)
      (fun e he ⟨b, hbU, hvNb⟩ y hvMy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, (Finset.mem_filter.mp hbU).2.tail ⟨e, he, hvNb, hvMy⟩⟩)

/-- General nonempty-flat corollary for arbitrary (possibly loopy) finite binary rank-preserving
reductions `N ≠ M`. -/
theorem IsBinary.exists_nonempty_isFlat_isRankPreservingReduction
    {M N : Matroid α} [M.Finite] (hM : M.IsBinary) (hN : N.IsBinary)
    (hr : N.IsRankPreservingReduction M) (hne : N ≠ M) :
    ∃ F : Set α, M.IsFlat F ∧ F.Nonempty ∧ (N.Loopless → F ⊂ M.E) ∧
      N.IsRankPreservingReduction ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right) ∧
      ((M ↾ F).disjointSum (M ／ F) disjoint_sdiff_right).IsRankPreservingReduction M := by
  by_cases hloop : N.Loopless
  · obtain ⟨F, hFflat, hFne, hFssub, hNS, hSM⟩ :=
      hM.exists_proper_isFlat_isRankPreservingReduction hN hr hne
    exact ⟨F, hFflat, hFne, fun _ ↦ hFssub, hNS, hSM⟩
  · have hEne : M.E.Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
      hne ((ground_eq_empty_iff.mp (hr.ground_eq.trans hemp)).trans
        (ground_eq_empty_iff.mp hemp).symm)
    have hS_eq : (M ↾ M.E).disjointSum (M ／ M.E) disjoint_sdiff_right = M := by
      refine ext_indep (disjointSum_restrict_contract_ground Subset.rfl) fun I hIE ↦ ?_
      rw [disjointSum_restrict_contract_ground Subset.rfl] at hIE
      rw [disjointSum_restrict_contract_indep_iff, sdiff_self, inter_empty,
        inter_eq_self_of_subset_left hIE, restrict_indep_iff, and_iff_left hIE,
        and_iff_left (hIE.trans subset_union_left), and_iff_left (M ／ M.E).empty_indep]
    exact ⟨M.E, M.ground_isFlat, hEne, fun hl ↦ (hloop hl).elim, by rwa [hS_eq], by rw [hS_eq]⟩

/-- Sharpness of `[N.Loopless]` in Lucas's proper-flat theorem on `M = unif 1 2`. -/
theorem exists_isBinary_isRankPreservingReduction_not_loopless_no_proper_isFlat :
    ∃ M N : Matroid (Fin 2), M.Finite ∧ M.Loopless ∧ ¬ N.Loopless ∧ M.IsBinary ∧ N.IsBinary ∧
      N.IsRankPreservingReduction M ∧ N ≠ M ∧
      ¬ ∃ F : Set (Fin 2), M.IsFlat F ∧ F.Nonempty ∧ F ⊂ M.E := by
  let M : Matroid (Fin 2) := unif 1 2
  have hP_M : Pairwise (Disjoint on fun _ : Unit ↦ (univ : Set (Fin 2))) := fun _ _ h ↦ (h rfl).elim
  have hcov_M : (univ : Set (Fin 2)) ⊆ ⋃ _ : Unit, (univ : Set (Fin 2)) :=
    fun _ hx ↦ mem_iUnion.mpr ⟨(), hx⟩
  have hM_part : M = partitionMatroid univ (fun _ : Unit ↦ univ) (fun _ ↦ 1) hP_M := by
    refine ext_indep (by simp [M]) fun I _ ↦ ?_
    rw [unif_indep_iff, partitionMatroid_indep_iff_of_subset hcov_M]; simp
  have hP_N : Pairwise (Disjoint on fun _ : Unit ↦ ({(0 : Fin 2)} : Set (Fin 2))) :=
    fun _ _ h ↦ (h rfl).elim
  let N : Matroid (Fin 2) := partitionMatroid univ (fun _ : Unit ↦ {(0 : Fin 2)}) (fun _ ↦ 1) hP_N
  have h1_loop : N.IsLoop 1 := partitionMatroid_isLoop_of_notMem_iUnion (mem_univ 1) (by simp)
  have hN0_ind : N.Indep {0} :=
    partitionMatroid_indep_iff.mpr ⟨subset_univ _, by simp, fun _ ↦ by simp⟩
  have hred : N.IsRankPreservingReduction M := ⟨⟨by simp [N, M], fun I hI ↦ by
    rw [partitionMatroid_indep_iff] at hI; rw [unif_indep_iff]
    exact (encard_le_encard (by simpa using hI.2.1 : I ⊆ {0})).trans (by simp)⟩, by
    have hN_le : N.eRank ≤ 1 := by
      simpa using partitionMatroid_eRank_le (univ : Set (Fin 2))
        (fun _ : Unit ↦ {(0 : Fin 2)}) (fun _ ↦ 1) hP_N
    have h1_le_N : 1 ≤ N.eRank := by simpa using hN0_ind.encard_le_eRank
    have hM_rk : M.eRank = 1 := by simp [M, unif_def, unifOn_eRank_eq]
    exact le_antisymm (hN_le.trans_eq hM_rk.symm) (hM_rk.trans_le h1_le_N)⟩
  have hne : N ≠ M := fun hEq ↦ h1_loop.dep.not_indep (hEq.symm ▸ by simp [M, unif_indep_iff])
  have hno_flat : ¬ ∃ F : Set (Fin 2), M.IsFlat F ∧ F.Nonempty ∧ F ⊂ M.E := by
    rintro ⟨F, hFflat, ⟨x, hxF⟩, hFssub⟩; obtain ⟨y, _, hyF⟩ := exists_of_ssubset hFssub
    have hx_ind : M.Indep {x} := by simp [M, unif_indep_iff]
    have hnot_ind : ¬ M.Indep (insert y {x}) := by
      rw [unif_indep_iff, encard_pair (fun (h : y = x) ↦ hyF (h ▸ hxF)), Nat.cast_one]; decide
    have hy_clx : y ∈ M.closure {x} := by
      by_contra hynot; exact hnot_ind (hx_ind.insert_indep_iff.mpr (Or.inl ⟨by simp [M], hynot⟩))
    exact hyF (hFflat.closure ▸ M.closure_mono (singleton_subset_iff.mpr hxF) hy_clx)
  exact ⟨M, N, inferInstance, unif_one_two_coloring_witness.1.loopless,
    fun _ ↦ N.not_isLoop 1 h1_loop, hM_part ▸ partitionMatroid_one_isBinary _ _ hP_M,
    partitionMatroid_one_isBinary _ _ hP_N, hred, hne, hno_flat⟩

end LucasTheorem

/-! ### 4. Greene–Magnanti Partition Basis Exchange Theorem -/

section GreeneMagnanti

variable {α : Type*}

private lemma ncard_iUnion_fin_eq {β : Type*} :
    ∀ {n : ℕ} {S : Fin n → Set β}, Pairwise (Disjoint on S) → (∀ i, (S i).Finite) →
      (⋃ i, S i).ncard = ∑ i : Fin n, (S i).ncard
  | 0, _, _, _ => by simp
  | n + 1, S, hdisj, hfin => by
    have hu : (⋃ i : Fin (n + 1), S i) = S 0 ∪ ⋃ j : Fin n, S j.succ := by
      ext x; simp [Fin.exists_fin_succ]
    have hd : Disjoint (S 0) (⋃ j : Fin n, S j.succ) :=
      disjoint_iUnion_right.mpr fun j ↦ hdisj (Fin.succ_ne_zero j).symm
    rw [hu, ncard_union_eq hd (hfin 0) (finite_iUnion fun j ↦ hfin j.succ), Fin.sum_univ_succ,
      ncard_iUnion_fin_eq (S := fun j : Fin n ↦ S j.succ)
        (fun _ _ hij ↦ hdisj ((Fin.succ_injective n).ne hij)) (fun j ↦ hfin j.succ)]

private lemma rk_union_sdiff_iUnion_add_mul_le (M : Matroid α) [M.RankFinite] (Z B₁ : Set α) :
    ∀ (m : ℕ) (S : Fin (m + 1) → Set α), Pairwise (Disjoint on S) →
      M.rk (Z ∪ (B₁ \ ⋃ i, S i)) + m * M.rk (Z ∪ B₁) ≤ ∑ i : Fin (m + 1), M.rk (Z ∪ (B₁ \ S i))
  | 0, S, _ => by have hu : (⋃ i : Fin 1, S i) = S 0 := by ext x; simp
                  simp [hu]
  | m + 1, S, hdisj => by
    let V : Set α := ⋃ j : Fin (m + 1), S j.succ
    have hUV_disj : Disjoint (S 0) V :=
      disjoint_iUnion_right.mpr fun j ↦ hdisj (Fin.succ_ne_zero j).symm
    have hUV_union : S 0 ∪ V = ⋃ i : Fin (m + 1 + 1), S i := by ext x; simp [V, Fin.exists_fin_succ]
    have hinter : (Z ∪ (B₁ \ S 0)) ∩ (Z ∪ (B₁ \ V)) = Z ∪ (B₁ \ (S 0 ∪ V)) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_sdiff]; tauto
    have hunion : (Z ∪ (B₁ \ S 0)) ∪ (Z ∪ (B₁ \ V)) = Z ∪ B₁ := by
      ext x; simp only [mem_union, mem_sdiff]
      refine ⟨by tauto, fun h ↦ h.elim (fun hxZ ↦ Or.inl (Or.inl hxZ)) fun hxB ↦ ?_⟩
      by_cases hxU : x ∈ S 0
      · exact Or.inr (Or.inr ⟨hxB, fun hxV ↦ hUV_disj.le_bot ⟨hxU, hxV⟩⟩)
      · exact Or.inl (Or.inr ⟨hxB, hxU⟩)
    have hsub := M.rk_submod (Z ∪ (B₁ \ S 0)) (Z ∪ (B₁ \ V))
    rw [hinter, hunion, hUV_union] at hsub
    have hih := rk_union_sdiff_iUnion_add_mul_le M Z B₁ m (fun j ↦ S j.succ)
      (fun _ _ hij ↦ hdisj ((Fin.succ_injective (m + 1)).ne hij))
    change M.rk (Z ∪ (B₁ \ V)) + m * M.rk (Z ∪ B₁) ≤ _ at hih
    rw [Fin.sum_univ_succ, add_mul, one_mul]; omega

private lemma exists_partition_exchange_fin_finite {M : Matroid α} [M.Finite]
    {q : ℕ} (hq : 0 < q) {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    {X : Fin q → Set α} (hXdisj : Pairwise (Disjoint on X)) (hXcov : ⋃ i, X i = B₁) :
    ∃ Y : Fin q → Set α, Pairwise (Disjoint on Y) ∧ ⋃ i, Y i = B₂ ∧
      ∀ i, M.IsBase ((B₁ \ X i) ∪ Y i) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hB₁_fin : B₁.Finite := hB₁.finite
  have hB₂_fin : B₂.Finite := hB₂.finite
  have hXi_sub (i : Fin (m + 1)) : X i ⊆ B₁ := hXcov ▸ subset_iUnion X i
  let N : Fin (m + 1) → Matroid α := fun i ↦ (M ／ (B₁ \ X i)) ↾ B₂
  have hNi_rk_Z (i : Fin (m + 1)) {Z : Set α} (hZ : Z ⊆ B₂) :
      (N i).rk Z + (B₁ \ X i).ncard = M.rk (Z ∪ (B₁ \ X i)) := by
    have hrk_restrict : (N i).rk Z = (M ／ (B₁ \ X i)).rk Z := by
      dsimp only [N]; rw [rk_def, restrict_eRk_eq _ hZ, rk_def]
    rw [hrk_restrict, ← (hB₁.indep.sdiff (X i)).rk_eq_ncard]
    exact M.contract_rk_add_rk_eq (B₁ \ X i) Z
  have hsum_X : ∑ i : Fin (m + 1), (X i).ncard = B₁.ncard :=
    hXcov ▸ (ncard_iUnion_fin_eq hXdisj fun i ↦ hB₁_fin.subset (hXi_sub i)).symm
  have hsum_sdiff : ∑ i : Fin (m + 1), (B₁ \ X i).ncard = m * M.rank := by
    have hterm (i : Fin (m + 1)) : (B₁ \ X i).ncard + (X i).ncard = M.rank := by
      rw [ncard_sdiff_add_ncard_of_subset (hXi_sub i) hB₁_fin, hB₁.ncard_eq_rank]
    have hsum_add : (∑ i : Fin (m + 1), (B₁ \ X i).ncard) + ∑ i : Fin (m + 1), (X i).ncard =
        (m + 1) * M.rank := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum_X, hB₁.ncard_eq_rank, add_mul, one_mul] at hsum_add; omega
  have hhall : ∀ Z ⊆ B₂, Z.ncard ≤ ∑ i : Fin (m + 1), (N i).rk Z := fun Z hZ ↦ by
    have hsum_eq : (∑ i : Fin (m + 1), (N i).rk Z) + (∑ i : Fin (m + 1), (B₁ \ X i).ncard) =
        ∑ i : Fin (m + 1), M.rk (Z ∪ (B₁ \ X i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hNi_rk_Z i hZ
    have hsub := rk_union_sdiff_iUnion_add_mul_le M Z B₁ m X hXdisj
    rw [hXcov, sdiff_self, union_empty, (hB₂.indep.subset hZ).rk_eq_ncard] at hsub
    have hrk_ZB₁ : M.rk (Z ∪ B₁) = M.rank := le_antisymm (M.rk_le_rank _)
      (hB₁.ncard_eq_rank ▸ hB₁.indep.rk_eq_ncard ▸ M.rk_mono subset_union_right)
    rw [hrk_ZB₁] at hsub; omega
  let M₁ : Matroid (Fin (m + 1) × α) := Matroid.sum' N
  have hM₁_E : M₁.E = univ ×ˢ B₂ := by ext ⟨i, b⟩; simp [M₁, N]
  have hE_fin : (univ ×ˢ B₂ : Set (Fin (m + 1) × α)).Finite := finite_univ.prod hB₂_fin
  have : M₁.Finite := ⟨hM₁_E ▸ hE_fin⟩
  let P_fib : α → Set (Fin (m + 1) × α) := fun b ↦ univ ×ˢ {b}
  have hP_fib : Pairwise (Disjoint on P_fib) := fun _ _ hne ↦ disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦
    hne ((mem_singleton_iff.mp h₁.2).symm.trans (mem_singleton_iff.mp h₂.2))
  have hcov_fib : univ ×ˢ B₂ ⊆ ⋃ b, P_fib b :=
    fun ⟨i, b⟩ _ ↦ mem_iUnion.mpr ⟨b, mem_univ i, mem_singleton b⟩
  let M₂ : Matroid (Fin (m + 1) × α) := partitionMatroid (univ ×ˢ B₂) P_fib (fun _ ↦ 1) hP_fib
  have hex_I : ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ I.ncard = B₂.ncard := by
    rw [exists_common_indep_ncard_eq_iff M₁ M₂ B₂.ncard]
    intro W hWE; rw [hM₁_E] at hWE ⊢
    let Z : Set α := {b ∈ B₂ | univ ×ˢ {b} ⊆ W}
    have hZB₂ : Z ⊆ B₂ := fun _ h ↦ h.1
    have hlb₁ : ∑ i : Fin (m + 1), (N i).rk Z ≤ M₁.rk W := by
      choose J hJ using fun i : Fin (m + 1) ↦ (N i).exists_isBasis' (Prod.mk i ⁻¹' W)
      let J_tot : Set (Fin (m + 1) × α) := ⋃ i, Prod.mk i '' J i
      have hJ_sub_W : J_tot ⊆ W := by rintro _ ⟨_, ⟨i, rfl⟩, _, hbJ, rfl⟩; exact (hJ i).subset hbJ
      have hJ_pre (i : Fin (m + 1)) : Prod.mk i ⁻¹' J_tot = J i := by ext b; simp [J_tot]
      have hJ_ind : M₁.Indep J_tot := sum'_indep_iff.mpr fun i ↦ (hJ_pre i) ▸ (hJ i).indep
      have hJ_card : J_tot.ncard = ∑ i : Fin (m + 1), (N i).rk (Prod.mk i ⁻¹' W) := by
        rw [ncard_iUnion_fin_eq (S := fun i ↦ Prod.mk i '' J i)
          (fun _ _ hne ↦ disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦
            hne (congrArg Prod.fst (h₁.trans h₂.symm)))
          (fun i ↦ (hE_fin.subset hWE).subset (by rintro _ ⟨_, hb, rfl⟩; exact (hJ i).subset hb))]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ncard_image_of_injective _ (Prod.mk_right_injective i), (hJ i).rk_eq_ncard]
      exact (Finset.sum_le_sum fun i _ ↦
        (N i).rk_mono fun b (hbZ : b ∈ Z) ↦ hbZ.2 ⟨mem_univ i, mem_singleton b⟩).trans
        (hJ_card ▸ hJ_ind.rk_eq_ncard ▸ M₁.rk_mono hJ_sub_W)
    have hlb₂ : (B₂ \ Z).ncard ≤ M₂.rk ((univ ×ˢ B₂) \ W) := by
      have hex_idx (b : ↑(B₂ \ Z)) : ∃ i : Fin (m + 1), (i, b.val) ∉ W := by
        by_contra! hall; exact b.property.2 ⟨b.property.1, by
          rintro ⟨i, y⟩ ⟨_, hy⟩; dsimp at hy; rw [mem_singleton_iff.mp hy]; exact hall i⟩
      choose idx hidx using hex_idx
      let K : Set (Fin (m + 1) × α) := range fun b : ↑(B₂ \ Z) ↦ (idx b, b.val)
      have hK_sub : K ⊆ (univ ×ˢ B₂) \ W := by
        rintro _ ⟨b, rfl⟩; exact ⟨⟨mem_univ _, b.property.1⟩, hidx b⟩
      have hK_ind : M₂.Indep K := by
        rw [partitionMatroid_indep_iff_of_subset hcov_fib]
        refine ⟨hK_sub.trans sdiff_subset, fun a ↦ ?_⟩; rw [Nat.cast_one, encard_le_one_iff]
        rintro _ _ ⟨⟨b₁, rfl⟩, _, ha₁⟩ ⟨⟨b₂, rfl⟩, _, ha₂⟩
        rw [Subtype.ext ((mem_singleton_iff.mp ha₁).trans (mem_singleton_iff.mp ha₂).symm)]
      have hK_card : K.ncard = (B₂ \ Z).ncard := by
        rw [ncard_range_of_injective (fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)),
          Nat.card_coe_set_eq]
      exact hK_card ▸ hK_ind.rk_eq_ncard ▸
        rk_mono_of_isRkFinite (M₂.isRkFinite_of_finite hE_fin.sdiff) hK_sub
    have := ncard_sdiff_add_ncard_of_subset hZB₂ hB₂_fin; have := hhall Z hZB₂; omega
  obtain ⟨I, hIM₁, hIM₂, hIcard⟩ := hex_I
  rw [sum'_indep_iff] at hIM₁; rw [partitionMatroid_indep_iff_of_subset hcov_fib] at hIM₂
  let Y : Fin (m + 1) → Set α := fun i ↦ Prod.mk i ⁻¹' I
  have hYi_sub (i : Fin (m + 1)) : Y i ⊆ B₂ := (restrict_indep_iff.mp (hIM₁ i)).2
  have hfib_le (b : α) : (I ∩ P_fib b).encard ≤ 1 := by simpa using hIM₂.2 b
  have hYdisj : Pairwise (Disjoint on Y) := fun i₁ i₂ hne ↦ disjoint_left.mpr fun b hb₁ hb₂ ↦
    hne (congrArg Prod.fst (encard_le_one_iff.mp (hfib_le b) (i₁, b) (i₂, b)
      ⟨hb₁, mem_univ i₁, mem_singleton b⟩ ⟨hb₂, mem_univ i₂, mem_singleton b⟩))
  have hYcov : ⋃ i, Y i = B₂ := by
    have himg : Prod.snd '' I = ⋃ i, Y i := by ext b; simp [Y]
    have hinj_snd : InjOn Prod.snd I := fun ⟨i₁, b₁⟩ h₁ ⟨i₂, b₂⟩ h₂ hsnd ↦ by
      dsimp at hsnd; subst hsnd
      exact encard_le_one_iff.mp (hfib_le b₁) (i₁, b₁) (i₂, b₁)
        ⟨h₁, mem_univ i₁, mem_singleton b₁⟩ ⟨h₂, mem_univ i₂, mem_singleton b₁⟩
    exact eq_of_subset_of_ncard_le (iUnion_subset hYi_sub)
      (by rw [← himg, hinj_snd.ncard_image, hIcard]) hB₂_fin
  have hsum_Y : ∑ i : Fin (m + 1), (Y i).ncard = B₁.ncard := by
    rw [hB₁.ncard_eq_ncard_of_isBase hB₂, ← hYcov]
    exact (ncard_iUnion_fin_eq hYdisj fun i ↦ hB₂_fin.subset (hYi_sub i)).symm
  have hYi_le_Xi (i : Fin (m + 1)) : (Y i).ncard ≤ (X i).ncard := by
    have := hNi_rk_Z i Subset.rfl
    have hrk_B₂ : M.rk (B₂ ∪ (B₁ \ X i)) = M.rank := le_antisymm (M.rk_le_rank _)
      (hB₂.ncard_eq_rank ▸ hB₂.indep.rk_eq_ncard ▸ M.rk_mono subset_union_left)
    have := ncard_sdiff_add_ncard_of_subset (hXi_sub i) hB₁_fin; have := hB₁.ncard_eq_rank
    have : (Y i).ncard ≤ (N i).rk B₂ := (hIM₁ i).rk_eq_ncard ▸ (N i).rk_mono (hYi_sub i)
    omega
  have hYi_eq_Xi (i : Fin (m + 1)) : (Y i).ncard = (X i).ncard := by
    by_contra hne_card
    have := Finset.sum_lt_sum (fun j _ ↦ hYi_le_Xi j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hYi_le_Xi i) hne_card⟩
    omega
  refine ⟨Y, hYdisj, hYcov, fun i ↦ ?_⟩
  obtain ⟨hdisj_u, hind_u⟩ :=
    (hB₁.indep.sdiff (X i)).contract_indep_iff.mp (restrict_indep_iff.mp (hIM₁ i)).1
  rw [union_comm] at hind_u; refine isBase_of_indep_of_rank_le hind_u ?_
  rw [ncard_union_eq hdisj_u.symm hB₁_fin.sdiff (hB₂_fin.subset (hYi_sub i)), hYi_eq_Xi i,
    ncard_sdiff_add_ncard_of_subset (hXi_sub i) hB₁_fin, hB₁.ncard_eq_rank]

/-- **Greene–Magnanti Partition Basis Exchange Theorem** (Greene–Magnanti, 1975). -/
theorem IsBase.exists_partition_exchange {ι : Type*} [Finite ι] {M : Matroid α}
    [M.RankFinite] {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    {X : ι → Set α} (hXdisj : Pairwise (Disjoint on X)) (hXcov : ⋃ i, X i = B₁) :
    ∃ Y : ι → Set α, Pairwise (Disjoint on Y) ∧ ⋃ i, Y i = B₂ ∧
      ∀ i, M.IsBase ((B₁ \ X i) ∪ Y i) := by
  obtain ⟨q, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hB₁_emp : B₁ = ∅ := by
      rw [← hXcov]; ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false]
      rintro ⟨i, _⟩; exact (eι i).elim0
    subst hB₁_emp
    have hB₂_emp : B₂ = ∅ := (hB₁.eq_of_subset_isBase hB₂ (empty_subset B₂)).symm
    subst hB₂_emp
    refine ⟨fun _ ↦ ∅, fun i _ _ ↦ (eι i).elim0, ?_, fun i ↦ (eι i).elim0⟩
    ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false]; rintro ⟨i, _⟩; exact (eι i).elim0
  · let E₀ : Set α := B₁ ∪ B₂
    have hE₀_sub : E₀ ⊆ M.E := union_subset hB₁.subset_ground hB₂.subset_ground
    let M₀ : Matroid α := M ↾ E₀
    have : M₀.Finite := ⟨hB₁.finite.union hB₂.finite⟩
    have hB₁_0 : M₀.IsBase B₁ := (isBase_restrict_iff hE₀_sub).mpr <|
      hB₁.indep.isBasis_of_subset_of_subset_closure subset_union_left
        (by rw [hB₁.closure_eq]; exact hE₀_sub)
    have hB₂_0 : M₀.IsBase B₂ := (isBase_restrict_iff hE₀_sub).mpr <|
      hB₂.indep.isBasis_of_subset_of_subset_closure subset_union_right
        (by rw [hB₂.closure_eq]; exact hE₀_sub)
    let X' : Fin q → Set α := fun j ↦ X (eι.symm j)
    have hX'cov : ⋃ j, X' j = B₁ := by
      rw [← hXcov]; ext x; simp only [X', mem_iUnion]
      exact ⟨fun ⟨j, hx⟩ ↦ ⟨eι.symm j, hx⟩, fun ⟨i, hx⟩ ↦ ⟨eι i, by simpa using hx⟩⟩
    obtain ⟨Y', hY'disj, hY'cov, hY'base⟩ := exists_partition_exchange_fin_finite hq hB₁_0 hB₂_0
      (fun _ _ hne ↦ hXdisj (eι.symm.injective.ne hne)) hX'cov
    refine ⟨fun i ↦ Y' (eι i), fun _ _ hne ↦ hY'disj (eι.injective.ne hne), ?_, fun i ↦ ?_⟩
    · rw [← hY'cov]; ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨i, hx⟩ ↦ ⟨eι i, hx⟩, fun ⟨j, hx⟩ ↦ ⟨eι.symm j, by simpa using hx⟩⟩
    · have hbase₀ : M₀.IsBase ((B₁ \ X i) ∪ Y' (eι i)) := by simpa [X'] using hY'base (eι i)
      exact isBase_of_indep_of_rank_le ((isBase_restrict_iff hE₀_sub).mp hbase₀).indep
        (by rw [hbase₀.ncard_eq_ncard_of_isBase hB₁_0, hB₁.ncard_eq_rank])

/-- **Greene–Brylawski Symmetric Subset Basis Exchange Corollary**. -/
theorem IsBase.exists_subset_exchange {M : Matroid α} [M.RankFinite] {B₁ B₂ X : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hX : X ⊆ B₁) :
    ∃ Y ⊆ B₂, M.IsBase ((B₁ \ X) ∪ Y) ∧ M.IsBase (X ∪ (B₂ \ Y)) := by
  let P : Bool → Set α | true => X | false => B₁ \ X
  have hPdisj : Pairwise (Disjoint on P) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂
    exacts [(hne rfl).elim, disjoint_sdiff_left, disjoint_sdiff_right, (hne rfl).elim]
  have hPcov : ⋃ b, P b = B₁ := by
    ext x; simp only [mem_iUnion, Bool.exists_bool, P]
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) fun h₂ ↦ hX h₂,
      fun hxB ↦ (em (x ∈ X)).elim Or.inr fun hxX ↦ Or.inl ⟨hxB, hxX⟩⟩
  obtain ⟨Q, hQdisj, hQcov, hQbase⟩ := hB₁.exists_partition_exchange hB₂ hPdisj hPcov
  have hQf_eq : Q false = B₂ \ Q true := by
    ext x; have hunion : Q false ∪ Q true = B₂ := by rw [← hQcov]; ext z; simp [Bool.exists_bool]
    exact ⟨fun hxf ↦ ⟨hunion ▸ Or.inl hxf, fun hxt ↦ (hQdisj (by decide)).le_bot ⟨hxf, hxt⟩⟩,
      fun ⟨hxB₂, hnot_t⟩ ↦ (hunion ▸ hxB₂).resolve_right hnot_t⟩
  refine ⟨Q true, hQcov ▸ subset_iUnion Q true, hQbase true, ?_⟩
  have hf := hQbase false; dsimp only [P] at hf; rwa [sdiff_sdiff_cancel_left hX, hQf_eq] at hf

end GreeneMagnanti

/-! ### 5. Bérczi–Schwarcz–Yamaguchi Partition-Reduction Conjecture -/

section BercziSchwarczYamaguchiConjecture

/-- **Bérczi–Schwarcz–Yamaguchi Partition-Reduction Conjecture** (Bérczi–Schwarcz–Yamaguchi,
2019): every finite `k`-colorable matroid `M` admits a `(2 * k)`-colorable partition-matroid
reduction `N` (arXiv:1911.10485). -/
def BercziSchwarczYamaguchiPartitionReductionConjecture : Prop :=
  ∀ ⦃α : Type⦄ (M : Matroid α) [M.Finite] (k : ℕ), M.Colorable k →
    ∃ N : Matroid α, N.IsReduction M ∧ N.IsPartitionMatroid ∧ N.Colorable (2 * k)

/-- Definitional expansion of `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`. -/
lemma bercziSchwarczYamaguchiPartitionReductionConjecture_def :
    BercziSchwarczYamaguchiPartitionReductionConjecture =
      (∀ ⦃α : Type⦄ (M : Matroid α) [M.Finite] (k : ℕ), M.Colorable k →
        ∃ N : Matroid α, N.IsReduction M ∧ N.IsPartitionMatroid ∧ N.Colorable (2 * k)) := rfl

/-- Unfolding equivalence for `Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`. -/
@[simp, grind =] theorem bercziSchwarczYamaguchiPartitionReductionConjecture_iff :
    BercziSchwarczYamaguchiPartitionReductionConjecture ↔
      ∀ ⦃α : Type⦄ (M : Matroid α) [M.Finite] (k : ℕ), M.Colorable k →
        ∃ N : Matroid α, N.IsReduction M ∧ N.IsPartitionMatroid ∧ N.Colorable (2 * k) := Iff.rfl

/-- Equivalent unit-capacity formulation of
`Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture`. -/
theorem bercziSchwarczYamaguchiPartitionReductionConjecture_iff_isUnitPartitionMatroid :
    BercziSchwarczYamaguchiPartitionReductionConjecture ↔
      ∀ ⦃α : Type⦄ (M : Matroid α) [M.Finite] (k : ℕ), M.Colorable k →
        ∃ N : Matroid α, N.IsReduction M ∧ N.IsUnitPartitionMatroid ∧ N.Colorable (2 * k) := by
  rw [bercziSchwarczYamaguchiPartitionReductionConjecture_iff]
  refine ⟨fun h α M _ k hcol ↦ ?_, fun h α M _ k hcol ↦ ?_⟩
  · obtain ⟨N₀, hr₀, hP₀, hcol₀⟩ := h M k hcol
    have : N₀.Finite := ⟨hr₀.1 ▸ M.ground_finite⟩
    obtain ⟨N, hr₁, hU, hcol₁⟩ := hP₀.exists_isUnitPartitionMatroid_reduction hcol₀
    exact ⟨N, hr₁.trans hr₀, hU, hcol₁⟩
  · obtain ⟨N, hr, hU, hcolN⟩ := h M k hcol; exact ⟨N, hr, hU.isPartitionMatroid, hcolN⟩

/-- Conditional common list-coloring bound under
`BercziSchwarczYamaguchiPartitionReductionConjecture` via Galvin's theorem. -/
theorem BercziSchwarczYamaguchiPartitionReductionConjecture.isCommonChoosable
    (hConj : BercziSchwarczYamaguchiPartitionReductionConjecture) {α : Type}
    {M₁ M₂ : Matroid α} [M₁.Finite] {k₁ k₂ : ℕ} (hE : M₁.E = M₂.E)
    (hcol₁ : M₁.Colorable k₁) (hcol₂ : M₂.Colorable k₂) :
    M₁.IsCommonChoosable M₂ (2 * max k₁ k₂) := by
  have hU_conj :=
    bercziSchwarczYamaguchiPartitionReductionConjecture_iff_isUnitPartitionMatroid.mp hConj
  have : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
  obtain ⟨N₁, hr₁, hU₁, hcolN₁⟩ := hU_conj M₁ k₁ hcol₁
  obtain ⟨N₂, hr₂, hU₂, hcolN₂⟩ := hU_conj M₂ k₂ hcol₂
  have : N₁.Finite := ⟨hr₁.1 ▸ M₁.ground_finite⟩
  rw [← Nat.mul_max_mul_left 2 k₁ k₂]
  exact isCommonChoosable_of_isReduction hr₁ hr₂
    (hU₁.isCommonChoosable_of_colorable hU₂ (hr₁.1.trans (hE.trans hr₂.1.symm)) hcolN₁ hcolN₂)

/-- Conditional common list-chromatic bound under
`BercziSchwarczYamaguchiPartitionReductionConjecture`. -/
theorem BercziSchwarczYamaguchiPartitionReductionConjecture.commonListChromaticNumber_le_two_mul
    (hConj : BercziSchwarczYamaguchiPartitionReductionConjecture) {α : Type}
    (M₁ M₂ : Matroid α) [M₁.Finite] :
    M₁.commonListChromaticNumber M₂ ≤ 2 * M₁.commonChromaticNumber M₂ := by
  by_cases htop : M₁.commonChromaticNumber M₂ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp htop
    have hcom : M₁.CommonColorable M₂ k :=
      (commonChromaticNumber_le_iff_commonColorable M₁ M₂).mp (by rw [← hk_eq])
    have hch := hConj.isCommonChoosable hcom.1 hcom.colorable_left hcom.colorable_right
    rw [max_self] at hch
    calc M₁.commonListChromaticNumber M₂
        ≤ ((2 * k : ℕ) : ℕ∞) := hch.commonListChromaticNumber_le
      _ = 2 * (k : ℕ∞) := by push_cast; rfl
      _ = 2 * M₁.commonChromaticNumber M₂ := by rw [hk_eq]

/-- Unconditionally proved graphic special case of
`BercziSchwarczYamaguchiPartitionReductionConjecture`. -/
theorem IsGraphic.exists_isPartitionMatroid_reduction_two_mul {α : Type*} {M : Matroid α}
    [M.Finite] {k : ℕ} (hG : M.IsGraphic) (hcol : M.Colorable k) :
    ∃ N : Matroid α, N.IsReduction M ∧ N.IsPartitionMatroid ∧ N.Colorable (2 * k) := by
  obtain ⟨N, hr, hU, hcolN⟩ := hG.exists_isUnitPartitionMatroid_reduction hcol
  exact ⟨N, hr, hU.isPartitionMatroid, hcolN.mono (Nat.sub_le (2 * k) 1)⟩

end BercziSchwarczYamaguchiConjecture

end Matroid
