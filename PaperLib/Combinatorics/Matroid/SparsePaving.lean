module

public import PaperLib.Combinatorics.Matroid.Paving
public import Mathlib.Combinatorics.Matroid.Minor.Order

/-!
# Paving Minor Closure and Sparse Paving Matroids

This module establishes contraction and minor closure of finite-rank paving matroids, the
equivalence between simplicity and pavingness in rank `3`, and the theory of sparse paving
matroids (`Matroid.IsSparsePaving`), defined as matroids `M` such that both `M` and its dual `M✶`
are paving.

## Main declarations
- `Matroid.IsPaving.contract_of_isRkFinite`, `Matroid.IsPaving.contract`,
  `Matroid.IsPaving.minor`, `Matroid.Simple.isPaving_of_eRank_le_three`,
  `Matroid.Simple.isPaving_of_rank_le_three`, `Matroid.IsPaving.simple_of_three_le_eRank`,
  `Matroid.IsPaving.simple_of_three_le_rank`:
  contraction and minor permanence of paving matroids and rank-`3` simplicity equivalence.
- `Matroid.IsSparsePaving`, `Matroid.isSparsePaving_def`, `Matroid.isSparsePaving_iff`,
  `Matroid.IsSparsePaving.isPaving`, `Matroid.IsSparsePaving.dual_isPaving`,
  `Matroid.IsSparsePaving.dual`, `Matroid.isSparsePaving_dual_iff`, `Matroid.IsSparsePaving.iso`:
  sparse paving matroids, self-duality, and isomorphism invariance.
- `Matroid.isSparsePaving_unifOn`, `Matroid.isSparsePaving_unif`, `Matroid.IsSparsePaving.delete`,
  `Matroid.IsSparsePaving.contract`, `Matroid.IsSparsePaving.restrict`,
  `Matroid.IsSparsePaving.minor`:
  sparse pavingness of uniform matroids and minor permanence.
- `Matroid.IsPaving.dual_isPaving_iff_forall_isCircuit_ncard_inter`,
  `Matroid.isSparsePaving_iff_forall_isCircuit_ncard_inter`:
  finite circuit-intersection characterization of dual pavingness and sparse pavingness.
- `Matroid.isSparsePaving_unif_two_four`, `Matroid.exists_isPaving_and_not_dual_isPaving`:
  positive $U_{2,4}$ witness and a rank-`3` loopless paving matroid on `Fin 5` whose dual is not
  paving.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

section PavingMinorAndSimple

variable {α : Type*} {M N : Matroid α} {C : Set α}

/-- Contracting a rank-finite set `C` from a paving matroid `M` yields a paving matroid `M ／ C`. -/
theorem IsPaving.contract_of_isRkFinite (hP : M.IsPaving) (hC : M.IsRkFinite C) :
    (M ／ C).IsPaving := by
  rw [isPaving_iff_forall_indep]
  intro I hIE hlt
  rw [contract_ground] at hIE
  obtain ⟨J, hJ⟩ := M.exists_isBasis' C
  have hJC : J.encard = M.eRk C := hJ.encard_eq_eRk
  have hne_top : M.eRk C ≠ ⊤ := hC.eRk_lt_top.ne
  have hrk_add : (M ／ C).eRank + M.eRk C ≤ M.eRank := by
    rw [← eRk_ground, contract_eRk_add_eRk]
    exact M.eRk_le_eRank _
  have hIJ_lt : (I ∪ J).encard < M.eRank := by
    calc
      (I ∪ J).encard ≤ I.encard + J.encard := encard_union_le I J
      _ = I.encard + M.eRk C := by rw [hJC]
      _ < (M ／ C).eRank + M.eRk C := WithTop.add_lt_add_right hne_top hlt
      _ ≤ M.eRank := hrk_add
  have hIJ_sub : I ∪ J ⊆ M.E := union_subset (hIE.trans sdiff_subset) hJ.indep.subset_ground
  have hdj : Disjoint C I := disjoint_sdiff_right.mono_right hIE
  exact hJ.contract_indep_iff.mpr ⟨hP.indep_of_encard_lt_eRank hIJ_sub hIJ_lt, hdj⟩

/-- Contracting any subset `C` from a finite-rank paving matroid `M` yields a paving matroid. -/
theorem IsPaving.contract [RankFinite M] (hP : M.IsPaving) (C : Set α) : (M ／ C).IsPaving :=
  hP.contract_of_isRkFinite (M.isRkFinite_set C)

/-- Every minor `N ≤m M` of a finite-rank paving matroid `M` is paving. -/
theorem IsPaving.minor [RankFinite M] (hP : M.IsPaving) (hNM : N ≤m M) : N.IsPaving := by
  obtain ⟨C, D, rfl⟩ := hNM
  exact (hP.contract C).delete D

/-- Every simple matroid of extended rank at most `3` is paving. -/
theorem Simple.isPaving_of_eRank_le_three [M.Simple] (hr : M.eRank ≤ 3) : M.IsPaving :=
  fun _ hC ↦ hr.trans hC.three_le_encard

/-- Every finite-rank simple matroid of rank at most `3` is paving. -/
theorem Simple.isPaving_of_rank_le_three [RankFinite M] [M.Simple] (hr : M.rank ≤ 3) :
    M.IsPaving := by
  refine Simple.isPaving_of_eRank_le_three ?_
  rw [← M.cast_rank_eq]
  exact_mod_cast hr

/-- Every paving matroid of extended rank at least `3` is simple. -/
theorem IsPaving.simple_of_three_le_eRank (hP : M.IsPaving) (hr : 3 ≤ M.eRank) : M.Simple :=
  ⟨fun _ hIE hcard ↦ hP.indep_of_encard_lt_eRank hIE (lt_of_le_of_lt hcard
    (lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hr))⟩

/-- Every finite-rank paving matroid of rank at least `3` is simple. -/
theorem IsPaving.simple_of_three_le_rank [RankFinite M] (hP : M.IsPaving) (hr : 3 ≤ M.rank) :
    M.Simple := by
  refine hP.simple_of_three_le_eRank ?_
  rw [← M.cast_rank_eq]
  exact_mod_cast hr

end PavingMinorAndSimple

section IsSparsePaving

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {E C D S : Set α}

/-- A matroid `M` is *sparse paving* if both `M` and its dual `M✶` are paving. -/
def IsSparsePaving (M : Matroid α) : Prop :=
  M.IsPaving ∧ M✶.IsPaving

/-- Unfolded definition of `Matroid.IsSparsePaving`. -/
lemma isSparsePaving_def (M : Matroid α) :
    M.IsSparsePaving ↔ M.IsPaving ∧ M✶.IsPaving := Iff.rfl

/-- Characterization of `Matroid.IsSparsePaving`. -/
lemma isSparsePaving_iff :
    M.IsSparsePaving ↔ M.IsPaving ∧ M✶.IsPaving := Iff.rfl

/-- A sparse paving matroid `M` is paving. -/
lemma IsSparsePaving.isPaving (hSP : M.IsSparsePaving) : M.IsPaving := hSP.1

/-- The dual `M✶` of a sparse paving matroid `M` is paving. -/
lemma IsSparsePaving.dual_isPaving (hSP : M.IsSparsePaving) : M✶.IsPaving := hSP.2

/-- The dual of a sparse paving matroid is sparse paving. -/
lemma IsSparsePaving.dual (hSP : M.IsSparsePaving) : M✶.IsSparsePaving :=
  ⟨hSP.2, by simpa using hSP.1⟩

/-- A matroid `M✶` is sparse paving if and only if `M` is sparse paving. -/
@[simp] theorem isSparsePaving_dual_iff : M✶.IsSparsePaving ↔ M.IsSparsePaving :=
  ⟨fun h ↦ by simpa using h.dual, IsSparsePaving.dual⟩

/-- Sparse pavingness is preserved across bundled matroid isomorphisms. -/
lemma IsSparsePaving.iso (hSP : M.IsSparsePaving) (φ : M.Iso N) : N.IsSparsePaving :=
  ⟨hSP.1.iso φ, hSP.2.iso φ.dual⟩

/-- Every finite uniform matroid `unifOn E k` is sparse paving. -/
theorem isSparsePaving_unifOn (hE : E.Finite) (k : ℕ) : (unifOn E k).IsSparsePaving := by
  refine ⟨isPaving_unifOn E k, ?_⟩
  rcases le_or_gt k E.ncard with hk | hk
  · rw [unifOn_dual_eq hE hk]
    exact isPaving_unifOn E (E.ncard - k)
  · have hle : E.encard ≤ k := by
      rw [← hE.cast_ncard_eq]
      exact_mod_cast hk.le
    rw [unifOn_eq_freeOn hle, freeOn_dual_eq, ← unifOn_zero]
    exact isPaving_unifOn E 0

/-- Every canonical uniform matroid `unif k n` is sparse paving. -/
theorem isSparsePaving_unif (k n : ℕ) : (unif k n).IsSparsePaving := by
  rw [unif_def]
  exact isSparsePaving_unifOn finite_univ k

/-- Deleting any subset `D` from a sparse paving matroid with finite-rank dual yields a sparse
paving matroid. -/
lemma IsSparsePaving.delete [RankFinite M✶] (hSP : M.IsSparsePaving) (D : Set α) :
    (M ＼ D).IsSparsePaving :=
  ⟨hSP.isPaving.delete D, by rw [dual_delete]; exact hSP.dual_isPaving.contract D⟩

/-- Contracting any subset `C` from a finite-rank sparse paving matroid yields a sparse paving
matroid. -/
lemma IsSparsePaving.contract [RankFinite M] (hSP : M.IsSparsePaving) (C : Set α) :
    (M ／ C).IsSparsePaving :=
  ⟨hSP.isPaving.contract C, by rw [dual_contract]; exact hSP.dual_isPaving.delete C⟩

/-- Restricting a sparse paving matroid with finite-rank dual to any subset `S ⊆ M.E` yields a
sparse paving matroid. -/
lemma IsSparsePaving.restrict [RankFinite M✶] (hSP : M.IsSparsePaving) (hSE : S ⊆ M.E) :
    (M ↾ S).IsSparsePaving := by
  rw [← delete_compl hSE]
  exact hSP.delete (M.E \ S)

/-- Every minor `N ≤m M` of a finite sparse paving matroid `M` is sparse paving. -/
theorem IsSparsePaving.minor {N : Matroid α} [M.Finite] (hSP : M.IsSparsePaving) (hNM : N ≤m M) :
    N.IsSparsePaving := by
  obtain ⟨C, D, rfl⟩ := hNM
  exact (hSP.contract C).delete D

/-- **Circuit-Intersection Characterization of Dual Pavingness**: for a finite paving matroid `M`,
the dual `M✶` is paving if and only if every two distinct circuits `C₁ ≠ C₂` of cardinality `M.rank`
satisfy `(C₁ ∩ C₂).ncard + 2 ≤ M.rank`. -/
theorem IsPaving.dual_isPaving_iff_forall_isCircuit_ncard_inter [M.Finite] (hP : M.IsPaving) :
    M✶.IsPaving ↔ ∀ C₁ C₂, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      C₁.ncard = M.rank → C₂.ncard = M.rank → (C₁ ∩ C₂).ncard + 2 ≤ M.rank := by
  constructor
  · intro hD C₁ C₂ hC₁ hC₂ hne hc₁ hc₂
    obtain ⟨hH₁, -, -⟩ := hP.isHyperplane_closure_of_dep_finite hC₁.dep hc₁
    obtain ⟨hH₂, -, -⟩ := hP.isHyperplane_closure_of_dep_finite hC₂.dep hc₂
    by_cases hHeq : M.closure C₁ = M.closure C₂
    · set H := M.closure C₁
      have hC₁H : C₁ ⊆ H := M.subset_closure C₁ hC₁.subset_ground
      have hC₂H : C₂ ⊆ H := hHeq ▸ M.subset_closure C₂ hC₂.subset_ground
      have hHfin : H.Finite := M.set_finite H (M.closure_subset_ground C₁)
      have hC₁fin : C₁.Finite := M.set_finite C₁ hC₁.subset_ground
      have hC₂fin : C₂.Finite := M.set_finite C₂ hC₂.subset_ground
      have hlt : M.rank < H.ncard := by
        refine lt_of_not_ge fun hle ↦ hne ?_
        have hEq1 : C₁ = H := eq_of_subset_of_ncard_le hC₁H (by omega) hHfin
        exact (eq_of_subset_of_ncard_le (hC₂H.trans_eq hEq1.symm) (by omega) hC₁fin).symm
      have hK : M✶.IsCircuit (M.E \ H) := (isHyperplane_iff_compl_isCocircuit.mp hH₁).1
      have hK_ge : M✶.rank ≤ (M.E \ H).ncard :=
        (isPaving_iff_forall_ncard_ge_rank.mp hD) (M.E \ H) hK
      have hsum : (M.E \ H).ncard + H.ncard = M.E.ncard := by
        rw [← ncard_union_eq disjoint_sdiff_left M.ground_finite.sdiff hHfin,
          sdiff_union_self, union_eq_self_of_subset_right hH₁.subset_ground]
      have hrank_sum := M.rank_add_dual_rank
      omega
    · have hinter := hP.ncard_inter_le_rank_sub_two hH₁ hH₂ hHeq
      have hsub : C₁ ∩ C₂ ⊆ M.closure C₁ ∩ M.closure C₂ :=
        inter_subset_inter (M.subset_closure C₁ hC₁.subset_ground)
          (M.subset_closure C₂ hC₂.subset_ground)
      have hfin : (M.closure C₁ ∩ M.closure C₂).Finite :=
        (M.set_finite _ (M.closure_subset_ground C₁)).inter_of_left _
      have hle : (C₁ ∩ C₂).ncard ≤ (M.closure C₁ ∩ M.closure C₂).ncard :=
        ncard_le_ncard hsub hfin
      omega
  · intro hinter
    rw [isPaving_iff_forall_ncard_ge_rank]
    intro K hK
    by_contra! hlt
    have hKc : M.IsCocircuit K := hK
    obtain ⟨hH, hKE⟩ := isCocircuit_iff_compl_isHyperplane.mp hKc
    set H := M.E \ K
    have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    have hHfin : H.Finite := M.set_finite H hH.subset_ground
    have hKfin : K.Finite := M.set_finite K hKE
    have hsum : H.ncard + K.ncard = M.E.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_left hHfin hKfin,
        sdiff_union_self, union_eq_self_of_subset_right hKE]
    have hrank_sum := M.rank_add_dual_rank
    have hH_gt : M.rank < H.ncard := by omega
    obtain ⟨I, hI⟩ := M.exists_isBasis H
    have hIfin : I.Finite := hHfin.subset hI.subset
    have hIcard : I.ncard = M.rk H := hI.rk_eq_ncard.symm
    have hsdiff_fin : (H \ I).Finite := hHfin.sdiff
    have hsdiff_sum : (H \ I).ncard + I.ncard = H.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_left hsdiff_fin hIfin,
        sdiff_union_self, union_eq_self_of_subset_right hI.subset]
    have h2_le : 2 ≤ (H \ I).ncard := by omega
    obtain ⟨x, y, hx, hy, hxy⟩ := (one_lt_ncard_iff hsdiff_fin).mp (by omega)
    set C₁ := M.fundCircuit x I
    set C₂ := M.fundCircuit y I
    have hC₁ : M.IsCircuit C₁ := hI.indep.fundCircuit_isCircuit (hI.subset_closure hx.1) hx.2
    have hC₂ : M.IsCircuit C₂ := hI.indep.fundCircuit_isCircuit (hI.subset_closure hy.1) hy.2
    have hC₁_ge : M.rank ≤ C₁.ncard := (isPaving_iff_forall_ncard_ge_rank.mp hP) C₁ hC₁
    have hC₂_ge : M.rank ≤ C₂.ncard := (isPaving_iff_forall_ncard_ge_rank.mp hP) C₂ hC₂
    have hxI_fin : (insert x I).Finite := hIfin.insert x
    have hyI_fin : (insert y I).Finite := hIfin.insert y
    have hxI_card : (insert x I).ncard = M.rank := by
      rw [ncard_insert_of_notMem hx.2 hIfin, hIcard, hrkH]
    have hyI_card : (insert y I).Finite ∧ (insert y I).ncard = M.rank :=
      ⟨hyI_fin, by rw [ncard_insert_of_notMem hy.2 hIfin, hIcard, hrkH]⟩
    have hC₁_eq : C₁ = insert x I :=
      eq_of_subset_of_ncard_le (M.fundCircuit_subset_insert x I) (by omega) hxI_fin
    have hC₂_eq : C₂ = insert y I :=
      eq_of_subset_of_ncard_le (M.fundCircuit_subset_insert y I) (by omega) hyI_card.1
    have hCne : C₁ ≠ C₂ := by
      intro hEq
      have hxC₂ : x ∈ C₂ := hEq ▸ hC₁_eq ▸ mem_insert x I
      rw [hC₂_eq, mem_insert_iff] at hxC₂
      exact hxC₂.elim hxy hx.2
    have hC₁_card : C₁.ncard = M.rank := by rw [hC₁_eq, hxI_card]
    have hC₂_card : C₂.ncard = M.rank := by rw [hC₂_eq, hyI_card.2]
    have hbound := hinter C₁ C₂ hC₁ hC₂ hCne hC₁_card hC₂_card
    have hI_sub : I ⊆ C₁ ∩ C₂ := subset_inter (hC₁_eq ▸ subset_insert x I)
      (hC₂_eq ▸ subset_insert y I)
    have hCinter_fin : (C₁ ∩ C₂).Finite := (M.set_finite C₁ hC₁.subset_ground).inter_of_left _
    have hIle : I.ncard ≤ (C₁ ∩ C₂).ncard := ncard_le_ncard hI_sub hCinter_fin
    omega

/-- Finite circuit-intersection characterization of sparse paving matroids. -/
theorem isSparsePaving_iff_forall_isCircuit_ncard_inter [M.Finite] :
    M.IsSparsePaving ↔ M.IsPaving ∧ ∀ C₁ C₂, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      C₁.ncard = M.rank → C₂.ncard = M.rank → (C₁ ∩ C₂).ncard + 2 ≤ M.rank :=
  ⟨fun hSP ↦ ⟨hSP.isPaving,
      (hSP.isPaving.dual_isPaving_iff_forall_isCircuit_ncard_inter).mp hSP.dual_isPaving⟩,
    fun ⟨hP, hinter⟩ ↦ ⟨hP,
      (hP.dual_isPaving_iff_forall_isCircuit_ncard_inter).mpr hinter⟩⟩

/-- Positive benchmark witness: the four-point line `unif 2 4` ($U_{2,4}$) is sparse paving. -/
theorem isSparsePaving_unif_two_four : (unif 2 4).IsSparsePaving :=
  isSparsePaving_unif 2 4

/-- Separation witness on `Fin 5`: there exists a finite nonempty loopless rank-`3` paving matroid
whose dual is not paving (and hence not sparse paving). -/
theorem exists_isPaving_and_not_dual_isPaving :
    ∃ M : Matroid (Fin 5),
      M.Finite ∧ M.Nonempty ∧ M.Loopless ∧ M.rank = 3 ∧ M.IsPaving ∧ ¬ M✶.IsPaving := by
  let A : Set (Fin 5) := {0, 1, 2, 3}
  let B : Set (Fin 5) := {4}
  have hdj : Disjoint (unifOn A 2).E (freeOn B).E := by
    rw [unifOn_ground, freeOn_ground, disjoint_singleton_right]
    decide
  let M : Matroid (Fin 5) := (unifOn A 2).disjointSum (freeOn B) hdj
  have hAcard : A.ncard = 4 := by
    rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
      ncard_insert_of_notMem (by decide), ncard_singleton]
  have heRank : M.eRank = 3 := by
    rw [disjointSum_eRank, unifOn_eRank_eq, eRank_freeOn, ← (Set.toFinite A).cast_ncard_eq,
      hAcard, encard_singleton]
    rfl
  have hrank : M.rank = 3 := by rw [rank_def, heRank]; rfl
  have hsimple : M.Simple := by
    refine ⟨fun I hIE hle ↦ ?_⟩
    rw [disjointSum_ground_eq, unifOn_ground, freeOn_ground] at hIE
    rw [disjointSum_indep_iff, unifOn_ground, freeOn_ground, unifOn_indep_iff, freeOn_indep_iff]
    refine ⟨⟨inter_subset_right, (encard_mono inter_subset_left).trans hle⟩,
      inter_subset_right, hIE⟩
  have hP : M.IsPaving := Simple.isPaving_of_eRank_le_three (by rw [heRank])
  have hne : M.Nonempty := ⟨⟨4, by rw [disjointSum_ground_eq, freeOn_ground]; exact Or.inr rfl⟩⟩
  have hD_rank : M✶.rank = 2 := by
    have hM_ncard : M.E.ncard = 5 := by
      have hME : M.E = univ := by
        rw [disjointSum_ground_eq, unifOn_ground, freeOn_ground]
        ext x
        have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
          rcases x with ⟨k, hk⟩
          omega
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [A, B]
      rw [hME]
      simp
    have hsum := M.rank_add_dual_rank
    omega
  have hD_loop : M✶.IsLoop 4 := by
    refine IsColoop.dual_isLoop (isColoop_iff_forall_mem_isBase.mpr fun B' hB' ↦ ?_)
    rw [disjointSum_isBase_iff, freeOn_ground, freeOn_isBase_iff] at hB'
    have h4 : (4 : Fin 5) ∈ B' ∩ B := by rw [hB'.2.1]; rfl
    exact h4.1
  refine ⟨M, inferInstance, hne, inferInstance, hrank, hP, fun hDP ↦ ?_⟩
  have hle := hDP.rank_le_one_of_isLoop hD_loop
  omega

end IsSparsePaving

end Matroid
