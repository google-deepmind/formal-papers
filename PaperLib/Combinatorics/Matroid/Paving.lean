module

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Flat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Paving Matroids and Fundamental-Graph Connected Minors

This module develops paving matroids, their dependent-hyperplane and rank characterizations,
disconnected/boundary-rank classifications, and the fundamental bipartite graph of a matroid with
respect to a base together with Oxley's connectedness criterion and nested connected minor chains:

## Main declarations
- `Matroid.IsPaving`, `Matroid.isPaving_def`, `Matroid.isPaving_iff_forall_indep`,
  `Matroid.isPaving_iff_forall_ncard_ge_rank`, `Matroid.isPaving_unifOn`, `Matroid.isPaving_unif`,
  `Matroid.IsPaving.iso`, `Matroid.IsPaving.delete_coloop`, `Matroid.IsPaving.delete_loop`,
  `Matroid.IsPaving.restrict`, `Matroid.IsPaving.delete`,
  `Matroid.IsPaving.restrict_of_isSeparator`, `Matroid.IsPaving.rank_le_one_of_isLoop`,
  `Matroid.exists_isPaving_and_not_isPaving`:
  paving matroids and basic invariance/witness API.
- `Matroid.IsPaving.isHyperplane_closure_of_dep`,
  `Matroid.IsPaving.isHyperplane_closure_of_dep_finite`,
  `Matroid.IsPaving.dep_iff_exists_isHyperplane`,
  `Matroid.IsPaving.isBase_iff_forall_isHyperplane`, `Matroid.IsPaving.ncard_inter_le_rank_sub_two`,
  `Matroid.IsPaving.rk_eq_of_isPaving`:
  dependent hyperplanes, pairwise intersection bound, and exact rank formula for paving matroids.
- `Matroid.eq_unifOn_of_loopless_rank_eq_one`, `Matroid.eq_unifOn_of_coloopless_rank_eq_sub_one`,
  `Matroid.IsPaving.eq_disjointSum_unif_of_not_connected`:
  boundary-rank uniform characterizations and disconnected loopless/coloopless paving decomposition.
- `Matroid.fundamentalGraph`, `Matroid.connected_iff_fundamentalGraph_connected`,
  `Matroid.connected_minor_of_connected_induced`, `Matroid.exists_nested_connected_chain`:
  the fundamental bipartite graph of `(M, B)`, Oxley's fundamental-graph connectedness criterion,
  induced connected minors, and strictly nested connected minor chains.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Paving Matroids -/

section IsPaving

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {C I : Set α} {e : α}

/-- A matroid `M` is *paving* if every circuit `C` of `M` has extended cardinality at least
`M.eRank`. -/
def IsPaving (M : Matroid α) : Prop :=
  ∀ C, M.IsCircuit C → M.eRank ≤ C.encard

/-- Unfolded definition of `Matroid.IsPaving`. -/
lemma isPaving_def (M : Matroid α) :
    M.IsPaving ↔ ∀ C, M.IsCircuit C → M.eRank ≤ C.encard := Iff.rfl

/-- A matroid `M` is paving if and only if every subset `I ⊆ M.E` of extended cardinality strictly
less than `M.eRank` is independent in `M`. -/
theorem isPaving_iff_forall_indep :
    M.IsPaving ↔ ∀ I ⊆ M.E, I.encard < M.eRank → M.Indep I := by
  refine ⟨fun hP I hIE hlt ↦ by_contra fun hnot ↦ ?_, fun hI C hC ↦ le_of_not_gt fun hlt ↦ ?_⟩
  · obtain ⟨C, hCI, hC⟩ := ((not_indep_iff hIE).mp hnot).exists_isCircuit_subset
    exact (hP C hC).not_gt ((encard_mono hCI).trans_lt hlt)
  · exact hC.not_indep (hI C hC.subset_ground hlt)

/-- In a paving matroid `M`, every subset `I ⊆ M.E` with `I.encard < M.eRank` is independent. -/
lemma IsPaving.indep_of_encard_lt_eRank (hP : M.IsPaving) (hIE : I ⊆ M.E)
    (hlt : I.encard < M.eRank) : M.Indep I :=
  isPaving_iff_forall_indep.mp hP I hIE hlt

/-- In a finite-rank paving matroid `M`, every finite subset `I ⊆ M.E` with `I.ncard < M.rank` is
independent. -/
lemma IsPaving.indep_of_ncard_lt_rank [RankFinite M] (hP : M.IsPaving) (hIE : I ⊆ M.E)
    (hIfin : I.Finite) (hlt : I.ncard < M.rank) : M.Indep I := by
  refine hP.indep_of_encard_lt_eRank hIE ?_
  rw [← hIfin.cast_ncard_eq, ← M.cast_rank_eq]
  exact_mod_cast hlt

/-- Finite-rank cardinality characterization of paving matroids: in a finite-rank matroid `M`,
`M.IsPaving` holds if and only if every circuit `C` of `M` satisfies `M.rank ≤ C.ncard`. -/
theorem isPaving_iff_forall_ncard_ge_rank [RankFinite M] :
    M.IsPaving ↔ ∀ C, M.IsCircuit C → M.rank ≤ C.ncard := by
  have hCfin : ∀ C, M.IsCircuit C → C.Finite := fun C hC ↦ by
    obtain ⟨e, heC⟩ := hC.nonempty
    exact ((hC.sdiff_singleton_indep heC).finite.insert e).subset fun x hx ↦ by
      by_cases hxe : x = e
      · exact hxe ▸ mem_insert e (C \ {e})
      · exact mem_insert_of_mem e ⟨hx, hxe⟩
  refine ⟨fun hP C hC ↦ ?_, fun hC C hC' ↦ ?_⟩
  · have hle := hP C hC
    rw [← M.cast_rank_eq, ← (hCfin C hC).cast_ncard_eq] at hle
    exact Nat.cast_le.mp hle
  · rw [← M.cast_rank_eq, ← (hCfin C hC').cast_ncard_eq]
    exact Nat.cast_le.mpr (hC C hC')

/-- Every uniform matroid `unifOn E k` is paving. -/
theorem isPaving_unifOn (E : Set α) (k : ℕ) : (unifOn E k).IsPaving := by
  intro C hC
  rw [unifOn_isCircuit_iff] at hC
  rw [unifOn_eRank_eq, hC.2]
  exact (min_le_right E.encard (k : ℕ∞)).trans le_self_add

/-- Every canonical uniform matroid `unif k n` is paving. -/
theorem isPaving_unif (k n : ℕ) : (unif k n).IsPaving := by
  rw [unif_def]
  exact isPaving_unifOn univ k

/-- Pavingness is preserved across bundled matroid isomorphisms. -/
lemma IsPaving.iso (hP : M.IsPaving) (φ : M.Iso N) : N.IsPaving := by
  intro C hC
  have hCE : C ⊆ N.E := hC.subset_ground
  have hC' : M.IsCircuit (φ.symm.image C) := (φ.symm.isCircuit_image_iff hCE).mpr hC
  rw [← φ.eRank_eq, ← φ.symm.encard_image hCE]
  exact hP _ hC'

/-- Deleting a coloop from a paving matroid yields a paving matroid. -/
lemma IsPaving.delete_coloop (hP : M.IsPaving) (he : M.IsColoop e) :
    (M ＼ {e}).IsPaving := by
  intro C hC
  have hCM : M.IsCircuit C := (delete_isCircuit_iff.mp hC).1
  calc
    (M ＼ {e}).eRank ≤ (M ＼ {e}).eRank + 1 := le_self_add
    _ = M.eRank := he.deleteElem_eRank_add_one_eq
    _ ≤ C.encard := hP C hCM

/-- Deleting a loop from a paving matroid yields a paving matroid. -/
lemma IsPaving.delete_loop (hP : M.IsPaving) (he : M.IsLoop e) :
    (M ＼ {e}).IsPaving := by
  intro C hC
  have hCM : M.IsCircuit C := (delete_isCircuit_iff.mp hC).1
  rw [deleteElem_eRank_eq_of_not_isColoop he.not_isColoop]
  exact hP C hCM

/-- Restricting a paving matroid `M` to any subset `S ⊆ M.E` yields a paving matroid `M ↾ S`. -/
lemma IsPaving.restrict (hP : M.IsPaving) {S : Set α} (hSE : S ⊆ M.E) : (M ↾ S).IsPaving := by
  rw [isPaving_iff_forall_indep]
  intro I hIS hlt
  rw [restrict_ground_eq] at hIS
  rw [restrict_indep_iff]
  have hle : (M ↾ S).eRank ≤ M.eRank := by
    rw [← eRk_ground, restrict_ground_eq, restrict_eRk_eq M Subset.rfl]
    exact M.eRk_le_eRank S
  exact ⟨hP.indep_of_encard_lt_eRank (hIS.trans hSE) (hlt.trans_le hle), hIS⟩

/-- Deleting any subset `D` from a paving matroid `M` yields a paving matroid `M ＼ D`. -/
lemma IsPaving.delete (hP : M.IsPaving) (D : Set α) : (M ＼ D).IsPaving := by
  rw [delete_eq_restrict]
  exact hP.restrict sdiff_subset

/-- Restricting a paving matroid `M` to a separator `S` yields a paving matroid `M ↾ S`. -/
lemma IsPaving.restrict_of_isSeparator (hP : M.IsPaving) {S : Set α} (hS : M.IsSeparator S) :
    (M ↾ S).IsPaving :=
  hP.restrict hS.subset_ground

/-- If a paving matroid `M` contains a loop, then `M.rank ≤ 1`. -/
lemma IsPaving.rank_le_one_of_isLoop (hP : M.IsPaving) (he : M.IsLoop e) :
    M.rank ≤ 1 := by
  have hle : M.eRank ≤ 1 := by
    simpa [encard_singleton] using hP {e} he.isCircuit
  rw [rank_def]
  exact ENat.toNat_le_of_le_natCast hle

/-- Non-vacuity and non-tautology witness for `Matroid.IsPaving`: on any type `α` with
`3 ≤ ENat.card α`, there exist both a paving matroid and a non-paving matroid on `α`. -/
theorem exists_isPaving_and_not_isPaving (α : Type*) (hα : 3 ≤ ENat.card α) :
    (∃ M : Matroid α, M.Nonempty ∧ M.IsPaving) ∧
    (∃ M : Matroid α, M.Nonempty ∧ ¬ M.IsPaving) := by
  have h3 : (3 : ℕ∞) ≤ (univ : Set α).encard := by simpa [encard_univ] using hα
  obtain ⟨S, -, hScard⟩ := exists_subset_encard_eq h3
  have hSpos : S.Nonempty := nonempty_of_encard_ne_zero (by rw [hScard]; decide)
  obtain ⟨c, hcS⟩ := hSpos
  have hS'card : (S \ {c}).encard = 2 := by
    have h1 := encard_sdiff_singleton_add_one hcS
    rw [hScard] at h1
    have hfin : (S \ {c}).Finite :=
      (finite_of_encard_le_coe (k := 3) hScard.le).subset sdiff_subset
    rw [← hfin.cast_ncard_eq] at h1 ⊢
    have h1' : (((S \ {c}).ncard + 1 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := by simpa using h1
    have h2 : (S \ {c}).ncard = 2 := by have := Nat.cast_inj.mp h1'; omega
    rw [h2]; rfl
  obtain ⟨a, b, hab, hSab⟩ := encard_eq_two.mp hS'card
  have hdj : Disjoint (freeOn ({a, b} : Set α)).E (loopyOn ({c} : Set α)).E := by
    rw [freeOn_ground, loopyOn_ground, ← hSab]
    exact disjoint_sdiff_left
  refine ⟨⟨unifOn S 2, ⟨⟨c, hcS⟩⟩, isPaving_unifOn S 2⟩,
    ⟨(freeOn {a, b}).disjointSum (loopyOn {c}) hdj,
      ⟨⟨c, by rw [disjointSum_ground_eq, loopyOn_ground]; exact Or.inr (mem_singleton c)⟩⟩,
      fun hP ↦ ?_⟩⟩
  have hc_loop : ((freeOn {a, b}).disjointSum (loopyOn {c}) hdj).IsLoop c := by
    rw [← singleton_dep, dep_iff, disjointSum_ground_eq, disjointSum_indep_iff,
      freeOn_ground, loopyOn_ground, loopyOn_indep_iff]
    refine ⟨fun h ↦ ?_, singleton_subset_iff.mpr (Or.inr (mem_singleton c))⟩
    have hc_mem : c ∈ ({c} : Set α) ∩ {c} := ⟨mem_singleton c, mem_singleton c⟩
    rw [h.2.1] at hc_mem
    exact notMem_empty c hc_mem
  have hrk : ((freeOn {a, b}).disjointSum (loopyOn {c}) hdj).eRank = 2 := by
    rw [disjointSum_eRank, eRank_freeOn, eRank_loopyOn, add_zero, encard_pair hab]
  have hle : ((freeOn {a, b}).disjointSum (loopyOn {c}) hdj).eRank ≤ 1 := by
    simpa [encard_singleton] using hP {c} hc_loop.isCircuit
  rw [hrk] at hle
  exact absurd (show (2 : ℕ∞) ≤ 1 from hle) (by decide)

end IsPaving

/-! ### 2. Dependent Hyperplanes and Exact Rank Formula -/

section DependentHyperplanes

variable {α : Type*} {M : Matroid α} {D X B H H₁ H₂ A : Set α}

private lemma IsPaving.rk_eq_rank_sub_one_of_dep_ncard_eq_rank [RankFinite M]
    (hP : M.IsPaving) (hD : M.Dep D) (hDfin : D.Finite) (hDcard : D.ncard = M.rank) :
    M.rk D + 1 = M.rank := by
  have hlt : M.rk D < M.rank := by
    have hle : M.rk D ≤ M.rank := M.rk_le_rank D
    refine lt_of_le_of_ne hle fun hEq ↦ hD.not_indep ?_
    rw [← nullity_eq_zero_iff_indep hD.subset_ground hDfin, nullity_def,
      inter_eq_self_of_subset_left hD.subset_ground, hDcard, hEq, Nat.sub_self]
  obtain ⟨e, heD⟩ : D.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hD
    exact hD.not_indep M.empty_indep
  have hsub_card : (D \ {e}).ncard + 1 = M.rank := by
    rw [← hDcard, ncard_sdiff_singleton_add_one heD hDfin]
  have hsub_ind : M.Indep (D \ {e}) :=
    hP.indep_of_ncard_lt_rank (sdiff_subset.trans hD.subset_ground) (hDfin.subset sdiff_subset)
      (by omega)
  have hge : (D \ {e}).ncard ≤ M.rk D := by
    rw [← hsub_ind.rk_eq_ncard]
    exact M.rk_mono sdiff_subset
  omega

/-- In a finite-rank paving matroid `M`, the closure of any finite dependent set `D` of size
`M.rank` is a dependent hyperplane of cardinality at least `M.rank`. -/
theorem IsPaving.isHyperplane_closure_of_dep [RankFinite M] (hP : M.IsPaving)
    (hD : M.Dep D) (hDfin : D.Finite) (hDcard : D.ncard = M.rank) :
    M.IsHyperplane (M.closure D) ∧ M.Dep (M.closure D) ∧
      (M.rank : ℕ∞) ≤ (M.closure D).encard := by
  have hrk : M.rk D + 1 = M.rank := hP.rk_eq_rank_sub_one_of_dep_ncard_eq_rank hD hDfin hDcard
  have hHyp : M.IsHyperplane (M.closure D) := by
    rw [isHyperplane_iff_rk_add_one_eq_rank]
    exact ⟨M.isFlat_closure D, by rw [rk_closure_eq, hrk]⟩
  have hDep : M.Dep (M.closure D) :=
    hD.superset (M.subset_closure D hD.subset_ground) (M.closure_subset_ground D)
  have hcard : (M.rank : ℕ∞) ≤ (M.closure D).encard := by
    rw [← hDcard, hDfin.cast_ncard_eq]
    exact encard_mono (M.subset_closure D hD.subset_ground)
  exact ⟨hHyp, hDep, hcard⟩

/-- Finite-matroid specialization of `IsPaving.isHyperplane_closure_of_dep` with natural-number
cardinality `M.rank ≤ (M.closure D).ncard`. -/
lemma IsPaving.isHyperplane_closure_of_dep_finite [M.Finite] (hP : M.IsPaving)
    (hD : M.Dep D) (hDcard : D.ncard = M.rank) :
    M.IsHyperplane (M.closure D) ∧ M.Dep (M.closure D) ∧ M.rank ≤ (M.closure D).ncard := by
  have hDfin : D.Finite := M.set_finite D hD.subset_ground
  obtain ⟨hHyp, hDep, hcard⟩ := hP.isHyperplane_closure_of_dep hD hDfin hDcard
  have hcl_fin : (M.closure D).Finite := M.set_finite _ (M.closure_subset_ground D)
  rw [← hcl_fin.cast_ncard_eq, Nat.cast_le] at hcard
  exact ⟨hHyp, hDep, hcard⟩

/-- In a finite-rank paving matroid `M`, a finite subset `X ⊆ M.E` of cardinality `M.rank` is
dependent if and only if it is contained in some dependent hyperplane `H` of `M`. -/
theorem IsPaving.dep_iff_exists_isHyperplane [RankFinite M] (hP : M.IsPaving)
    (hXE : X ⊆ M.E) (hXfin : X.Finite) (hXcard : X.ncard = M.rank) :
    M.Dep X ↔ ∃ H, M.IsHyperplane H ∧ M.Dep H ∧ X ⊆ H := by
  refine ⟨fun hD ↦ ?_, fun ⟨H, hH, _, hXH⟩ ↦ ?_⟩
  · obtain ⟨hHyp, hDep, _⟩ := hP.isHyperplane_closure_of_dep hD hXfin hXcard
    exact ⟨M.closure X, hHyp, hDep, M.subset_closure X hXE⟩
  · rw [dep_iff]
    refine ⟨fun hI ↦ ?_, hXE⟩
    have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    have hle : M.rank ≤ M.rk H := by
      rw [← hXcard, ← hI.rk_eq_ncard]
      exact M.rk_mono hXH
    omega

/-- In a finite-rank paving matroid `M`, a subset `B ⊆ M.E` is a base if and only if `B` is finite
with `B.ncard = M.rank` and `B` is not contained in any dependent hyperplane of `M`. -/
theorem IsPaving.isBase_iff_forall_isHyperplane [RankFinite M] (hP : M.IsPaving)
    (hBE : B ⊆ M.E) :
    M.IsBase B ↔ B.Finite ∧ B.ncard = M.rank ∧
      ∀ H, M.IsHyperplane H → M.Dep H → ¬ B ⊆ H := by
  refine ⟨fun hB ↦ ⟨hB.finite, hB.ncard_eq_rank, fun H hH _ hBH ↦ ?_⟩,
    fun ⟨hBfin, hBcard, hnoH⟩ ↦ ?_⟩
  · have hsp : M.Spanning H := hB.spanning.superset hBH hH.subset_ground
    exact hH.not_spanning hsp
  · have hnotdep : ¬ M.Dep B := by
      rw [hP.dep_iff_exists_isHyperplane hBE hBfin hBcard]
      rintro ⟨H, hH, hHD, hBH⟩
      exact hnoH H hH hHD hBH
    have hI : M.Indep B := (not_dep_iff hBE).mp hnotdep
    refine hI.isBase_of_eRk_ge hBfin ?_
    rw [hI.eRk_eq_encard, ← hBfin.cast_ncard_eq, hBcard, M.cast_rank_eq]

/-- In a finite paving matroid `M`, any two distinct hyperplanes `H₁ ≠ H₂` satisfy
`(H₁ ∩ H₂).ncard + 2 ≤ M.rank`. -/
theorem IsPaving.ncard_inter_le_rank_sub_two [M.Finite] (hP : M.IsPaving)
    (hH₁ : M.IsHyperplane H₁) (hH₂ : M.IsHyperplane H₂) (hne : H₁ ≠ H₂) :
    (H₁ ∩ H₂).ncard + 2 ≤ M.rank := by
  have h1 := isHyperplane_iff_rk_add_one_eq_rank.mp hH₁
  have h2 := isHyperplane_iff_rk_add_one_eq_rank.mp hH₂
  have hss : H₁ ∩ H₂ ⊂ H₁ := by
    refine ssubset_of_subset_of_ne inter_subset_left fun hEq ↦ hne ?_
    have hsub : H₁ ⊆ H₂ := hEq ▸ inter_subset_right
    exact Subset.antisymm hsub (hH₁.2 ⟨hH₂.isFlat, hH₂.ssubset_ground⟩ hsub)
  have hrk_lt : M.rk (H₁ ∩ H₂) < M.rk H₁ := by
    have hle : M.rk (H₁ ∩ H₂) ≤ M.rk H₁ := M.rk_mono inter_subset_left
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    obtain ⟨e, he₁, he₁₂⟩ := exists_of_ssubset hss
    have hF : M.IsFlat (H₁ ∩ H₂) := hH₁.isFlat.inter hH₂.isFlat
    have hcl_sub : M.closure (H₁ ∩ H₂) = H₁ ∩ H₂ := hF.closure
    have hecl : e ∉ M.closure (H₁ ∩ H₂) := by rwa [hcl_sub]
    have hins : M.rk (insert e (H₁ ∩ H₂)) = M.rk (H₁ ∩ H₂) := by
      have hge : M.rk (H₁ ∩ H₂) ≤ M.rk (insert e (H₁ ∩ H₂)) := M.rk_mono (subset_insert e _)
      have hle' : M.rk (insert e (H₁ ∩ H₂)) ≤ M.rk H₁ :=
        M.rk_mono (insert_subset he₁ inter_subset_left)
      omega
    exact hecl ((mem_closure_iff_rk_insert_eq (M.isRkFinite_set _)
      (hH₁.subset_ground he₁)).mpr hins)
  have hrk_le : M.rk (H₁ ∩ H₂) + 2 ≤ M.rank := by omega
  have hind : M.Indep (H₁ ∩ H₂) := by
    by_contra hnot
    have hD : M.Dep (H₁ ∩ H₂) :=
      (not_indep_iff (inter_subset_left.trans hH₁.subset_ground)).mp hnot
    obtain ⟨C, hCsub, hC⟩ := hD.exists_isCircuit_subset
    have hCcard : M.rank ≤ C.ncard := (isPaving_iff_forall_ncard_ge_rank.mp hP) C hC
    obtain ⟨e, heC⟩ := hC.nonempty
    have hCe_ind : M.Indep (C \ {e}) := hC.sdiff_singleton_indep heC
    have hCfin : C.Finite := M.set_finite C hC.subset_ground
    have hCe_card : (C \ {e}).ncard + 1 = C.ncard := ncard_sdiff_singleton_add_one heC hCfin
    have hle : (C \ {e}).ncard ≤ M.rk (H₁ ∩ H₂) := by
      rw [← hCe_ind.rk_eq_ncard]
      exact M.rk_mono (sdiff_subset.trans hCsub)
    omega
  rw [← hind.rk_eq_ncard]
  exact hrk_le

/-- Exact rank formula for any subset `A ⊆ M.E` of a finite paving matroid `M`:
`M.rk A = M.rank - 1` when `A` has cardinality at least `M.rank` and lies inside a dependent
hyperplane, and `M.rk A = min A.ncard M.rank` otherwise. -/
theorem IsPaving.rk_eq_of_isPaving [M.Finite] (hP : M.IsPaving) (hAE : A ⊆ M.E) :
    M.rk A =
      @ite ℕ (∃ H, M.IsHyperplane H ∧ M.Dep H ∧ A ⊆ H ∧ M.rank ≤ A.ncard)
        (Classical.propDecidable _) (M.rank - 1) (min A.ncard M.rank) := by
  have hAfin : A.Finite := M.set_finite A hAE
  split_ifs with h
  · obtain ⟨H, hH, _, hAH, hleA⟩ := h
    have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    have hupper : M.rk A ≤ M.rank - 1 := by have := M.rk_mono hAH; omega
    have hlower : M.rank - 1 ≤ M.rk A := by
      have hsub_le : ((M.rank - 1 : ℕ) : ℕ∞) ≤ A.encard := by
        rw [← hAfin.cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
      obtain ⟨I, hIA, hIcard⟩ := exists_subset_encard_eq hsub_le
      have hIfin : I.Finite := hAfin.subset hIA
      have hIncard : I.ncard = M.rank - 1 := by
        rw [← hIfin.cast_ncard_eq, Nat.cast_inj] at hIcard; exact hIcard
      have hIind : M.Indep I := by
        by_cases hr0 : M.rank = 0
        · exact (ncard_eq_zero hIfin).mp (by omega) ▸ M.empty_indep
        · exact hP.indep_of_ncard_lt_rank (hIA.trans hAE) hIfin (by omega)
      rw [← hIncard, ← hIind.rk_eq_ncard]; exact M.rk_mono hIA
    exact le_antisymm hupper hlower
  · by_cases hlt : A.ncard < M.rank
    · rw [(hP.indep_of_ncard_lt_rank hAE hAfin hlt).rk_eq_ncard, min_eq_left hlt.le]
    · push Not at hlt
      rw [min_eq_right hlt]
      refine le_antisymm (M.rk_le_rank A) (le_of_not_gt fun hrk_lt ↦ h ?_)
      have hsub_le : (M.rank : ℕ∞) ≤ A.encard := by
        rw [← hAfin.cast_ncard_eq]; exact Nat.cast_le.mpr hlt
      obtain ⟨X, hXA, hXcard⟩ := exists_subset_encard_eq hsub_le
      have hXfin : X.Finite := hAfin.subset hXA
      have hXncard : X.ncard = M.rank := by
        rw [← hXfin.cast_ncard_eq, Nat.cast_inj] at hXcard; exact hXcard
      have hXdep : M.Dep X := by
        rw [dep_iff]
        refine ⟨fun hXI ↦ ?_, hXA.trans hAE⟩
        have : M.rank ≤ M.rk A := by rw [← hXncard, ← hXI.rk_eq_ncard]; exact M.rk_mono hXA
        omega
      obtain ⟨hHyp, hDep, _⟩ := hP.isHyperplane_closure_of_dep hXdep hXfin hXncard
      have hrkX : M.rk X + 1 = M.rank :=
        hP.rk_eq_rank_sub_one_of_dep_ncard_eq_rank hXdep hXfin hXncard
      have hrkA_eq : M.rk A = M.rk X := by have := M.rk_mono hXA; omega
      refine ⟨M.closure X, hHyp, hDep, fun x hxA ↦ ?_, hlt⟩
      rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) (hAE hxA)]
      have h1 := M.rk_mono (subset_insert x X)
      have h2 := M.rk_mono (insert_subset hxA hXA)
      omega

end DependentHyperplanes

/-! ### 3. Boundary-Rank Uniformity and Disconnected Paving Matroids -/

section BoundaryAndDisconnected

variable {α : Type*} {M : Matroid α}

/-- Every finite loopless matroid of rank `1` is equal to the uniform matroid `unifOn M.E 1`. -/
theorem eq_unifOn_of_loopless_rank_eq_one [M.Finite]
    (hloopless : ∀ e ∈ M.E, ¬ M.IsLoop e) (hrank : M.rank = 1) :
    M = unifOn M.E 1 := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [unifOn_indep_iff, and_iff_right hIE]
  have hIfin : I.Finite := M.set_finite I hIE
  refine ⟨fun hI ↦ ?_, fun hle ↦ ?_⟩
  · have hrk : I.ncard ≤ 1 := by
      rw [← hI.rk_eq_ncard, ← hrank]
      exact M.rk_le_rank I
    rw [← hIfin.cast_ncard_eq]
    exact_mod_cast hrk
  · rcases (encard_le_one_iff_subsingleton.mp hle).eq_empty_or_singleton with rfl | ⟨e, rfl⟩
    · exact M.empty_indep
    · have heE : e ∈ M.E := hIE (mem_singleton e)
      exact indep_singleton.mpr (isNonloop_iff_notMem_loops heE |>.mpr (hloopless e heE))

/-- Every finite coloopless matroid of corank `1` (`M.rank + 1 = M.E.ncard`) is equal to the
uniform matroid `unifOn M.E M.rank`. -/
theorem eq_unifOn_of_coloopless_rank_eq_sub_one [M.Finite]
    (hcoloopless : ∀ e ∈ M.E, ¬ M.IsColoop e) (hrank : M.rank + 1 = M.E.ncard) :
    M = unifOn M.E M.rank := by
  have hdual_rank : M✶.rank = 1 := by
    have hsum := M.rank_add_dual_rank
    omega
  have hdual_loopless : ∀ e ∈ M✶.E, ¬ M✶.IsLoop e := by
    intro e he hloop
    exact hcoloopless e he (dual_isLoop_iff_isColoop.mp hloop)
  have hdual_eq : M✶ = unifOn M.E 1 := by
    have h := eq_unifOn_of_loopless_rank_eq_one hdual_loopless hdual_rank
    rwa [dual_ground] at h
  have h1le : 1 ≤ M.E.ncard := by omega
  have hEq := congr_arg Matroid.dual hdual_eq
  rw [dual_dual, unifOn_dual_eq M.ground_finite h1le] at hEq
  simpa [show M.E.ncard - 1 = M.rank by omega] using hEq

/-- If a finite loopless coloopless paving matroid `M` is disconnected, then `M` has rank `2` and
splits along a nontrivial proper separator `S` into two rank-`1` uniform matroids `unifOn S 1` and
`unifOn (M.E \ S) 1`. -/
theorem IsPaving.eq_disjointSum_unif_of_not_connected [M.Finite] (hP : M.IsPaving)
    (hloopless : ∀ e ∈ M.E, ¬ M.IsLoop e) (hcoloopless : ∀ e ∈ M.E, ¬ M.IsColoop e)
    (hnotconn : ¬ M.Connected) :
    ∃ S, M.IsSeparator S ∧ S.Nonempty ∧ (M.E \ S).Nonempty ∧
      M ↾ S = unifOn S 1 ∧ M ↾ (M.E \ S) = unifOn (M.E \ S) 1 ∧ M.rank = 2 := by
  rw [connected_iff] at hnotconn
  push Not at hnotconn
  obtain ⟨S, hSsep, hSne, hSgr_eq⟩ := hnotconn
  have hSE : S ⊆ M.E := hSsep.subset_ground
  have hCne : (M.E \ S).Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hSgr_eq (Subset.antisymm hSE hsub)
  have hS_not_ind : ¬ M.Indep S := by
    intro hSind
    obtain ⟨e, heS⟩ := hSne
    have heCo : M.IsColoop e := by
      refine (isColoop_iff_forall_notMem_isCircuit (hSE heS)).mpr fun C hC heC ↦ ?_
      rcases hSsep.subset_or_disjoint_of_isCircuit hC with hCS | hdj
      · exact hC.not_indep (hSind.subset hCS)
      · exact hdj.notMem_of_mem_left heC heS
    exact hcoloopless e (hSE heS) heCo
  have hC_not_ind : ¬ M.Indep (M.E \ S) := by
    intro hCind
    obtain ⟨e, heC⟩ := hCne
    have heCo : M.IsColoop e := by
      refine (isColoop_iff_forall_notMem_isCircuit heC.1).mpr fun C hC heCirc ↦ ?_
      rcases hSsep.compl.subset_or_disjoint_of_isCircuit hC with hCS | hdj
      · exact hC.not_indep (hCind.subset hCS)
      · exact hdj.notMem_of_mem_left heCirc heC
    exact hcoloopless e heC.1 heCo
  obtain ⟨C₁, hC₁S, hC₁⟩ := ((not_indep_iff hSE).mp hS_not_ind).exists_isCircuit_subset
  obtain ⟨C₂, hC₂S, hC₂⟩ := ((not_indep_iff sdiff_subset).mp hC_not_ind).exists_isCircuit_subset
  have hC₁_rk : M.rk S + 1 ≤ M.rank := by
    have hadd := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hSsep).2
    obtain ⟨e, heC⟩ := hCne
    have h1 : 1 ≤ M.rk (M.E \ S) := by
      have hnl : M.IsNonloop e := (isNonloop_iff_notMem_loops heC.1).mpr (hloopless e heC.1)
      have hsing : M.rk {e} = 1 := by rw [hnl.indep.rk_eq_ncard, ncard_singleton]
      rw [← hsing]
      exact M.rk_mono (singleton_subset_iff.mpr heC)
    omega
  have hC₂_rk : M.rk (M.E \ S) + 1 ≤ M.rank := by
    have hadd := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hSsep).2
    obtain ⟨e, heS⟩ := hSne
    have h1 : 1 ≤ M.rk S := by
      have hnl : M.IsNonloop e :=
        (isNonloop_iff_notMem_loops (hSE heS)).mpr (hloopless e (hSE heS))
      have hsing : M.rk {e} = 1 := by rw [hnl.indep.rk_eq_ncard, ncard_singleton]
      rw [← hsing]
      exact M.rk_mono (singleton_subset_iff.mpr heS)
    omega
  have hC₁_ge : M.rank ≤ C₁.ncard := (isPaving_iff_forall_ncard_ge_rank.mp hP) C₁ hC₁
  have hC₂_ge : M.rank ≤ C₂.ncard := (isPaving_iff_forall_ncard_ge_rank.mp hP) C₂ hC₂
  obtain ⟨e₁, he₁⟩ := hC₁.nonempty
  obtain ⟨e₂, he₂⟩ := hC₂.nonempty
  have hC₁_le : C₁.ncard - 1 ≤ M.rk S := by
    have hind := hC₁.sdiff_singleton_indep he₁
    have hfin := M.set_finite C₁ hC₁.subset_ground
    have hdiff := ncard_sdiff_singleton_add_one he₁ hfin
    have hmono : (C₁ \ {e₁}).ncard ≤ M.rk S := by
      rw [← hind.rk_eq_ncard]
      exact M.rk_mono (sdiff_subset.trans hC₁S)
    omega
  have hC₂_le : C₂.ncard - 1 ≤ M.rk (M.E \ S) := by
    have hind := hC₂.sdiff_singleton_indep he₂
    have hfin := M.set_finite C₂ hC₂.subset_ground
    have hdiff := ncard_sdiff_singleton_add_one he₂ hfin
    have hmono : (C₂ \ {e₂}).ncard ≤ M.rk (M.E \ S) := by
      rw [← hind.rk_eq_ncard]
      exact M.rk_mono (sdiff_subset.trans hC₂S)
    omega
  have hadd := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hSsep).2
  have hrk2 : M.rank = 2 := by omega
  have hrkS : M.rk S = 1 := by omega
  have hrkC : M.rk (M.E \ S) = 1 := by omega
  have hMS_fin : (M ↾ S).Finite := ⟨M.set_finite S hSE⟩
  have hMC_fin : (M ↾ (M.E \ S)).Finite := ⟨M.set_finite (M.E \ S) sdiff_subset⟩
  have hMS_rank : (M ↾ S).rank = 1 := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl, hrkS]
  have hMC_rank : (M ↾ (M.E \ S)).rank = 1 := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl, hrkC]
  have hMS_ll : ∀ e ∈ (M ↾ S).E, ¬ (M ↾ S).IsLoop e := by
    intro e he hloop
    rw [restrict_ground_eq] at he
    have hnotI : ¬ (M ↾ S).Indep {e} := hloop.dep.not_indep
    rw [restrict_indep_iff, singleton_subset_iff, and_iff_left he] at hnotI
    exact hnotI (indep_singleton.mpr ((isNonloop_iff_notMem_loops (hSE he)).mpr
      (hloopless e (hSE he))))
  have hMC_ll : ∀ e ∈ (M ↾ (M.E \ S)).E, ¬ (M ↾ (M.E \ S)).IsLoop e := by
    intro e he hloop
    rw [restrict_ground_eq] at he
    have hnotI : ¬ (M ↾ (M.E \ S)).Indep {e} := hloop.dep.not_indep
    rw [restrict_indep_iff, singleton_subset_iff, and_iff_left he] at hnotI
    exact hnotI (indep_singleton.mpr ((isNonloop_iff_notMem_loops he.1).mpr
      (hloopless e he.1)))
  have hMS_eq : M ↾ S = unifOn S 1 := by
    simpa [restrict_ground_eq] using eq_unifOn_of_loopless_rank_eq_one hMS_ll hMS_rank
  have hMC_eq : M ↾ (M.E \ S) = unifOn (M.E \ S) 1 := by
    simpa [restrict_ground_eq] using eq_unifOn_of_loopless_rank_eq_one hMC_ll hMC_rank
  exact ⟨S, hSsep, hSne, hCne, hMS_eq, hMC_eq, hrk2⟩

end BoundaryAndDisconnected

/-! ### 4. Fundamental Bipartite Graph, Oxley Prop 4.3.2, and Nested Connected Minors -/

section FundamentalGraph

variable {α : Type*} {M : Matroid α} {B S : Set α} {x y e : α}

/-- The fundamental bipartite graph of a matroid `M` with respect to a set `B : Set α`:
two elements `x, y` are adjacent if one lies in `B`, the other lies in `M.E \ B`, and the element
of `B` belongs to the fundamental circuit of the element of `M.E \ B` with respect to `B`. -/
def fundamentalGraph (M : Matroid α) (B : Set α) : SimpleGraph α where
  Adj x y :=
    (x ∈ B ∧ y ∈ M.E \ B ∧ x ∈ M.fundCircuit y B) ∨
      (y ∈ B ∧ x ∈ M.E \ B ∧ y ∈ M.fundCircuit x B)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨hxB, ⟨_, hxnB⟩, _⟩ ↦ hxnB hxB)
    (fun ⟨hxB, ⟨_, hxnB⟩, _⟩ ↦ hxnB hxB)⟩

/-- Unfolded definition of adjacency in `Matroid.fundamentalGraph`. -/
lemma fundamentalGraph_def (M : Matroid α) (B : Set α) (x y : α) :
    (M.fundamentalGraph B).Adj x y ↔
      (x ∈ B ∧ y ∈ M.E \ B ∧ x ∈ M.fundCircuit y B) ∨
        (y ∈ B ∧ x ∈ M.E \ B ∧ y ∈ M.fundCircuit x B) := Iff.rfl

/-- Characterization of adjacency in `Matroid.fundamentalGraph`. -/
@[simp, grind =] lemma fundamentalGraph_adj_iff (M : Matroid α) (B : Set α) (x y : α) :
    (M.fundamentalGraph B).Adj x y ↔
      (x ∈ B ∧ y ∈ M.E \ B ∧ x ∈ M.fundCircuit y B) ∨
        (y ∈ B ∧ x ∈ M.E \ B ∧ y ∈ M.fundCircuit x B) := Iff.rfl

/-- Every vertex incident to an edge of `M.fundamentalGraph B` lies in `M.E` whenever `B ⊆ M.E`. -/
lemma fundamentalGraph_mem_ground_left (hBE : B ⊆ M.E)
    (h : (M.fundamentalGraph B).Adj x y) : x ∈ M.E :=
  h.elim (fun ⟨hxB, _, _⟩ ↦ hBE hxB) (fun ⟨_, hx, _⟩ ↦ hx.1)

/-- Adjacent elements in `M.fundamentalGraph B` are circuit-equivalent in `M` when `B` is a base. -/
private lemma IsBase.circuitRel_of_fundamentalGraph_adj (hB : M.IsBase B)
    (h : (M.fundamentalGraph B).Adj x y) : M.CircuitRel x y := by
  rcases h with ⟨_, ⟨hyE, hyB⟩, hxC⟩ | ⟨_, ⟨hxE, hxB⟩, hyC⟩
  · exact (hB.fundCircuit_isCircuit hyE hyB).circuitRel hxC (M.mem_fundCircuit y B)
  · exact (hB.fundCircuit_isCircuit hxE hxB).circuitRel (M.mem_fundCircuit x B) hyC

/-- Reachability in `(M.fundamentalGraph B).induce M.E` implies `M.CircuitRel` in any finitary
matroid `M` with base `B`. -/
private lemma IsBase.circuitRel_of_reachable [Finitary M] (hB : M.IsBase B) {u v : M.E}
    (hreach : ((M.fundamentalGraph B).induce M.E).Reachable u v) : M.CircuitRel u.val v.val := by
  obtain ⟨w⟩ := hreach
  induction w with
  | @nil u' => exact circuitRel_refl u'.property
  | cons hadj _ ih => exact (hB.circuitRel_of_fundamentalGraph_adj hadj).trans ih

/-- Oxley's fundamental-graph connectedness criterion: in a finite nonempty matroid `M` with base
`B`, `M` is connected if and only if the induced fundamental graph
`(M.fundamentalGraph B).induce M.E` is connected. -/
theorem connected_iff_fundamentalGraph_connected [M.Finite] [M.Nonempty] (hB : M.IsBase B) :
    M.Connected ↔ ((M.fundamentalGraph B).induce M.E).Connected := by
  refine ⟨fun hconn ↦ ?_, fun hgraph ↦ ?_⟩
  · obtain ⟨e₀, he₀⟩ := M.ground_nonempty
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨e₀, he₀⟩, fun v ↦ ?_⟩
    set X : Set α := {x ∈ M.E | ∃ hx : x ∈ M.E,
      ((M.fundamentalGraph B).induce M.E).Reachable ⟨e₀, he₀⟩ ⟨x, hx⟩}
    have hXE : X ⊆ M.E := fun _ hx ↦ hx.1
    have hXsep : M.IsSeparator X := by
      have hB1 : M.Indep (B ∩ X) := hB.indep.subset inter_subset_left
      have hB2 : M.Indep (B \ X) := hB.indep.subset sdiff_subset
      have hclX : X ⊆ M.closure (B ∩ X) := by
        intro e heX
        by_cases heB : e ∈ B
        · exact M.mem_closure_of_mem' ⟨heB, heX⟩ (hXE heX)
        · have hCe : M.IsCircuit (M.fundCircuit e B) := hB.fundCircuit_isCircuit (hXE heX) heB
          have hsub : M.fundCircuit e B \ {e} ⊆ B ∩ X := by
            intro f ⟨hfC, hfe⟩
            have hfB : f ∈ B := (M.fundCircuit_subset_insert e B hfC).resolve_left hfe
            have hfE : f ∈ M.E := hB.subset_ground hfB
            have hadj : ((M.fundamentalGraph B).induce M.E).Adj ⟨e, heX.1⟩ ⟨f, hfE⟩ :=
              Or.inr ⟨hfB, ⟨heX.1, heB⟩, hfC⟩
            obtain ⟨_, hr⟩ := heX.2
            exact ⟨hfB, hfE, hfE, hr.trans hadj.reachable⟩
          exact M.closure_mono hsub
            (hCe.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e B))
      have hclC : M.E \ X ⊆ M.closure (B \ X) := by
        intro e ⟨heE, heX⟩
        by_cases heB : e ∈ B
        · exact M.mem_closure_of_mem' ⟨heB, heX⟩ heE
        · have hCe : M.IsCircuit (M.fundCircuit e B) := hB.fundCircuit_isCircuit heE heB
          have hsub : M.fundCircuit e B \ {e} ⊆ B \ X := by
            intro f ⟨hfC, hfe⟩
            have hfB : f ∈ B := (M.fundCircuit_subset_insert e B hfC).resolve_left hfe
            have hfE : f ∈ M.E := hB.subset_ground hfB
            have hfnotX : f ∉ X := by
              intro hfX
              obtain ⟨_, hr⟩ := hfX.2
              have hadj : ((M.fundamentalGraph B).induce M.E).Adj ⟨f, hfE⟩ ⟨e, heE⟩ :=
                Or.inl ⟨hfB, ⟨heE, heB⟩, hfC⟩
              exact heX ⟨heE, heE, hr.trans hadj.reachable⟩
            exact ⟨hfB, hfnotX⟩
          exact M.closure_mono hsub
            (hCe.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e B))
      have hrk1 : M.rk X ≤ (B ∩ X).ncard := by
        rw [← hB1.rk_eq_ncard, ← M.rk_closure_eq (B ∩ X)]
        exact M.rk_mono hclX
      have hrk2 : M.rk (M.E \ X) ≤ (B \ X).ncard := by
        rw [← hB2.rk_eq_ncard, ← M.rk_closure_eq (B \ X)]
        exact M.rk_mono hclC
      have hdj : Disjoint (B ∩ X) (B \ X) := disjoint_sdiff_right.mono_left inter_subset_right
      have hcard : (B ∩ X).ncard + (B \ X).ncard = M.rank := by
        rw [← ncard_union_eq hdj (hB.finite.subset inter_subset_left)
          (hB.finite.subset sdiff_subset), inter_union_sdiff, hB.ncard_eq_rank]
      have hge := M.rank_le_rk_add_rk_compl X
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      exact ⟨hXE, by omega⟩
    have he₀X : e₀ ∈ X := ⟨he₀, he₀, SimpleGraph.Reachable.refl _⟩
    have hXeq : X = M.E :=
      hXsep.eq_empty_or_eq_ground.resolve_left (Set.Nonempty.ne_empty ⟨e₀, he₀X⟩)
    have hvX : v.val ∈ X := by rw [hXeq]; exact v.property
    exact hvX.2.2
  · refine connected_of_forall_circuitRel fun x hx y hy ↦ ?_
    exact hB.circuitRel_of_reachable (hgraph ⟨x, hx⟩ ⟨y, hy⟩)

/-- Fundamental circuits in `N := (M ／ (B \ S)) ↾ S` agree with intersections of fundamental
circuits in `M` with `S` for elements of `S \ B`. -/
private lemma fundCircuit_contract_restrict_eq (hB : M.IsBase B) {S : Set α} (hSE : S ⊆ M.E)
    {y : α} (hyS : y ∈ S) (hyB : y ∉ B) :
    ((M ／ (B \ S)) ↾ S).fundCircuit y (B ∩ S) = M.fundCircuit y B ∩ S := by
  set C := B \ S
  have hCind : M.Indep C := hB.indep.subset sdiff_subset
  have hdj : Disjoint (B ∩ S) C := disjoint_sdiff_right.mono_left inter_subset_right
  have hBS_base : ((M ／ C) ↾ S).IsBase (B ∩ S) := by
    have hB_con : (M ／ C).IsBase (B ∩ S) := by
      rw [hCind.contract_isBase_iff]
      exact ⟨by rwa [inter_union_sdiff], hdj⟩
    have hBS_sub : B ∩ S ⊆ S := inter_subset_right
    have hBS_ind : ((M ／ C) ↾ S).Indep (B ∩ S) :=
      restrict_indep_iff.mpr ⟨hB_con.indep, hBS_sub⟩
    refine hBS_ind.isBase_of_forall_insert fun e he ↦ ?_
    rw [restrict_ground_eq] at he
    rw [restrict_indep_iff, not_and]
    intro hMC_ind
    have he_notC : e ∉ C := fun h ↦ h.2 he.1
    have hMC_E : e ∈ (M ／ C).E := ⟨hSE he.1, he_notC⟩
    exact absurd (hB_con.insert_dep ⟨hMC_E, he.2⟩).not_indep (not_not.mpr hMC_ind)
  have hFC_sub : ((M ／ C) ↾ S).fundCircuit y (B ∩ S) ⊆ insert y (B ∩ S) :=
    fundCircuit_subset_insert _ _ _
  ext x
  by_cases hxy : x = y
  · subst hxy
    simp [mem_fundCircuit, hyS]
  · have hset_of_mem : x ∈ S → insert y (B ∩ S) \ {x} ∪ C = insert y B \ {x} := fun hxS ↦ by
      ext z
      simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff, mem_singleton_iff, C]
      constructor
      · rintro (⟨hz | ⟨hzB, _⟩, hzx⟩ | ⟨hzB, hzS⟩)
        · exact ⟨Or.inl hz, hzx⟩
        · exact ⟨Or.inr hzB, hzx⟩
        · exact ⟨Or.inr hzB, fun hzx ↦ hzS (hzx ▸ hxS)⟩
      · rintro ⟨rfl | hzB, hzx⟩
        · exact Or.inl ⟨Or.inl rfl, hzx⟩
        · by_cases hzS : z ∈ S
          · exact Or.inl ⟨Or.inr ⟨hzB, hzS⟩, hzx⟩
          · exact Or.inr ⟨hzB, hzS⟩
    constructor
    · intro hx
      have hxBS : x ∈ B ∩ S := (hFC_sub hx).resolve_left hxy
      refine ⟨?_, hxBS.2⟩
      rw [hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hSE hyS) hyB]
      have hx_ind := (hBS_base.indep.mem_fundCircuit_iff
        (hBS_base.closure_eq ▸ (by rw [restrict_ground_eq]; exact hyS)) (fun h ↦ hyB h.1)).mp hx
      rw [restrict_indep_iff, hCind.contract_indep_iff, hset_of_mem hxBS.2] at hx_ind
      exact hx_ind.1.2
    · rintro ⟨hxFC, hxS⟩
      rw [hBS_base.indep.mem_fundCircuit_iff
        (hBS_base.closure_eq ▸ (by rw [restrict_ground_eq]; exact hyS)) (fun h ↦ hyB h.1)]
      have hMind := (hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hSE hyS) hyB).mp hxFC
      rw [restrict_indep_iff]
      refine ⟨?_, sdiff_subset.trans (insert_subset hyS inter_subset_right)⟩
      rw [hCind.contract_indep_iff, hset_of_mem hxS]
      refine ⟨disjoint_left.mpr fun z hz1 hz2 ↦ ?_, hMind⟩
      rcases hz1.1 with rfl | hzBS
      · exact hz2.2 hyS
      · exact hz2.2 hzBS.2

/-- Given a finite matroid `M`, a base `B`, and a subset `S ⊆ M.E` inducing a connected subgraph of
`M.fundamentalGraph B`, the minor `N := (M ／ (B \ S)) ↾ S` has ground set `S`, base `B ∩ S`,
is connected, and satisfies base-lifting `N.IsBase B' → M.IsBase (B' ∪ (B \ S))` with `B' ⊆ S` and
`Disjoint B' (B \ S)`. -/
theorem connected_minor_of_connected_induced [M.Finite] (hB : M.IsBase B)
    (hSE : S ⊆ M.E) (hconn : ((M.fundamentalGraph B).induce S).Connected) :
    let N := (M ／ (B \ S)) ↾ S
    N.E = S ∧ N.IsBase (B ∩ S) ∧ N.Connected ∧
      ∀ B', N.IsBase B' → B' ⊆ S ∧ Disjoint B' (B \ S) ∧ M.IsBase (B' ∪ (B \ S)) := by
  intro N
  have hNE : N.E = S := restrict_ground_eq
  have hCind : M.Indep (B \ S) := hB.indep.subset sdiff_subset
  have hS_sub : S ⊆ (M ／ (B \ S)).E := by
    rw [contract_ground]
    exact subset_sdiff.mpr ⟨hSE, disjoint_sdiff_right⟩
  have hdj : Disjoint (B ∩ S) (B \ S) := disjoint_sdiff_right.mono_left inter_subset_right
  have hB_con : (M ／ (B \ S)).IsBase (B ∩ S) := by
    rw [hCind.contract_isBase_iff]
    exact ⟨by rwa [inter_union_sdiff], hdj⟩
  have hN_base : N.IsBase (B ∩ S) := by
    have hBS_ind : N.Indep (B ∩ S) := restrict_indep_iff.mpr ⟨hB_con.indep, inter_subset_right⟩
    refine hBS_ind.isBase_of_forall_insert fun e he ↦ ?_
    rw [hNE] at he
    rw [restrict_indep_iff, not_and]
    intro hMC_ind
    exact absurd (hB_con.insert_dep ⟨hS_sub he.1, he.2⟩).not_indep (not_not.mpr hMC_ind)
  have hN_fin : N.Finite := ⟨by rw [hNE]; exact M.set_finite S hSE⟩
  have hN_ne : N.Nonempty := ⟨by
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    exact ⟨v, hNE ▸ hv⟩⟩
  have hgraph_iso : ((N.fundamentalGraph (B ∩ S)).induce N.E) ≃g
      ((M.fundamentalGraph B).induce S) :=
    { toFun := fun x ↦ ⟨x.val, hNE ▸ x.property⟩
      invFun := fun y ↦ ⟨y.val, hNE.symm ▸ y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        have huS : u ∈ S := hNE ▸ hu
        have hvS : v ∈ S := hNE ▸ hv
        simp only [SimpleGraph.induce_adj, fundamentalGraph_adj_iff, hNE]
        constructor
        · rintro (⟨huB, ⟨_, hvB⟩, huFC⟩ | ⟨hvB, ⟨_, huB⟩, hvFC⟩)
          · have hvBS : v ∉ B ∩ S := fun h ↦ hvB h.1
            refine Or.inl ⟨⟨huB, huS⟩, ⟨hvS, hvBS⟩, ?_⟩
            rw [fundCircuit_contract_restrict_eq hB hSE hvS hvB]
            exact ⟨huFC, huS⟩
          · have huBS : u ∉ B ∩ S := fun h ↦ huB h.1
            refine Or.inr ⟨⟨hvB, hvS⟩, ⟨huS, huBS⟩, ?_⟩
            rw [fundCircuit_contract_restrict_eq hB hSE huS huB]
            exact ⟨hvFC, hvS⟩
        · rintro (⟨huBS, ⟨_, hvBS⟩, huFC⟩ | ⟨hvBS, ⟨_, huBS⟩, hvFC⟩)
          · have hvB : v ∉ B := fun h ↦ hvBS ⟨h, hvS⟩
            rw [fundCircuit_contract_restrict_eq hB hSE hvS hvB] at huFC
            exact Or.inl ⟨huBS.1, ⟨hSE hvS, hvB⟩, huFC.1⟩
          · have huB : u ∉ B := fun h ↦ huBS ⟨h, huS⟩
            rw [fundCircuit_contract_restrict_eq hB hSE huS huB] at hvFC
            exact Or.inr ⟨hvBS.1, ⟨hSE huS, huB⟩, hvFC.1⟩ }
  have hN_conn : N.Connected := by
    rw [connected_iff_fundamentalGraph_connected hN_base]
    exact hgraph_iso.connected_iff.mpr hconn
  refine ⟨hNE, hN_base, hN_conn, fun B' hB' ↦ ?_⟩
  have hB'S : B' ⊆ S := hNE ▸ hB'.subset_ground
  have hdisj : Disjoint B' (B \ S) := disjoint_sdiff_right.mono_left hB'S
  have hB'_con_ind : (M ／ (B \ S)).Indep B' := (restrict_indep_iff.mp hB'.indep).1
  have hB'_card : B'.encard = (B ∩ S).encard := by
    rw [hB'.encard_eq_eRank, hN_base.encard_eq_eRank]
  have hB'_con_base : (M ／ (B \ S)).IsBase B' := by
    refine hB'_con_ind.isBase_of_eRk_ge hB'.finite ?_
    rw [hB'_con_ind.eRk_eq_encard, hB'_card, hB_con.encard_eq_eRank]
  exact ⟨hB'S, hdisj, (hCind.contract_isBase_iff.mp hB'_con_base).1⟩

/-- Helper lemma: removing a vertex `v` from a connected induced subgraph `G.induce S` with
`|S| ≥ 3` yields a connected induced subgraph `G.induce (S \ {v})` keeping a prescribed element
`e`. -/
private lemma exists_mem_ne_connected_induce_sdiff {G : SimpleGraph α} {S : Set α} {e : α}
    (hSfin : S.Finite) (hconn : (G.induce S).Connected) (hcard : 3 ≤ S.ncard) :
    ∃ v ∈ S, v ≠ e ∧ (G.induce (S \ {v})).Connected := by
  classical
  have : Finite S := hSfin.to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hS_nontriv : Nontrivial S := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have hcard_eq : Fintype.card S = S.ncard := by
      rw [ncard_eq_toFinset_card S hSfin, Set.Finite.card_toFinset]
    omega
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  obtain ⟨u, w, huw, hdu, hdw⟩ := hTtree.exists_ne_and_degree_eq_one
  have hchoice : ∃ v : S, v.val ≠ e ∧ T.degree v = 1 := by
    by_cases hue : u.val = e
    · refine ⟨w, fun hwe ↦ huw (Subtype.ext (hue.trans hwe.symm)), hdw⟩
    · exact ⟨u, hue, hdu⟩
  obtain ⟨v, hve, hdv⟩ := hchoice
  have hT_conn : (T.induce ({v}ᶜ : Set S)).Connected :=
    hTtree.connected.induce_compl_singleton_of_degree_eq_one hdv
  have hG_conn : ((G.induce S).induce ({v}ᶜ : Set S)).Connected :=
    hT_conn.mono fun _ _ h ↦ hTG h
  let φ : ((G.induce S).induce ({v}ᶜ : Set S)) ≃g G.induce (S \ {v.val}) :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.val.property, fun hxv ↦ x.property (Subtype.ext hxv)⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 (congr_arg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨v.val, v.property, hve, φ.connected_iff.mp hG_conn⟩

/-- Auxiliary descending construction of a strictly nested connected vertex chain in a finite
connected induced graph `G.induce S`. -/
private lemma exists_nested_connected_sets {G : SimpleGraph α} :
    ∀ (m : ℕ) (S : Set α) (e : α),
      S.Finite → (G.induce S).Connected → e ∈ S → S.ncard = m + 2 →
      ∃ f : Fin (m + 1) → Set α,
        e ∈ f 0 ∧
        f ⟨m, Nat.lt_succ_self m⟩ = S ∧
        (∀ h : Fin (m + 1), (f h).ncard = h.val + 2) ∧
        (∀ (h : Fin (m + 1)) (hh : h.val + 1 < m + 1), f h ⊂ f ⟨h.val + 1, hh⟩) ∧
        (∀ h : Fin (m + 1), (G.induce (f h)).Connected)
  | 0, S, e, _, hconn, heS, hcard => by
    refine ⟨fun _ ↦ S, heS, rfl, fun h ↦ by
        cases h using Fin.cases with
        | zero => exact hcard
        | succ i => exact Fin.elim0 i,
      fun h hh ↦ by omega, fun _ ↦ hconn⟩
  | m + 1, S, e, hSfin, hconn, heS, hcard => by
    obtain ⟨v, hvS, hve, hconn'⟩ :=
      exists_mem_ne_connected_induce_sdiff (e := e) hSfin hconn (by omega)
    have hS'fin : (S \ {v}).Finite := hSfin.subset sdiff_subset
    have hS'card : (S \ {v}).ncard = m + 2 := by
      have := ncard_sdiff_singleton_add_one hvS hSfin
      omega
    obtain ⟨g, hg0, hglast, hgcard, hgss, hgconn⟩ :=
      exists_nested_connected_sets m (S \ {v}) e hS'fin hconn' ⟨heS, Ne.symm hve⟩ hS'card
    let f : Fin (m + 2) → Set α := fun i ↦
      if hi : i.val < m + 1 then g ⟨i.val, hi⟩ else S
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [f, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      exact hg0
    · simp only [f, lt_self_iff_false, ↓reduceDIte]
    · intro h
      by_cases hi : h.val < m + 1
      · simp only [f, hi, ↓reduceDIte]
        exact hgcard ⟨h.val, hi⟩
      · simp only [f, hi, ↓reduceDIte]
        have heq : h.val = m + 1 := by omega
        rw [hcard, heq]
    · intro h hh
      by_cases hi : h.val + 1 < m + 1
      · have hi0 : h.val < m + 1 := by omega
        simp only [f, hi0, hi, ↓reduceDIte]
        exact hgss ⟨h.val, hi0⟩ hi
      · have hi0 : h.val < m + 1 := by omega
        have heq : h.val = m := by omega
        simp only [f, hi0, hi, ↓reduceDIte]
        have hgeq : g ⟨h.val, hi0⟩ = S \ {v} := by
          convert hglast using 2
          exact Fin.ext heq
        rw [hgeq]
        exact ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦
          (hEq.symm ▸ hvS : v ∈ S \ {v}).2 rfl⟩
    · intro h
      by_cases hi : h.val < m + 1
      · have hfh : f h = g ⟨h.val, hi⟩ := dite_eq_left hi
        rw [hfh]
        exact hgconn ⟨h.val, hi⟩
      · have hfh : f h = S := dite_eq_right hi
        rw [hfh]
        exact hconn

/-- Every connected finite matroid `M` with `2 ≤ M.E.ncard`, element `e ∈ M.E`, and base `B`
admits a strictly nested chain `S : Fin (M.E.ncard - 1) → Set α` starting at `e ∈ S 0`, ending at
`M.E`, with `(S h).ncard = h + 2`, such that every `S h` induces a connected subgraph of
`M.fundamentalGraph B` and hence each minor `N_h := (M ／ (B \ S h)) ↾ S h` is connected with
`1 ≤ N_h.rank` and `N_h.rank < (S h).ncard`. -/
theorem exists_nested_connected_chain [M.Finite] [M.Connected] (hB : M.IsBase B)
    (he : e ∈ M.E) (hcard : 2 ≤ M.E.ncard) :
    let q := M.E.ncard - 1
    ∃ S : Fin q → Set α,
      e ∈ S ⟨0, by omega⟩ ∧
      S ⟨q - 1, by omega⟩ = M.E ∧
      (∀ h : Fin q, S h ⊆ M.E) ∧
      (∀ h : Fin q, (S h).ncard = h.val + 2) ∧
      (∀ (h : Fin q) (hh : h.val + 1 < q), S h ⊂ S ⟨h.val + 1, hh⟩) ∧
      (∀ h : Fin q, ((M.fundamentalGraph B).induce (S h)).Connected) ∧
      (∀ h : Fin q,
        let N := (M ／ (B \ S h)) ↾ S h
        N.Connected ∧ 1 ≤ N.rank ∧ N.rank < (S h).ncard) := by
  intro q
  have : M.Nonempty := ⟨⟨e, he⟩⟩
  have hGconn : ((M.fundamentalGraph B).induce M.E).Connected :=
    (connected_iff_fundamentalGraph_connected hB).mp inferInstance
  set m := M.E.ncard - 2
  have hq_eq : q = m + 1 := by omega
  have hEcard : M.E.ncard = m + 2 := by omega
  obtain ⟨f, hf0, hflast, hfcard, hfss, hfconn⟩ :=
    exists_nested_connected_sets (G := M.fundamentalGraph B) m M.E e
      M.ground_finite hGconn he hEcard
  let castFin : Fin q → Fin (m + 1) := fun h ↦ ⟨h.val, by omega⟩
  let S : Fin q → Set α := fun h ↦ f (castFin h)
  have hS_sub_aux : ∀ (k : ℕ) (hk : k < m + 1) (i : Fin (m + 1)), i.val ≤ k →
      f i ⊆ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk i hik
      have hi : i = ⟨0, hk⟩ := Fin.ext (by change i.val = 0; omega)
      rw [hi]
    | succ k ih =>
      intro hk i hik
      by_cases hik' : i.val ≤ k
      · exact (ih (by omega) i hik').trans (hfss ⟨k, by omega⟩ hk).subset
      · have hi : i = ⟨k + 1, hk⟩ := Fin.ext (by change i.val = k + 1; omega)
        rw [hi]
  have hS_sub : ∀ h : Fin q, S h ⊆ M.E := fun h ↦ by
    rw [← hflast]
    exact hS_sub_aux m (Nat.lt_succ_self m) (castFin h) (by change h.val ≤ m; omega)
  refine ⟨S, ?_, ?_, hS_sub, fun h ↦ hfcard (castFin h), fun h hh ↦ ?_,
    fun h ↦ hfconn (castFin h), fun h ↦ ?_⟩
  · exact hf0
  · change f ⟨q - 1, _⟩ = M.E
    have hqm : (⟨q - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext (by change q - 1 = m; omega)
    rw [hqm]
    exact hflast
  · exact hfss (castFin h) (by change h.val + 1 < m + 1; omega)
  · intro N
    obtain ⟨hNE, hNbase, hNconn, _⟩ :=
      connected_minor_of_connected_induced hB (hS_sub h) (hfconn (castFin h))
    have hN_fin : N.Finite := ⟨by rw [hNE]; exact M.set_finite (S h) (hS_sub h)⟩
    have hScard_ge : 2 ≤ (S h).ncard := by
      have h1 : (S h).ncard = h.val + 2 := hfcard (castFin h)
      omega
    have hrank_pos : 1 ≤ N.rank := by
      by_contra hr0
      have hr0' : N.rank = 0 := by omega
      obtain ⟨x, hx⟩ : (S h).Nonempty := (ncard_pos (M.set_finite _ (hS_sub h))).mp (by omega)
      have hx_loop : N.IsLoop x := by
        by_contra hnotloop
        have hnl : N.IsNonloop x := (isNonloop_iff_notMem_loops (hNE ▸ hx)).mpr hnotloop
        have h1 : 1 ≤ N.rank := by
          have hle := N.rk_le_rank {x}
          rwa [hnl.indep.rk_eq_ncard, ncard_singleton] at hle
        omega
      have hNE_sing : N.E = {x} := hx_loop.eq_singleton_of_connected
      rw [hNE] at hNE_sing
      rw [hNE_sing, ncard_singleton] at hScard_ge
      omega
    have hrank_lt : N.rank < (S h).ncard := by
      have hle : N.rank ≤ (S h).ncard := by
        rw [← hNbase.ncard_eq_rank]
        exact ncard_le_ncard inter_subset_right (M.set_finite _ (hS_sub h))
      refine lt_of_le_of_ne hle fun hEq ↦ ?_
      have hBS_eq : B ∩ S h = S h :=
        eq_of_subset_of_ncard_le inter_subset_right
          (by rw [hNbase.ncard_eq_rank, hEq]) (M.set_finite _ (hS_sub h))
      obtain ⟨x, hx⟩ : (S h).Nonempty := (ncard_pos (M.set_finite _ (hS_sub h))).mp (by omega)
      have hx_coloop : N.IsColoop x := by
        rw [isColoop_iff_forall_notMem_isCircuit (hNE ▸ hx)]
        intro C hC _
        have hCS : C ⊆ S h := hNE ▸ hC.subset_ground
        exact hC.not_indep (hNbase.indep.subset (hBS_eq.symm ▸ hCS))
      have hNE_sing : N.E = {x} := hx_coloop.eq_singleton_of_connected
      rw [hNE] at hNE_sing
      rw [hNE_sing, ncard_singleton] at hScard_ge
      omega
    exact ⟨hNconn, hrank_pos, hrank_lt⟩

end FundamentalGraph

end Matroid
