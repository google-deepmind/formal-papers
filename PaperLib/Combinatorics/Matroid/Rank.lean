module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Tactic.TautoSet

/-!
# Natural-Number Rank, Nullity, Isomorphisms, and Uniform Matroids

This module develops natural-number rank, nullity, and corank invariants on `Matroid α`, bundled
matroid isomorphisms across distinct ambient types, and uniform matroids with their Whitney
duality and minor-closure isomorphisms:

## Main declarations
- `Matroid.rank`, `Matroid.rk`, `Matroid.nullity`, `Matroid.corank`: natural-number invariants.
- `Matroid.isSubmodular_finset_rk`, `Matroid.isSubmodular_rk`: `TauCeti.IsSubmodular` bridges.
- `Matroid.contract_eRk_add_eRk`, `Matroid.contract_rk_add_rk`, `Matroid.dual_rk_add_rank`,
  `Matroid.dual_corank_eq_nullity_compl`: minor and Whitney dual rank/nullity/corank identities.
- `Matroid.Iso`, `Matroid.Iso.image`, `Matroid.IsIso`: bundled matroid isomorphisms and invariance.
- `Matroid.unifOn`, `Matroid.unif`, `Matroid.unifOn_dual_eq`, `Matroid.unifDeleteElemIso`,
  `Matroid.unifContractElemIso`: uniform matroids, Whitney duality, and minor isomorphisms.

## References

* Shuchi Chawla, Kira Goldner, Anna R. Karlin, J. Benjamin Miller, *Non-Adaptive Matroid Prophet
  Inequalities*, arXiv:2011.09406 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Set.Notation

namespace Matroid

/-! ### 1. Natural-Number Rank, Nullity, and Corank -/

section NatRank

variable {α : Type*} {M N : Matroid α} {I B C D X Y : Set α} {e : α}

/-- Natural-number rank of `M`, equal to `M.eRank.toNat` (`0` when `M` has infinite rank). -/
noncomputable def rank (M : Matroid α) : ℕ := M.eRank.toNat

/-- Unfolded definition of `Matroid.rank`. -/
lemma rank_def (M : Matroid α) : M.rank = M.eRank.toNat := rfl

/-- Casting `M.rank` to `ℕ∞` recovers `M.eRank` for any finite-rank matroid. -/
@[simp] lemma cast_rank_eq (M : Matroid α) [RankFinite M] : (M.rank : ℕ∞) = M.eRank :=
  ENat.natCast_toNat (M.eRank_ne_top_iff.mpr ‹RankFinite M›)

/-- Every base of a matroid `M` has `ncard` equal to `M.rank`. -/
lemma IsBase.ncard_eq_rank (hB : M.IsBase B) : B.ncard = M.rank := by
  rw [ncard_def, hB.encard_eq_eRank, rank_def]

/-- Natural-number rank of a set `X` in `M`, equal to `(M.eRk X).toNat` (`0` when `¬IsRkFinite`). -/
noncomputable def rk (M : Matroid α) (X : Set α) : ℕ := (M.eRk X).toNat

/-- Unfolded definition of `Matroid.rk`. -/
lemma rk_def (M : Matroid α) (X : Set α) : M.rk X = (M.eRk X).toNat := rfl

/-- The natural-number rank of the empty set is `0`. -/
@[simp] lemma rk_empty (M : Matroid α) : M.rk ∅ = 0 := by simp [rk_def]

/-- The natural-number rank of the ground set `M.E` equals `M.rank`. -/
@[simp] lemma rk_ground (M : Matroid α) : M.rk M.E = M.rank := by simp [rk_def, rank_def]

/-- Intersecting `X` with `M.E` does not change `M.rk X`. -/
@[simp] lemma rk_inter_ground (M : Matroid α) (X : Set α) : M.rk (X ∩ M.E) = M.rk X := by
  simp [rk_def]

/-- Taking the matroid closure does not change `M.rk X`. -/
@[simp] lemma rk_closure_eq (M : Matroid α) (X : Set α) : M.rk (M.closure X) = M.rk X := by
  simp [rk_def]

/-- The natural-number rank of `X` in the restriction `M ↾ R` equals `M.rk (X ∩ R)`. -/
@[simp] lemma restrict_rk_eq' (M : Matroid α) (R X : Set α) : (M ↾ R).rk X = M.rk (X ∩ R) := by
  simp [rk_def]

/-- Restriction rank agrees with ambient rank on subsets of the restriction ground set. -/
lemma restrict_rk_eq (M : Matroid α) {R : Set α} (h : X ⊆ R) : (M ↾ R).rk X = M.rk X := by
  rw [restrict_rk_eq', inter_eq_self_of_subset_left h]

/-- Casting `M.rk X` to `ℕ∞` recovers `M.eRk X` whenever `X` has finite rank in `M`. -/
@[simp] lemma cast_rk_eq (hX : M.IsRkFinite X) : (M.rk X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (eRk_ne_top_iff.mpr hX)

/-- The natural-number rank of an independent set equals its `ncard`. -/
lemma Indep.rk_eq_ncard (hI : M.Indep I) : M.rk I = I.ncard := by
  rw [rk_def, hI.eRk_eq_encard, ncard_def]

/-- If `I` is an `IsBasis'` of `X` in `M`, then `M.rk X = I.ncard`. -/
lemma IsBasis'.rk_eq_ncard (hI : M.IsBasis' I X) : M.rk X = I.ncard := by
  rw [rk_def, hI.eRk_eq_encard, ncard_def]

/-- If `I` is a basis of `X` in `M`, then `M.rk X = I.ncard`. -/
lemma IsBasis.rk_eq_ncard (hI : M.IsBasis I X) : M.rk X = I.ncard := hI.isBasis'.rk_eq_ncard

/-- Monotonicity of `M.rk` below a finite-rank set `Y`. -/
lemma rk_mono_of_isRkFinite (hY : M.IsRkFinite Y) (hXY : X ⊆ Y) : M.rk X ≤ M.rk Y := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rk_eq (hY.subset hXY), cast_rk_eq hY]
  exact M.eRk_mono hXY

/-- In a finite-rank matroid, `M.rk` is monotone on `Set α`. -/
lemma rk_mono (M : Matroid α) [RankFinite M] : Monotone M.rk :=
  fun _ _ hXY ↦ rk_mono_of_isRkFinite (M.isRkFinite_set _) hXY

/-- The rank of any finite set `X` is at most `X.ncard`. -/
lemma rk_le_ncard (hX : X.Finite) : M.rk X ≤ X.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rk_eq (M.isRkFinite_of_finite hX), hX.cast_ncard_eq]
  exact M.eRk_le_encard X

/-- Whenever `X ∩ M.E` is finite, `M.rk X` is bounded by `(X ∩ M.E).ncard`. -/
lemma rk_le_ncard_inter_ground (hX : (X ∩ M.E).Finite) : M.rk X ≤ (X ∩ M.E).ncard := by
  rw [← rk_inter_ground]
  exact rk_le_ncard hX

/-- In a finite-rank matroid, every set has rank at most `M.rank`. -/
lemma rk_le_rank (M : Matroid α) [RankFinite M] (X : Set α) : M.rk X ≤ M.rank := by
  rw [← rk_ground, ← rk_inter_ground]
  exact M.rk_mono inter_subset_right

/-- Submodularity of natural-number rank on finite-rank subsets `X` and `Y`. -/
theorem rk_inter_add_rk_union_le (hX : M.IsRkFinite X) (hY : M.IsRkFinite Y) :
    M.rk (X ∩ Y) + M.rk (X ∪ Y) ≤ M.rk X + M.rk Y := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_add,
    cast_rk_eq hX.inter_right, cast_rk_eq (hX.union hY), cast_rk_eq hX, cast_rk_eq hY]
  exact M.eRk_inter_add_eRk_union_le X Y

/-- Submodularity of `M.rk` in any finite-rank matroid. -/
theorem rk_submod (M : Matroid α) [RankFinite M] (X Y : Set α) :
    M.rk (X ∩ Y) + M.rk (X ∪ Y) ≤ M.rk X + M.rk Y :=
  rk_inter_add_rk_union_le (M.isRkFinite_set X) (M.isRkFinite_set Y)

/-- For every matroid `M` (including infinite-rank matroids), restricting `M.rk` to finite subsets
`Finset α` yields a submodular function in the sense of `TauCeti.IsSubmodular`. -/
theorem isSubmodular_finset_rk [DecidableEq α] (M : Matroid α) :
    TauCeti.IsSubmodular (fun A : Finset α ↦ M.rk (A : Set α)) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change M.rk ((A ∪ B : Finset α) : Set α) + M.rk ((A ∩ B : Finset α) : Set α) ≤
    M.rk (A : Set α) + M.rk (B : Set α)
  rw [Finset.coe_union, Finset.coe_inter, add_comm]
  exact rk_inter_add_rk_union_le (M.isRkFinite_of_finite A.finite_toSet)
    (M.isRkFinite_of_finite B.finite_toSet)

/-- In a finite-rank matroid, `M.rk : Set α → ℕ` satisfies `TauCeti.IsSubmodular`. -/
theorem isSubmodular_rk (M : Matroid α) [RankFinite M] : TauCeti.IsSubmodular M.rk :=
  (TauCeti.isSubmodular_def M.rk).mpr fun X Y ↦
    (add_comm (M.rk (X ∪ Y)) (M.rk (X ∩ Y))).trans_le (M.rk_submod X Y)

/-- Inserting one element increases the natural-number rank of a finite-rank set by at most one. -/
lemma rk_insert_le (hX : M.IsRkFinite X) (e : α) : M.rk (insert e X) ≤ M.rk X + 1 := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one,
    cast_rk_eq (hX.insert e), cast_rk_eq hX]
  exact M.eRk_insert_le_add_one e X

/-- Closure-rank characterization: for a finite-rank set `X` and `e ∈ M.E`, `e ∈ M.closure X`
holds if and only if inserting `e` leaves `M.rk` unchanged. -/
theorem mem_closure_iff_rk_insert_eq (hX : M.IsRkFinite X) (he : e ∈ M.E) :
    e ∈ M.closure X ↔ M.rk (insert e X) = M.rk X := by
  refine ⟨fun h ↦ by rw [← rk_closure_eq, closure_insert_eq_of_mem_closure h, rk_closure_eq],
    fun h ↦ by_contra fun hecl ↦ ?_⟩
  have h1 := M.eRk_insert_eq_add_one (X := X) ⟨he, hecl⟩
  rw [← cast_rk_eq (hX.insert e), ← cast_rk_eq hX, ← Nat.cast_one, ← Nat.cast_add,
    Nat.cast_inj, h] at h1
  omega

/-! #### Minor and Dual Rank Identities -/

/-- Deleting `D` computes extended rank via set difference: `(M ＼ D).eRk X = M.eRk (X \ D)`. -/
@[simp] lemma delete_eRk_eq (M : Matroid α) (D X : Set α) : (M ＼ D).eRk X = M.eRk (X \ D) := by
  have h : X ∩ (M.E \ D) = (X \ D) ∩ M.E := by tauto_set
  rw [delete_eq_restrict, restrict_eRk_eq', h, eRk_inter_ground]

/-- Deleting `D` computes natural-number rank via set difference: `(M ＼ D).rk X = M.rk (X \ D)`. -/
@[simp] lemma delete_rk_eq (M : Matroid α) (D X : Set α) : (M ＼ D).rk X = M.rk (X \ D) := by
  rw [rk_def, delete_eRk_eq, rk_def]

/-- Deleting a coloop drops `eRank` by `1` (stated in addition form). -/
lemma IsColoop.deleteElem_eRank_add_one_eq (he : M.IsColoop e) :
    (M ＼ {e}).eRank + 1 = M.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hB' : (M ＼ {e}).IsBase (B \ {e}) := by
    rw [delete_isBase_iff]
    refine (hB.indep.sdiff {e}).isBasis_of_subset_of_subset_closure
      (sdiff_subset_sdiff_left hB.subset_ground) ?_
    rw [closure_sdiff_eq_of_subset_coloops _ (singleton_subset_iff.mpr he), hB.closure_eq]
  rw [← hB'.encard_eq_eRank, ← hB.encard_eq_eRank,
    encard_sdiff_singleton_add_one (he.mem_of_isBase hB)]

/-- Deleting a coloop in a finite-rank matroid drops `rank` by `1`. -/
lemma IsColoop.deleteElem_rank_add_one_eq [RankFinite M] (he : M.IsColoop e) :
    (M ＼ {e}).rank + 1 = M.rank := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_one, cast_rank_eq, cast_rank_eq]
  exact he.deleteElem_eRank_add_one_eq

/-- Deleting an element that is not a coloop preserves `eRank`. -/
lemma deleteElem_eRank_eq_of_not_isColoop (he : ¬ M.IsColoop e) :
    (M ＼ {e}).eRank = M.eRank := by
  by_cases heE : e ∈ M.E
  · rw [delete_eq_restrict, ((isColoop_iff_sdiff_not_spanning.not_left.mp he)).eRank_restrict]
  · rw [deleteElem_eq_self heE]

/-- Deleting an element that is not a coloop preserves `rank`. -/
lemma deleteElem_rank_eq_of_not_isColoop (he : ¬ M.IsColoop e) : (M ＼ {e}).rank = M.rank := by
  rw [rank_def, deleteElem_eRank_eq_of_not_isColoop he, rank_def]

/-- Unconditional `ℕ∞`-rank contraction identity: `(M ／ C).eRk X + M.eRk C = M.eRk (X ∪ C)`. -/
theorem contract_eRk_add_eRk (M : Matroid α) (C X : Set α) :
    (M ／ C).eRk X + M.eRk C = M.eRk (X ∪ C) := by
  obtain ⟨IC, hIC⟩ := M.exists_isBasis' C
  obtain ⟨IX, hIX⟩ := (M ／ C).exists_isBasis' X
  have hIX_ind : M.Indep (IX ∪ IC) ∧ Disjoint C IX := hIC.contract_indep_iff.mp hIX.indep
  have hbasis : M.IsBasis' (IX ∪ IC) (X ∪ C) := by
    rw [isBasis'_iff_isBasis_inter_ground]
    refine hIX_ind.1.isBasis_of_subset_of_subset_closure
      (subset_inter (union_subset_union hIX.subset hIC.subset) hIX_ind.1.subset_ground) ?_
    have hcl1 : (X \ C) ∩ M.E ⊆ M.closure (IX ∪ C) := by
      have hsub : (X \ C) ∩ M.E = X ∩ (M ／ C).E := by rw [contract_ground]; tauto_set
      have hcl_c := hIX.isBasis_inter_ground.subset_closure
      rw [contract_closure_eq, ← hsub] at hcl_c
      exact fun x hx ↦ (hcl_c hx).1
    rw [closure_union_congr_right hIC.closure_eq_closure]
    rintro x ⟨hxX | hxC, hxE⟩
    · by_cases hxC' : x ∈ C
      · exact M.mem_closure_of_mem' (Or.inr hxC') hxE
      · exact hcl1 ⟨⟨hxX, hxC'⟩, hxE⟩
    · exact M.mem_closure_of_mem' (Or.inr hxC) hxE
  rw [← hIX.encard_eq_eRk, ← hIC.encard_eq_eRk, ← hbasis.encard_eq_eRk,
    encard_union_eq (hIX_ind.2.symm.mono_right hIC.subset)]

/-- Finite-rank sets remain finite-rank after contracting any set `C`. -/
lemma IsRkFinite.contract (hX : M.IsRkFinite X) (C : Set α) : (M ／ C).IsRkFinite X := by
  obtain ⟨IC, hIC⟩ := M.exists_isBasis' C
  obtain ⟨IX, hIX⟩ := (M ／ C).exists_isBasis' X
  exact hIX.isRkFinite_of_finite <|
    hX.finite_of_indep_subset ((hIC.contract_indep_iff.mp hIX.indep).1.subset subset_union_left)
      hIX.subset

/-- Natural-number contraction rank identity on finite-rank sets `C` and `X`. -/
theorem contract_rk_add_rk (hC : M.IsRkFinite C) (hX : M.IsRkFinite X) :
    (M ／ C).rk X + M.rk C = M.rk (X ∪ C) := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, cast_rk_eq (hX.contract C), cast_rk_eq hC,
    cast_rk_eq (hX.union hC)]
  exact M.contract_eRk_add_eRk C X

/-- Natural-number contraction rank identity in a finite-rank matroid. -/
lemma contract_rk_add_rk_eq (M : Matroid α) [RankFinite M] (C X : Set α) :
    (M ／ C).rk X + M.rk C = M.rk (X ∪ C) :=
  contract_rk_add_rk (M.isRkFinite_set C) (M.isRkFinite_set X)

/-- Contracting a nonloop drops `eRank` by `1`. -/
lemma IsNonloop.contractElem_eRank_add_one_eq (he : M.IsNonloop e) :
    (M ／ {e}).eRank + 1 = M.eRank := by
  have h := M.contract_eRk_add_eRk {e} (M.E \ {e})
  have hunion : M.E \ {e} ∪ {e} = M.E :=
    sdiff_union_of_subset (singleton_subset_iff.mpr he.mem_ground)
  rw [hunion, eRk_ground, he.eRk_eq, ← contract_ground, eRk_ground] at h
  exact h

/-- Contracting a nonloop in a finite-rank matroid drops `rank` by `1`. -/
lemma IsNonloop.contractElem_rank_add_one_eq [RankFinite M] (he : M.IsNonloop e) :
    (M ／ {e}).rank + 1 = M.rank := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_one, cast_rank_eq, cast_rank_eq]
  exact he.contractElem_eRank_add_one_eq

/-- Additivity of extended set rank `eRk` across a disjoint sum of matroids. -/
@[simp] lemma disjointSum_eRk (M N : Matroid α) (h : Disjoint M.E N.E) (X : Set α) :
    (M.disjointSum N h).eRk X = M.eRk X + N.eRk X := by
  obtain ⟨IM, hIM⟩ := M.exists_isBasis (X ∩ M.E)
  obtain ⟨IN, hIN⟩ := N.exists_isBasis (X ∩ N.E)
  have hIM_E : IM ⊆ M.E := hIM.indep.subset_ground
  have hIN_E : IN ⊆ N.E := hIN.indep.subset_ground
  have hB : (M.disjointSum N h).IsBasis (IM ∪ IN) (X ∩ (M.E ∪ N.E)) := by
    rw [disjointSum_isBasis_iff]
    have h1 : (IM ∪ IN) ∩ M.E = IM := by
      rw [union_inter_distrib_right, inter_eq_self_of_subset_left hIM_E,
        (h.symm.mono_left hIN_E).inter_eq, union_empty]
    have h2 : (IM ∪ IN) ∩ N.E = IN := by
      rw [union_inter_distrib_right, (h.mono_left hIM_E).inter_eq,
        inter_eq_self_of_subset_left hIN_E, empty_union]
    rw [h1, h2, inter_assoc, inter_eq_self_of_subset_right subset_union_left,
      inter_assoc, inter_eq_self_of_subset_right subset_union_right]
    exact ⟨hIM, hIN, (union_subset_union hIM.subset hIN.subset).trans
      (inter_union_distrib_left X M.E N.E).symm.subset, inter_subset_right⟩
  rw [← (M.disjointSum N h).eRk_inter_ground X, disjointSum_ground_eq, ← hB.encard_eq_eRk,
    encard_union_eq (h.mono hIM_E hIN_E), hIM.encard_eq_eRk, hIN.encard_eq_eRk,
    eRk_inter_ground, eRk_inter_ground]

/-- Additivity of extended matroid rank `eRank` across a disjoint sum of matroids. -/
@[simp] lemma disjointSum_eRank (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).eRank = M.eRank + N.eRank := by
  rw [eRank_def, disjointSum_ground_eq, disjointSum_eRk, eRk_ground_union, eRk_union_ground]

/-- Additivity of natural-number set rank across a disjoint sum of matroids. -/
lemma disjointSum_rk (h : Disjoint M.E N.E) (hXM : M.IsRkFinite X) (hXN : N.IsRkFinite X) :
    (M.disjointSum N h).rk X = M.rk X + N.rk X := by
  have hXsum : (M.disjointSum N h).IsRkFinite X := eRk_lt_top_iff.mp <| by
    rw [disjointSum_eRk]; exact ENat.add_lt_top.mpr ⟨hXM.eRk_lt_top, hXN.eRk_lt_top⟩
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, cast_rk_eq hXsum, cast_rk_eq hXM, cast_rk_eq hXN]
  exact disjointSum_eRk M N h X

/-- Additivity of natural-number matroid rank across a disjoint sum of finite-rank matroids. -/
lemma disjointSum_rank (M N : Matroid α) [RankFinite M] [RankFinite N] (h : Disjoint M.E N.E) :
    (M.disjointSum N h).rank = M.rank + N.rank := by
  rw [← rk_ground, disjointSum_ground_eq,
    disjointSum_rk h (M.isRkFinite_set _) (N.isRkFinite_set _),
    ← M.rk_inter_ground (M.E ∪ N.E), ← N.rk_inter_ground (M.E ∪ N.E),
    inter_eq_self_of_subset_right subset_union_left,
    inter_eq_self_of_subset_right subset_union_right, rk_ground, rk_ground]

/-- Whitney's dual rank formula (subtraction-free natural-number form) on a finite matroid:
`M✶.rk X + M.rank = M.rk (M.E \ X) + X.ncard` for every `X ⊆ M.E`. -/
theorem dual_rk_add_rank [M.Finite] (hX : X ⊆ M.E) :
    M✶.rk X + M.rank = M.rk (M.E \ X) + X.ncard := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_add,
    cast_rk_eq (M✶.isRkFinite_set X), cast_rank_eq, cast_rk_eq (M.isRkFinite_set _),
    (M.set_finite X hX).cast_ncard_eq]
  exact M.eRk_dual_add_eRank X hX

/-- In any finite matroid `M`, `M.rank + M✶.rank = M.E.ncard`. -/
theorem rank_add_dual_rank (M : Matroid α) [M.Finite] :
    M.rank + M✶.rank = M.E.ncard := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, cast_rank_eq, cast_rank_eq,
    M.ground_finite.cast_ncard_eq]
  exact M.eRank_add_eRank_dual

/-! #### Nullity and Corank -/

/-- Nullity of a set `X` in `M`, defined as `(X ∩ M.E).ncard - M.rk X`. -/
noncomputable def nullity (M : Matroid α) (X : Set α) : ℕ := (X ∩ M.E).ncard - M.rk X

/-- Unfolded definition of `Matroid.nullity`. -/
lemma nullity_def (M : Matroid α) (X : Set α) : M.nullity X = (X ∩ M.E).ncard - M.rk X := rfl

/-- The nullity of the empty set is `0`. -/
@[simp] lemma nullity_empty (M : Matroid α) : M.nullity ∅ = 0 := by simp [nullity_def]

/-- Intersecting `X` with `M.E` does not change `M.nullity X`. -/
@[simp] lemma nullity_inter_ground (M : Matroid α) (X : Set α) :
    M.nullity (X ∩ M.E) = M.nullity X := by simp [nullity_def]

/-- Rank-nullity identity for any subset `X` whose intersection with `M.E` is finite. -/
lemma rk_add_nullity (hX : (X ∩ M.E).Finite) : M.rk X + M.nullity X = (X ∩ M.E).ncard := by
  have hle : M.rk (X ∩ M.E) ≤ (X ∩ M.E).ncard := rk_le_ncard hX
  rw [nullity_def, ← rk_inter_ground]; omega

/-- A finite subset `X ⊆ M.E` has nullity zero if and only if it is independent in `M`. -/
lemma nullity_eq_zero_iff_indep (hX : X ⊆ M.E) (hfin : X.Finite) :
    M.nullity X = 0 ↔ M.Indep X := by
  rw [nullity_def, inter_eq_self_of_subset_left hX, Nat.sub_eq_zero_iff_le]
  refine ⟨fun hle ↦ ?_, fun hI ↦ by rw [hI.rk_eq_ncard]⟩
  have h_eq : M.rk X = X.ncard := le_antisymm (rk_le_ncard hfin) hle
  rw [indep_iff_eRk_eq_encard_of_finite hfin, ← cast_rk_eq (M.isRkFinite_of_finite hfin),
    ← hfin.cast_ncard_eq, h_eq]

/-- Corank of a set `X` in `M`, defined as `M.rank - M.rk X`. -/
noncomputable def corank (M : Matroid α) (X : Set α) : ℕ := M.rank - M.rk X

/-- Unfolded definition of `Matroid.corank`. -/
lemma corank_def (M : Matroid α) (X : Set α) : M.corank X = M.rank - M.rk X := rfl

/-- The corank of the full ground set `M.E` is `0`. -/
@[simp] lemma corank_ground (M : Matroid α) : M.corank M.E = 0 := by simp [corank_def]

/-- The corank of the empty set equals `M.rank`. -/
@[simp] lemma corank_empty (M : Matroid α) : M.corank ∅ = M.rank := by simp [corank_def]

/-- Intersecting `X` with `M.E` does not change `M.corank X`. -/
@[simp] lemma corank_inter_ground (M : Matroid α) (X : Set α) :
    M.corank (X ∩ M.E) = M.corank X := by simp [corank_def]

/-- Rank-corank identity in a finite-rank matroid. -/
lemma rk_add_corank (M : Matroid α) [RankFinite M] (X : Set α) : M.rk X + M.corank X = M.rank := by
  have hle : M.rk X ≤ M.rank := M.rk_le_rank X
  rw [corank_def]; omega

/-- In a finite-rank matroid, a subset `X ⊆ M.E` has corank zero if and only if it is spanning. -/
lemma corank_eq_zero_iff_spanning [RankFinite M] (hX : X ⊆ M.E) :
    M.corank X = 0 ↔ M.Spanning X := by
  rw [corank_def, Nat.sub_eq_zero_iff_le, spanning_iff_eRk_le hX,
    ← cast_rank_eq, ← cast_rk_eq (M.isRkFinite_set X), Nat.cast_le]

/-- Dual corank equals primal nullity of the ground-set complement in any finite matroid. -/
theorem dual_corank_eq_nullity_compl [M.Finite] (hX : X ⊆ M.E) :
    M✶.corank X = M.nullity (M.E \ X) := by
  have h1 := M.dual_rk_add_rank hX
  have h2 := M.rank_add_dual_rank
  have h3 : X.ncard + (M.E \ X).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite X hX) M.ground_finite.sdiff,
      union_sdiff_cancel hX]
  have h4 := M✶.rk_add_corank X
  have hinter : (M.E \ X) ∩ M.E = M.E \ X := inter_eq_self_of_subset_left sdiff_subset
  have h5 : M.rk (M.E \ X) + M.nullity (M.E \ X) = (M.E \ X).ncard := by
    simpa [hinter] using M.rk_add_nullity (X := M.E \ X) (hinter.symm ▸ M.ground_finite.sdiff)
  omega

/-- Dual nullity equals primal corank of the ground-set complement in any finite matroid. -/
theorem dual_nullity_eq_corank_compl [M.Finite] (hX : X ⊆ M.E) :
    M✶.nullity X = M.corank (M.E \ X) := by
  have h := M✶.dual_corank_eq_nullity_compl (X := M.E \ X) sdiff_subset
  rw [dual_dual, dual_ground, sdiff_sdiff_cancel_left hX] at h
  exact h.symm

end NatRank

/-! ### 2. Bundled Matroid Isomorphisms -/

section Isomorphism

variable {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}

/-- A bundled isomorphism between matroids `M : Matroid α` and `N : Matroid β`: an equivalence
`toEquiv : M.E ≃ N.E` transporting `M.restrictSubtype M.E` onto `N.restrictSubtype N.E`. -/
@[ext]
structure Iso (M : Matroid α) (N : Matroid β) where
  /-- Ground-set equivalence between `M.E` and `N.E`. -/
  toEquiv : M.E ≃ N.E
  /-- Compatibility of `toEquiv` with the matroid structures restricted to `M.E` and `N.E`. -/
  mapEquiv_restrictSubtype' :
    (M.restrictSubtype M.E).mapEquiv toEquiv = N.restrictSubtype N.E

namespace Iso

/-- Transport of `M.restrictSubtype M.E` along `e.toEquiv` equals `N.restrictSubtype N.E`. -/
lemma mapEquiv_restrictSubtype (e : M.Iso N) :
    (M.restrictSubtype M.E).mapEquiv e.toEquiv = N.restrictSubtype N.E :=
  e.mapEquiv_restrictSubtype'

/-- Image of a subset `X : Set α` in `Set β` along `e : M.Iso N` (intersecting with `M.E`). -/
def image (e : M.Iso N) (X : Set α) : Set β := (↑) '' (e.toEquiv '' (M.E ↓∩ X))

/-- Unfolded definition of `Matroid.Iso.image`. -/
lemma image_def (e : M.Iso N) (X : Set α) : e.image X = (↑) '' (e.toEquiv '' (M.E ↓∩ X)) := rfl

/-- The image `e.image X` of any set `X` lies inside the target ground set `N.E`. -/
@[simp] lemma image_subset_ground (e : M.Iso N) (X : Set α) : e.image X ⊆ N.E := by
  rintro y ⟨⟨_, hy⟩, _, rfl⟩; exact hy

/-- Intersecting with `M.E` does not change `e.image X`. -/
lemma image_inter_ground (e : M.Iso N) (X : Set α) : e.image (X ∩ M.E) = e.image X := by
  ext y; simp [image_def]

/-- The image of the empty set under a matroid isomorphism is empty. -/
@[simp] lemma image_empty (e : M.Iso N) : e.image ∅ = ∅ := by simp [image_def]

/-- A matroid isomorphism maps the source ground set `M.E` onto `N.E`. -/
@[simp] lemma image_ground (e : M.Iso N) : e.image M.E = N.E := by
  ext y
  simp only [image_def, mem_image, Subtype.exists]
  exact ⟨fun ⟨_, haN, _, rfl⟩ ↦ haN, fun hy ↦ ⟨y, hy, ⟨(e.toEquiv.symm ⟨y, hy⟩).val,
    (e.toEquiv.symm ⟨y, hy⟩).property, (e.toEquiv.symm ⟨y, hy⟩).property, by simp⟩, rfl⟩⟩

/-- `Iso.image` preserves binary set unions. -/
@[simp] lemma image_union (e : M.Iso N) (X Y : Set α) :
    e.image (X ∪ Y) = e.image X ∪ e.image Y := by
  rw [image_def, preimage_union, Set.image_union, Set.image_union, ← image_def, ← image_def]

/-- `Iso.image` preserves binary set intersections. -/
@[simp] lemma image_inter (e : M.Iso N) (X Y : Set α) :
    e.image (X ∩ Y) = e.image X ∩ e.image Y := by
  rw [image_def, preimage_inter, Set.image_inter e.toEquiv.injective,
    Set.image_inter Subtype.val_injective, ← image_def, ← image_def]

/-- `Iso.image` preserves set differences. -/
@[simp] lemma image_sdiff (e : M.Iso N) (X Y : Set α) :
    e.image (X \ Y) = e.image X \ e.image Y := by
  rw [image_def, preimage_sdiff, Set.image_sdiff e.toEquiv.injective,
    Set.image_sdiff Subtype.val_injective, ← image_def, ← image_def]

/-- Monotonicity of `Iso.image`. -/
lemma image_mono (e : M.Iso N) {X Y : Set α} (hXY : X ⊆ Y) : e.image X ⊆ e.image Y :=
  Set.image_mono (Set.image_mono (preimage_mono hXY))

private lemma preimage_image_eq (e : M.Iso N) (X : Set α) :
    N.E ↓∩ e.image X = e.toEquiv '' (M.E ↓∩ X) := Subtype.val_injective.preimage_image _

private lemma symm_image_preimage_image (e : M.Iso N) (X : Set α) :
    e.toEquiv.symm '' (N.E ↓∩ e.image X) = M.E ↓∩ X := by
  rw [e.preimage_image_eq, e.toEquiv.symm_image_image]

/-- A matroid isomorphism preserves `ℕ∞`-cardinality on subsets of `M.E`. -/
@[simp] lemma encard_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    (e.image X).encard = X.encard := by
  rw [image_def, Subtype.val_injective.encard_image, e.toEquiv.injective.encard_image,
    ← Subtype.val_injective.encard_image, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hX]

/-- A matroid isomorphism preserves `Set.ncard` on subsets of `M.E`. -/
@[simp] lemma ncard_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    (e.image X).ncard = X.ncard := by rw [ncard_def, e.encard_image hX, ← ncard_def]

/-- Construct a bundled matroid isomorphism from a ground-set equivalence `f : M.E ≃ N.E` that
preserves independence of subsets of `M.E` in both directions. -/
def ofForallIndep (f : M.E ≃ N.E)
    (hindep : ∀ I : Set M.E, M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (f '' I))) : M.Iso N where
  toEquiv := f
  mapEquiv_restrictSubtype' := ext_indep (by simp) fun J _ ↦ by
    rw [mapEquiv_indep_iff, restrictSubtype_indep_iff, restrictSubtype_indep_iff,
      hindep (f.symm '' J), f.image_symm_image]

/-- The underlying ground-set equivalence of `ofForallIndep f hindep` is `f`. -/
@[simp] lemma ofForallIndep_toEquiv (f : M.E ≃ N.E)
    (hindep : ∀ I : Set M.E, M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (f '' I))) :
    (ofForallIndep f hindep).toEquiv = f := rfl

/-- Construct a bundled matroid isomorphism from `f : α ≃ β` satisfying `M.mapEquiv f = N`. -/
def ofEquiv {f : α ≃ β} (h : M.mapEquiv f = N) : M.Iso N :=
  let g : M.E ≃ N.E := f.subtypeEquiv fun x ↦ by simp [← h]
  ofForallIndep g fun I ↦ by
    subst h
    rw [mapEquiv_indep_iff]
    have himg : f.symm '' ((↑) '' (g '' I)) = (↑) '' I := by
      ext x; constructor
      · rintro ⟨_, ⟨_, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩; exact ⟨w, hwI, (f.symm_apply_apply w.val).symm⟩
      · rintro ⟨w, hwI, rfl⟩; exact ⟨f w.val, ⟨g w, ⟨w, hwI, rfl⟩, rfl⟩, f.symm_apply_apply w.val⟩
    rw [himg]

/-- Identity isomorphism on a matroid `M`. -/
protected def refl (M : Matroid α) : M.Iso M := ofForallIndep (Equiv.refl M.E) (fun I ↦ by simp)

/-- The underlying equivalence of `Iso.refl M` is `Equiv.refl M.E`. -/
@[simp] lemma refl_toEquiv (M : Matroid α) : (Iso.refl M).toEquiv = Equiv.refl M.E := rfl

/-- The identity isomorphism acts as the identity on subsets of `M.E`. -/
@[simp] lemma refl_image {X : Set α} (hX : X ⊆ M.E) : (Iso.refl M).image X = X := by
  ext x
  simp only [image_def, refl_toEquiv, Equiv.refl_apply, mem_image,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hX hx, hx⟩⟩

/-- Inverse of a matroid isomorphism `e : M.Iso N`. -/
protected def symm (e : M.Iso N) : N.Iso M :=
  ofForallIndep e.toEquiv.symm fun I ↦ by
    simpa [restrictSubtype_indep_iff] using
      congr_arg (fun K ↦ K.Indep I) e.mapEquiv_restrictSubtype.symm

/-- The underlying equivalence of `e.symm` is `e.toEquiv.symm`. -/
@[simp] lemma symm_toEquiv (e : M.Iso N) : e.symm.toEquiv = e.toEquiv.symm := rfl

/-- Inversion of bundled matroid isomorphisms is involutive. -/
@[simp] lemma symm_symm (e : M.Iso N) : e.symm.symm = e := by ext x; rfl

/-- Applying `e.symm.image` after `e.image` recovers any subset `X ⊆ M.E`. -/
@[simp] lemma symm_image_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    e.symm.image (e.image X) = X := by
  rw [image_def, e.preimage_image_eq, symm_toEquiv, e.toEquiv.symm_image_image]
  ext x
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hX hx, hx⟩⟩

/-- Applying `e.image` after `e.symm.image` recovers any subset `Y ⊆ N.E`. -/
@[simp] lemma image_symm_image (e : M.Iso N) {Y : Set β} (hY : Y ⊆ N.E) :
    e.image (e.symm.image Y) = Y := e.symm.symm_image_image hY

/-- Composition of matroid isomorphisms `M.Iso N` and `N.Iso P`. -/
protected def trans (e₁ : M.Iso N) (e₂ : N.Iso P) : M.Iso P :=
  ofForallIndep (e₁.toEquiv.trans e₂.toEquiv) fun I ↦ by
    have h₁ := congr_arg (fun K ↦ K.Indep (e₁.toEquiv '' I)) e₁.mapEquiv_restrictSubtype
    have h₂ := congr_arg (fun K ↦ K.Indep (e₂.toEquiv '' (e₁.toEquiv '' I)))
      e₂.mapEquiv_restrictSubtype
    simp only [mapEquiv_indep_iff, restrictSubtype_indep_iff, Equiv.symm_image_image,
      eq_iff_iff] at h₁ h₂
    rw [Equiv.coe_trans, Set.image_comp, ← h₂, ← h₁]

/-- The underlying equivalence of `e₁.trans e₂` is `e₁.toEquiv.trans e₂.toEquiv`. -/
@[simp] lemma trans_toEquiv (e₁ : M.Iso N) (e₂ : N.Iso P) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

/-- The image under a composite isomorphism equals the composition of images. -/
@[simp] lemma trans_image (e₁ : M.Iso N) (e₂ : N.Iso P) (X : Set α) :
    (e₁.trans e₂).image X = e₂.image (e₁.image X) := by
  rw [e₂.image_def, e₁.preimage_image_eq, image_def, trans_toEquiv,
    Equiv.coe_trans, Set.image_comp]

/-! #### Invariance of Matroid Structure and Rank Invariants -/

/-- A matroid isomorphism preserves independence on subsets of the ground set. -/
lemma indep_image_iff (e : M.Iso N) {I : Set α} (hI : I ⊆ M.E) :
    N.Indep (e.image I) ↔ M.Indep I := by
  rw [← restrictSubtype_indep_iff_of_subset (e.image_subset_ground I),
    ← e.mapEquiv_restrictSubtype, mapEquiv_indep_iff, e.symm_image_preimage_image,
    restrictSubtype_indep_iff_of_subset hI]

/-- A matroid isomorphism preserves bases on subsets of the ground set. -/
lemma isBase_image_iff (e : M.Iso N) {B : Set α} (hB : B ⊆ M.E) :
    N.IsBase (e.image B) ↔ M.IsBase B := by
  have h1 : (N.restrictSubtype N.E).IsBase (N.E ↓∩ e.image B) ↔ N.IsBase (e.image B) := by
    rw [restrictSubtype_ground_isBase_iff, Subtype.image_preimage_coe N.E (e.image B),
      inter_eq_self_of_subset_right (e.image_subset_ground B)]
  have h2 : (M.restrictSubtype M.E).IsBase (M.E ↓∩ B) ↔ M.IsBase B := by
    rw [restrictSubtype_ground_isBase_iff, Subtype.image_preimage_coe M.E B,
      inter_eq_self_of_subset_right hB]
  rw [← h1, ← e.mapEquiv_restrictSubtype, mapEquiv_isBase_iff, e.symm_image_preimage_image, h2]

/-- A matroid isomorphism preserves relative bases on subsets of the ground set. -/
lemma isBasis_image_iff (e : M.Iso N) {I X : Set α} (hI : I ⊆ M.E) (hX : X ⊆ M.E) :
    N.IsBasis (e.image I) (e.image X) ↔ M.IsBasis I X := by
  have h1 : (N.restrictSubtype N.E).IsBasis (N.E ↓∩ e.image I) (N.E ↓∩ e.image X) ↔
      N.IsBasis (e.image I) (e.image X) := by
    rw [restrictSubtype_ground_isBasis_iff, Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right (e.image_subset_ground I),
      inter_eq_self_of_subset_right (e.image_subset_ground X)]
  have h2 : (M.restrictSubtype M.E).IsBasis (M.E ↓∩ I) (M.E ↓∩ X) ↔ M.IsBasis I X := by
    rw [restrictSubtype_ground_isBasis_iff, Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hI, inter_eq_self_of_subset_right hX]
  rw [← h1, ← e.mapEquiv_restrictSubtype, mapEquiv_isBasis_iff,
    e.symm_image_preimage_image, e.symm_image_preimage_image, h2]

/-- A matroid isomorphism preserves dependent subsets of the ground set. -/
lemma dep_image_iff (e : M.Iso N) {D : Set α} (hD : D ⊆ M.E) :
    N.Dep (e.image D) ↔ M.Dep D := by
  rw [dep_iff, dep_iff, e.indep_image_iff hD, and_iff_left (e.image_subset_ground D),
    and_iff_left hD]

/-- A matroid isomorphism preserves circuits contained in the ground set. -/
lemma isCircuit_image_iff (e : M.Iso N) {C : Set α} (hC : C ⊆ M.E) :
    N.IsCircuit (e.image C) ↔ M.IsCircuit C := by
  rw [isCircuit_iff, isCircuit_iff, e.dep_image_iff hC]
  refine and_congr_right fun _ ↦ ⟨fun h D hD hDC ↦ ?_, fun h D hD hDC ↦ ?_⟩
  · have hDE : D ⊆ M.E := hDC.trans hC
    rw [← e.symm_image_image hDE, h (e.dep_image_iff hDE |>.mpr hD) (e.image_mono hDC),
      e.symm_image_image hC]
  · have hDE : D ⊆ N.E := hD.subset_ground
    rw [← e.image_symm_image hDE,
      h (e.symm.dep_image_iff hDE |>.mpr hD) (e.symm_image_image hC ▸ e.symm.image_mono hDC)]

private lemma image_singleton (e : M.Iso N) {x : α} (hx : x ∈ M.E) :
    e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y
  simp only [image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).property, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma image_insert (e : M.Iso N) {x : α} (hx : x ∈ M.E) (X : Set α) :
    e.image (insert x X) = insert (e.toEquiv ⟨x, hx⟩ : β) (e.image X) := by
  rw [← singleton_union, e.image_union, e.image_singleton hx, singleton_union]

private lemma mem_image_equiv_iff (e : M.Iso N) {x : α} (hx : x ∈ M.E) {S : Set α} (hS : S ⊆ M.E) :
    (e.toEquiv ⟨x, hx⟩ : β) ∈ e.image S ↔ x ∈ S := by
  rw [← singleton_subset_iff, ← e.image_singleton hx]
  refine ⟨fun h ↦ ?_, fun h ↦ e.image_mono (singleton_subset_iff.mpr h)⟩
  have h' := e.symm.image_mono h
  rwa [e.symm_image_image (singleton_subset_iff.mpr hx), e.symm_image_image hS,
    singleton_subset_iff] at h'

/-- Closure commutes with `Iso.image` on subsets of the ground set. -/
lemma closure_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    N.closure (e.image X) = e.image (M.closure X) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X
  have hIE : I ⊆ M.E := hI.indep.subset_ground
  have hIN : N.IsBasis (e.image I) (e.image X) := (e.isBasis_image_iff hIE hX).mpr hI
  rw [← hIN.closure_eq_closure, ← hI.closure_eq_closure]
  ext y
  by_cases hyN : y ∈ N.E
  · obtain ⟨⟨x, hxM⟩, hx_eq⟩ := e.toEquiv.surjective ⟨y, hyN⟩
    have hy_val : (e.toEquiv ⟨x, hxM⟩ : β) = y := congr_arg Subtype.val hx_eq
    rw [← hy_val, e.mem_image_equiv_iff hxM (M.closure_subset_ground I),
      hIN.indep.mem_closure_iff', hI.indep.mem_closure_iff',
      and_iff_right (e.toEquiv ⟨x, hxM⟩).property, and_iff_right hxM, ← e.image_insert hxM I,
      e.indep_image_iff (insert_subset hxM hIE), e.mem_image_equiv_iff hxM hIE]
  · exact iff_of_false (fun h ↦ hyN (N.closure_subset_ground _ h))
      (fun h ↦ hyN (e.image_subset_ground _ h))

/-- A matroid isomorphism preserves flats contained in the ground set. -/
lemma isFlat_image_iff (e : M.Iso N) {F : Set α} (hF : F ⊆ M.E) :
    N.IsFlat (e.image F) ↔ M.IsFlat F := by
  rw [isFlat_iff_closure_eq, isFlat_iff_closure_eq, e.closure_image hF]
  exact ⟨fun h ↦ by rw [← e.symm_image_image (M.closure_subset_ground F), h,
    e.symm_image_image hF], fun h ↦ by rw [h]⟩

/-- A matroid isomorphism preserves extended subset rank `eRk` on subsets of `M.E`. -/
@[simp] lemma eRk_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    N.eRk (e.image X) = M.eRk X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X
  have hIE : I ⊆ M.E := hI.indep.subset_ground
  rw [← ((e.isBasis_image_iff hIE hX).mpr hI).encard_eq_eRk, ← hI.encard_eq_eRk,
    e.encard_image hIE]

/-- Isomorphic matroids have equal `ℕ∞`-rank. -/
lemma eRank_eq (e : M.Iso N) : M.eRank = N.eRank := by
  rw [eRank_def, N.eRank_def, ← e.image_ground, e.eRk_image Subset.rfl]

/-- A matroid isomorphism preserves natural-number subset rank `rk` on subsets of `M.E`. -/
@[simp] lemma rk_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    N.rk (e.image X) = M.rk X := by rw [rk_def, rk_def, e.eRk_image hX]

/-- Isomorphic matroids have equal natural-number rank. -/
lemma rank_eq (e : M.Iso N) : M.rank = N.rank := by rw [rank_def, rank_def, e.eRank_eq]

/-- A matroid isomorphism preserves nullity on subsets of `M.E`. -/
@[simp] lemma nullity_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    N.nullity (e.image X) = M.nullity X := by
  rw [nullity_def, nullity_def, inter_eq_self_of_subset_left (e.image_subset_ground X),
    inter_eq_self_of_subset_left hX, e.ncard_image hX, e.rk_image hX]

/-- A matroid isomorphism preserves corank on subsets of `M.E`. -/
@[simp] lemma corank_image (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    N.corank (e.image X) = M.corank X := by rw [corank_def, corank_def, e.rank_eq, e.rk_image hX]

/-! #### Functoriality under Duality and Minors -/

/-- Dual isomorphism `M✶.Iso N✶` induced by `e : M.Iso N`. -/
def dual (e : M.Iso N) : M✶.Iso N✶ where
  toEquiv := e.toEquiv
  mapEquiv_restrictSubtype' := by
    change (M✶.restrictSubtype M.E).mapEquiv e.toEquiv = N✶.restrictSubtype N.E
    rw [← restrictSubtype_dual, ← restrictSubtype_dual, ← e.mapEquiv_restrictSubtype,
      mapEquiv_eq_map, mapEquiv_eq_map, map_dual]

/-- The dual isomorphism `e.dual` has the same underlying ground-set equivalence as `e`. -/
@[simp] lemma dual_toEquiv (e : M.Iso N) : e.dual.toEquiv = e.toEquiv := rfl

/-- The dual isomorphism `e.dual` induces the same subset image map as `e`. -/
@[simp] lemma dual_image (e : M.Iso N) (X : Set α) : e.dual.image X = e.image X := rfl

/-- Restriction isomorphism `(M ↾ X).Iso (N ↾ e.image X)` for `X ⊆ M.E`. -/
def restrict (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) : (M ↾ X).Iso (N ↾ e.image X) :=
  let g : (M ↾ X).E ≃ (N ↾ e.image X).E :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.val, hX x.property⟩).val,
        ⟨e.toEquiv ⟨x.val, hX x.property⟩, ⟨⟨x.val, hX x.property⟩, x.property, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.val, e.image_subset_ground X y.property⟩).val, by
        obtain ⟨_, ⟨z, hzX, rfl⟩, hval⟩ := y.property
        have hz_eq : (⟨y.val, e.image_subset_ground X y.property⟩ : N.E) = e.toEquiv z :=
          Subtype.ext hval.symm
        rwa [hz_eq, Equiv.symm_apply_apply]⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  ofForallIndep g fun I ↦ by
    have hsubI : ((↑) '' I : Set α) ⊆ X := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
    have hsubgI : ((↑) '' (g '' I) : Set β) = e.image ((↑) '' I) := by
      ext b; constructor
      · rintro ⟨_, ⟨w, hwI, rfl⟩, rfl⟩
        exact ⟨e.toEquiv ⟨w.val, hX w.property⟩, ⟨⟨w.val, hX w.property⟩, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨a, haM⟩, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩; exact ⟨g w, ⟨w, hwI, rfl⟩, rfl⟩
    rw [restrict_indep_iff, restrict_indep_iff, hsubgI, and_iff_left hsubI,
      and_iff_left (e.image_mono hsubI), e.indep_image_iff (hsubI.trans hX)]

/-- Deletion isomorphism `(M ＼ D).Iso (N ＼ e.image D)` for `D ⊆ M.E`. -/
def delete (e : M.Iso N) {D : Set α} (hD : D ⊆ M.E) : (M ＼ D).Iso (N ＼ e.image D) :=
  let g : (M ＼ D).E ≃ (N ＼ e.image D).E :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.val, x.property.1⟩).val, (e.toEquiv ⟨x.val,
      x.property.1⟩).property, by
        rintro ⟨_, ⟨z, hzD, rfl⟩, hval⟩
        have hx_eq : x.val = z.val :=
          congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hval.symm))
        exact x.property.2 (hx_eq ▸ hzD)⟩
      invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.val, y.property.1⟩).val,
        (e.toEquiv.symm ⟨y.val, y.property.1⟩).property, fun hmemD ↦ y.property.2 <|
          ⟨⟨y.val, y.property.1⟩, ⟨⟨_, hD hmemD⟩, hmemD, Equiv.apply_symm_apply _ _⟩, rfl⟩⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  ofForallIndep g fun I ↦ by
    have hsubI : ((↑) '' I : Set α) ⊆ M.E \ D := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
    have hsubgI : ((↑) '' (g '' I) : Set β) = e.image ((↑) '' I) := by
      ext b; constructor
      · rintro ⟨_, ⟨w, hwI, rfl⟩, rfl⟩
        exact ⟨e.toEquiv ⟨w.val, w.property.1⟩, ⟨⟨w.val, w.property.1⟩, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨a, haM⟩, ⟨w, hwI, rfl⟩, rfl⟩, rfl⟩; exact ⟨g w, ⟨w, hwI, rfl⟩, rfl⟩
    rw [delete_indep_iff, delete_indep_iff, hsubgI,
      and_iff_left (disjoint_sdiff_left.mono_left hsubI),
      and_iff_left (disjoint_sdiff_left.mono_left (e.image_sdiff _ _ ▸ e.image_mono hsubI)),
      e.indep_image_iff (hsubI.trans sdiff_subset)]

/-- Contraction isomorphism `(M ／ C).Iso (N ／ e.image C)` for `C ⊆ M.E`. -/
def contract (e : M.Iso N) {C : Set α} (hC : C ⊆ M.E) : (M ／ C).Iso (N ／ e.image C) :=
  (e.dual.delete (show C ⊆ M✶.E from hC)).dual

end Iso

/-- Propositional existence of a matroid isomorphism between `M` and `N`. -/
def IsIso (M : Matroid α) (N : Matroid β) : Prop := Nonempty (M.Iso N)

/-- Unfolded definition of `Matroid.IsIso`. -/
lemma isIso_def (M : Matroid α) (N : Matroid β) : M.IsIso N ↔ Nonempty (M.Iso N) := Iff.rfl

/-- Every matroid is isomorphic to itself. -/
@[refl] lemma isIso_refl (M : Matroid α) : M.IsIso M := ⟨Iso.refl M⟩

/-- Symmetry of matroid isomorphism existence. -/
@[symm] lemma IsIso.symm {M : Matroid α} {N : Matroid β} (h : M.IsIso N) : N.IsIso M :=
  h.map Iso.symm

/-- Transitivity of matroid isomorphism existence. -/
@[trans] lemma IsIso.trans {M : Matroid α} {N : Matroid β} {P : Matroid γ}
    (h₁ : M.IsIso N) (h₂ : N.IsIso P) : M.IsIso P := Nonempty.map2 Iso.trans h₁ h₂

/-- On any nontrivial carrier `α`, there exist distinct isomorphic matroids `M ≠ N`. -/
theorem exists_isIso_ne (α : Type*) [Nontrivial α] :
    ∃ M N : Matroid α, M ≠ N ∧ M.IsIso N := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨freeOn {a}, freeOn {b},
    fun h ↦ hab (singleton_eq_singleton_iff.mp (congr_arg Matroid.E h)),
    ⟨Iso.ofForallIndep
      { toFun := fun _ ↦ ⟨b, mem_singleton b⟩, invFun := fun _ ↦ ⟨a, mem_singleton a⟩
        left_inv := fun x ↦ by ext; exact x.property.symm, right_inv :=
          fun y ↦ by ext; exact y.property.symm }
      fun I ↦ ?_⟩⟩
  simp only [freeOn_indep_iff]
  constructor <;> rintro - _ ⟨⟨_, hx⟩, _, rfl⟩ <;> exact hx

/-- On any nontrivial carrier `α`, there exist non-isomorphic matroids on the same ground set. -/
theorem exists_not_isIso_same_ground (α : Type*) [Nontrivial α] :
    ∃ M N : Matroid α, M.E = N.E ∧ ¬ M.IsIso N := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  refine ⟨freeOn {a}, loopyOn {a}, rfl, fun ⟨e⟩ ↦ ?_⟩
  have h : (freeOn {a}).rank = (loopyOn {a}).rank := e.rank_eq
  rw [rank_def, rank_def, eRank_freeOn, encard_singleton, ENat.toNat_one,
    eRank_loopyOn, ENat.toNat_zero] at h
  omega

end Isomorphism

/-! ### 3. Uniform Matroids -/

section Uniform

variable {α : Type*} {E X C B I : Set α} {k n : ℕ}

/-- The uniform matroid of rank bound `k` on ground set `E : Set α`, whose independent sets are
precisely the subsets of `E` of `ℕ∞`-cardinality at most `k`. -/
def unifOn (E : Set α) (k : ℕ) : Matroid α :=
  (IndepMatroid.ofBddAugment E (fun I ↦ I ⊆ E ∧ I.encard ≤ k)
    ⟨empty_subset E, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, (encard_mono hIJ).trans hJ.2⟩)
    (fun {I J} hI hJ hIJ ↦ by
      obtain ⟨e, heJ, heI⟩ := not_subset.mp fun hsub ↦ hIJ.not_ge (encard_mono hsub)
      exact ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1,
        (encard_insert_of_notMem heI).trans_le (Order.add_one_le_of_lt (hIJ.trans_le hJ.2))⟩)
    ⟨k, fun _ hI ↦ hI.2⟩ (fun _ hI ↦ hI.1)).matroid

/-- The canonical uniform matroid $U_{k,n}$ on `Fin n`, defined as `unifOn Set.univ k`. -/
def unif (k n : ℕ) : Matroid (Fin n) := unifOn univ k

/-- Unfolded definition of `Matroid.unif`. -/
lemma unif_def (k n : ℕ) : unif k n = unifOn (univ : Set (Fin n)) k := rfl

/-- The ground set of `unifOn E k` is `E`. -/
@[simp] lemma unifOn_ground (E : Set α) (k : ℕ) : (unifOn E k).E = E := rfl

/-- The ground set of `unif k n` is `Set.univ : Set (Fin n)`. -/
@[simp] lemma unif_ground (k n : ℕ) : (unif k n).E = univ := rfl

/-- Independence characterization of `unifOn E k`. -/
@[simp] lemma unifOn_indep_iff : (unifOn E k).Indep I ↔ I ⊆ E ∧ I.encard ≤ k := Iff.rfl

/-- Independence characterization of `unif k n`. -/
@[simp] lemma unif_indep_iff {I : Set (Fin n)} : (unif k n).Indep I ↔ I.encard ≤ k := by
  simp [unif_def]

/-- Every uniform matroid `unifOn E k` has finite rank. -/
instance instRankFiniteUnifOn (E : Set α) (k : ℕ) : RankFinite (unifOn E k) := by
  rw [unifOn]; infer_instance

/-- Every canonical uniform matroid `unif k n` on `Fin n` is finite. -/
instance instFiniteUnif (k n : ℕ) : (unif k n).Finite := inferInstance

/-- The rank-`0` uniform matroid `unifOn E 0` coincides with `loopyOn E`. -/
@[simp] lemma unifOn_zero (E : Set α) : unifOn E 0 = loopyOn E :=
  ext_indep rfl fun _ _ ↦ by
    rw [unifOn_indep_iff, loopyOn_indep_iff, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ empty_subset E, h⟩⟩

/-- When `E.encard ≤ k`, `unifOn E k` coincides with the free matroid `freeOn E`. -/
lemma unifOn_eq_freeOn (hE : E.encard ≤ k) : unifOn E k = freeOn E :=
  ext_indep rfl fun _ _ ↦ by
    rw [unifOn_indep_iff, freeOn_indep_iff, and_iff_left_iff_imp]
    exact fun hIE ↦ (encard_mono hIE).trans hE

/-- When `k ≤ E.encard`, the bases of `unifOn E k` are the subsets of `E` of cardinality `k`. -/
lemma unifOn_isBase_iff_of_le (hk : (k : ℕ∞) ≤ E.encard) :
    (unifOn E k).IsBase B ↔ B ⊆ E ∧ B.encard = k := by
  rw [isBase_iff_maximal_indep, maximal_subset_iff]
  simp only [unifOn_indep_iff]
  refine ⟨fun ⟨⟨hBE, hBk⟩, hmax⟩ ↦ ⟨hBE, hBk.antisymm <| le_of_not_gt fun hlt ↦ ?_⟩,
    fun ⟨hBE, hBk⟩ ↦ ⟨⟨hBE, hBk.le⟩, fun J ⟨_, hJk⟩ hBJ ↦
      (finite_of_encard_le_coe hJk).eq_of_subset_of_encard_le' hBJ (hJk.trans_eq hBk.symm)⟩⟩
  obtain ⟨e, heE, heB⟩ := not_subset.mp fun hsub ↦ (hlt.trans_le hk).not_ge (encard_mono hsub)
  have hins : insert e B ⊆ E ∧ (insert e B).encard ≤ k :=
    ⟨insert_subset heE hBE, (encard_insert_of_notMem heB).trans_le (Order.add_one_le_of_lt hlt)⟩
  exact heB (hmax hins (subset_insert e B) ▸ mem_insert e B)

/-- When `k ≤ n`, the bases of `unif k n` are the subsets of `Fin n` of cardinality `k`. -/
lemma unif_isBase_iff {B : Set (Fin n)} (hk : k ≤ n) :
    (unif k n).IsBase B ↔ B.encard = k := by
  have hle : (k : ℕ∞) ≤ (univ : Set (Fin n)).encard := by simp [hk]
  simpa [unif_def] using unifOn_isBase_iff_of_le (E := (univ : Set (Fin n))) hle (B := B)

/-- The circuits of `unifOn E k` are precisely the `(k + 1)`-element subsets of `E`. -/
@[simp] lemma unifOn_isCircuit_iff :
    (unifOn E k).IsCircuit C ↔ C ⊆ E ∧ C.encard = k + 1 := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, unifOn_indep_iff, unifOn_ground]
  refine ⟨fun ⟨⟨hnot, hCE⟩, hmin⟩ ↦ ⟨hCE, ?_⟩, fun ⟨hCE, hcard⟩ ↦ ?_⟩
  · have hgt : (k : ℕ∞) < C.encard := lt_of_not_ge fun hle ↦ hnot ⟨hCE, hle⟩
    obtain ⟨e, heC⟩ := nonempty_of_encard_ne_zero (ne_of_gt ((zero_le : (0 : ℕ∞) ≤ k).trans_lt hgt))
    refine le_antisymm ?_ (Order.add_one_le_of_lt hgt)
    rw [← encard_sdiff_singleton_add_one heC]
    exact add_le_add_left (unifOn_indep_iff.mp (hmin e heC)).2 1
  · refine ⟨⟨fun ⟨_, hle⟩ ↦ ?_, hCE⟩, fun e heC ↦ unifOn_indep_iff.mpr ⟨sdiff_subset.trans hCE, ?_⟩⟩
    · have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by simpa [hcard] using hle
      exact absurd (Nat.cast_le.mp h1) (by omega)
    · have hfin : (C \ {e}).Finite :=
        (finite_of_encard_le_coe (k := k + 1) (by simp [hcard])).subset sdiff_subset
      have h1 := encard_sdiff_singleton_add_one heC
      rw [hcard, ← hfin.cast_ncard_eq] at h1
      have h1' : (((C \ {e}).ncard + 1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by simpa using h1
      have h2 : (C \ {e}).ncard = k := by have := Nat.cast_inj.mp h1'; omega
      rw [← hfin.cast_ncard_eq, h2]

/-- The circuits of `unif k n` are the `(k + 1)`-element subsets of `Fin n`. -/
lemma unif_isCircuit_iff {C : Set (Fin n)} : (unif k n).IsCircuit C ↔ C.encard = k + 1 := by
  simp [unif_def]

/-- Extended subset rank of `X` in `unifOn E k`: `min (X ∩ E).encard k`. -/
@[simp] lemma unifOn_eRk_eq (E : Set α) (k : ℕ) (X : Set α) :
    (unifOn E k).eRk X = min (X ∩ E).encard k := by
  refine le_antisymm (le_min ?_ (eRk_le_iff.mpr fun _ _ hI ↦ (unifOn_indep_iff.mp hI).2)) ?_
  · rw [← eRk_inter_ground, unifOn_ground]; exact (unifOn E k).eRk_le_encard (X ∩ E)
  · obtain ⟨I, hIsub, hIcard⟩ := exists_subset_encard_eq (min_le_left ((X ∩ E).encard) (k : ℕ∞))
    exact le_eRk_iff.mpr ⟨I, hIsub.trans inter_subset_left,
      ⟨hIsub.trans inter_subset_right, hIcard.trans_le (min_le_right _ _)⟩, hIcard⟩

/-- Extended ambient rank of `unifOn E k`: `min E.encard k`. -/
@[simp] lemma unifOn_eRank_eq (E : Set α) (k : ℕ) : (unifOn E k).eRank = min E.encard k := by
  rw [eRank_def, unifOn_ground, unifOn_eRk_eq, inter_self]

/-- Natural-number rank of `X` in `unifOn E k` when `X ∩ E` is finite. -/
lemma unifOn_rk_eq_of_finite (hX : (X ∩ E).Finite) (k : ℕ) :
    (unifOn E k).rk X = min (X ∩ E).ncard k := by
  rw [rk_def, unifOn_eRk_eq, ← hX.cast_ncard_eq]
  rcases le_total (X ∩ E).ncard k with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle, ENat.toNat_natCast]
  · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle, ENat.toNat_natCast]

/-- Natural-number rank of `X` in `unifOn E k` on a finite ground set `E`. -/
lemma unifOn_rk_eq (hE : E.Finite) (k : ℕ) (X : Set α) : (unifOn E k).rk X = min (X ∩ E).ncard k :=
  unifOn_rk_eq_of_finite (hE.subset inter_subset_right) k

/-- Natural-number rank of `X` in `unif k n`. -/
lemma unif_rk_eq (k n : ℕ) (X : Set (Fin n)) : (unif k n).rk X = min X.ncard k := by
  rw [unif_def, unifOn_rk_eq finite_univ, inter_univ]

/-- Natural-number ambient rank of `unif k n`: `min n k`. -/
@[simp] lemma unif_rank_eq (k n : ℕ) : (unif k n).rank = min n k := by
  have h : (unif k n).rank = (unif k n).rk univ := by rw [rank_def, rk_def, eRank_def, unif_ground]
  rw [h, unif_rk_eq]; simp

/-- Whitney duality for uniform matroids on a finite ground set `E` with `k ≤ E.ncard`. -/
theorem unifOn_dual_eq (hE : E.Finite) (hk : k ≤ E.ncard) :
    (unifOn E k)✶ = unifOn E (E.ncard - k) := by
  have hk_enc : (k : ℕ∞) ≤ E.encard := hE.cast_ncard_eq ▸ Nat.cast_le.mpr hk
  have hk_sub_enc : ((E.ncard - k : ℕ) : ℕ∞) ≤ E.encard :=
    hE.cast_ncard_eq ▸ Nat.cast_le.mpr (Nat.sub_le _ _)
  refine ext_isBase rfl fun B (hBE : B ⊆ E) ↦ ?_
  rw [dual_isBase_iff hBE, unifOn_ground, unifOn_isBase_iff_of_le hk_enc,
    unifOn_isBase_iff_of_le hk_sub_enc, and_iff_right sdiff_subset, and_iff_right hBE]
  have hBfin : B.Finite := hE.subset hBE
  rw [← hBfin.cast_ncard_eq, ← hE.sdiff.cast_ncard_eq, Nat.cast_inj, Nat.cast_inj]
  have hsum : B.ncard + (E \ B).ncard = E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right hBfin hE.sdiff, union_sdiff_cancel hBE]
  omega

/-- Whitney duality for canonical uniform matroids: `(unif k n)✶ = unif (n - k) n` for `k ≤ n`. -/
@[simp] theorem unif_dual_eq (hk : k ≤ n) : (unif k n)✶ = unif (n - k) n := by
  have hn : (univ : Set (Fin n)).ncard = n := by simp
  rw [unif_def, unif_def, unifOn_dual_eq finite_univ (by rwa [hn]), hn]

/-- Deleting any element `e` from `unif k (n + 1)` yields a matroid isomorphic to `unif k n`. -/
def unifDeleteElemIso (k n : ℕ) (e : Fin (n + 1)) :
    ((unif k (n + 1)) ＼ {e}).Iso (unif k n) :=
  let f : ((unif k (n + 1)) ＼ {e}).E ≃ (unif k n).E :=
    { toFun := fun x ↦ ⟨(finSuccAboveEquiv e).symm ⟨x.val, x.property.2⟩, mem_univ _⟩
      invFun := fun y ↦ ⟨(finSuccAboveEquiv e y.val).val, mem_univ _,
        (finSuccAboveEquiv e y.val).property⟩
      left_inv := fun x ↦ Subtype.ext <| congr_arg (fun z : { z : Fin (n + 1) // z ≠ e } ↦ z.val)
        ((finSuccAboveEquiv e).apply_symm_apply ⟨x.val, x.property.2⟩)
      right_inv := fun y ↦ Subtype.ext <| (finSuccAboveEquiv e).symm_apply_apply y.val }
  Iso.ofForallIndep f fun I ↦ by
    have hsub : ((↑) '' I : Set (Fin (n + 1))) ⊆ univ \ {e} := by
      rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
    have hcard : (((↑) '' (f '' I) : Set (Fin n))).encard =
        (((↑) '' I : Set (Fin (n + 1)))).encard := by
      rw [Subtype.val_injective.encard_image, f.injective.encard_image,
        Subtype.val_injective.encard_image]
    rw [delete_indep_iff, unif_indep_iff, unif_indep_iff, hcard,
      and_iff_left (disjoint_sdiff_left.mono_left hsub)]

/-- Contracting any element `e` from `unif (k + 1) (n + 1)` yields a matroid isomorphic to
`unif k n`. -/
def unifContractElemIso (k n : ℕ) (e : Fin (n + 1)) :
    ((unif (k + 1) (n + 1)) ／ {e}).Iso (unif k n) :=
  let f : ((unif (k + 1) (n + 1)) ／ {e}).E ≃ (unif k n).E :=
    { toFun := fun x ↦ ⟨(finSuccAboveEquiv e).symm ⟨x.val, x.property.2⟩, mem_univ _⟩
      invFun := fun y ↦ ⟨(finSuccAboveEquiv e y.val).val, mem_univ _,
        (finSuccAboveEquiv e y.val).property⟩
      left_inv := fun x ↦ Subtype.ext <| congr_arg (fun z : { z : Fin (n + 1) // z ≠ e } ↦ z.val)
        ((finSuccAboveEquiv e).apply_symm_apply ⟨x.val, x.property.2⟩)
      right_inv := fun y ↦ Subtype.ext <| (finSuccAboveEquiv e).symm_apply_apply y.val }
  Iso.ofForallIndep f fun I ↦ by
    have he : (unif (k + 1) (n + 1)).IsNonloop e := by
      rw [← indep_singleton, unif_indep_iff, encard_singleton]
      exact Nat.cast_le.mpr (Nat.succ_pos k)
    have heI : e ∉ ((↑) '' I : Set (Fin (n + 1))) := by rintro ⟨⟨_, _, ha⟩, _, heq⟩; exact ha heq
    have hcard : (((↑) '' (f '' I) : Set (Fin n))).encard =
        (((↑) '' I : Set (Fin (n + 1)))).encard := by
      rw [Subtype.val_injective.encard_image, f.injective.encard_image,
        Subtype.val_injective.encard_image]
    rw [he.contractElem_indep_iff, and_iff_right heI, unif_indep_iff, unif_indep_iff,
      encard_insert_of_notMem heI, hcard, ← (Set.toFinite _).cast_ncard_eq]
    change (((((↑) '' I : Set (Fin (n + 1)))).ncard + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) ↔
      ((((↑) '' I : Set (Fin (n + 1)))).ncard : ℕ∞) ≤ (k : ℕ∞)
    rw [Nat.cast_le, Nat.cast_le]; omega

/-- Single-element deletion of `unif k (n + 1)` is isomorphic (`IsIso`) to `unif k n`. -/
theorem unif_deleteElem_isIso (k n : ℕ) (e : Fin (n + 1)) :
    ((unif k (n + 1)) ＼ {e}).IsIso (unif k n) := ⟨unifDeleteElemIso k n e⟩

/-- Single-element contraction of `unif (k + 1) (n + 1)` is isomorphic (`IsIso`) to `unif k n`. -/
theorem unif_contractElem_isIso (k n : ℕ) (e : Fin (n + 1)) :
    ((unif (k + 1) (n + 1)) ／ {e}).IsIso (unif k n) := ⟨unifContractElemIso k n e⟩

end Uniform

end Matroid
