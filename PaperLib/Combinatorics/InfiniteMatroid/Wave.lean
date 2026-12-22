module

public import Mathlib.Combinatorics.Matroid.Minor.Contract

import Mathlib.Tactic.TautoSet

/-!
# Aharoni Waves and Wave Conditions for Infinite Matroids

This module develops contraction onto a set (`Matroid.contractTo`) and Aharoni's wave machinery
(`Matroid.IsWave`, `Matroid.IsTrivialWave`, `Matroid.maxWave`, `Matroid.HasWaveCondition`, and
`Matroid.HasStrongWaveCondition`) for arbitrary (possibly infinite) matroids on a type `α`.

Given matroids `M` and `N`, an `(M, N)`-wave is a common ground-set subset `W` such that `M ↾ W`
admits a base that is independent in `N.contractTo W := N ／ (N.E \ W)`. Using well-ordering of
index families and matroid duality, arbitrary unions of `(M, N)`-waves are again `(M, N)`-waves,
yielding a canonical `⊆`-largest `(M, N)`-wave `M.maxWave N` whose contraction-deletion minor pair
`(M ／ M.maxWave N, N ＼ M.maxWave N)` has empty maximum wave. We establish the reduction of
Aharoni's wave condition `M.HasWaveCondition N` to `M.maxWave N`, the coindependence and complement
spanning properties of `M`-loops in `N`, loop-deletion base invariance on contractions `N.contractTo
X`, full matroid duality `M✶.HasWaveCondition N✶ ↔ N.HasWaveCondition M`, and `[Nontrivial α]`
positive and negative witnesses separating the wave predicates.

## Main declarations

- `Matroid.contractTo`: contraction `M.contractTo X := M ／ (M.E \ X)` of `M` onto `X`, with
  ground set `M.E ∩ X`, dual `(M.contractTo X)✶ = M✶ ↾ (M.E ∩ X)`, iterated contraction identities,
  and minor base-gluing theorems (`Matroid.IsBase.union_of_restrict_isBase_contract`,
  `Matroid.IsBase.union_of_contractTo_isBase_delete`).
- `Matroid.IsWave`, `Matroid.IsTrivialWave`: `(M, N)`-waves and loop-supported trivial waves.
- `Matroid.IsWave.iUnion`, `Matroid.IsWave.sUnion`, `Matroid.IsWave.union`: closure of
  `(M, N)`-waves under arbitrary and binary unions.
- `Matroid.maxWave`: the `⊆`-maximum `(M, N)`-wave `⋃₀ {W | M.IsWave N W}`, with
  `Matroid.IsWave.union_of_contract_delete` and
  `Matroid.maxWave_contract_maxWave_delete_eq_empty`.
- `Matroid.HasWaveCondition`, `Matroid.HasStrongWaveCondition`: Aharoni's wave condition and strong
  wave condition, with `Matroid.hasWaveCondition_iff_maxWave`,
  `Matroid.HasWaveCondition.subset_closure_diff_of_loops`,
  `Matroid.HasWaveCondition.isBase_contractTo_of_delete_loops`, and
  `Matroid.hasWaveCondition_dual_iff`.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### Contraction onto a set -/

section ContractTo

variable {α : Type*} {M : Matroid α} {X Y W I J B B₁ B₂ S D C : Set α}

/-- The contraction of a matroid `M` onto a set `X`, defined as `M ／ (M.E \ X)`. Its ground set
is `M.E ∩ X` (and equals `X` whenever `X ⊆ M.E`). -/
def contractTo (M : Matroid α) (X : Set α) : Matroid α := M ／ (M.E \ X)

/-- Definitional expansion of `Matroid.contractTo`. -/
theorem contractTo_def (M : Matroid α) (X : Set α) : M.contractTo X = M ／ (M.E \ X) := rfl

/-- Ground set of `M.contractTo X`. -/
@[simp, grind =] theorem contractTo_ground (M : Matroid α) (X : Set α) :
    (M.contractTo X).E = M.E ∩ X := by
  rw [contractTo_def, contract_ground, sdiff_sdiff_right_self]

/-- When `X ⊆ M.E`, the ground set of `M.contractTo X` is `X`. -/
theorem contractTo_ground_of_subset (hX : X ⊆ M.E) : (M.contractTo X).E = X := by
  rw [contractTo_ground, inter_eq_self_of_subset_right hX]

/-- Intersecting `X` with `M.E` on the left does not change `M.contractTo`. -/
@[simp, grind =] theorem contractTo_inter_ground_left (M : Matroid α) (X : Set α) :
    M.contractTo (M.E ∩ X) = M.contractTo X := by
  rw [contractTo_def, contractTo_def, inter_comm, sdiff_inter_self_eq_sdiff]

/-- Intersecting `X` with `M.E` on the right does not change `M.contractTo`. -/
@[simp, grind =] theorem contractTo_inter_ground_right (M : Matroid α) (X : Set α) :
    M.contractTo (X ∩ M.E) = M.contractTo X := by rw [inter_comm, contractTo_inter_ground_left]

/-- Contracting `M` onto its own ground set recovers `M`. -/
@[simp, grind =] theorem contractTo_ground_self (M : Matroid α) : M.contractTo M.E = M := by
  rw [contractTo_def, sdiff_self, contract_empty]

/-- Contracting `M` onto `∅` yields `emptyOn α`. -/
@[simp, grind =] theorem contractTo_empty (M : Matroid α) : M.contractTo ∅ = emptyOn α := by
  rw [← ground_eq_empty_iff, contractTo_ground, inter_empty]

/-- Contracting `emptyOn α` onto any set `X` yields `emptyOn α`. -/
@[simp, grind =] theorem emptyOn_contractTo (X : Set α) : (emptyOn α).contractTo X = emptyOn α := by
  rw [← ground_eq_empty_iff, contractTo_ground, emptyOn_ground, empty_inter]

/-- Contracting `C` from `M` agrees with contracting `M` onto `M.E \ C`. -/
theorem contract_eq_contractTo_sdiff (M : Matroid α) (C : Set α) :
    M ／ C = M.contractTo (M.E \ C) := by
  rw [contractTo_def, sdiff_sdiff_right_self, inter_comm, contract_inter_ground_eq]

/-- `M.contractTo X` is finite whenever `M` is finite. -/
instance instFiniteContractTo [M.Finite] (X : Set α) : (M.contractTo X).Finite := by
  rw [contractTo_def]; infer_instance

/-- `M.contractTo X` has finite rank whenever `M` has finite rank. -/
instance instRankFiniteContractTo [RankFinite M] (X : Set α) : RankFinite (M.contractTo X) := by
  rw [contractTo_def]; infer_instance

/-- `M.contractTo X` is finitary whenever `M` is finitary. -/
instance instFinitaryContractTo [Finitary M] (X : Set α) : Finitary (M.contractTo X) := by
  rw [contractTo_def]; infer_instance

/-- The dual of `M.contractTo X` is `M✶ ↾ (M.E ∩ X)`. -/
@[simp, grind =] theorem contractTo_dual (M : Matroid α) (X : Set α) :
    (M.contractTo X)✶ = M✶ ↾ (M.E ∩ X) := by
  rw [contractTo_def, dual_contract, delete_eq_restrict, dual_ground, sdiff_sdiff_right_self]

/-- For `X ⊆ M.E`, the dual of `M.contractTo X` is `M✶ ↾ X`. -/
theorem contractTo_dual_of_subset (hX : X ⊆ M.E) : (M.contractTo X)✶ = M✶ ↾ X := by
  rw [contractTo_dual, inter_eq_self_of_subset_right hX]

/-- For `X ⊆ M.E`, the dual of `M ↾ X` is `M✶.contractTo X`. -/
@[simp, grind =] theorem dual_restrict_eq_contractTo_dual (hX : X ⊆ M.E) :
    (M ↾ X)✶ = M✶.contractTo X := by
  rw [← dual_inj, dual_dual, contractTo_dual, dual_dual, dual_ground,
    inter_eq_self_of_subset_right hX]

/-- Duality of bases for `M.contractTo W`: for `B ⊆ W ⊆ M.E`, `B` is a base of `M.contractTo W`
if and only if `W \ B` is a base of `M✶ ↾ W`. -/
theorem contractTo_isBase_iff_dual_restrict_isBase (hW : W ⊆ M.E) (hBW : B ⊆ W) :
    (M.contractTo W).IsBase B ↔ (M✶ ↾ W).IsBase (W \ B) := by
  have hBE : B ⊆ (M.contractTo W).E := by rwa [contractTo_ground_of_subset hW]
  rw [base_iff_dual_isBase_compl hBE, contractTo_dual_of_subset hW,
    contractTo_ground_of_subset hW]

/-- Duality of independence in `M.contractTo W`: for `B ⊆ W ⊆ M.E`, `B` is independent in
`M.contractTo W` if and only if `W \ B` is spanning in `M✶ ↾ W`. -/
theorem contractTo_indep_iff_dual_restrict_spanning (hW : W ⊆ M.E) (hBW : B ⊆ W) :
    (M.contractTo W).Indep B ↔ (M✶ ↾ W).Spanning (W \ B) := by
  rw [← dual_coindep_iff, contractTo_dual_of_subset hW, coindep_iff_compl_spanning hBW,
    restrict_ground_eq]

/-- Unbounded-subset form of `Matroid.contractTo_indep_iff_dual_restrict_spanning` for
`W ⊆ M.E`. -/
theorem contractTo_indep_iff_dual_restrict_spanning' (hW : W ⊆ M.E) :
    (M.contractTo W).Indep B ↔ B ⊆ W ∧ (M✶ ↾ W).Spanning (W \ B) := by
  refine ⟨fun h ↦ ?_, fun ⟨hBW, hsp⟩ ↦
    (contractTo_indep_iff_dual_restrict_spanning hW hBW).2 hsp⟩
  have hBW : B ⊆ W := h.subset_ground.trans (by rw [contractTo_ground]; exact inter_subset_right)
  exact ⟨hBW, (contractTo_indep_iff_dual_restrict_spanning hW hBW).1 h⟩

/-- Duality of spanning sets in `M.contractTo W`: for `S ⊆ W ⊆ M.E`, `S` is spanning in
`M.contractTo W` if and only if `W \ S` is independent in `M✶ ↾ W`. -/
theorem contractTo_spanning_iff_dual_restrict_indep (hW : W ⊆ M.E) (hSW : S ⊆ W) :
    (M.contractTo W).Spanning S ↔ (M✶ ↾ W).Indep (W \ S) := by
  have hSE : S ⊆ (M.contractTo W).E := by rwa [contractTo_ground_of_subset hW]
  rw [spanning_iff_compl_coindep hSE, coindep_def, contractTo_dual_of_subset hW,
    contractTo_ground_of_subset hW]

/-- Every set independent in `M.contractTo X` is independent in `M`. -/
theorem Indep.of_contractTo (h : (M.contractTo X).Indep I) : M.Indep I := by
  rw [contractTo_def] at h
  exact h.of_contract

/-- If `I` is independent in `M ／ X` and `J ⊆ X` is independent in `M`, then `I ∪ J` is
independent in `M`. -/
theorem Indep.union_of_contract_indep (hI : (M ／ X).Indep I) (hJ : M.Indep J) (hJX : J ⊆ X) :
    M.Indep (I ∪ J) := by
  obtain ⟨K, hKX, hJK⟩ := hJ.subset_isBasis'_of_subset hJX
  exact ((hKX.contract_indep_iff.1 hI).1).subset (union_subset_union_right I hJK)

/-- Intersecting any `M`-spanning set `S` with `X` yields a spanning set of `M.contractTo X`. -/
theorem Spanning.contractTo_inter (hS : M.Spanning S) (X : Set α) :
    (M.contractTo X).Spanning (S ∩ X) := by
  have hSE : S ⊆ M.E := hS.subset_ground
  have hcon := hS.contract (M.E \ X)
  have heq : S \ (M.E \ X) = S ∩ X := by tauto_set
  rwa [← contractTo_def, heq] at hcon

/-- Contracting a set `I` disjoint from `X` before contracting onto `X` leaves `M.contractTo X`
unchanged. -/
theorem contract_contractTo_of_disjoint (hIX : Disjoint I X) :
    (M ／ I).contractTo X = M.contractTo X := by
  rw [contractTo_def, contractTo_def, contract_contract, contract_eq_contract_iff]
  ext e
  simp only [mem_inter_iff, contract_ground, mem_union, mem_sdiff]
  refine ⟨fun ⟨h1, heE⟩ ↦ ⟨⟨heE, ?_⟩, heE⟩, fun ⟨⟨heE, heX⟩, _⟩ ↦ ⟨?_, heE⟩⟩
  · exact h1.elim (fun heI ↦ hIX.notMem_of_mem_left heI) fun h2 ↦ h2.2
  · by_cases heI : e ∈ I
    · exact .inl heI
    · exact .inr ⟨⟨heE, heI⟩, heX⟩

/-- Iterated contraction onto `X ⊆ M.E \ I` satisfies `(M ／ I).contractTo X = M.contractTo X`. -/
theorem contract_contractTo_of_subset (hX : X ⊆ M.E \ I) :
    (M ／ I).contractTo X = M.contractTo X :=
  contract_contractTo_of_disjoint (disjoint_of_subset_right hX disjoint_sdiff_right)

/-- Iterated `contractTo` along nested sets `X ⊆ Y` collapses to `M.contractTo X`. -/
theorem contractTo_contractTo_of_subset (hXY : X ⊆ Y) :
    (M.contractTo Y).contractTo X = M.contractTo X := by
  rw [contractTo_def M Y]
  exact contract_contractTo_of_disjoint (disjoint_sdiff_left.mono_right hXY)

/-- Contracting `Y \ X` from `M.contractTo Y` for `X ⊆ Y` yields `M.contractTo X`. -/
theorem contractTo_contract_sdiff (hXY : X ⊆ Y) :
    (M.contractTo Y) ／ (Y \ X) = M.contractTo X := by
  rw [contractTo_def, contractTo_def, contract_contract, contract_eq_contract_iff]; tauto_set

/-- Deleting `D` and then contracting onto `X` equals contracting onto `D ∪ X` and deleting `D`. -/
theorem delete_contractTo (M : Matroid α) (D X : Set α) :
    (M ＼ D).contractTo X = (M.contractTo (D ∪ X)) ＼ D := by
  have hdj : Disjoint (M.E \ (D ∪ X)) D :=
    disjoint_sdiff_left.mono_left (sdiff_subset_sdiff_right subset_union_left)
  rw [contractTo_def, contractTo_def, delete_ground, sdiff_sdiff, ← M.contract_delete_comm hdj]

/-- **Base union identity (restriction and contraction)**: if `B₁` is a base of `M ↾ W` and `B₂`
is a base of `M ／ W`, then `B₁ ∪ B₂` is a base of `M`. -/
theorem IsBase.union_of_restrict_isBase_contract (hB₁ : (M ↾ W).IsBase B₁)
    (hB₂ : (M ／ W).IsBase B₂) : M.IsBase (B₁ ∪ B₂) := by
  have hB₁' : M.IsBasis' B₁ W := isBase_restrict_iff'.1 hB₁
  have hind : M.Indep (B₁ ∪ B₂) := by
    rw [union_comm]; exact (hB₁'.contract_indep_iff.1 hB₂.indep).1
  have hspW : M.Spanning (B₂ ∪ (W ∩ M.E)) := (contract_spanning_iff'.1 hB₂.spanning).1
  have hclW : M.closure B₁ = M.closure (W ∩ M.E) := hB₁'.isBasis_inter_ground.closure_eq_closure
  refine hind.isBase_of_spanning ?_
  rw [spanning_iff_closure_eq hind.subset_ground, closure_union_congr_left hclW, union_comm]
  exact hspW.closure_eq

/-- **Base union identity (`contractTo` and deletion)**: if `B₁` is a base of `M.contractTo W`
and `B₂` is a base of `M ＼ W`, then `B₁ ∪ B₂` is a base of `M`. -/
theorem IsBase.union_of_contractTo_isBase_delete (hB₁ : (M.contractTo W).IsBase B₁)
    (hB₂ : (M ＼ W).IsBase B₂) : M.IsBase (B₁ ∪ B₂) := by
  rw [union_comm]; rw [delete_eq_restrict] at hB₂; rw [contractTo_def] at hB₁
  exact hB₂.union_of_restrict_isBase_contract hB₁

end ContractTo

/-! ### Aharoni waves, trivial waves, and arbitrary unions -/

section Waves

variable {α : Type*} {M N : Matroid α} {W W₀ W₁ : Set α} {e : α}

/-- An `(M, N)`-wave is a subset `W` of both `M.E` and `N.E` such that `M ↾ W` admits a base `B`
that is independent in `N.contractTo W`. -/
def IsWave (M N : Matroid α) (W : Set α) : Prop :=
  W ⊆ M.E ∧ W ⊆ N.E ∧ ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).Indep B

/-- Definitional characterization of `Matroid.IsWave`. -/
theorem isWave_def (M N : Matroid α) (W : Set α) :
    M.IsWave N W ↔ W ⊆ M.E ∧ W ⊆ N.E ∧ ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).Indep B := Iff.rfl

/-- Every `(M, N)`-wave is contained in `M.E`. -/
theorem IsWave.subset_ground_left (h : M.IsWave N W) : W ⊆ M.E := h.1

/-- Every `(M, N)`-wave is contained in `N.E`. -/
theorem IsWave.subset_ground_right (h : M.IsWave N W) : W ⊆ N.E := h.2.1

/-- Witness extraction for an `(M, N)`-wave. -/
theorem IsWave.exists_isBase_indep (h : M.IsWave N W) :
    ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).Indep B := h.2.2

/-- When `M.E = N.E`, `M.IsWave N W` simplifies to `W ⊆ M.E` and the existence of an
`(N.contractTo W)`-independent base of `M ↾ W`. -/
theorem isWave_iff_of_ground_eq (hE : M.E = N.E) :
    M.IsWave N W ↔ W ⊆ M.E ∧ ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).Indep B := by
  rw [isWave_def, ← hE, and_self_left]

/-- Characterization of `Matroid.IsWave` in terms of `Matroid.IsBasis`. -/
theorem isWave_iff_exists_isBasis :
    M.IsWave N W ↔ W ⊆ M.E ∧ W ⊆ N.E ∧ ∃ B, M.IsBasis B W ∧ (N.contractTo W).Indep B :=
  ⟨fun ⟨hWM, hWN, B, hB, hind⟩ ↦ ⟨hWM, hWN, B, (isBase_restrict_iff hWM).1 hB, hind⟩,
    fun ⟨hWM, hWN, B, hB, hind⟩ ↦ ⟨hWM, hWN, B, (isBase_restrict_iff hWM).2 hB, hind⟩⟩

/-- The empty set is an `(M, N)`-wave for any matroids `M` and `N`. -/
@[simp, grind .] theorem isWave_empty (M N : Matroid α) : M.IsWave N ∅ :=
  ⟨empty_subset _, empty_subset _, ∅, by simp, empty_indep _⟩

/-- A trivial `(M, N)`-wave is a common ground-set subset `W` consisting entirely of `M`-loops. -/
def IsTrivialWave (M N : Matroid α) (W : Set α) : Prop :=
  W ⊆ M.E ∧ W ⊆ N.E ∧ ∀ e ∈ W, M.IsLoop e

/-- Definitional characterization of `Matroid.IsTrivialWave`. -/
theorem isTrivialWave_def (M N : Matroid α) (W : Set α) :
    M.IsTrivialWave N W ↔ W ⊆ M.E ∧ W ⊆ N.E ∧ ∀ e ∈ W, M.IsLoop e := Iff.rfl

/-- Every trivial `(M, N)`-wave is contained in `M.E`. -/
theorem IsTrivialWave.subset_ground_left (h : M.IsTrivialWave N W) : W ⊆ M.E := h.1

/-- Every trivial `(M, N)`-wave is contained in `N.E`. -/
theorem IsTrivialWave.subset_ground_right (h : M.IsTrivialWave N W) : W ⊆ N.E := h.2.1

/-- Every element of a trivial `(M, N)`-wave is a loop of `M`. -/
theorem IsTrivialWave.isLoop (h : M.IsTrivialWave N W) (he : e ∈ W) : M.IsLoop e := h.2.2 e he

/-- Every trivial `(M, N)`-wave is contained in `M.loops`. -/
theorem IsTrivialWave.subset_loops (h : M.IsTrivialWave N W) : W ⊆ M.loops :=
  fun _ he ↦ h.isLoop he

/-- A subset `W` is a trivial `(M, N)`-wave if and only if `W ⊆ N.E` and `W ⊆ M.loops`. -/
theorem isTrivialWave_iff_subset_loops : M.IsTrivialWave N W ↔ W ⊆ N.E ∧ W ⊆ M.loops :=
  ⟨fun h ↦ ⟨h.subset_ground_right, h.subset_loops⟩,
    fun ⟨hWN, hWL⟩ ↦ ⟨hWL.trans M.loops_subset_ground, hWN, fun _ he ↦ hWL he⟩⟩

/-- The empty set is a trivial `(M, N)`-wave for any matroids `M` and `N`. -/
@[simp, grind .] theorem isTrivialWave_empty (M N : Matroid α) : M.IsTrivialWave N ∅ :=
  ⟨empty_subset _, empty_subset _, fun _ he ↦ False.elim he⟩

/-- A singleton `{e}` is a trivial `(M, N)`-wave iff `e ∈ N.E` and `e` is an `M`-loop. -/
@[simp, grind =] theorem isTrivialWave_singleton_iff :
    M.IsTrivialWave N {e} ↔ e ∈ N.E ∧ M.IsLoop e := by
  rw [isTrivialWave_iff_subset_loops, singleton_subset_iff, singleton_subset_iff, isLoop_iff]

/-- Subsets of trivial `(M, N)`-waves are trivial `(M, N)`-waves. -/
theorem IsTrivialWave.subset (h : M.IsTrivialWave N W) (h₀ : W₀ ⊆ W) :
    M.IsTrivialWave N W₀ :=
  ⟨h₀.trans h.subset_ground_left, h₀.trans h.subset_ground_right,
    fun _ hx ↦ h.isLoop (h₀ hx)⟩

/-- Every trivial `(M, N)`-wave is an `(M, N)`-wave witnessed by the empty set. -/
theorem IsTrivialWave.isWave (h : M.IsTrivialWave N W) : M.IsWave N W := by
  refine ⟨h.subset_ground_left, h.subset_ground_right, ∅, ?_, empty_indep _⟩
  rw [isBase_restrict_iff h.subset_ground_left]
  exact (isBasis_iff_empty_of_subset_loops h.subset_loops).2 rfl

/-- An `(M, N)`-wave `W` is trivial if and only if every element of `W` is an `M`-loop. -/
theorem isWave_and_forall_isLoop_iff :
    (M.IsWave N W ∧ ∀ e ∈ W, M.IsLoop e) ↔ M.IsTrivialWave N W :=
  ⟨fun ⟨hW, hL⟩ ↦ ⟨hW.subset_ground_left, hW.subset_ground_right, hL⟩,
    fun h ↦ ⟨h.isWave, h.2.2⟩⟩

private lemma iUnion_subset_closure_iUnion_piece {κ : Type*} [LinearOrder κ] [WellFoundedLT κ]
    (P : Matroid α) {U S : κ → Set α} (hSE : ∀ i, S i ⊆ P.E)
    (hcl : ∀ i, U i ⊆ P.closure (S i)) :
    ⋃ i, U i ⊆ P.closure (⋃ i, S i \ ⋃ j ∈ Iio i, U j) := by
  let piece : κ → Set α := fun i ↦ S i \ ⋃ j ∈ Iio i, U j
  have hle : ∀ i : κ, (⋃ j ∈ Iic i, U j) ⊆ P.closure (⋃ j ∈ Iic i, piece j) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hlt : (⋃ j ∈ Iio i, U j) ⊆ P.closure (⋃ k ∈ Iic i, piece k) := by
        refine iUnion₂_subset fun j (hj : j < i) ↦ ?_
        have hj_sub : U j ⊆ ⋃ k ∈ Iic j, U k := subset_biUnion_of_mem (mem_Iic.2 le_rfl)
        have hmon : (⋃ k ∈ Iic j, piece k) ⊆ ⋃ k ∈ Iic i, piece k :=
          biUnion_subset_biUnion_left (Iic_subset_Iic.2 hj.le)
        exact (hj_sub.trans (ih j hj)).trans (P.closure_mono hmon)
      have hSi : S i ⊆ P.closure (⋃ k ∈ Iic i, piece k) := by
        intro x hx
        by_cases hxlt : x ∈ ⋃ j ∈ Iio i, U j
        · exact hlt hxlt
        · have hx_piece : x ∈ piece i := ⟨hx, hxlt⟩
          have hx_mem : x ∈ ⋃ k ∈ Iic i, piece k :=
            subset_biUnion_of_mem (mem_Iic.2 le_rfl) hx_piece
          exact P.mem_closure_of_mem' hx_mem (hSE i hx)
      have hUi : U i ⊆ P.closure (⋃ k ∈ Iic i, piece k) :=
        (hcl i).trans (closure_subset_closure_of_subset_closure hSi)
      refine iUnion₂_subset fun j (hj : j ≤ i) ↦ ?_
      rcases lt_or_eq_of_le hj with hjlt | rfl
      · exact (subset_biUnion_of_mem (mem_Iio.2 hjlt)).trans hlt
      · exact hUi
  refine iUnion_subset fun i ↦ ?_
  have hi : U i ⊆ ⋃ j ∈ Iic i, U j := subset_biUnion_of_mem (mem_Iic.2 le_rfl)
  have hmon : (⋃ j ∈ Iic i, piece j) ⊆ ⋃ j, piece j :=
    iUnion₂_subset fun j _ ↦ subset_iUnion piece j
  exact (hi.trans (hle i)).trans (P.closure_mono hmon)

private lemma isWave_iUnion_of_wellFoundedLT {κ : Type*} [LinearOrder κ] [WellFoundedLT κ]
    {U : κ → Set α} (h : ∀ k, M.IsWave N (U k)) : M.IsWave N (⋃ k, U k) := by
  have hUM : ∀ k, U k ⊆ M.E := fun k ↦ (h k).subset_ground_left
  have hUN : ∀ k, U k ⊆ N.E := fun k ↦ (h k).subset_ground_right
  have htotM : (⋃ k, U k) ⊆ M.E := iUnion_subset hUM
  have htotN : (⋃ k, U k) ⊆ N.E := iUnion_subset hUN
  choose B hBM hBN using fun k : κ ↦ (h k).exists_isBase_indep
  have hBU : ∀ k, B k ⊆ U k := fun k ↦ by simpa using (hBM k).subset_ground
  have hclM : ∀ k, U k ⊆ M.closure (B k) := fun k ↦
    (M.restrict_spanning_iff (hBU k) (hUM k)).1 (hBM k).spanning
  have hclN : ∀ k, U k ⊆ N✶.closure (U k \ B k) := fun k ↦ by
    have hsp : (N✶ ↾ U k).Spanning (U k \ B k) :=
      (contractTo_indep_iff_dual_restrict_spanning (hUN k) (hBU k)).1 (hBN k)
    exact (N✶.restrict_spanning_iff sdiff_subset (show U k ⊆ N✶.E from hUN k)).1 hsp
  let Ult : κ → Set α := fun k ↦ ⋃ j ∈ Iio k, U j
  let Btot : Set α := ⋃ k, B k \ Ult k
  have hBtot_sub : Btot ⊆ ⋃ k, U k :=
    iUnion_subset fun k ↦ (sdiff_subset.trans (hBU k)).trans (subset_iUnion U k)
  have hM_span : (M ↾ ⋃ k, U k).Spanning Btot := by
    rw [M.restrict_spanning_iff hBtot_sub htotM]
    exact iUnion_subset_closure_iUnion_piece M (fun k ↦ (hBU k).trans (hUM k)) hclM
  have h_compl_sub : (⋃ k, (U k \ B k) \ Ult k) ⊆ (⋃ k, U k) \ Btot := by
    refine iUnion_subset fun i x hx ↦ ⟨mem_iUnion.2 ⟨i, hx.1.1⟩, fun hmem ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact hx.2 (mem_biUnion (mem_Iio.2 hki) (hBU k hk.1))
    · exact hx.1.2 hk.1
    · exact hk.2 (mem_biUnion (mem_Iio.2 hik) hx.1.1)
  have hN_indep : (N.contractTo (⋃ k, U k)).Indep Btot := by
    rw [contractTo_indep_iff_dual_restrict_spanning htotN hBtot_sub,
      N✶.restrict_spanning_iff sdiff_subset (show ⋃ k, U k ⊆ N✶.E from htotN)]
    have h1 := iUnion_subset_closure_iUnion_piece N✶
      (fun k ↦ sdiff_subset.trans (show U k ⊆ N✶.E from hUN k)) hclN
    exact h1.trans (N✶.closure_mono h_compl_sub)
  obtain ⟨B₀, hB₀, hB₀_sub⟩ := hM_span.exists_isBase_subset
  exact ⟨htotM, htotN, B₀, hB₀, hN_indep.subset hB₀_sub⟩

/-- **Wave union theorem (indexed form)**: the union of any indexed family of `(M, N)`-waves is
an `(M, N)`-wave. -/
theorem IsWave.iUnion {ι : Sort*} {W : ι → Set α} (h : ∀ i, M.IsWave N (W i)) :
    M.IsWave N (⋃ i, W i) := by
  let κ := PLift ι
  obtain ⟨linOrd, hwf⟩ := exists_wellFoundedLT κ
  have hU_eq : (⋃ i, W i) = ⋃ k : κ, W k.down :=
    Subset.antisymm (iUnion_subset fun i ↦ subset_iUnion (fun k : κ ↦ W k.down) ⟨i⟩)
      (iUnion_subset fun k ↦ subset_iUnion W k.down)
  rw [hU_eq]
  exact @isWave_iUnion_of_wellFoundedLT α M N κ linOrd hwf (fun k ↦ W k.down) fun k ↦ h k.down

/-- **Wave union theorem (bounded indexed form)**: any bounded union of `(M, N)`-waves is an
`(M, N)`-wave. -/
theorem IsWave.biUnion {ι : Sort*} {p : ι → Prop} {W : ι → Set α}
    (h : ∀ i, p i → M.IsWave N (W i)) : M.IsWave N (⋃ (i) (_ : p i), W i) :=
  IsWave.iUnion fun i ↦ IsWave.iUnion fun hi ↦ h i hi

/-- **Wave union theorem (`sUnion` form)**: the union `⋃₀ 𝒮` of any collection `𝒮` of
`(M, N)`-waves is an `(M, N)`-wave. -/
theorem IsWave.sUnion {𝒮 : Set (Set α)} (h : ∀ W ∈ 𝒮, M.IsWave N W) :
    M.IsWave N (⋃₀ 𝒮) := by
  rw [sUnion_eq_biUnion]
  exact IsWave.biUnion h

/-- The union of two `(M, N)`-waves is an `(M, N)`-wave. -/
theorem IsWave.union (h₀ : M.IsWave N W₀) (h₁ : M.IsWave N W₁) :
    M.IsWave N (W₀ ∪ W₁) := by
  rw [union_eq_iUnion]
  exact IsWave.iUnion fun b ↦ Bool.casesOn b h₁ h₀

end Waves

/-! ### The maximum wave `maxWave` and contraction-deletion reduction -/

section MaxWave

variable {α : Type*} {M N : Matroid α} {W W₀ W₁ : Set α}

/-- The `⊆`-largest `(M, N)`-wave, defined as the union of all `(M, N)`-waves. -/
def maxWave (M N : Matroid α) : Set α := ⋃₀ {W | M.IsWave N W}

/-- Definitional expansion of `Matroid.maxWave`. -/
theorem maxWave_def (M N : Matroid α) : M.maxWave N = ⋃₀ {W | M.IsWave N W} := rfl

/-- `M.maxWave N` is itself an `(M, N)`-wave. -/
theorem maxWave_isWave (M N : Matroid α) : M.IsWave N (M.maxWave N) := IsWave.sUnion fun _ hW ↦ hW

/-- `M.maxWave N` is contained in `M.E`. -/
theorem maxWave_subset_ground_left (M N : Matroid α) : M.maxWave N ⊆ M.E :=
  (M.maxWave_isWave N).subset_ground_left

/-- `M.maxWave N` is contained in `N.E`. -/
theorem maxWave_subset_ground_right (M N : Matroid α) : M.maxWave N ⊆ N.E :=
  (M.maxWave_isWave N).subset_ground_right

/-- Every `(M, N)`-wave is contained in `M.maxWave N`. -/
theorem IsWave.subset_maxWave (h : M.IsWave N W) : W ⊆ M.maxWave N := subset_sUnion_of_mem h

/-- Every trivial `(M, N)`-wave is contained in `M.maxWave N`. -/
theorem subset_maxWave_of_isTrivialWave (h : M.IsTrivialWave N W) : W ⊆ M.maxWave N :=
  h.isWave.subset_maxWave

/-- Every `M`-loop belonging to `N.E` lies in `M.maxWave N`. -/
theorem loops_inter_ground_subset_maxWave (M N : Matroid α) : M.loops ∩ N.E ⊆ M.maxWave N :=
  subset_maxWave_of_isTrivialWave (isTrivialWave_iff_subset_loops.2
    ⟨inter_subset_right, inter_subset_left⟩)

/-- When `M.E = N.E`, all `M`-loops lie in `M.maxWave N`. -/
theorem loops_subset_maxWave (hE : M.E = N.E) : M.loops ⊆ M.maxWave N :=
  subset_maxWave_of_isTrivialWave (isTrivialWave_iff_subset_loops.2
    ⟨M.loops_subset_ground.trans_eq hE, Subset.rfl⟩)

/-- `M.maxWave N` is empty if and only if every `(M, N)`-wave is empty. -/
theorem maxWave_eq_empty_iff : M.maxWave N = ∅ ↔ ∀ W, M.IsWave N W → W = ∅ :=
  ⟨fun h _ hW ↦ eq_empty_of_subset hW.subset_maxWave h, fun h ↦ h _ (M.maxWave_isWave N)⟩

/-- The maximum wave of `(emptyOn α, N)` is `∅`. -/
@[simp, grind =] theorem maxWave_emptyOn_left (N : Matroid α) : (emptyOn α).maxWave N = ∅ :=
  eq_empty_of_subset (maxWave_subset_ground_left _ _) rfl

/-- The maximum wave of `(M, emptyOn α)` is `∅`. -/
@[simp, grind =] theorem maxWave_emptyOn_right (M : Matroid α) : M.maxWave (emptyOn α) = ∅ :=
  eq_empty_of_subset (maxWave_subset_ground_right _ _) rfl

/-- If `W₀` is an `(M, N)`-wave and `W₁` is an `(M ／ W₀, N ＼ W₀)`-wave, then `W₀ ∪ W₁` is an
`(M, N)`-wave. -/
theorem IsWave.union_of_contract_delete (h₀ : M.IsWave N W₀)
    (h₁ : (M ／ W₀).IsWave (N ＼ W₀) W₁) : M.IsWave N (W₀ ∪ W₁) := by
  obtain ⟨hW₀M, hW₀N, B₀, hB₀M, hB₀N⟩ := h₀
  obtain ⟨hW₁M, hW₁N, B₁, hB₁M, hB₁N⟩ := h₁
  rw [contract_ground, subset_sdiff] at hW₁M
  rw [delete_ground, subset_sdiff] at hW₁N
  have hdj : Disjoint W₀ W₁ := hW₁M.2.symm
  refine ⟨union_subset hW₀M hW₁M.1, union_subset hW₀N hW₁N.1, B₀ ∪ B₁, ?_, ?_⟩
  · have hres₀ : ((M ↾ (W₀ ∪ W₁)) ↾ W₀).IsBase B₀ := by
      rwa [M.restrict_restrict_eq subset_union_left]
    have hcon₁ : ((M ↾ (W₀ ∪ W₁)) ／ W₀).IsBase B₁ := by
      rwa [M.restrict_contract_eq_contract_restrict subset_union_left,
        union_sdiff_cancel_left hdj.inter_eq.subset]
    exact hres₀.union_of_restrict_isBase_contract hcon₁
  · have hB₁_sub : B₁ ⊆ W₁ := by simpa using hB₁M.subset_ground
    rw [delete_contractTo, delete_indep_iff] at hB₁N
    have hB₀N' : ((N.contractTo (W₀ ∪ W₁)) ／ W₁).Indep B₀ := by
      have hsdiff : (W₀ ∪ W₁) \ W₀ = W₁ := union_sdiff_cancel_left hdj.inter_eq.subset
      have hcon : (N.contractTo (W₀ ∪ W₁)) ／ W₁ = N.contractTo W₀ := by
        nth_rw 2 [← hsdiff]
        exact contractTo_contract_sdiff subset_union_left
      rwa [hcon]
    exact hB₀N'.union_of_contract_indep hB₁N.1 hB₁_sub

/-- Contracting `M.maxWave N` in `M` and deleting `M.maxWave N` in `N` leaves no nonempty wave:
the maximum `(M ／ M.maxWave N, N ＼ M.maxWave N)`-wave is `∅`. -/
theorem maxWave_contract_maxWave_delete_eq_empty (M N : Matroid α) :
    (M ／ M.maxWave N).maxWave (N ＼ M.maxWave N) = ∅ := by
  set W := M.maxWave N
  set W₁ := (M ／ W).maxWave (N ＼ W)
  have hW₁ : (M ／ W).IsWave (N ＼ W) W₁ := maxWave_isWave _ _
  have hsubM : W₁ ⊆ M.E \ W := hW₁.subset_ground_left
  have hsubW : W ∪ W₁ ⊆ W := ((M.maxWave_isWave N).union_of_contract_delete hW₁).subset_maxWave
  have hW₁_sub : W₁ ⊆ W := subset_union_right.trans hsubW
  exact eq_empty_iff_forall_notMem.2 fun x hx ↦ (hsubM hx).2 (hW₁_sub hx)

end MaxWave

/-! ### Wave conditions `HasWaveCondition` and `HasStrongWaveCondition` -/

section WaveCondition

variable {α : Type*} {M N : Matroid α} {W X L B : Set α} {e : α}

/-- Aharoni's wave condition `cond(M, N)` for matroids `M` and `N` on a common ground set:
for every `(M, N)`-wave `W`, the contraction `N.contractTo W` admits a base that is independent
in `M ↾ W`. -/
def HasWaveCondition (M N : Matroid α) : Prop :=
  M.E = N.E ∧ ∀ ⦃W⦄, M.IsWave N W → ∃ B, (N.contractTo W).IsBase B ∧ (M ↾ W).Indep B

/-- Definitional characterization of `Matroid.HasWaveCondition`. -/
theorem hasWaveCondition_def (M N : Matroid α) :
    M.HasWaveCondition N ↔
      M.E = N.E ∧ ∀ ⦃W⦄, M.IsWave N W → ∃ B, (N.contractTo W).IsBase B ∧ (M ↾ W).Indep B :=
  Iff.rfl

/-- `M.HasWaveCondition N` implies `M.E = N.E`. -/
theorem HasWaveCondition.ground_eq (h : M.HasWaveCondition N) : M.E = N.E := h.1

/-- Witness extraction from `M.HasWaveCondition N` at any `(M, N)`-wave `W`. -/
theorem HasWaveCondition.exists_isBase_indep (h : M.HasWaveCondition N) (hW : M.IsWave N W) :
    ∃ B, (N.contractTo W).IsBase B ∧ (M ↾ W).Indep B := h.2 hW

/-- Equivalent form of `Matroid.HasWaveCondition` writing `M.Indep B` in place of
`(M ↾ W).Indep B`. -/
theorem hasWaveCondition_iff_forall_isWave_indep :
    M.HasWaveCondition N ↔
      M.E = N.E ∧ ∀ ⦃W⦄, M.IsWave N W → ∃ B, (N.contractTo W).IsBase B ∧ M.Indep B := by
  refine ⟨fun ⟨hE, h⟩ ↦ ⟨hE, fun W hW ↦ ?_⟩, fun ⟨hE, h⟩ ↦ ⟨hE, fun W hW ↦ ?_⟩⟩
  · obtain ⟨B, hBN, hBM⟩ := h hW; exact ⟨B, hBN, hBM.of_restrict⟩
  · obtain ⟨B, hBN, hBM⟩ := h hW
    have hBW : B ⊆ W :=
      hBN.subset_ground.trans (by rw [contractTo_ground]; exact inter_subset_right)
    exact ⟨B, hBN, hBM.indep_restrict_of_subset hBW⟩

/-- `emptyOn α` satisfies `HasWaveCondition` with itself. -/
@[simp, grind .] theorem hasWaveCondition_emptyOn (α : Type*) :
    (emptyOn α).HasWaveCondition (emptyOn α) :=
  ⟨rfl, fun W hW ↦ ⟨∅, by simp [eq_empty_of_subset hW.subset_ground_left rfl], empty_indep _⟩⟩

/-- **Reduction of `HasWaveCondition` to `maxWave`**: `M.HasWaveCondition N` holds if and only if
`M.E = N.E` and `N.contractTo (M.maxWave N)` admits a base independent in `M ↾ M.maxWave N`. -/
theorem hasWaveCondition_iff_maxWave :
    M.HasWaveCondition N ↔
      M.E = N.E ∧
        ∃ B, (N.contractTo (M.maxWave N)).IsBase B ∧ (M ↾ M.maxWave N).Indep B := by
  refine ⟨fun h ↦ ⟨h.ground_eq, h.exists_isBase_indep (M.maxWave_isWave N)⟩,
    fun ⟨hE, B, hBN, hBM⟩ ↦ ⟨hE, fun W hW ↦ ?_⟩⟩
  have hWW : W ⊆ M.maxWave N := hW.subset_maxWave
  have hsp : (N.contractTo W).Spanning (B ∩ W) := by
    simpa [contractTo_contractTo_of_subset hWW] using hBN.spanning.contractTo_inter W
  obtain ⟨B₀, hB₀, hB₀_sub⟩ := hsp.exists_isBase_subset
  have hBM₀ : M.Indep B₀ := hBM.of_restrict.subset (hB₀_sub.trans inter_subset_left)
  exact ⟨B₀, hB₀, hBM₀.indep_restrict_of_subset (hB₀_sub.trans inter_subset_right)⟩

/-- **Necessity of `HasWaveCondition`**: if `M.E = N.E` and `N` admits an `M`-independent base,
then `M.HasWaveCondition N`. -/
theorem hasWaveCondition_of_exists_isBase_indep (hE : M.E = N.E)
    (h : ∃ B, N.IsBase B ∧ M.Indep B) : M.HasWaveCondition N := by
  obtain ⟨B, hBN, hBM⟩ := h
  rw [hasWaveCondition_iff_maxWave]
  obtain ⟨B₀, hB₀, hB₀_sub⟩ := (hBN.spanning.contractTo_inter (M.maxWave N)).exists_isBase_subset
  exact ⟨hE, B₀, hB₀, (hBM.subset (hB₀_sub.trans inter_subset_left)).indep_restrict_of_subset
    (hB₀_sub.trans inter_subset_right)⟩

/-- Every matroid `M` satisfies `M.HasWaveCondition M`. -/
theorem hasWaveCondition_refl (M : Matroid α) : M.HasWaveCondition M :=
  let ⟨B, hB⟩ := M.exists_isBase
  hasWaveCondition_of_exists_isBase_indep rfl ⟨B, hB, hB.indep⟩

/-- If `M.E = N.E` and `M.maxWave N = ∅`, then `M.HasWaveCondition N` holds. -/
theorem hasWaveCondition_of_maxWave_eq_empty (hE : M.E = N.E) (hW : M.maxWave N = ∅) :
    M.HasWaveCondition N := by
  rw [hasWaveCondition_iff_maxWave, hW]; exact ⟨hE, ∅, by simp, empty_indep _⟩

/-- For any matroids `M` and `N` on the same ground set, `(M ／ W, N ＼ W)` satisfies
`HasWaveCondition` at `W = M.maxWave N`. -/
theorem hasWaveCondition_contract_maxWave_delete (hE : M.E = N.E) :
    (M ／ M.maxWave N).HasWaveCondition (N ＼ M.maxWave N) :=
  hasWaveCondition_of_maxWave_eq_empty (by simp [hE])
    (maxWave_contract_maxWave_delete_eq_empty M N)

/-- The strong wave condition `cond⁺(M, N)`: `M.HasWaveCondition N` holds and `M.maxWave N`
consists solely of `M`-loops. -/
def HasStrongWaveCondition (M N : Matroid α) : Prop :=
  M.HasWaveCondition N ∧ ∀ e ∈ M.maxWave N, M.IsLoop e

/-- Definitional characterization of `Matroid.HasStrongWaveCondition`. -/
theorem hasStrongWaveCondition_def (M N : Matroid α) :
    M.HasStrongWaveCondition N ↔ M.HasWaveCondition N ∧ ∀ e ∈ M.maxWave N, M.IsLoop e := Iff.rfl

/-- `HasStrongWaveCondition` implies `HasWaveCondition`. -/
theorem HasStrongWaveCondition.hasWaveCondition (h : M.HasStrongWaveCondition N) :
    M.HasWaveCondition N := h.1

/-- `M.HasStrongWaveCondition N` implies `M.E = N.E`. -/
theorem HasStrongWaveCondition.ground_eq (h : M.HasStrongWaveCondition N) : M.E = N.E :=
  h.1.ground_eq

/-- Under `M.HasStrongWaveCondition N`, every element of `M.maxWave N` is an `M`-loop. -/
theorem HasStrongWaveCondition.isLoop_of_mem_maxWave (h : M.HasStrongWaveCondition N)
    (he : e ∈ M.maxWave N) : M.IsLoop e := h.2 e he

/-- Under `M.HasStrongWaveCondition N`, `M.maxWave N` is a trivial `(M, N)`-wave. -/
theorem HasStrongWaveCondition.maxWave_isTrivialWave (h : M.HasStrongWaveCondition N) :
    M.IsTrivialWave N (M.maxWave N) := isWave_and_forall_isLoop_iff.1 ⟨M.maxWave_isWave N, h.2⟩

/-- Under `M.HasStrongWaveCondition N`, every `(M, N)`-wave is trivial. -/
theorem HasStrongWaveCondition.isTrivialWave_of_isWave (h : M.HasStrongWaveCondition N)
    (hW : M.IsWave N W) : M.IsTrivialWave N W :=
  h.maxWave_isTrivialWave.subset hW.subset_maxWave

/-- Under `M.HasStrongWaveCondition N`, every element of any `(M, N)`-wave `W` is an `M`-loop. -/
theorem HasStrongWaveCondition.isLoop_of_mem_of_isWave (h : M.HasStrongWaveCondition N)
    (hW : M.IsWave N W) (he : e ∈ W) : M.IsLoop e :=
  (h.isTrivialWave_of_isWave hW).isLoop he

/-- `M.HasStrongWaveCondition N` holds if and only if `M.HasWaveCondition N` holds and every
`(M, N)`-wave is trivial. -/
theorem hasStrongWaveCondition_iff_forall_isWave :
    M.HasStrongWaveCondition N ↔
      M.HasWaveCondition N ∧ ∀ ⦃W⦄, M.IsWave N W → M.IsTrivialWave N W :=
  ⟨fun h ↦ ⟨h.hasWaveCondition, fun _ hW ↦ h.isTrivialWave_of_isWave hW⟩,
    fun ⟨h, htriv⟩ ↦ ⟨h, (htriv (M.maxWave_isWave N)).2.2⟩⟩

/-- `emptyOn α` satisfies `HasStrongWaveCondition` with itself. -/
@[simp, grind .] theorem hasStrongWaveCondition_emptyOn (α : Type*) :
    (emptyOn α).HasStrongWaveCondition (emptyOn α) :=
  ⟨hasWaveCondition_emptyOn α, by simp⟩

/-- If `M.E = N.E` and `M.maxWave N = ∅`, then `M.HasStrongWaveCondition N` holds. -/
theorem hasStrongWaveCondition_of_maxWave_eq_empty (hE : M.E = N.E) (hW : M.maxWave N = ∅) :
    M.HasStrongWaveCondition N :=
  ⟨hasWaveCondition_of_maxWave_eq_empty hE hW, by simp [hW]⟩

/-- For any matroids `M` and `N` on the same ground set, `(M ／ W, N ＼ W)` satisfies
`HasStrongWaveCondition` at `W = M.maxWave N`. -/
theorem hasStrongWaveCondition_contract_maxWave_delete (hE : M.E = N.E) :
    (M ／ M.maxWave N).HasStrongWaveCondition (N ＼ M.maxWave N) :=
  hasStrongWaveCondition_of_maxWave_eq_empty (by simp [hE])
    (maxWave_contract_maxWave_delete_eq_empty M N)

/-! ### Loop spanning, loop deletion on `contractTo`, and matroid duality -/

/-- Under `M.HasWaveCondition N`, every set `L` of `M`-loops is coindependent in `N`. -/
theorem HasWaveCondition.coindep_of_loops (h : M.HasWaveCondition N)
    (hL : ∀ e ∈ L, M.IsLoop e) : N.Coindep L := by
  have hLM : L ⊆ M.E := fun e he ↦ (hL e he).mem_ground
  have hLN : L ⊆ N.E := hLM.trans_eq h.ground_eq
  have htriv : M.IsTrivialWave N L := ⟨hLM, hLN, hL⟩
  obtain ⟨B, hBN, hBM⟩ := h.exists_isBase_indep htriv.isWave
  have hB_emp : B = ∅ := hBM.of_restrict.eq_empty_of_subset_loops
    ((restrict_indep_iff.1 hBM).2.trans htriv.subset_loops)
  rw [hB_emp] at hBN
  have hsp : (N✶ ↾ L).IsBase L := by
    simpa using (contractTo_isBase_iff_dual_restrict_isBase hLN (empty_subset L)).1 hBN
  exact hsp.indep.of_restrict

/-- Under `M.HasWaveCondition N`, `M.loops` is coindependent in `N`. -/
theorem HasWaveCondition.coindep_loops (h : M.HasWaveCondition N) : N.Coindep M.loops :=
  h.coindep_of_loops fun _ he ↦ he

/-- Under `M.HasWaveCondition N`, every set `L` of `M`-loops is spanned in `N` by `N.E \ L`. -/
theorem HasWaveCondition.subset_closure_diff_of_loops (h : M.HasWaveCondition N)
    (hL : ∀ e ∈ L, M.IsLoop e) : L ⊆ N.closure (N.E \ L) := by
  have hco : N.Coindep L := h.coindep_of_loops hL
  rw [hco.closure_compl]
  exact hco.subset_ground

/-- Under `M.HasWaveCondition N`, deleting any set `L` of `M`-loops from `N.contractTo X`
preserves bases disjoint from `L`. -/
theorem HasWaveCondition.contractTo_delete_isBase_iff_of_loops (h : M.HasWaveCondition N)
    (X : Set α) (hL : ∀ e ∈ L, M.IsLoop e) :
    ((N.contractTo X) ＼ L).IsBase B ↔ (N.contractTo X).IsBase B ∧ Disjoint B L := by
  set K := N.contractTo X
  have hcoN : N.Coindep (L ∩ K.E) := h.coindep_of_loops fun e he ↦ hL e he.1
  have hcoK : K.Coindep (L ∩ K.E) := by
    rw [coindep_def, contractTo_dual]
    exact hcoN.indep.indep_restrict_of_subset (inter_subset_right.trans_eq (N.contractTo_ground X))
  rw [← K.delete_inter_ground_eq L, hcoK.delete_isBase_iff]
  refine and_congr_right fun hBK ↦ ?_
  have hBE : B ⊆ K.E := hBK.subset_ground
  exact ⟨fun hdj ↦ disjoint_left.2 fun x hxB hxL ↦ hdj.notMem_of_mem_left hxB ⟨hxL, hBE hxB⟩,
    fun hdj ↦ hdj.mono_right inter_subset_left⟩

/-- Under `M.HasWaveCondition N`, every base of `(N.contractTo X) ＼ L` for a set `L` of
`M`-loops is already a base of `N.contractTo X`. -/
theorem HasWaveCondition.isBase_contractTo_of_delete_loops (h : M.HasWaveCondition N)
    (hL : ∀ e ∈ L, M.IsLoop e) (hB : ((N.contractTo X) ＼ L).IsBase B) :
    (N.contractTo X).IsBase B :=
  ((h.contractTo_delete_isBase_iff_of_loops X hL).1 hB).1

private lemma dual_isWave_aux (h : M✶.IsWave N✶ W) : N.IsWave M W := by
  obtain ⟨hWM, hWN, B', hB'M, hB'N⟩ := h
  rw [dual_ground] at hWM hWN
  have hB'W : B' ⊆ W := by simpa using hB'M.subset_ground
  have hbase : (M.contractTo W).IsBase (W \ B') := by
    rw [contractTo_isBase_iff_dual_restrict_isBase hWM sdiff_subset, sdiff_sdiff_cancel_left hB'W]
    exact hB'M
  have hsp : (N ↾ W).Spanning (W \ B') := by
    have h1 := (contractTo_indep_iff_dual_restrict_spanning (M := N✶) hWN hB'W).1 hB'N
    simpa using h1
  obtain ⟨B, hBN, hBS⟩ := hsp.exists_isBase_subset
  exact ⟨hWN, hWM, B, hBN, hbase.indep.subset hBS⟩

/-- **Duality of waves**: `W` is an `(M✶, N✶)`-wave if and only if `W` is an `(N, M)`-wave. -/
@[simp, grind =] theorem dual_isWave_dual_iff : M✶.IsWave N✶ W ↔ N.IsWave M W :=
  ⟨dual_isWave_aux, fun h ↦ dual_isWave_aux (by simpa using h : N✶✶.IsWave M✶✶ W)⟩

/-- Asymmetric form of wave duality: `W` is an `(M✶, N)`-wave iff `W` is an `(N✶, M)`-wave. -/
theorem isWave_dual_iff : M✶.IsWave N W ↔ N✶.IsWave M W := by
  rw [← dual_dual N, dual_isWave_dual_iff, dual_dual]

/-- The maximum `(M✶, N✶)`-wave coincides with the maximum `(N, M)`-wave. -/
@[simp, grind =] theorem dual_maxWave_dual (M N : Matroid α) : M✶.maxWave N✶ = N.maxWave M := by
  simp [maxWave_def]

/-- **Duality of `HasWaveCondition`**: `M✶.HasWaveCondition N✶` holds if and only if
`N.HasWaveCondition M` holds. -/
@[simp, grind =] theorem hasWaveCondition_dual_iff :
    M✶.HasWaveCondition N✶ ↔ N.HasWaveCondition M := by
  have haux : ∀ {P Q : Matroid α}, P✶.HasWaveCondition Q✶ → Q.HasWaveCondition P := by
    intro P Q ⟨hE, h⟩
    rw [dual_ground, dual_ground] at hE
    refine ⟨hE.symm, fun W hW ↦ ?_⟩
    obtain ⟨B', hB'Q, hB'P⟩ := h (dual_isWave_dual_iff.2 hW)
    have hWQ : W ⊆ Q.E := hW.subset_ground_left
    have hWP : W ⊆ P.E := hW.subset_ground_right
    have hB'W : B' ⊆ W :=
      hB'Q.subset_ground.trans (by rw [contractTo_ground]; exact inter_subset_right)
    have hbaseQ : (Q ↾ W).IsBase (W \ B') := by
      have h1 := (contractTo_isBase_iff_dual_restrict_isBase (M := Q✶) hWQ hB'W).1 hB'Q
      simpa using h1
    have hspP : (P.contractTo W).Spanning (W \ B') := by
      rw [contractTo_spanning_iff_dual_restrict_indep hWP sdiff_subset,
        sdiff_sdiff_cancel_left hB'W]
      exact hB'P
    obtain ⟨B, hBP, hB_sub⟩ := hspP.exists_isBase_subset
    exact ⟨B, hBP, hbaseQ.indep.subset hB_sub⟩
  exact ⟨haux, fun h ↦ by
    have h' : N✶✶.HasWaveCondition M✶✶ := by simpa using h
    exact haux h'⟩

end WaveCondition

/-! ### Non-vacuity and separation witnesses on `[Nontrivial α]` -/

section Witnesses

variable {α : Type*} [Nontrivial α]

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exist matroids `M, N` on a common
nonempty ground set and a nonempty `(M, N)`-wave `W` that is not trivial. -/
theorem exists_isWave_nonempty_not_isTrivialWave :
    ∃ (M N : Matroid α) (W : Set α),
      M.E = N.E ∧ W.Nonempty ∧ M.IsWave N W ∧ ¬ M.IsTrivialWave N W := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  refine ⟨freeOn E, freeOn E, E, rfl, ⟨a, mem_insert a {b}⟩, ?_, fun htriv ↦ ?_⟩
  · refine ⟨Subset.rfl, Subset.rfl, E, by simp, ?_⟩
    change ((freeOn E).contractTo (freeOn E).E).Indep E; rw [contractTo_ground_self]; simp
  · exact (htriv.isLoop (mem_insert a {b})).not_indep_of_mem (mem_singleton a)
      (freeOn_indep (by simp [E]))

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exist matroids `M, N` on a common
ground set and a nonempty trivial `(M, N)`-wave `W`. -/
theorem exists_isTrivialWave_nonempty :
    ∃ (M N : Matroid α) (W : Set α), M.E = N.E ∧ W.Nonempty ∧ M.IsTrivialWave N W := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  refine ⟨loopyOn E, freeOn E, {a}, rfl, singleton_nonempty a, ?_⟩
  rw [isTrivialWave_singleton_iff, freeOn_ground, loopyOn_isLoop_iff]
  exact ⟨mem_insert a {b}, mem_insert a {b}⟩

/-- Non-tautology witness: on any nontrivial carrier `α`, there exist matroids `M, N` on a common
ground set and a nonempty subset `W ⊆ M.E` that is not an `(M, N)`-wave. -/
theorem exists_not_isWave_of_subset_ground :
    ∃ (M N : Matroid α) (W : Set α), M.E = N.E ∧ W.Nonempty ∧ W ⊆ M.E ∧ ¬ M.IsWave N W := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.2 (mem_insert a {b})
  refine ⟨freeOn E, loopyOn E, {a}, rfl, singleton_nonempty a, haE, ?_⟩
  rintro ⟨-, -, B, hBM, hBN⟩
  rw [freeOn_restrict haE, freeOn_isBase_iff] at hBM
  rw [hBM] at hBN
  exact absurd (loopyOn_indep_iff.1 hBN.of_contractTo) (singleton_nonempty a).ne_empty

/-- Positive witness for `HasStrongWaveCondition` on a nonempty two-element ground set over any
`[Nontrivial α]`. -/
theorem exists_hasStrongWaveCondition_nonempty :
    ∃ M N : Matroid α, M.E.Nonempty ∧ M.HasStrongWaveCondition N := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  refine ⟨freeOn E, loopyOn E, ⟨a, mem_insert a {b}⟩,
    hasStrongWaveCondition_of_maxWave_eq_empty rfl ?_⟩
  rw [maxWave_eq_empty_iff]
  rintro W ⟨hWE, -, B, hBM, hBN⟩
  rw [freeOn_restrict (show W ⊆ E from hWE), freeOn_isBase_iff] at hBM
  rw [hBM] at hBN; exact loopyOn_indep_iff.1 hBN.of_contractTo

/-- Separation witness: on any nontrivial carrier `α`, there exist matroids `M, N` on a nonempty
common ground set satisfying `M.HasWaveCondition N` while failing `M.HasStrongWaveCondition N`. -/
theorem exists_hasWaveCondition_not_hasStrongWaveCondition :
    ∃ M N : Matroid α, M.E.Nonempty ∧ M.HasWaveCondition N ∧ ¬ M.HasStrongWaveCondition N := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  refine ⟨freeOn E, freeOn E, ⟨a, mem_insert a {b}⟩, hasWaveCondition_refl _, fun hstrong ↦ ?_⟩
  have hwave : (freeOn E).IsWave (freeOn E) E := by
    refine ⟨Subset.rfl, Subset.rfl, E, by simp, ?_⟩
    change ((freeOn E).contractTo (freeOn E).E).Indep E
    rw [contractTo_ground_self]; simp
  have hloop : (freeOn E).IsLoop a := hstrong.isLoop_of_mem_of_isWave hwave (mem_insert a {b})
  exact hloop.not_indep_of_mem (mem_singleton a) (freeOn_indep (by simp [E]))

/-- Negative witness: on any nontrivial carrier `α`, there exist matroids `M, N` on a nonempty
common ground set failing `M.HasWaveCondition N`. -/
theorem exists_ground_eq_not_hasWaveCondition :
    ∃ M N : Matroid α, M.E.Nonempty ∧ M.E = N.E ∧ ¬ M.HasWaveCondition N := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  refine ⟨loopyOn E, freeOn E, ⟨a, mem_insert a {b}⟩, rfl, fun hcond ↦ ?_⟩
  have ha_loop : ∀ x ∈ ({a} : Set α), (loopyOn E).IsLoop x := fun x hx ↦ by
    rw [mem_singleton_iff.1 hx, loopyOn_isLoop_iff]; exact mem_insert a {b}
  have hsub := hcond.subset_closure_diff_of_loops ha_loop
  rw [freeOn_ground, freeOn_closure_eq] at hsub
  exact (hsub (mem_singleton a)).1.2 (mem_singleton a)

end Witnesses

end Matroid
