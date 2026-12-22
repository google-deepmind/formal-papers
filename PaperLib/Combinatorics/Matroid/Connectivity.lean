module

public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Tactic.TautoSet

/-!
# Tutte Connectivity, Separators, and Circuit Equivalence

This module develops Tutte's quantitative connectivity function on finite-rank matroids together
with its Bixby–Cunningham uncrossing submodularity and Whitney duality invariance on finite
matroids, the structural theory and Boolean algebra of separators on arbitrary (possibly infinite)
matroids, and Whitney's circuit equivalence relation and `2`-connectedness (`Matroid.Connected`) on
arbitrary and finitary matroids:

## Main declarations
- `Matroid.tutteConn`: Tutte connectivity function `M.rk X + M.rk (M.E \ X) - M.rank`, with
  `Matroid.tutteConn_add_rank`, `Matroid.tutteConn_inter_add_tutteConn_union_le`,
  `Matroid.isSubmodular_tutteConn`, `Matroid.isSymmSubmodular_tutteConn_subtype`, and
  `Matroid.dual_tutteConn_eq`.
- `Matroid.IsSeparator`: separators of an arbitrary matroid `M`, with direct-sum, circuit-dichotomy,
  and finite-rank Tutte-connectivity characterizations (`Matroid.isSeparator_iff_eq_disjointSum`,
  `Matroid.isSeparator_iff_forall_isCircuit`, `Matroid.isSeparator_iff_rk_add_rk_compl_eq_rank`,
  `Matroid.isSeparator_iff_tutteConn_eq_zero`), unconditional Whitney duality
  (`Matroid.dual_isSeparator_iff`), Boolean algebra closure (`Matroid.IsSeparator.compl`,
  `Matroid.IsSeparator.union`, `Matroid.IsSeparator.inter`, `Matroid.IsSeparator.sdiff`), and
  singleton characterization (`Matroid.singleton_isSeparator_iff`).
- `Matroid.CircuitRel`: Whitney's circuit equivalence relation on `M.E`, with transitivity
  (`Matroid.CircuitRel.trans`) and bundled `Setoid M.E` (`Matroid.circuitRelSetoid`) on finitary
  matroids, and unconditional separator closure (`Matroid.isSeparator_iff_circuitRel_closed`).
- `Matroid.Connected`: mixin `Prop` class for connected (`2`-connected) matroids whose only
  separators are `∅` and `M.E`, with unconditional duality (`Matroid.dual_connected_iff`),
  finitary circuit-equivalence characterization (`Matroid.connected_iff_forall_circuitRel`),
  uniform-matroid classification (`Matroid.unif_connected_iff`, `Matroid.unif_two_four_connected`),
  and `[Nontrivial α]` non-vacuity and non-tautology witnesses.

## References

* Dillon Mayhew, Andrew Probert, *Supersolvable saturated matroids and chordal graphs*,
  arXiv:2301.03776 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Tutte Connectivity Function -/

section TutteConn

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X Y : Set α}

/-- The Tutte connectivity function `λ_M(X) = M.rk X + M.rk (M.E \ X) - M.rank` of a matroid `M` at
`X : Set α`. In any finite-rank matroid `[RankFinite M]`, submodularity guarantees
`M.rank ≤ M.rk X + M.rk (M.E \ X)` so natural-number subtraction does not truncate. -/
noncomputable def tutteConn (M : Matroid α) (X : Set α) : ℕ :=
  M.rk X + M.rk (M.E \ X) - M.rank

/-- Unfolded definition of `Matroid.tutteConn`. -/
lemma tutteConn_def (M : Matroid α) (X : Set α) :
    M.tutteConn X = M.rk X + M.rk (M.E \ X) - M.rank := rfl

/-- Intersecting `X` with `M.E` does not change `M.tutteConn X`. -/
@[simp] lemma tutteConn_inter_ground (M : Matroid α) (X : Set α) :
    M.tutteConn (X ∩ M.E) = M.tutteConn X := by
  have hsdiff : M.E \ (X ∩ M.E) = M.E \ X := by tauto_set
  rw [tutteConn_def, tutteConn_def, rk_inter_ground, hsdiff]

/-- The Tutte connectivity of the empty set is `0`. -/
@[simp] lemma tutteConn_empty (M : Matroid α) : M.tutteConn ∅ = 0 := by
  rw [tutteConn_def, rk_empty, sdiff_empty, rk_ground, zero_add, Nat.sub_self]

/-- The Tutte connectivity of the full ground set `M.E` is `0`. -/
@[simp] lemma tutteConn_ground (M : Matroid α) : M.tutteConn M.E = 0 := by
  rw [tutteConn_def, rk_ground, sdiff_self, rk_empty, add_zero, Nat.sub_self]

/-- Ground-set complement symmetry of Tutte connectivity: `M.tutteConn (M.E \ X) = M.tutteConn X`
for every subset `X : Set α` (without requiring `X ⊆ M.E`). -/
lemma tutteConn_compl (M : Matroid α) (X : Set α) :
    M.tutteConn (M.E \ X) = M.tutteConn X := by
  have hsdiff : M.E \ (M.E \ X) = X ∩ M.E := by tauto_set
  rw [tutteConn_def, tutteConn_def, hsdiff, rk_inter_ground, add_comm]

/-- In any finite-rank matroid, `M.rank ≤ M.rk X + M.rk (M.E \ X)` by submodularity of `M.rk`. -/
lemma rank_le_rk_add_rk_compl (M : Matroid α) [RankFinite M] (X : Set α) :
    M.rank ≤ M.rk X + M.rk (M.E \ X) := by
  have hsub := M.rk_submod (X ∩ M.E) (M.E \ X)
  have hinter : (X ∩ M.E) ∩ (M.E \ X) = ∅ := by tauto_set
  have hunion : (X ∩ M.E) ∪ (M.E \ X) = M.E := by tauto_set
  rwa [hinter, hunion, rk_empty, zero_add, rk_ground, rk_inter_ground] at hsub

/-- Exact subtraction-free identity for Tutte connectivity in a finite-rank matroid:
`M.tutteConn X + M.rank = M.rk X + M.rk (M.E \ X)` for every `X : Set α`. -/
theorem tutteConn_add_rank [RankFinite M] (X : Set α) :
    M.tutteConn X + M.rank = M.rk X + M.rk (M.E \ X) := by
  have hle := M.rank_le_rk_add_rk_compl X
  rw [tutteConn_def]; omega

/-- In a finite-rank matroid, `M.tutteConn X` is bounded above by `M.rk X`. -/
lemma tutteConn_le_rk [RankFinite M] (X : Set α) : M.tutteConn X ≤ M.rk X := by
  have h1 := M.tutteConn_add_rank X
  have h2 := M.rk_le_rank (M.E \ X)
  omega

/-- In a finite-rank matroid, `M.tutteConn X` is bounded above by `M.rk (M.E \ X)`. -/
lemma tutteConn_le_rk_compl [RankFinite M] (X : Set α) : M.tutteConn X ≤ M.rk (M.E \ X) := by
  have h1 := M.tutteConn_add_rank X
  have h2 := M.rk_le_rank X
  omega

/-- Bundled matroid isomorphisms preserve Tutte connectivity on subsets of the ground set. -/
@[simp] lemma Iso.tutteConn_image (e : M.Iso N) (hX : X ⊆ M.E) :
    N.tutteConn (e.image X) = M.tutteConn X := by
  have hcompl : N.E \ e.image X = e.image (M.E \ X) := by rw [e.image_sdiff, e.image_ground]
  rw [tutteConn_def, tutteConn_def, e.rk_image hX, hcompl, e.rk_image sdiff_subset, e.rank_eq]

/-- Bixby–Cunningham uncrossing submodularity of Tutte connectivity in any finite-rank matroid,
valid unconditionally for all `X Y : Set α`. -/
theorem tutteConn_inter_add_tutteConn_union_le [RankFinite M] (X Y : Set α) :
    M.tutteConn (X ∩ Y) + M.tutteConn (X ∪ Y) ≤ M.tutteConn X + M.tutteConn Y := by
  have h1 := M.rk_submod X Y
  have h2 := M.rk_submod (M.E \ X) (M.E \ Y)
  have h_inter : (M.E \ X) ∩ (M.E \ Y) = M.E \ (X ∪ Y) := by tauto_set
  have h_union : (M.E \ X) ∪ (M.E \ Y) = M.E \ (X ∩ Y) := by tauto_set
  rw [h_inter, h_union] at h2
  have ha := M.tutteConn_add_rank (X ∩ Y)
  have hb := M.tutteConn_add_rank (X ∪ Y)
  have hc := M.tutteConn_add_rank X
  have hd := M.tutteConn_add_rank Y
  omega

/-- In a finite-rank matroid, `M.tutteConn : Set α → ℕ` satisfies `TauCeti.IsSubmodular`. -/
theorem isSubmodular_tutteConn (M : Matroid α) [RankFinite M] :
    TauCeti.IsSubmodular M.tutteConn :=
  (TauCeti.isSubmodular_def M.tutteConn).mpr fun X Y ↦
    (add_comm (M.tutteConn (X ∪ Y)) (M.tutteConn (X ∩ Y))).trans_le
      (M.tutteConn_inter_add_tutteConn_union_le X Y)

/-- On the Boolean algebra `Set M.E` of ground-set subsets of a finite-rank matroid `M`, Tutte
connectivity is symmetric submodular (`TauCeti.IsSymmSubmodular`). -/
theorem isSymmSubmodular_tutteConn_subtype (M : Matroid α) [RankFinite M] :
    TauCeti.IsSymmSubmodular (fun S : Set M.E ↦ M.tutteConn ((↑) '' S)) where
  symm S := by
    have hcompl : ((↑) '' (Sᶜ : Set M.E) : Set α) = M.E \ ((↑) '' S) := by
      ext x; simp only [mem_image, mem_compl_iff, mem_sdiff, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun ⟨_, hS⟩ ↦ hnot hS⟩,
        fun ⟨hx, hnot⟩ ↦ ⟨hx, fun hS ↦ hnot ⟨hx, hS⟩⟩⟩
    rw [hcompl, tutteConn_compl]
  submodular := (TauCeti.isSubmodular_def _).mpr fun S T ↦ by
    change M.tutteConn ((↑) '' (S ∪ T)) + M.tutteConn ((↑) '' (S ∩ T)) ≤
      M.tutteConn ((↑) '' S) + M.tutteConn ((↑) '' T)
    rw [image_union, image_inter Subtype.val_injective, add_comm]
    exact M.tutteConn_inter_add_tutteConn_union_le _ _

/-- Whitney duality invariance of Tutte connectivity on any finite matroid:
`M✶.tutteConn X = M.tutteConn X` for every `X : Set α`. -/
theorem dual_tutteConn_eq [M.Finite] (X : Set α) : M✶.tutteConn X = M.tutteConn X := by
  rw [← M✶.tutteConn_inter_ground X, dual_ground, ← M.tutteConn_inter_ground X]
  set Y := X ∩ M.E
  have hYE : Y ⊆ M.E := inter_subset_right
  have h1 := M.dual_rk_add_rank hYE
  have h2 := M.dual_rk_add_rank (X := M.E \ Y) sdiff_subset
  rw [sdiff_sdiff_cancel_left hYE] at h2
  have h3 := M.rank_add_dual_rank
  have h4 : Y.ncard + (M.E \ Y).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite Y hYE) M.ground_finite.sdiff,
      union_sdiff_cancel hYE]
  have h5 := M✶.tutteConn_add_rank Y
  rw [dual_ground] at h5
  have h6 := M.tutteConn_add_rank Y
  omega

end TutteConn

/-! ### 2. Separators, Direct Sums, and Boolean Algebra Structure -/

section Separator

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {X Y C I : Set α} {e : α}

/-- A subset `X ⊆ M.E` is a separator of `M` if a subset `I ⊆ M.E` is independent in `M` if and
only if both `I ∩ X` and `I \ X` are independent in `M`. -/
def IsSeparator (M : Matroid α) (X : Set α) : Prop :=
  X ⊆ M.E ∧ ∀ ⦃I : Set α⦄, I ⊆ M.E → (M.Indep I ↔ M.Indep (I ∩ X) ∧ M.Indep (I \ X))

/-- Unfolded definition of `Matroid.IsSeparator`. -/
lemma isSeparator_def (M : Matroid α) (X : Set α) :
    M.IsSeparator X ↔
      X ⊆ M.E ∧ ∀ ⦃I : Set α⦄, I ⊆ M.E → (M.Indep I ↔ M.Indep (I ∩ X) ∧ M.Indep (I \ X)) :=
  Iff.rfl

/-- Every separator of `M` is contained in the ground set `M.E`. -/
lemma IsSeparator.subset_ground (hX : M.IsSeparator X) : X ⊆ M.E := hX.1

/-- Independence across a separator splits unconditionally on arbitrary subsets `I : Set α`. -/
lemma IsSeparator.indep_iff (hX : M.IsSeparator X) :
    M.Indep I ↔ M.Indep (I ∩ X) ∧ M.Indep (I \ X) := by
  refine ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hIE : I ⊆ M.E :=
    inter_union_sdiff I X ▸ union_subset h1.subset_ground h2.subset_ground
  exact (hX.2 hIE).mpr ⟨h1, h2⟩

/-- Characterization of `Matroid.IsSeparator` quantifying over arbitrary `I : Set α`. -/
lemma isSeparator_iff_indep :
    M.IsSeparator X ↔ X ⊆ M.E ∧ ∀ I : Set α, M.Indep I ↔ M.Indep (I ∩ X) ∧ M.Indep (I \ X) :=
  ⟨fun hX ↦ ⟨hX.subset_ground, fun _ ↦ hX.indep_iff⟩, fun ⟨hXE, h⟩ ↦ ⟨hXE, fun I _ ↦ h I⟩⟩

/-! #### Disjoint Sum Compatibility -/

/-- Restricting `M.disjointSum N h` to the left summand ground set `M.E` recovers `M`. -/
@[simp] lemma disjointSum_restrict_left (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h) ↾ M.E = M := by
  refine ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ ?_
  rw [restrict_indep_iff, disjointSum_indep_iff, inter_eq_self_of_subset_left hIE,
    (h.mono_left hIE).inter_eq]
  simp only [N.empty_indep, hIE, hIE.trans subset_union_left, and_true]

/-- Restricting `M.disjointSum N h` to the right summand ground set `N.E` recovers `N`. -/
@[simp] lemma disjointSum_restrict_right (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h) ↾ N.E = N := by
  rw [disjointSum_comm, disjointSum_restrict_left]

/-- Whitney duality commutes with `Matroid.disjointSum` on arbitrary matroids. -/
theorem disjointSum_dual (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h)✶ = M✶.disjointSum N✶ h := by
  have h' : Disjoint M✶.E N✶.E := by rwa [dual_ground, dual_ground]
  change (M.disjointSum N h)✶ = M✶.disjointSum N✶ h'
  refine ext_isBase (by simp) fun B hB ↦ ?_
  have hBsum : B ⊆ (M.disjointSum N h).E := by rwa [dual_ground] at hB
  have hB' : B ⊆ M.E ∪ N.E := by rwa [disjointSum_ground_eq] at hBsum
  rw [dual_isBase_iff hBsum, disjointSum_ground_eq, disjointSum_isBase_iff, disjointSum_isBase_iff,
    dual_ground, dual_ground, dual_isBase_iff inter_subset_right,
    dual_isBase_iff inter_subset_right, and_iff_left hB', and_iff_left sdiff_subset]
  have h1 : (M.E ∪ N.E) \ B ∩ M.E = M.E \ (B ∩ M.E) := by tauto_set
  have h2 : (M.E ∪ N.E) \ B ∩ N.E = N.E \ (B ∩ N.E) := by tauto_set
  rw [h1, h2]

/-- In any disjoint sum `M.disjointSum N h`, the left ground set `M.E` is a separator. -/
lemma disjointSum_isSeparator_left (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).IsSeparator M.E := by
  refine ⟨disjointSum_ground_eq.symm ▸ subset_union_left, fun I hI ↦ ?_⟩
  rw [disjointSum_ground_eq] at hI
  have h1 : I ∩ M.E ∩ N.E = ∅ := (h.mono_left inter_subset_right).inter_eq
  have h2 : (I \ M.E) ∩ M.E = ∅ := by tauto_set
  have h3 : (I \ M.E) ∩ N.E = I ∩ N.E := by
    ext x; simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨⟨hxI, _⟩, hxN⟩ ↦ ⟨hxI, hxN⟩,
      fun ⟨hxI, hxN⟩ ↦ ⟨⟨hxI, h.notMem_of_mem_right hxN⟩, hxN⟩⟩
  rw [disjointSum_indep_iff, disjointSum_indep_iff, disjointSum_indep_iff, inter_assoc, inter_self,
    h1, h2, h3]
  simp only [M.empty_indep, N.empty_indep, hI, inter_subset_right.trans subset_union_left,
    sdiff_subset.trans hI, true_and, and_true]

/-- In any disjoint sum `M.disjointSum N h`, the right ground set `N.E` is a separator. -/
lemma disjointSum_isSeparator_right (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).IsSeparator N.E := by
  rw [disjointSum_comm]; exact disjointSum_isSeparator_left N M h.symm

private lemma restrict_compl_disjoint (M : Matroid α) (X : Set α) :
    Disjoint (M ↾ X).E (M ↾ (M.E \ X)).E := by
  rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_right

/-! #### Equivalent Characterizations of Separators -/

/-- Direct-sum characterization of separators: `X` is a separator of `M` if and only if `X ⊆ M.E`
and `M` decomposes as `(M ↾ X).disjointSum (M ↾ (M.E \ X))`. -/
theorem isSeparator_iff_eq_disjointSum :
    M.IsSeparator X ↔
      X ⊆ M.E ∧ M = (M ↾ X).disjointSum (M ↾ (M.E \ X)) disjoint_sdiff_right := by
  let hdj := restrict_compl_disjoint M X
  change M.IsSeparator X ↔ X ⊆ M.E ∧ M = (M ↾ X).disjointSum (M ↾ (M.E \ X)) hdj
  refine ⟨fun hX ↦ ⟨hX.subset_ground, ?_⟩, fun ⟨hXE, hEq⟩ ↦ ?_⟩
  · refine ext_indep (by simp [union_sdiff_cancel hX.subset_ground]) fun I hIE ↦ ?_
    have hsdiff : I ∩ (M.E \ X) = I \ X := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hxI, _, hxX⟩ ↦ ⟨hxI, hxX⟩, fun ⟨hxI, hxX⟩ ↦ ⟨hxI, hIE hxI, hxX⟩⟩
    rw [hX.2 hIE, disjointSum_indep_iff, restrict_ground_eq, restrict_ground_eq, restrict_indep_iff,
      restrict_indep_iff, hsdiff]
    simp only [inter_subset_right, sdiff_subset_sdiff_left hIE,
      union_sdiff_cancel hX.subset_ground, hIE, and_true]
  · rw [hEq]
    have hsep := disjointSum_isSeparator_left (M ↾ X) (M ↾ (M.E \ X)) hdj
    rwa [restrict_ground_eq] at hsep

/-- Decompose `M` as the disjoint sum of `M ↾ X` and `M ↾ (M.E \ X)` along a separator `X`. -/
lemma IsSeparator.eq_disjointSum (hX : M.IsSeparator X) :
    M = (M ↾ X).disjointSum (M ↾ (M.E \ X)) disjoint_sdiff_right :=
  (isSeparator_iff_eq_disjointSum.mp hX).2

/-- Circuit dichotomy characterization of separators on an arbitrary matroid `M`: `X` is a
separator of `M` if and only if `X ⊆ M.E` and every circuit of `M` is either contained in `X` or
disjoint from `X`. -/
theorem isSeparator_iff_forall_isCircuit :
    M.IsSeparator X ↔ X ⊆ M.E ∧ ∀ ⦃C : Set α⦄, M.IsCircuit C → C ⊆ X ∨ Disjoint C X := by
  refine ⟨fun hX ↦ ⟨hX.subset_ground, fun C hC ↦ ?_⟩, fun ⟨hXE, hcirc⟩ ↦ ⟨hXE, fun I hIE ↦ ?_⟩⟩
  · by_contra! hnot
    obtain ⟨y, hyC, hyX⟩ := not_subset.mp hnot.1
    obtain ⟨x, hxC, hxX⟩ := not_disjoint_iff.mp hnot.2
    have hss1 : C ∩ X ⊂ C := ssubset_of_subset_not_subset inter_subset_left fun h ↦ hyX (h hyC).2
    have hss2 : C \ X ⊂ C := ssubset_of_subset_not_subset sdiff_subset fun h ↦ (h hxC).2 hxX
    exact hC.not_indep (hX.indep_iff.mpr ⟨hC.ssubset_indep hss1, hC.ssubset_indep hss2⟩)
  · refine ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩,
      fun ⟨h1, h2⟩ ↦ by_contra fun hnot ↦ ?_⟩
    obtain ⟨C, hCI, hC⟩ := ((not_indep_iff hIE).mp hnot).exists_isCircuit_subset
    rcases hcirc hC with hCX | hdisj
    · exact hC.not_indep (h1.subset (subset_inter hCI hCX))
    · exact hC.not_indep (h2.subset (subset_sdiff.mpr ⟨hCI, hdisj⟩))

/-- Every circuit of `M` is either contained in or disjoint from any separator `X`. -/
lemma IsSeparator.subset_or_disjoint_of_isCircuit (hX : M.IsSeparator X) (hC : M.IsCircuit C) :
    C ⊆ X ∨ Disjoint C X :=
  (isSeparator_iff_forall_isCircuit.mp hX).2 hC

/-- Unconditional `ℕ∞`-rank additivity across a separator `X` of `M`. -/
lemma IsSeparator.eRk_add_eRk_compl_eq_eRank (hX : M.IsSeparator X) :
    M.eRk X + M.eRk (M.E \ X) = M.eRank := by
  let hdj := restrict_compl_disjoint M X
  have hEq : M.eRank = ((M ↾ X).disjointSum (M ↾ (M.E \ X)) hdj).eRank :=
    congr_arg Matroid.eRank hX.eq_disjointSum
  rw [disjointSum_eRank, (M ↾ X).eRank_def, (M ↾ (M.E \ X)).eRank_def, restrict_ground_eq,
    restrict_ground_eq, restrict_eRk_eq', restrict_eRk_eq', inter_self, inter_self] at hEq
  exact hEq.symm

/-- Finite-rank characterization of separators via rank additivity: in a finite-rank matroid `M`,
`X` is a separator if and only if `X ⊆ M.E` and `M.rk X + M.rk (M.E \ X) = M.rank`. -/
theorem isSeparator_iff_rk_add_rk_compl_eq_rank [RankFinite M] :
    M.IsSeparator X ↔ X ⊆ M.E ∧ M.rk X + M.rk (M.E \ X) = M.rank := by
  refine ⟨fun hX ↦ ⟨hX.subset_ground, ?_⟩, fun ⟨hXE, hrk⟩ ↦ ⟨hXE, fun I hIE ↦ ?_⟩⟩
  · rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, cast_rk_eq (M.isRkFinite_set X),
      cast_rk_eq (M.isRkFinite_set _), cast_rank_eq]
    exact hX.eRk_add_eRk_compl_eq_eRank
  · refine ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨J₁, hJ₁, hIJ₁⟩ := h1.subset_isBasis_of_subset inter_subset_right hXE
    obtain ⟨J₂, hJ₂, hIJ₂⟩ := h2.subset_isBasis_of_subset (sdiff_subset_sdiff_left hIE) sdiff_subset
    have hdisj : Disjoint J₁ J₂ := disjoint_sdiff_right.mono hJ₁.subset hJ₂.subset
    have hJ_sub : J₁ ∪ J₂ ⊆ M.E :=
      union_subset (hJ₁.subset.trans hXE) (hJ₂.subset.trans sdiff_subset)
    have hspan : M.Spanning (J₁ ∪ J₂) := by
      rw [spanning_iff_ground_subset_closure hJ_sub]
      intro x hxE
      by_cases hxX : x ∈ X
      · exact M.closure_mono subset_union_left (hJ₁.subset_closure hxX)
      · exact M.closure_mono subset_union_right (hJ₂.subset_closure ⟨hxE, hxX⟩)
    obtain ⟨B, hB, hBJ⟩ := hspan.exists_isBase_subset
    have hcard : (J₁ ∪ J₂).ncard = B.ncard := by
      rw [ncard_union_eq hdisj hJ₁.indep.finite hJ₂.indep.finite, ← hJ₁.rk_eq_ncard,
        ← hJ₂.rk_eq_ncard, hrk, hB.ncard_eq_rank]
    have hBJ_eq : B = J₁ ∪ J₂ :=
      eq_of_subset_of_ncard_le hBJ hcard.le (hJ₁.indep.finite.union hJ₂.indep.finite)
    exact hB.indep.subset ((inter_union_sdiff I X ▸ union_subset_union hIJ₁ hIJ₂).trans_eq
      hBJ_eq.symm)

/-- Quantitative Tutte-connectivity characterization of separators in a finite-rank matroid:
`X` is a separator of `M` if and only if `X ⊆ M.E` and `M.tutteConn X = 0`. -/
theorem isSeparator_iff_tutteConn_eq_zero [RankFinite M] :
    M.IsSeparator X ↔ X ⊆ M.E ∧ M.tutteConn X = 0 := by
  rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
  refine and_congr_right fun _ ↦ ?_
  have h := M.tutteConn_add_rank X
  omega

/-- Every separator in a finite-rank matroid has Tutte connectivity `0`. -/
lemma IsSeparator.tutteConn_eq_zero [RankFinite M] (hX : M.IsSeparator X) : M.tutteConn X = 0 :=
  (isSeparator_iff_tutteConn_eq_zero.mp hX).2

/-! #### Duality, Boolean Algebra Closure, and Singletons -/

private lemma dual_eq_restrict_disjointSum_of_isSeparator (hX : M.IsSeparator X) :
    ∃ hdj : Disjoint (M ↾ X)✶.E (M ↾ (M.E \ X))✶.E,
      M✶ = (M ↾ X)✶.disjointSum (M ↾ (M.E \ X))✶ hdj := by
  let hdj := restrict_compl_disjoint M X
  refine ⟨by rwa [dual_ground, dual_ground], ?_⟩
  have hM : M = (M ↾ X).disjointSum (M ↾ (M.E \ X)) hdj := hX.eq_disjointSum
  conv_lhs => rw [hM]
  exact disjointSum_dual (M ↾ X) (M ↾ (M.E \ X)) hdj

/-- Every separator of `M` is also a separator of the dual matroid `M✶` (without finiteness). -/
theorem IsSeparator.dual (hX : M.IsSeparator X) : M✶.IsSeparator X := by
  obtain ⟨hdj', hEq⟩ := dual_eq_restrict_disjointSum_of_isSeparator hX
  rw [hEq]
  have hsep := disjointSum_isSeparator_left (M ↾ X)✶ (M ↾ (M.E \ X))✶ hdj'
  rwa [dual_ground, restrict_ground_eq] at hsep

/-- Unconditional Whitney duality invariance of separators: `M✶.IsSeparator X ↔ M.IsSeparator X`. -/
@[simp] theorem dual_isSeparator_iff : M✶.IsSeparator X ↔ M.IsSeparator X :=
  ⟨fun h ↦ by simpa using h.dual, IsSeparator.dual⟩

/-- The empty set is always a separator of `M`. -/
@[simp] lemma empty_isSeparator (M : Matroid α) : M.IsSeparator ∅ :=
  isSeparator_iff_forall_isCircuit.mpr ⟨empty_subset M.E, fun _ _ ↦ Or.inr (disjoint_empty _)⟩

/-- The full ground set `M.E` is always a separator of `M`. -/
@[simp] lemma ground_isSeparator (M : Matroid α) : M.IsSeparator M.E :=
  isSeparator_iff_forall_isCircuit.mpr ⟨Subset.rfl, fun _ hC ↦ Or.inl hC.subset_ground⟩

/-- Separators are closed under ground-set complementation `M.E \ X`. -/
lemma IsSeparator.compl (hX : M.IsSeparator X) : M.IsSeparator (M.E \ X) := by
  refine isSeparator_iff_forall_isCircuit.mpr ⟨sdiff_subset, fun C hC ↦ ?_⟩
  rcases hX.subset_or_disjoint_of_isCircuit hC with hsub | hdisj
  · exact Or.inr (disjoint_sdiff_right.mono_left hsub)
  · exact Or.inl (subset_sdiff.mpr ⟨hC.subset_ground, hdisj⟩)

/-- For `X ⊆ M.E`, `M.E \ X` is a separator of `M` if and only if `X` is a separator of `M`. -/
lemma compl_isSeparator_iff (hX : X ⊆ M.E) : M.IsSeparator (M.E \ X) ↔ M.IsSeparator X :=
  ⟨fun h ↦ sdiff_sdiff_cancel_left hX ▸ h.compl, IsSeparator.compl⟩

/-- On a separator `X` of `M`, dualizing commutes with restriction: `(M ↾ X)✶ = M✶ ↾ X`. -/
theorem IsSeparator.restrict_dual_eq (hX : M.IsSeparator X) : (M ↾ X)✶ = M✶ ↾ X := by
  obtain ⟨hdj', hEq⟩ := dual_eq_restrict_disjointSum_of_isSeparator hX
  have hR := disjointSum_restrict_left (M ↾ X)✶ (M ↾ (M.E \ X))✶ hdj'
  rw [dual_ground, restrict_ground_eq, ← hEq] at hR
  exact hR.symm

/-- Deleting a separator `X` coincides with contracting `X`: `M ＼ X = M ／ X`. -/
theorem IsSeparator.delete_eq_contract (hX : M.IsSeparator X) : M ＼ X = M ／ X := by
  rw [← dual_delete_dual, delete_eq_restrict, delete_eq_restrict, dual_ground,
    hX.compl.dual.restrict_dual_eq, dual_dual]

private lemma Iso.isSeparator_of_image (e : M.Iso P) (hX : X ⊆ M.E)
    (h : P.IsSeparator (e.image X)) : M.IsSeparator X := by
  refine isSeparator_iff_forall_isCircuit.mpr ⟨hX, fun C hC ↦ ?_⟩
  have hCE : C ⊆ M.E := hC.subset_ground
  rcases h.subset_or_disjoint_of_isCircuit ((e.isCircuit_image_iff hCE).mpr hC) with hsub | hdisj
  · left
    rw [← e.symm_image_image hCE, ← e.symm_image_image hX]
    exact e.symm.image_mono hsub
  · right
    rw [disjoint_iff_inter_eq_empty, ← e.symm_image_image (inter_subset_left.trans hCE),
      e.image_inter, hdisj.inter_eq, e.symm.image_empty]

/-- Bundled matroid isomorphisms preserve separators on subsets of the ground set. -/
@[simp] lemma Iso.isSeparator_image_iff (e : M.Iso P) (hX : X ⊆ M.E) :
    P.IsSeparator (e.image X) ↔ M.IsSeparator X :=
  ⟨e.isSeparator_of_image hX, fun h ↦
    e.symm.isSeparator_of_image (e.image_subset_ground X) (by rwa [e.symm_image_image hX])⟩

/-- Separators of `M` are closed under binary union. -/
lemma IsSeparator.union (hX : M.IsSeparator X) (hY : M.IsSeparator Y) :
    M.IsSeparator (X ∪ Y) := by
  refine isSeparator_iff_forall_isCircuit.mpr
    ⟨union_subset hX.subset_ground hY.subset_ground, fun C hC ↦ ?_⟩
  rcases hX.subset_or_disjoint_of_isCircuit hC with hCX | hdisjX
  · exact Or.inl (hCX.trans subset_union_left)
  · exact (hY.subset_or_disjoint_of_isCircuit hC).imp (fun hCY ↦ hCY.trans subset_union_right)
      hdisjX.union_right

/-- Separators of `M` are closed under binary intersection. -/
lemma IsSeparator.inter (hX : M.IsSeparator X) (hY : M.IsSeparator Y) :
    M.IsSeparator (X ∩ Y) := by
  refine isSeparator_iff_forall_isCircuit.mpr
    ⟨inter_subset_left.trans hX.subset_ground, fun C hC ↦ ?_⟩
  rcases hX.subset_or_disjoint_of_isCircuit hC with hCX | hdisjX
  · exact (hY.subset_or_disjoint_of_isCircuit hC).imp (subset_inter hCX)
      (fun hdisjY ↦ hdisjY.mono_right inter_subset_right)
  · exact Or.inr (hdisjX.mono_right inter_subset_left)

/-- Separators of `M` are closed under set difference. -/
lemma IsSeparator.sdiff (hX : M.IsSeparator X) (hY : M.IsSeparator Y) :
    M.IsSeparator (X \ Y) := by
  have heq : X \ Y = X ∩ (M.E \ Y) := Set.ext fun x ↦
    ⟨fun ⟨hxX, hxY⟩ ↦ ⟨hxX, hX.subset_ground hxX, hxY⟩, fun ⟨hxX, _, hxY⟩ ↦ ⟨hxX, hxY⟩⟩
  exact heq ▸ hX.inter hY.compl

/-- Separators of `M` are closed under arbitrary set-indexed unions `⋃₀ S`. -/
lemma IsSeparator.sUnion {S : Set (Set α)} (hS : ∀ X ∈ S, M.IsSeparator X) :
    M.IsSeparator (⋃₀ S) := by
  refine isSeparator_iff_forall_isCircuit.mpr
    ⟨sUnion_subset fun X hX ↦ (hS X hX).subset_ground, fun C hC ↦ ?_⟩
  by_cases hdisj : Disjoint C (⋃₀ S)
  · exact Or.inr hdisj
  · obtain ⟨x, hxC, X, hxS, hxX⟩ := by simpa only [mem_sUnion] using not_disjoint_iff.mp hdisj
    exact ((hS X hxS).subset_or_disjoint_of_isCircuit hC).elim
      (fun hCX ↦ Or.inl (hCX.trans (subset_sUnion_of_mem hxS)))
      (fun hdisjX ↦ False.elim (hdisjX.notMem_of_mem_left hxC hxX))

/-- Separators of `M` are closed under arbitrary indexed intersections inside `M.E`. -/
lemma IsSeparator.biInter {ι : Type*} {s : Set ι} {X : ι → Set α}
    (hs : ∀ i ∈ s, M.IsSeparator (X i)) : M.IsSeparator (M.E ∩ ⋂ i ∈ s, X i) := by
  refine isSeparator_iff_forall_isCircuit.mpr ⟨inter_subset_left, fun C hC ↦ ?_⟩
  by_cases hsub : ∀ i ∈ s, C ⊆ X i
  · exact Or.inl (subset_inter hC.subset_ground (subset_iInter₂ hsub))
  · push Not at hsub
    obtain ⟨i, hi, hnot⟩ := hsub
    exact ((hs i hi).subset_or_disjoint_of_isCircuit hC).elim (fun hCX ↦ False.elim (hnot hCX))
      (fun hdisj ↦ Or.inr (hdisj.mono_right (inter_subset_right.trans (biInter_subset_of_mem hi))))

/-- Intersecting a separator `X` of `M` with `R ⊆ M.E` yields a separator of `M ↾ R`. -/
lemma IsSeparator.restrict (hX : M.IsSeparator X) {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).IsSeparator (X ∩ R) := by
  refine isSeparator_iff_forall_isCircuit.mpr ⟨inter_subset_right, fun C hC ↦ ?_⟩
  obtain ⟨hCM, hCR⟩ := (restrict_isCircuit_iff hR).mp hC
  exact (hX.subset_or_disjoint_of_isCircuit hCM).imp (fun hCX ↦ subset_inter hCX hCR)
    (fun hdisj ↦ hdisj.mono_right inter_subset_left)

/-- Every loop `e` of `M` spans a singleton separator `{e}`. -/
lemma IsLoop.isSeparator_singleton (he : M.IsLoop e) : M.IsSeparator {e} := by
  refine isSeparator_iff_forall_isCircuit.mpr
    ⟨singleton_subset_iff.mpr he.mem_ground, fun C hC ↦ ?_⟩
  by_cases heC : e ∈ C
  · exact Or.inl (he.eq_of_isCircuit_mem hC heC).le
  · exact Or.inr (disjoint_singleton_right.mpr heC)

/-- Every coloop `e` of `M` spans a singleton separator `{e}`. -/
lemma IsColoop.isSeparator_singleton (he : M.IsColoop e) : M.IsSeparator {e} :=
  dual_isSeparator_iff.mp he.dual_isLoop.isSeparator_singleton

/-- Singleton separator characterization: `{e}` is a separator of `M` if and only if `e` is a loop
or a coloop of `M` (both sides imply `e ∈ M.E`). -/
@[simp] theorem singleton_isSeparator_iff :
    M.IsSeparator {e} ↔ M.IsLoop e ∨ M.IsColoop e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsLoop.isSeparator_singleton IsColoop.isSeparator_singleton⟩
  have heE : e ∈ M.E := h.subset_ground (mem_singleton e)
  by_cases hloop : M.IsLoop e
  · exact Or.inl hloop
  · refine Or.inr ((isColoop_iff_forall_notMem_isCircuit heE).mpr fun C hC heC ↦ hloop ?_)
    rcases h.subset_or_disjoint_of_isCircuit hC with hsub | hdisj
    · exact singleton_isCircuit.mp (Subset.antisymm hsub (singleton_subset_iff.mpr heC) ▸ hC)
    · exact False.elim (disjoint_singleton_right.mp hdisj heC)

end Separator

/-! ### 3. Circuit Equivalence and Connected Matroids -/

section Connected

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {X C : Set α} {e f g : α}

/-- Whitney's circuit equivalence relation on `M`: `M.CircuitRel e f` holds if either `e = f` with
`e ∈ M.E`, or there exists a circuit `C` of `M` containing both `e` and `f`. -/
def CircuitRel (M : Matroid α) (e f : α) : Prop :=
  (e = f ∧ e ∈ M.E) ∨ ∃ C, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C

/-- Unfolded definition of `Matroid.CircuitRel`. -/
lemma circuitRel_def (M : Matroid α) (e f : α) :
    M.CircuitRel e f ↔ (e = f ∧ e ∈ M.E) ∨ ∃ C, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C := Iff.rfl

/-- Left ground-set membership from `M.CircuitRel e f`. -/
lemma CircuitRel.mem_ground_left (h : M.CircuitRel e f) : e ∈ M.E :=
  h.elim And.right fun ⟨_, hC, he, _⟩ ↦ hC.subset_ground he

/-- Right ground-set membership from `M.CircuitRel e f`. -/
lemma CircuitRel.mem_ground_right (h : M.CircuitRel e f) : f ∈ M.E :=
  h.elim (fun ⟨heq, he⟩ ↦ heq ▸ he) fun ⟨_, hC, _, hf⟩ ↦ hC.subset_ground hf

/-- Reflexivity of `Matroid.CircuitRel` on elements of `M.E`. -/
lemma circuitRel_refl (he : e ∈ M.E) : M.CircuitRel e e := Or.inl ⟨rfl, he⟩

/-- Reflexivity characterization: `M.CircuitRel e e` holds if and only if `e ∈ M.E`. -/
@[simp] lemma circuitRel_self_iff : M.CircuitRel e e ↔ e ∈ M.E :=
  ⟨CircuitRel.mem_ground_left, circuitRel_refl⟩

/-- Symmetry of `Matroid.CircuitRel`. -/
@[symm] lemma CircuitRel.symm (h : M.CircuitRel e f) : M.CircuitRel f e :=
  h.elim (fun ⟨heq, he⟩ ↦ Or.inl ⟨heq.symm, heq ▸ he⟩) fun ⟨C, hC, he, hf⟩ ↦ Or.inr ⟨C, hC, hf, he⟩

/-- Commutativity equivalence for `Matroid.CircuitRel`. -/
lemma circuitRel_comm : M.CircuitRel e f ↔ M.CircuitRel f e := ⟨CircuitRel.symm, CircuitRel.symm⟩

/-- For distinct elements `e ≠ f`, `M.CircuitRel e f` holds iff a circuit contains `{e, f}`. -/
lemma circuitRel_iff_of_ne (hne : e ≠ f) :
    M.CircuitRel e f ↔ ∃ C, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C := by simp [circuitRel_def, hne]

/-- Any two elements of a common circuit satisfy `Matroid.CircuitRel`. -/
lemma IsCircuit.circuitRel (hC : M.IsCircuit C) (he : e ∈ C) (hf : f ∈ C) : M.CircuitRel e f :=
  Or.inr ⟨C, hC, he, hf⟩

/-- A loop `e` of `M` is circuit-equivalent only to itself. -/
lemma IsLoop.circuitRel_iff (he : M.IsLoop e) : M.CircuitRel e f ↔ f = e := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with ⟨rfl, _⟩ | ⟨C, hC, heC, hfC⟩
    · rfl
    · exact mem_singleton_iff.mp ((he.eq_of_isCircuit_mem hC heC) ▸ hfC)
  · rintro rfl; exact circuitRel_refl he.mem_ground

/-- A coloop `e` of `M` is circuit-equivalent only to itself. -/
lemma IsColoop.circuitRel_iff (he : M.IsColoop e) : M.CircuitRel e f ↔ f = e := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with ⟨rfl, _⟩ | ⟨C, hC, heC, _⟩
    · rfl
    · exact False.elim (he.notMem_isCircuit hC heC)
  · rintro rfl; exact circuitRel_refl he.mem_ground

private lemma exists_isCircuit_pair_of_inter_nonempty [Finitary M] :
    ∀ (n : ℕ) {C₁ C₂ : Set α} {x z : α},
      M.IsCircuit C₁ → M.IsCircuit C₂ → (C₁ ∪ C₂).ncard ≤ n →
      x ∈ C₁ → z ∈ C₂ → (C₁ ∩ C₂).Nonempty →
      ∃ C, M.IsCircuit C ∧ x ∈ C ∧ z ∈ C
  | 0, C₁, C₂, x, _, hC₁, hC₂, hcard, hx₁, _, _ => by
    have hpos : 0 < (C₁ ∪ C₂).ncard :=
      (ncard_pos (hC₁.finite.union hC₂.finite)).mpr ⟨x, Or.inl hx₁⟩
    omega
  | n + 1, C₁, C₂, x, z, hC₁, hC₂, hcard, hx₁, hz₂, ⟨u, hu₁, hu₂⟩ => by
    by_cases hx₂ : x ∈ C₂
    · exact ⟨C₂, hC₂, hx₂, hz₂⟩
    by_cases hz₁ : z ∈ C₁
    · exact ⟨C₁, hC₁, hx₁, hz₁⟩
    obtain ⟨C₃, hC₃_sub, hC₃, hx₃⟩ := hC₁.strong_elimination hC₂ hu₁ hu₂ hx₁ hx₂
    by_cases hz₃ : z ∈ C₃
    · exact ⟨C₃, hC₃, hx₃, hz₃⟩
    have hnot_sub₁ : ¬ C₃ ⊆ C₁ := fun hsub ↦
      (hC₃_sub (hC₃.eq_of_subset_isCircuit hC₁ hsub ▸ hu₁)).2 rfl
    obtain ⟨w, hw₃, hw₁⟩ := not_subset.mp hnot_sub₁
    have hw₂ : w ∈ C₂ := ((hC₃_sub hw₃).1).resolve_left hw₁
    obtain ⟨C₄, hC₄_sub, hC₄, hz₄⟩ := hC₂.strong_elimination hC₃ hw₂ hw₃ hz₂ hz₃
    have hnot_sub₂ : ¬ C₄ ⊆ C₂ := fun hsub ↦
      (hC₄_sub (hC₄.eq_of_subset_isCircuit hC₂ hsub ▸ hw₂)).2 rfl
    obtain ⟨v, hv₄, hv₂⟩ := not_subset.mp hnot_sub₂
    have hv₁ : v ∈ C₁ := ((hC₃_sub (((hC₄_sub hv₄).1).resolve_left hv₂)).1).resolve_right hv₂
    have hss : C₁ ∪ C₄ ⊂ C₁ ∪ C₂ := by
      refine ssubset_of_subset_not_subset (union_subset subset_union_left ?_) fun h ↦ ?_
      · exact fun a ha ↦ (hC₄_sub ha).1.elim Or.inr fun ha₃ ↦ (hC₃_sub ha₃).1
      · exact (h (Or.inr hw₂)).elim hw₁ fun hwC₄ ↦ (hC₄_sub hwC₄).2 rfl
    have hlt := ncard_lt_ncard hss (hC₁.finite.union hC₂.finite)
    exact exists_isCircuit_pair_of_inter_nonempty n hC₁ hC₄ (by omega) hx₁ hz₄ ⟨v, hv₁, hv₄⟩

/-- Transitivity of Whitney's circuit equivalence relation on any finitary matroid
`[Finitary M]`. -/
@[trans] theorem CircuitRel.trans [Finitary M] (h₁ : M.CircuitRel e f) (h₂ : M.CircuitRel f g) :
    M.CircuitRel e g := by
  rcases h₁ with ⟨rfl, _⟩ | ⟨C₁, hC₁, he₁, hf₁⟩
  · exact h₂
  rcases h₂ with ⟨rfl, _⟩ | ⟨C₂, hC₂, hf₂, hg₂⟩
  · exact Or.inr ⟨C₁, hC₁, he₁, hf₁⟩
  · exact Or.inr (exists_isCircuit_pair_of_inter_nonempty (C₁ ∪ C₂).ncard hC₁ hC₂ le_rfl he₁ hg₂
      ⟨f, hf₁, hf₂⟩)

/-- On any finitary matroid `M`, `Matroid.CircuitRel` restricts to an equivalence relation on the
ground-set subtype `M.E`. -/
theorem equivalence_circuitRel_subtype (M : Matroid α) [Finitary M] :
    Equivalence (fun x y : M.E ↦ M.CircuitRel x.val y.val) :=
  ⟨fun x ↦ circuitRel_refl x.property, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Bundled `Setoid` on `M.E` induced by circuit equivalence on a finitary matroid `M`. -/
def circuitRelSetoid (M : Matroid α) [Finitary M] : Setoid M.E :=
  ⟨fun x y ↦ M.CircuitRel x.val y.val, M.equivalence_circuitRel_subtype⟩

/-- Unconditional circuit-equivalence closure characterization of separators: for any matroid `M`
(without finitary hypotheses), `X` is a separator of `M` if and only if `X ⊆ M.E` and `X` is closed
under `M.CircuitRel`. -/
theorem isSeparator_iff_circuitRel_closed :
    M.IsSeparator X ↔ X ⊆ M.E ∧ ∀ ⦃e f : α⦄, e ∈ X → M.CircuitRel e f → f ∈ X := by
  rw [isSeparator_iff_forall_isCircuit]
  refine and_congr_right fun _ ↦ ⟨fun h e f heX hef ↦ ?_, fun h C hC ↦ ?_⟩
  · rcases hef with ⟨rfl, _⟩ | ⟨C, hC, heC, hfC⟩
    · exact heX
    · exact (h hC).elim (fun hCX ↦ hCX hfC) fun hdisj ↦
        False.elim (hdisj.notMem_of_mem_left heC heX)
  · by_cases hdisj : Disjoint C X
    · exact Or.inr hdisj
    · obtain ⟨e, heC, heX⟩ := not_disjoint_iff.mp hdisj
      exact Or.inl fun f hfC ↦ h heX (hC.circuitRel heC hfC)

/-- Separators are closed under `Matroid.CircuitRel`. -/
lemma IsSeparator.mem_of_circuitRel (hX : M.IsSeparator X) (he : e ∈ X) (hef : M.CircuitRel e f) :
    f ∈ X :=
  (isSeparator_iff_circuitRel_closed.mp hX).2 he hef

/-- In a finitary matroid `M`, the circuit-equivalence class `{f ∈ M.E | M.CircuitRel e f}` of any
element `e : α` is a separator of `M`. -/
lemma isSeparator_setOf_circuitRel [Finitary M] (e : α) :
    M.IsSeparator {f ∈ M.E | M.CircuitRel e f} :=
  isSeparator_iff_circuitRel_closed.mpr
    ⟨fun _ hx ↦ hx.1, fun _ _ hx hxy ↦ ⟨hxy.mem_ground_right, hx.2.trans hxy⟩⟩

/-! #### Connected Matroids -/

/-- A matroid `M` is connected (or `2`-connected in Tutte's terminology) if its only separators are
`∅` and `M.E`. Under this convention, both the empty matroid and single-element matroids are
connected. -/
@[mk_iff]
protected class Connected (M : Matroid α) : Prop where
  /-- Every separator of `M` is either empty or equal to `M.E`. -/
  eq_empty_or_eq_ground_of_isSeparator : ∀ ⦃X : Set α⦄, M.IsSeparator X → X = ∅ ∨ X = M.E

/-- Every separator of a connected matroid `M` equals `∅` or `M.E`. -/
lemma IsSeparator.eq_empty_or_eq_ground [M.Connected] (hX : M.IsSeparator X) :
    X = ∅ ∨ X = M.E :=
  Matroid.Connected.eq_empty_or_eq_ground_of_isSeparator hX

/-- Unconditional Whitney duality preservation of matroid connectedness. -/
theorem Connected.dual (h : M.Connected) : M✶.Connected :=
  M✶.connected_iff.mpr fun _ hX ↦ by
    rw [dual_ground]; exact h.eq_empty_or_eq_ground_of_isSeparator (dual_isSeparator_iff.mp hX)

/-- Unconditional Whitney duality invariance of connectedness: `M✶.Connected ↔ M.Connected`. -/
@[simp] theorem dual_connected_iff : M✶.Connected ↔ M.Connected :=
  ⟨fun h ↦ by simpa using h.dual, Matroid.Connected.dual⟩

/-- The dual of a connected matroid is connected. -/
instance instConnectedDual [M.Connected] : M✶.Connected :=
  Matroid.Connected.dual ‹M.Connected›

private lemma Iso.connected_of_iso (e : M.Iso P) (h : M.Connected) : P.Connected :=
  P.connected_iff.mpr fun Y hY ↦ by
    have hYE : Y ⊆ P.E := hY.subset_ground
    refine (h.eq_empty_or_eq_ground_of_isSeparator ((e.symm.isSeparator_image_iff hYE).mpr hY)).imp
      (fun hemp ↦ ?_) (fun hgr ↦ ?_)
    · rw [← e.image_symm_image hYE, hemp, e.image_empty]
    · rw [← e.image_symm_image hYE, hgr, e.image_ground]

/-- Bundled matroid isomorphisms preserve connectedness. -/
lemma Iso.connected_iff (e : M.Iso P) : M.Connected ↔ P.Connected :=
  ⟨e.connected_of_iso, e.symm.connected_of_iso⟩

/-- Isomorphic matroids are simultaneously connected or disconnected. -/
lemma IsIso.connected_iff (h : M.IsIso P) : M.Connected ↔ P.Connected :=
  let ⟨e⟩ := h; e.connected_iff

/-- Quantitative characterization of connectedness in a finite-rank matroid: `M` is connected if
and only if `0 < M.tutteConn X` for every nonempty proper subset `X ⊆ M.E`. -/
theorem connected_iff_forall_tutteConn_pos [RankFinite M] :
    M.Connected ↔ ∀ ⦃X : Set α⦄, X ⊆ M.E → X.Nonempty → (M.E \ X).Nonempty → 0 < M.tutteConn X := by
  rw [connected_iff]
  refine ⟨fun h X hXE hne hcompl ↦ ?_, fun h X hX ↦ ?_⟩
  · by_contra hle
    have hzero : M.tutteConn X = 0 := by omega
    rcases h (isSeparator_iff_tutteConn_eq_zero.mpr ⟨hXE, hzero⟩) with rfl | rfl
    · exact not_nonempty_empty hne
    · rw [sdiff_self] at hcompl; exact not_nonempty_empty hcompl
  · by_cases hemp : X = ∅
    · exact Or.inl hemp
    · by_cases hgr : X = M.E
      · exact Or.inr hgr
      · have hpos := h hX.subset_ground (ne_empty_iff_nonempty.mp hemp)
          (sdiff_nonempty.mpr fun hsub ↦ hgr (Subset.antisymm hX.subset_ground hsub))
        have hzero := hX.tutteConn_eq_zero
        omega

/-- Pairwise circuit equivalence on `M.E` implies `M.Connected` for any matroid `M`. -/
lemma connected_of_forall_circuitRel (h : ∀ e ∈ M.E, ∀ f ∈ M.E, M.CircuitRel e f) :
    M.Connected :=
  M.connected_iff.mpr fun X hX ↦ by
    by_cases hemp : X = ∅
    · exact Or.inl hemp
    · obtain ⟨e, heX⟩ := ne_empty_iff_nonempty.mp hemp
      exact Or.inr (Subset.antisymm hX.subset_ground fun f hfE ↦
        hX.mem_of_circuitRel heX (h e (hX.subset_ground heX) f hfE))

/-- Circuit-equivalence characterization of connectedness on finitary matroids: a finitary matroid
`M` is connected if and only if `M.CircuitRel e f` holds for all `e ∈ M.E` and `f ∈ M.E`. -/
theorem connected_iff_forall_circuitRel [Finitary M] :
    M.Connected ↔ ∀ e ∈ M.E, ∀ f ∈ M.E, M.CircuitRel e f := by
  refine ⟨fun _ e he f hf ↦ ?_, connected_of_forall_circuitRel⟩
  rcases (M.isSeparator_setOf_circuitRel e).eq_empty_or_eq_ground with hemp | hgr
  · exact False.elim (notMem_empty e (hemp ▸ ⟨he, circuitRel_refl he⟩))
  · exact (hgr.symm ▸ hf).2

/-- Every matroid whose ground set has at most one element is connected. -/
lemma connected_of_subsingleton_ground (hE : M.E.Subsingleton) : M.Connected :=
  M.connected_iff.mpr fun X hX ↦ by
    rcases (hE.anti hX.subset_ground).eq_empty_or_singleton with rfl | ⟨e, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Subset.antisymm hX.subset_ground fun x hx ↦
        mem_singleton_iff.mpr (hE hx (hX.subset_ground (mem_singleton e))))

/-- The empty matroid on `α` is connected. -/
instance instConnectedEmptyOn (α : Type*) : (emptyOn α).Connected :=
  connected_of_subsingleton_ground (by simp)

/-- Every single-element free matroid `freeOn {e}` is connected. -/
lemma freeOn_singleton_connected (e : α) : (freeOn {e}).Connected :=
  connected_of_subsingleton_ground (by simp)

/-- Every single-element loopy matroid `loopyOn {e}` is connected. -/
lemma loopyOn_singleton_connected (e : α) : (loopyOn {e}).Connected :=
  connected_of_subsingleton_ground (by simp)

/-- If a connected matroid `M` contains a loop `e`, then `M.E = {e}`. -/
lemma IsLoop.eq_singleton_of_connected [M.Connected] (he : M.IsLoop e) : M.E = {e} :=
  (he.isSeparator_singleton.eq_empty_or_eq_ground.resolve_left
    (singleton_nonempty e).ne_empty).symm

/-- If a connected matroid `M` contains a coloop `e`, then `M.E = {e}`. -/
lemma IsColoop.eq_singleton_of_connected [M.Connected] (he : M.IsColoop e) : M.E = {e} :=
  (he.isSeparator_singleton.eq_empty_or_eq_ground.resolve_left
    (singleton_nonempty e).ne_empty).symm

/-- The disjoint sum of two nonempty matroids is never connected. -/
lemma not_connected_disjointSum (M N : Matroid α) [M.Nonempty] [N.Nonempty]
    (h : Disjoint M.E N.E) : ¬ (M.disjointSum N h).Connected := fun _ ↦ by
  rcases (disjointSum_isSeparator_left M N h).eq_empty_or_eq_ground with hemp | hgr
  · exact M.ground_nonempty.ne_empty hemp
  · obtain ⟨y, hyN⟩ := N.ground_nonempty
    exact h.notMem_of_mem_left (by rw [hgr, disjointSum_ground_eq]; exact Or.inr hyN) hyN

/-! #### Uniform Matroids and `[Nontrivial α]` Witnesses -/

/-- For `1 ≤ k` and `(k + 1 : ℕ) ≤ E.encard`, the uniform matroid `unifOn E k` is connected. -/
theorem unifOn_connected_of_pos {E : Set α} {k : ℕ} (hk : 1 ≤ k)
    (hE : ((k + 1 : ℕ) : ℕ∞) ≤ E.encard) : (unifOn E k).Connected := by
  refine connected_of_forall_circuitRel fun e he f hf ↦ ?_
  by_cases hne : e = f
  · exact hne ▸ circuitRel_refl he
  · set P : Set α := {e, f}
    have hPE : P ⊆ E := pair_subset he hf
    have hPcard : P.encard = 2 := encard_pair hne
    have hsum : (E \ P).encard + 2 = E.encard := by
      rw [← hPcard, ← encard_union_eq disjoint_sdiff_left, sdiff_union_of_subset hPE]
    have hle : ((k - 1 : ℕ) : ℕ∞) ≤ (E \ P).encard := by
      rcases eq_or_ne (E \ P).encard ⊤ with htop | hntop
      · exact htop ▸ le_top
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
        rw [← hm] at hsum ⊢
        have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ ((m + 2 : ℕ) : ℕ∞) := by simpa [← hsum] using hE
        have h2 : k + 1 ≤ m + 2 := Nat.cast_le.mp h1
        exact Nat.cast_le.mpr (by omega)
    obtain ⟨S, hSE, hScard⟩ := exists_subset_encard_eq hle
    have hCcard : (P ∪ S).encard = (k : ℕ∞) + 1 := by
      rw [encard_union_eq (disjoint_sdiff_right.mono_right hSE), hPcard, hScard]
      have hk1 : (2 : ℕ∞) + ((k - 1 : ℕ) : ℕ∞) = (((2 + (k - 1) : ℕ)) : ℕ∞) := by norm_cast
      rw [hk1, show 2 + (k - 1) = k + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hC : (unifOn E k).IsCircuit (P ∪ S) :=
      unifOn_isCircuit_iff.mpr ⟨union_subset hPE (hSE.trans sdiff_subset), hCcard⟩
    exact hC.circuitRel (Or.inl (mem_insert e {f})) (Or.inl (mem_insert_of_mem e (mem_singleton f)))

/-- Complete connectedness classification for canonical uniform matroids `unif k n` ($U_{k,n}$):
`unif k n` is connected if and only if `n ≤ 1` or `1 ≤ k ∧ k < n`. -/
theorem unif_connected_iff {k n : ℕ} :
    (unif k n).Connected ↔ n ≤ 1 ∨ (1 ≤ k ∧ k < n) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hn : n ≤ 1
    · exact Or.inl hn
    · refine Or.inr ?_
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hab : a ≠ b := fun heq ↦ by have hval : (0 : ℕ) = 1 := congr_arg Fin.val heq; omega
      have hk : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        have ha : (unif 0 n).IsLoop a := singleton_isCircuit.mp (unif_isCircuit_iff.mpr (by simp))
        have hE := ha.eq_singleton_of_connected
        rw [unif_ground] at hE
        exact hab (mem_singleton_iff.mp (hE ▸ mem_univ b)).symm
      refine ⟨hk, by_contra fun hge ↦ ?_⟩
      have ha : (unif k n).IsColoop a :=
        (isColoop_iff_forall_notMem_isCircuit (mem_univ a)).mpr fun C hC _ ↦ by
          have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
            simpa [unif_isCircuit_iff.mp hC] using encard_mono (subset_univ C)
          have := Nat.cast_le.mp hle; omega
      have hE := ha.eq_singleton_of_connected
      rw [unif_ground] at hE
      exact hab (mem_singleton_iff.mp (hE ▸ mem_univ b)).symm
  · rcases h with hn | ⟨hk, hkn⟩
    · refine connected_of_subsingleton_ground ?_
      rw [unif_ground]; exact fun x _ y _ ↦ Fin.ext (by omega)
    · rw [unif_def]
      refine unifOn_connected_of_pos hk ?_
      rw [show (univ : Set (Fin n)).encard = (n : ℕ∞) by simp]
      exact Nat.cast_le.mpr (by omega)

/-- The canonical `4`-point line `unif 2 4` ($U_{2,4}$) is connected. -/
instance instConnectedUnifTwoFour : (unif 2 4).Connected :=
  unif_connected_iff.mpr (Or.inr ⟨by omega, by omega⟩)

/-- Explicit theorem form of connectedness of `unif 2 4` ($U_{2,4}$). -/
theorem unif_two_four_connected : (unif 2 4).Connected := inferInstance

private lemma freeOn_isColoop {E : Set α} (he : e ∈ E) : (freeOn E).IsColoop e :=
  (isColoop_iff_forall_notMem_isCircuit he).mpr fun _ hC _ ↦
    hC.not_indep (freeOn_indep_iff.mpr hC.subset_ground)

/-- On any nontrivial carrier `α`, there exists a connected matroid with nontrivial (`≥ 2`-element)
ground set. -/
theorem exists_connected_nontrivial (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ M.E.Nontrivial ∧ M.Connected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨unifOn {a, b} 1, ⟨⟨a, mem_insert a {b}⟩⟩,
    ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩,
    unifOn_connected_of_pos (le_refl 1) (by rw [encard_pair hab]; rfl)⟩

/-- On any nontrivial carrier `α`, there exists a nonempty connected matroid. -/
theorem exists_nonempty_connected (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ M.Connected :=
  let ⟨M, hne, _, hconn⟩ := exists_connected_nontrivial α; ⟨M, hne, hconn⟩

/-- On any nontrivial carrier `α`, there exists a nonempty disconnected matroid. -/
theorem exists_nonempty_not_connected (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ ¬ M.Connected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨freeOn {a, b}, ⟨⟨a, mem_insert a {b}⟩⟩, fun _ ↦ ?_⟩
  have hE := (freeOn_isColoop (mem_insert a {b})).eq_singleton_of_connected
  rw [freeOn_ground] at hE
  exact hab (mem_singleton_iff.mp (hE ▸ mem_insert_of_mem a (mem_singleton b))).symm

/-- On any nontrivial carrier `α`, there exists a matroid with a nontrivial proper separator. -/
theorem exists_nontrivial_isSeparator (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (X : Set α), M.IsSeparator X ∧ X.Nonempty ∧ (M.E \ X).Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨freeOn {a, b}, {a}, (freeOn_isColoop (mem_insert a {b})).isSeparator_singleton,
    singleton_nonempty a, b, mem_insert_of_mem a (mem_singleton b),
    fun h ↦ hab (mem_singleton_iff.mp h).symm⟩

/-- On any nontrivial carrier `α`, there exists a subset of `M.E` that is not a separator. -/
theorem exists_subset_ground_not_isSeparator (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (X : Set α), X ⊆ M.E ∧ ¬ M.IsSeparator X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hconn : (unifOn {a, b} 1).Connected :=
    unifOn_connected_of_pos (le_refl 1) (by rw [encard_pair hab]; rfl)
  refine ⟨unifOn {a, b} 1, {a}, singleton_subset_iff.mpr (mem_insert a {b}), fun hsep ↦ ?_⟩
  rcases hsep.eq_empty_or_eq_ground with hemp | hgr
  · exact (singleton_nonempty a).ne_empty hemp
  · rw [unifOn_ground] at hgr
    exact hab (mem_singleton_iff.mp (hgr ▸ mem_insert_of_mem a (mem_singleton b))).symm

/-- On any nontrivial carrier `α`, there exist distinct circuit-equivalent elements in a matroid. -/
theorem exists_ne_circuitRel (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (e f : α), e ≠ f ∧ M.CircuitRel e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hC : (unifOn {a, b} 1).IsCircuit {a, b} := by
    rw [unifOn_isCircuit_iff, encard_pair hab]; exact ⟨Subset.rfl, rfl⟩
  exact ⟨unifOn {a, b} 1, a, b, hab,
    hC.circuitRel (mem_insert a {b}) (mem_insert_of_mem a (mem_singleton b))⟩

/-- On any nontrivial carrier `α`, there exist elements of `M.E` that are not circuit-equivalent. -/
theorem exists_mem_ground_not_circuitRel (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (e f : α), e ∈ M.E ∧ f ∈ M.E ∧ ¬ M.CircuitRel e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨freeOn {a, b}, a, b, mem_insert a {b}, mem_insert_of_mem a (mem_singleton b), fun h ↦ ?_⟩
  exact h.elim (fun ⟨heq, _⟩ ↦ hab heq) fun ⟨_, hC, _, _⟩ ↦
    hC.not_indep (freeOn_indep_iff.mpr hC.subset_ground)

end Connected

end Matroid
