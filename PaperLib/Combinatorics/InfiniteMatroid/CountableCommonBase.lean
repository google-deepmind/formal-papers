module

public import PaperLib.Combinatorics.InfiniteMatroid.CountableIntersection
public import PaperLib.Combinatorics.InfiniteMatroid.PackingCovering

import PaperLib.Combinatorics.InfiniteMatroid.CantorBernstein

/-!
# Countable Common Bases, Feasible Extensions, and Countable Finitary Packing–Covering

This module combines Joó's countable matroid intersection and mixed intersection theorems with the
Cantor–Bernstein common-base theorem and the Bowler–Carmesin partition-matroid reduction to
establish four main consequences for infinite matroids:

1. **Common-base wave characterizations**: for matroids `M` and `N` on a common ground set
   `M.E = N.E` where each of `M, N` is finitary or cofinitary, `M` and `N` share a common base if
   and only if both `M.HasWaveCondition N` and `N.HasWaveCondition M` hold whenever `M.E` is
   countable (`Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable`) or unconditionally
   across arbitrary ground sets in the mixed finitary–cofinitary cases
   (`Matroid.exists_common_isBase_iff_hasWaveCondition_of_finitary_cofinitary`,
   `Matroid.exists_common_isBase_iff_hasWaveCondition_of_cofinitary_finitary`).
2. **Feasible-set extension characterizations**: whenever `(M ／ I, N ／ I)` satisfies
   `Matroid.HasIntersectionProperty`—and hence unconditionally for countable nearly (co)finitary
   pairs and arbitrary-ground-set mixed nearly finitary / nearly cofinitary pairs—a set `I` is
   feasible for `(M, N)` if and only if `I` extends to an `M`-independent base of `N`
   (`Matroid.HasIntersectionProperty.isFeasible_iff_exists_isBase_indep`,
   `Matroid.isFeasible_iff_exists_isBase_indep_of_countable_nearly`).
3. **Unconditional countable finitary packing–covering**: every nonempty countable family of
   finitary matroids on a countable common ground set satisfies `Matroid.HasPackingCovering`
   (`Matroid.HasPackingCovering.of_countable_finitary`,
   `Matroid.hasPackingCovering_of_countable_finitary`).
4. **Sharpness and mixed infinite witnesses**: a `[Nontrivial α]` sharpness witness showing that
   one-sided `M.HasWaveCondition N` without `N.HasWaveCondition M` fails to produce a common base,
   and an explicit infinite direct-sum pair on `ℕ ⊕ ℕ` where `M` is finitary but not cofinitary,
   `N` is cofinitary but not finitary, and `M, N` satisfy both wave conditions and share a common
   base.

## Main declarations

- `Matroid.hasWaveCondition_and_symm_of_exists_common_isBase`,
  `Matroid.HasIntersectionProperty.exists_common_isBase_iff_hasWaveCondition`,
  `Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable`,
  `Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable_finitary`,
  `Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable_cofinitary`,
  `Matroid.exists_common_isBase_iff_hasWaveCondition_of_finitary_cofinitary`,
  `Matroid.exists_common_isBase_iff_hasWaveCondition_of_cofinitary_finitary`: wave-condition
  characterizations of common bases on countable and mixed ground sets.
- `Matroid.isFeasible_of_subset_isBase_indep`,
  `Matroid.HasIntersectionProperty.isFeasible_iff_exists_isBase_indep`,
  `Matroid.isFeasible_iff_exists_isBase_indep_of_countable_nearly`,
  `Matroid.isFeasible_iff_exists_isBase_indep_of_countable_finitary`,
  `Matroid.isFeasible_iff_exists_isBase_indep_of_nearlyFinitary_nearlyCofinitary`,
  `Matroid.isFeasible_iff_exists_isBase_indep_of_nearlyCofinitary_nearlyFinitary`: feasible-set
  characterizations via extension to an `M`-independent `N`-base.
- `Matroid.HasPackingCovering.of_countable_finitary`,
  `Matroid.hasPackingCovering_of_countable_finitary`: unconditional Bowler–Carmesin
  packing–covering theorem for countable families of finitary matroids on countable ground sets.
- `Matroid.exists_hasWaveCondition_not_symm_not_common_isBase`,
  `Matroid.exists_finitary_not_cofinitary_cofinitary_not_finitary_common_isBase`: one-sided wave
  sharpness witness on `[Nontrivial α]` and mixed non-cofinitary / non-finitary infinite common-base
  witness on `ℕ ⊕ ℕ`.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Countable and Mixed Common-Base Wave Characterizations -/

section CommonBase

variable {α : Type*} {M N : Matroid α}

/-- If `M.E = N.E` and `M, N` share a common base, then both `M.HasWaveCondition N` and
`N.HasWaveCondition M` hold. -/
theorem hasWaveCondition_and_symm_of_exists_common_isBase (hE : M.E = N.E)
    (h : ∃ B, M.IsBase B ∧ N.IsBase B) :
    M.HasWaveCondition N ∧ N.HasWaveCondition M := by
  obtain ⟨B, hBM, hBN⟩ := h
  exact ⟨hasWaveCondition_of_exists_isBase_indep hE ⟨B, hBN, hBM.indep⟩,
    hasWaveCondition_of_exists_isBase_indep hE.symm ⟨B, hBM, hBN.indep⟩⟩

/-- If `M.HasIntersectionProperty N` holds and each of `M` and `N` is finitary or cofinitary, then
`M` and `N` share a common base if and only if both `M.HasWaveCondition N` and
`N.HasWaveCondition M` hold. -/
theorem HasIntersectionProperty.exists_common_isBase_iff_hasWaveCondition
    (h : M.HasIntersectionProperty N) (hM : M.Finitary ∨ M.Cofinitary)
    (hN : N.Finitary ∨ N.Cofinitary) :
    (∃ B, M.IsBase B ∧ N.IsBase B) ↔ M.HasWaveCondition N ∧ N.HasWaveCondition M :=
  ⟨hasWaveCondition_and_symm_of_exists_common_isBase h.ground_eq, fun ⟨hMN, hNM⟩ ↦
    exists_common_isBase_of_finitary_or_cofinitary h.ground_eq hM hN
      (h.symm.exists_isBase_indep_of_hasWaveCondition hNM)
      (h.exists_isBase_indep_of_hasWaveCondition hMN)⟩

/-- **Countable Common-Base Wave Characterization**: for matroids `M` and `N` on a countable common
ground set `M.E = N.E` such that each of `M` and `N` is either finitary or cofinitary, `M` and `N`
share a common base if and only if both `M.HasWaveCondition N` and `N.HasWaveCondition M` hold. -/
theorem exists_common_isBase_iff_hasWaveCondition_of_countable
    (hE : M.E = N.E) (hcnt : M.E.Countable)
    (hM : M.Finitary ∨ M.Cofinitary) (hN : N.Finitary ∨ N.Cofinitary) :
    (∃ B, M.IsBase B ∧ N.IsBase B) ↔ M.HasWaveCondition N ∧ N.HasWaveCondition M := by
  have hM' : M.NearlyFinitary ∨ M.NearlyCofinitary :=
    hM.imp (@instNearlyFinitaryOfFinitary _ M) (@instNearlyCofinitaryOfCofinitary _ M)
  have hN' : N.NearlyFinitary ∨ N.NearlyCofinitary :=
    hN.imp (@instNearlyFinitaryOfFinitary _ N) (@instNearlyCofinitaryOfCofinitary _ N)
  exact (HasIntersectionProperty.of_countable_nearly hE hcnt hM'
    hN').exists_common_isBase_iff_hasWaveCondition hM hN

/-- For finitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `M` and `N`
share a common base if and only if both `M.HasWaveCondition N` and `N.HasWaveCondition M` hold. -/
theorem exists_common_isBase_iff_hasWaveCondition_of_countable_finitary
    [M.Finitary] [N.Finitary] (hE : M.E = N.E) (hcnt : M.E.Countable) :
    (∃ B, M.IsBase B ∧ N.IsBase B) ↔ M.HasWaveCondition N ∧ N.HasWaveCondition M :=
  exists_common_isBase_iff_hasWaveCondition_of_countable hE hcnt (.inl ‹_›) (.inl ‹_›)

/-- For cofinitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `M` and `N`
share a common base if and only if both `M.HasWaveCondition N` and `N.HasWaveCondition M` hold. -/
theorem exists_common_isBase_iff_hasWaveCondition_of_countable_cofinitary
    [M.Cofinitary] [N.Cofinitary] (hE : M.E = N.E) (hcnt : M.E.Countable) :
    (∃ B, M.IsBase B ∧ N.IsBase B) ↔ M.HasWaveCondition N ∧ N.HasWaveCondition M :=
  exists_common_isBase_iff_hasWaveCondition_of_countable hE hcnt (.inr ‹_›) (.inr ‹_›)

/-- **Mixed Finitary–Cofinitary Common-Base Wave Characterization**: for a finitary matroid `M` and
a cofinitary matroid `N` on an arbitrary common ground set `M.E = N.E`, `M` and `N` share a common
base if and only if both `M.HasWaveCondition N` and `N.HasWaveCondition M` hold. -/
theorem exists_common_isBase_iff_hasWaveCondition_of_finitary_cofinitary
    [M.Finitary] [N.Cofinitary] (hE : M.E = N.E) :
    (∃ B, M.IsBase B ∧ N.IsBase B) ↔ M.HasWaveCondition N ∧ N.HasWaveCondition M :=
  (HasIntersectionProperty.of_finitary_cofinitary hE).exists_common_isBase_iff_hasWaveCondition
    (.inl ‹_›) (.inr ‹_›)

/-- **Mixed Cofinitary–Finitary Common-Base Wave Characterization**: for a cofinitary matroid `M`
and a finitary matroid `N` on an arbitrary common ground set `M.E = N.E`, `M` and `N` share a
common base if and only if both `M.HasWaveCondition N` and `N.HasWaveCondition M` hold. -/
theorem exists_common_isBase_iff_hasWaveCondition_of_cofinitary_finitary
    [M.Cofinitary] [N.Finitary] (hE : M.E = N.E) :
    (∃ B, M.IsBase B ∧ N.IsBase B) ↔ M.HasWaveCondition N ∧ N.HasWaveCondition M :=
  (HasIntersectionProperty.of_cofinitary_finitary hE).exists_common_isBase_iff_hasWaveCondition
    (.inr ‹_›) (.inl ‹_›)

end CommonBase

/-! ### 2. Feasible-Set Extension Characterizations -/

section FeasibleExtension

variable {α : Type*} {M N : Matroid α} {I B : Set α}

/-- Every subset `I` of an `M`-independent base `B` of `N` on `M.E = N.E` is feasible for
`(M, N)`. -/
theorem isFeasible_of_subset_isBase_indep (hE : M.E = N.E)
    (hIB : I ⊆ B) (hBN : N.IsBase B) (hBM : M.Indep B) :
    M.IsFeasible N I := by
  have hIM : M.Indep I := hBM.subset hIB
  have hIN : N.Indep I := hBN.indep.subset hIB
  have hBN_con : (N ／ I).IsBase (B \ I) :=
    hIN.contract_isBase_iff.mpr ⟨by rwa [sdiff_union_of_subset hIB], disjoint_sdiff_left⟩
  have hBM_con : (M ／ I).Indep (B \ I) := hBM.diff_indep_contract_of_subset hIB
  exact isFeasible_def M N I |>.mpr ⟨hE, hIM, hIN,
    hasWaveCondition_of_exists_isBase_indep (by simp [hE]) ⟨B \ I, hBN_con, hBM_con⟩⟩

/-- When `(M ／ I).HasIntersectionProperty (N ／ I)` holds, `I` is feasible for `(M, N)` if and only
if `I` extends to an `M`-independent base of `N`. -/
theorem HasIntersectionProperty.isFeasible_iff_exists_isBase_indep
    (hint : (M ／ I).HasIntersectionProperty (N ／ I)) :
    M.IsFeasible N I ↔ ∃ B, I ⊆ B ∧ N.IsBase B ∧ M.Indep B := by
  refine ⟨fun hfeas ↦ ?_, fun ⟨B, hIB, hBN, hBM⟩ ↦ ?_⟩
  · obtain ⟨K, hKN, hKM⟩ :=
      hint.exists_isBase_indep_of_hasWaveCondition hfeas.hasWaveCondition_contract
    have hBN : N.IsBase (K ∪ I) := (hfeas.indep_right.contract_isBase_iff.mp hKN).1
    have hBM : M.Indep (K ∪ I) := (hfeas.indep_left.contract_indep_iff.mp hKM).2
    exact ⟨K ∪ I, subset_union_right, hBN, hBM⟩
  · have hE_sdiff : M.E \ I = N.E \ I := by simpa using hint.ground_eq
    have hE : M.E = N.E := by
      rw [← sdiff_union_of_subset (hIB.trans hBM.subset_ground), hE_sdiff,
        sdiff_union_of_subset (hIB.trans hBN.subset_ground)]
    exact isFeasible_of_subset_isBase_indep hE hIB hBN hBM

/-- **Feasible-Set Extension Characterization (Countable Nearly (Co)Finitary Case)**: if `M` and
`N` share a countable ground set `M.E = N.E` and each of `M` and `N` is nearly finitary or nearly
cofinitary, then `I` is feasible for `(M, N)` if and only if `I` extends to an `M`-independent
base of `N`. -/
theorem isFeasible_iff_exists_isBase_indep_of_countable_nearly
    (hE : M.E = N.E) (hcnt : M.E.Countable)
    (hM : M.NearlyFinitary ∨ M.NearlyCofinitary)
    (hN : N.NearlyFinitary ∨ N.NearlyCofinitary) :
    M.IsFeasible N I ↔ ∃ B, I ⊆ B ∧ N.IsBase B ∧ M.Indep B := by
  have hMI : (M ／ I).NearlyFinitary ∨ (M ／ I).NearlyCofinitary :=
    hM.imp (fun h ↦ @instNearlyFinitaryContract _ M h I)
      (fun h ↦ @instNearlyCofinitaryContract _ M h I)
  have hNI : (N ／ I).NearlyFinitary ∨ (N ／ I).NearlyCofinitary :=
    hN.imp (fun h ↦ @instNearlyFinitaryContract _ N h I)
      (fun h ↦ @instNearlyCofinitaryContract _ N h I)
  exact (HasIntersectionProperty.of_countable_nearly (M := M ／ I) (N := N ／ I)
    (by simp [hE]) (hcnt.mono sdiff_subset) hMI hNI).isFeasible_iff_exists_isBase_indep

/-- For finitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `I` is feasible
for `(M, N)` if and only if `I` extends to an `M`-independent base of `N`. -/
theorem isFeasible_iff_exists_isBase_indep_of_countable_finitary
    [M.Finitary] [N.Finitary] (hE : M.E = N.E) (hcnt : M.E.Countable) :
    M.IsFeasible N I ↔ ∃ B, I ⊆ B ∧ N.IsBase B ∧ M.Indep B :=
  isFeasible_iff_exists_isBase_indep_of_countable_nearly hE hcnt
    (.inl inferInstance) (.inl inferInstance)

/-- **Feasible-Set Extension Characterization (Mixed Nearly Finitary / Nearly Cofinitary Case)**:
for a nearly finitary matroid `M` and a nearly cofinitary matroid `N` on an arbitrary common ground
set `M.E = N.E`, `I` is feasible for `(M, N)` if and only if `I` extends to an `M`-independent
base of `N`. -/
theorem isFeasible_iff_exists_isBase_indep_of_nearlyFinitary_nearlyCofinitary
    [M.NearlyFinitary] [N.NearlyCofinitary] (hE : M.E = N.E) :
    M.IsFeasible N I ↔ ∃ B, I ⊆ B ∧ N.IsBase B ∧ M.Indep B :=
  (HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary (M := M ／ I) (N := N ／ I)
    (by simp [hE])).isFeasible_iff_exists_isBase_indep

/-- Symmetric counterpart of
`Matroid.isFeasible_iff_exists_isBase_indep_of_nearlyFinitary_nearlyCofinitary` for a nearly
cofinitary matroid `M` and a nearly finitary matroid `N` on an arbitrary common ground set
`M.E = N.E`. -/
theorem isFeasible_iff_exists_isBase_indep_of_nearlyCofinitary_nearlyFinitary
    [M.NearlyCofinitary] [N.NearlyFinitary] (hE : M.E = N.E) :
    M.IsFeasible N I ↔ ∃ B, I ⊆ B ∧ N.IsBase B ∧ M.Indep B :=
  (HasIntersectionProperty.of_nearlyCofinitary_nearlyFinitary (M := M ／ I) (N := N ／ I)
    (by simp [hE])).isFeasible_iff_exists_isBase_indep

end FeasibleExtension

/-! ### 3. Unconditional Countable Finitary Packing–Covering -/

section CountablePackingCovering

variable {α : Type*} {ι : Type*}

/-- **Unconditional Countable Finitary Packing–Covering Theorem (`E.Countable` form)**: every
nonempty countable-indexed family of finitary matroids sharing a countable ground set `E` satisfies
`Matroid.HasPackingCovering M E`. -/
theorem HasPackingCovering.of_countable_finitary [Nonempty ι] [Countable ι]
    {M : ι → Matroid α} [∀ i, (M i).Finitary] {E : Set α}
    (hEc : E.Countable) (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  hasPackingCovering_of_countable_finitary_intersection
    (fun _ _ _ _ hcnt hPQ ↦ HasIntersectionProperty.of_countable_finitary hPQ hcnt) M hEc hE

/-- **Unconditional Countable Finitary Packing–Covering Theorem (`[Countable α]` form)**: on any
countable ground carrier `α`, every nonempty countable-indexed family of finitary matroids sharing
a common ground set `E` satisfies `Matroid.HasPackingCovering M E`. -/
theorem hasPackingCovering_of_countable_finitary [Countable α] [Nonempty ι] [Countable ι]
    {M : ι → Matroid α} [∀ i, (M i).Finitary] {E : Set α}
    (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  HasPackingCovering.of_countable_finitary (to_countable E) hE

end CountablePackingCovering

/-! ### 4. Sharpness and Mixed Infinite Witnesses -/

section Witnesses

/-- **Sharpness of Two-Sided Wave Conditions**: on any nontrivial carrier `α`, there exist finitary
and cofinitary matroids `M` and `N` on a nonempty common ground set satisfying
`M.HasWaveCondition N` while failing `N.HasWaveCondition M` and admitting no common base. -/
theorem exists_hasWaveCondition_not_symm_not_common_isBase {α : Type*} [Nontrivial α] :
    ∃ M N : Matroid α,
      M.Finitary ∧ N.Finitary ∧ M.Cofinitary ∧ N.Cofinitary ∧
      M.E.Nonempty ∧ M.E = N.E ∧
      M.HasWaveCondition N ∧ ¬ N.HasWaveCondition M ∧
      ¬ ∃ B, M.IsBase B ∧ N.IsBase B := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := freeOn E
  let N : Matroid α := unifOn E 1
  have hEfin : E.Finite := (finite_singleton b).insert a
  have : M.Finite := ⟨hEfin⟩
  have : N.Finite := ⟨hEfin⟩
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have h1le : (1 : ℕ∞) ≤ E.encard := by rw [encard_pair hab]; exact one_le_two
  have hBaN : N.IsBase {a} := (unifOn_isBase_iff_of_le h1le).mpr ⟨haE, by simp⟩
  have hMN : M.HasWaveCondition N :=
    hasWaveCondition_of_exists_isBase_indep rfl ⟨{a}, hBaN, freeOn_indep haE⟩
  have hno_base : ¬ ∃ B, M.IsBase B ∧ N.IsBase B := by
    rintro ⟨B, hBM, hBN⟩
    rw [freeOn_isBase_iff] at hBM; subst hBM
    rw [unifOn_isBase_iff_of_le h1le, encard_pair hab] at hBN
    exact (by decide : (2 : ℕ∞) ≠ 1) hBN.2
  have hnot_NM : ¬ N.HasWaveCondition M := fun hNM ↦
    hno_base ((exists_common_isBase_iff_hasWaveCondition_of_finitary_cofinitary
      (M := M) (N := N) rfl).mpr ⟨hMN, hNM⟩)
  exact ⟨M, N, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨a, mem_insert a {b}⟩, rfl, hMN, hnot_NM, hno_base⟩

/-- **Infinite Mixed Finitary–Cofinitary Common-Base Witness on `ℕ ⊕ ℕ`**: the direct sums
`M = (uniqueBaseOn (univ \ {0}) univ).sum (unifOn univ 1)` and
`N = ((unifOn univ 1)✶).sum (uniqueBaseOn {0} univ)` on `Set.univ : Set (ℕ ⊕ ℕ)` satisfy that `M`
is finitary and not cofinitary, `N` is cofinitary and not finitary, both wave conditions
`M.HasWaveCondition N` and `N.HasWaveCondition M` hold, and `M, N` share a common base. -/
theorem exists_finitary_not_cofinitary_cofinitary_not_finitary_common_isBase :
    ∃ M N : Matroid (ℕ ⊕ ℕ),
      M.E = univ ∧ N.E = univ ∧
      M.Finitary ∧ ¬ M.Cofinitary ∧
      N.Cofinitary ∧ ¬ N.Finitary ∧
      (M.HasWaveCondition N ∧ N.HasWaveCondition M) ∧
      ∃ B, M.IsBase B ∧ N.IsBase B := by
  let M : Matroid (ℕ ⊕ ℕ) :=
    (uniqueBaseOn (univ \ {0} : Set ℕ) univ).sum (unifOn (univ : Set ℕ) 1)
  let N : Matroid (ℕ ⊕ ℕ) :=
    ((unifOn (univ : Set ℕ) 1)✶).sum (uniqueBaseOn ({0} : Set ℕ) univ)
  have hME : M.E = univ := by
    ext (x | y) <;> simp [M]
  have hNE : N.E = univ := by
    ext (x | y) <;> simp [N]
  have hM_fin : M.Finitary := sum_finitary_iff.mpr ⟨inferInstance, inferInstance⟩
  have hM_ncof : ¬ M.Cofinitary := fun h ↦
    not_cofinitary_unifOn_univ_nat_one (sum_cofinitary_iff.mp h).2
  have hN_cof : N.Cofinitary :=
    sum_cofinitary_iff.mpr ⟨inferInstance,
      cofinitary_def.mpr (by rw [uniqueBaseOn_dual_eq]; infer_instance)⟩
  have hN_nfin : ¬ N.Finitary := fun h ↦
    not_finitary_dual_unifOn_univ_nat_one (sum_finitary_iff.mp h).1
  let B : Set (ℕ ⊕ ℕ) := (Sum.inl '' (univ \ {0} : Set ℕ)) ∪ (Sum.inr '' ({0} : Set ℕ))
  have hpre_l : Sum.inl ⁻¹' B = (univ \ {0} : Set ℕ) := by
    ext n; simp [B]
  have hpre_r : Sum.inr ⁻¹' B = ({0} : Set ℕ) := by
    ext n; simp [B]
  have h1le : (1 : ℕ∞) ≤ (univ : Set ℕ).encard := by simp
  have hB0_unif : (unifOn (univ : Set ℕ) 1).IsBase {0} :=
    (unifOn_isBase_iff_of_le h1le).mpr ⟨subset_univ _, by simp⟩
  have hBM : M.IsBase B := by
    rw [sum_isBase_iff, hpre_l, hpre_r]
    exact ⟨(uniqueBaseOn_isBase_iff (subset_univ _)).mpr rfl, hB0_unif⟩
  have hBN : N.IsBase B := by
    rw [sum_isBase_iff, hpre_l, hpre_r]
    have hdual_base : ((unifOn (univ : Set ℕ) 1)✶).IsBase (univ \ {0}) := by
      simpa using hB0_unif.compl_isBase_dual
    exact ⟨hdual_base, (uniqueBaseOn_isBase_iff (subset_univ _)).mpr rfl⟩
  have hcom : ∃ B, M.IsBase B ∧ N.IsBase B := ⟨B, hBM, hBN⟩
  have hwave : M.HasWaveCondition N ∧ N.HasWaveCondition M :=
    hasWaveCondition_and_symm_of_exists_common_isBase (hME.trans hNE.symm) hcom
  exact ⟨M, N, hME, hNE, hM_fin, hM_ncof, hN_cof, hN_nfin, hwave, hcom⟩

end Witnesses

end Matroid
