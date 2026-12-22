module

public import PaperLib.Combinatorics.Polymatroid.Duality
public import PaperLib.Combinatorics.Polymatroid.Geometry

/-!
# Natural Duality for Finite Integer Polymatroids

The Jowett–Mo–Whittle natural dual `Polymatroid.dual` of an arbitrary finite integer polymatroid
`P : Polymatroid α`, its rank identities, agreement with `k`-duality under constant singleton rank,
connectedness invariance (`dual_connected_iff`), deletion/contraction swap
(`delete_dual_eq_dual_contract`), isomorphism functoriality (`Iso.dual`, `IsIso.dual`), matroid
specialization for loopless matroids and matroids with a unique loop, and non-involutivity /
non-commutation witnesses.

## Main declarations

- `Polymatroid.dual`, `Polymatroid.dual_def`, `Polymatroid.dual_ground`, `Polymatroid.dual_rk`,
  `Polymatroid.dual_rk_add_r`, `Polymatroid.dual_rk_finset_add_r`,
  `Polymatroid.dual_rk_of_subset`, `Polymatroid.dual_r_add_r`, `Polymatroid.dual_r`,
  `Polymatroid.dual_rk_singleton_add_r`, `Polymatroid.dual_rk_singleton`,
  `Polymatroid.dual_rk_sdiff_singleton`, `Polymatroid.dual_eq_kDual_of_forall_rk_eq`:
  the Jowett–Mo–Whittle natural dual and its rank formulas.
- `Polymatroid.dual_connected_iff`, `Polymatroid.delete_dual_eq_dual_contract`,
  `Polymatroid.Iso.dual`, `Polymatroid.IsIso.dual`, `Polymatroid.dual_ofMatroid_of_loopless`,
  `Polymatroid.dual_ofMatroid_rk_of_unique_loop`,
  `Polymatroid.dual_ofMatroid_delete_of_unique_loop`,
  `Polymatroid.dual_ofMatroid_contract_of_unique_loop`: connectedness preservation, deletion and
  contraction swap, isomorphism functoriality, and matroid duality specializations.
- `Polymatroid.exists_dual_dual_ne`, `Polymatroid.exists_contract_dual_ne_dual_delete`,
  `Polymatroid.exists_dual_connected_and_not_connected`: `[Nontrivial α]` non-involutivity,
  contraction-dual non-equality, and connectedness non-vacuity/non-tautology witnesses.

## References

* Xiaxia Guan, Xian'an Jin, *Connectivity for slice-projections of connected polymatroids*,
  arXiv:2606.22819 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped Matroid

namespace Polymatroid

/-! ### 1. The Jowett–Mo–Whittle Natural Dual -/

section NaturalDual
variable {α : Type*}

private lemma sum_ite_empty (P : Polymatroid α) :
    (∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ (∅ : Set α)) (Classical.propDecidable _) (P.rk {i}) 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp_all

private lemma sum_ite_eq_sum_toFinset (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    (∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) =
      ∑ i ∈ (P.finite_ground.subset hX).toFinset, P.rk {i} := by
  classical
  have hsub : (P.finite_ground.subset hX).toFinset ⊆ P.finite_ground.toFinset := by
    intro i hi
    exact P.finite_ground.mem_toFinset.mpr (hX ((P.finite_ground.subset hX).mem_toFinset.mp hi))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiX : i ∈ X := (P.finite_ground.subset hX).mem_toFinset.mp hi
    simp only [hiX, ↓reduceIte]
  · intro i _ hni
    have hiX : i ∉ X := fun hx ↦ hni ((P.finite_ground.subset hX).mem_toFinset.mpr hx)
    simp only [hiX, ↓reduceIte]

private lemma rk_le_sum_ite (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    P.rk X ≤ ∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0 := by
  rw [sum_ite_eq_sum_toFinset P hX]
  exact P.rk_le_sum_singleton (P.finite_ground.subset hX)

private lemma r_le_rk_sdiff_add_sum_ite (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    P.r ≤ P.rk (P.E \ X) + ∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0 := by
  have h1 : P.r ≤ P.rk (P.E \ X) + P.rk X := by
    conv_lhs => rw [← P.rk_ground, ← union_sdiff_cancel hX]
    rw [add_comm]
    exact P.rk_union_le_add X (P.E \ X)
  have h2 := rk_le_sum_ite P hX
  omega

private lemma sum_ite_add_sdiff (P : Polymatroid α) {X Y : Set α} (hXY : X ⊆ Y) :
    (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) +
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ Y \ X) (Classical.propDecidable _) (P.rk {i}) 0) =
      ∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ Y) (Classical.propDecidable _) (P.rk {i}) 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y
  · have hnyx : i ∉ Y \ X := fun h ↦ h.2 hx
    simp only [hx, hnyx, hy, ↓reduceIte, add_zero]
  · exact absurd (hXY hx) hy
  · have hyx : i ∈ Y \ X := ⟨hy, hx⟩
    simp only [hx, hyx, hy, ↓reduceIte, zero_add]
  · have hnyx : i ∉ Y \ X := fun h ↦ hy h.1
    simp only [hx, hnyx, hy, ↓reduceIte, add_zero]

private lemma sum_ite_inter_add_union (P : Polymatroid α) (X Y : Set α) :
    (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X ∩ Y) (Classical.propDecidable _) (P.rk {i}) 0) +
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X ∪ Y) (Classical.propDecidable _) (P.rk {i}) 0) =
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) +
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ Y) (Classical.propDecidable _) (P.rk {i}) 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y
  · have h1 : i ∈ X ∩ Y := ⟨hx, hy⟩
    have h2 : i ∈ X ∪ Y := Or.inl hx
    simp only [h1, h2, hx, hy, ↓reduceIte]
  · have h1 : i ∉ X ∩ Y := fun h ↦ hy h.2
    have h2 : i ∈ X ∪ Y := Or.inl hx
    simp only [h1, h2, hx, hy, ↓reduceIte, add_zero, zero_add]
  · have h1 : i ∉ X ∩ Y := fun h ↦ hx h.1
    have h2 : i ∈ X ∪ Y := Or.inr hy
    simp only [h1, h2, hx, hy, ↓reduceIte, zero_add]
  · have h1 : i ∉ X ∩ Y := fun h ↦ hx h.1
    have h2 : i ∉ X ∪ Y := fun h ↦ h.elim hx hy
    simp only [h1, h2, hx, hy, ↓reduceIte]

private lemma sum_ite_disjoint_union (P : Polymatroid α) {X Y : Set α} (hdisj : Disjoint X Y) :
    (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X ∪ Y) (Classical.propDecidable _) (P.rk {i}) 0) =
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) +
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ Y) (Classical.propDecidable _) (P.rk {i}) 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y
  · exact absurd hy (disjoint_left.mp hdisj hx)
  · have h1 : i ∈ X ∪ Y := Or.inl hx
    simp only [h1, hx, hy, ↓reduceIte, add_zero]
  · have h1 : i ∈ X ∪ Y := Or.inr hy
    simp only [h1, hx, hy, ↓reduceIte, zero_add]
  · have h1 : i ∉ X ∪ Y := fun h ↦ h.elim hx hy
    simp only [h1, hx, hy, ↓reduceIte, add_zero]

private lemma dual_aux_empty (P : Polymatroid α) :
    P.rk (P.E \ ∅) + (∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ (∅ : Set α)) (Classical.propDecidable _) (P.rk {i}) 0) - P.r = 0 := by
  rw [sdiff_empty, rk_ground, sum_ite_empty P, add_zero, Nat.sub_self]

private lemma dual_aux_mono (P : Polymatroid α) ⦃X Y : Set α⦄ (hXY : X ⊆ Y) (hYE : Y ⊆ P.E) :
    P.rk (P.E \ X) + (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) - P.r ≤
      P.rk (P.E \ Y) + (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ Y) (Classical.propDecidable _) (P.rk {i}) 0) - P.r := by
  have hpart : P.E \ X = (P.E \ Y) ∪ (Y \ X) := by
    ext e; simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨he, hnx⟩ ↦ (em (e ∈ Y)).elim (fun hy ↦ Or.inr ⟨hy, hnx⟩)
        (fun hny ↦ Or.inl ⟨he, hny⟩),
      fun h ↦ h.elim (fun ⟨he, hny⟩ ↦ ⟨he, fun hx ↦ hny (hXY hx)⟩)
        (fun ⟨hy, hnx⟩ ↦ ⟨hYE hy, hnx⟩)⟩
  have h1 : P.rk (P.E \ X) ≤ P.rk (P.E \ Y) + P.rk (Y \ X) := by
    rw [hpart]; exact P.rk_union_le_add (P.E \ Y) (Y \ X)
  have h2 := rk_le_sum_ite P (sdiff_subset.trans hYE : Y \ X ⊆ P.E)
  have h3 := sum_ite_add_sdiff P hXY
  exact Nat.sub_le_sub_right (by omega) P.r

private lemma dual_aux_submod (P : Polymatroid α) ⦃X Y : Set α⦄ (hXE : X ⊆ P.E) (hYE : Y ⊆ P.E) :
    (P.rk (P.E \ (X ∩ Y)) + (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X ∩ Y) (Classical.propDecidable _) (P.rk {i}) 0) - P.r) +
      (P.rk (P.E \ (X ∪ Y)) + (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X ∪ Y) (Classical.propDecidable _) (P.rk {i}) 0) - P.r) ≤
      (P.rk (P.E \ X) + (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) - P.r) +
      (P.rk (P.E \ Y) + (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ Y) (Classical.propDecidable _) (P.rk {i}) 0) - P.r) := by
  have h1 := r_le_rk_sdiff_add_sum_ite P (inter_subset_left.trans hXE : X ∩ Y ⊆ P.E)
  have h2 := r_le_rk_sdiff_add_sum_ite P (union_subset hXE hYE)
  have h3 := r_le_rk_sdiff_add_sum_ite P hXE
  have h4 := r_le_rk_sdiff_add_sum_ite P hYE
  have hsub := P.rk_submod (P.E \ X) (P.E \ Y)
  have hinter : (P.E \ X) ∩ (P.E \ Y) = P.E \ (X ∪ Y) := by
    ext e; simp only [mem_inter_iff, mem_sdiff, mem_union]; tauto
  have hunion : (P.E \ X) ∪ (P.E \ Y) = P.E \ (X ∩ Y) := by
    ext e; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  rw [hinter, hunion] at hsub
  have hsum := sum_ite_inter_add_union P X Y
  omega

/-- The Jowett–Mo–Whittle natural dual `P.dual` of a polymatroid `P`, on the same ground set
`P.E`, with rank on `X ⊆ P.E` given by `P.rk (P.E \ X) + (∑ i ∈ X, P.rk {i}) - P.r`. -/
noncomputable def dual (P : Polymatroid α) : Polymatroid α :=
  ofSetRank P.E P.finite_ground
    (fun X ↦ P.rk (P.E \ X) + (∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) - P.r)
    (by exact dual_aux_empty P)
    (fun X Y hXY hYE ↦ by exact dual_aux_mono P hXY hYE)
    (fun X Y hXE hYE ↦ by exact dual_aux_submod P hXE hYE)

/-- The natural dual `P.dual` has the same ground set as `P`. -/
@[simp] lemma dual_ground (P : Polymatroid α) : P.dual.E = P.E := rfl

/-- Unconditional rank formula for the natural dual `P.dual`. -/
lemma dual_rk (P : Polymatroid α) (X : Set α) :
    P.dual.rk X = P.rk (P.E \ X) + (∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) - P.r := by
  rw [dual, ofSetRank_rk]
  have hsdiff : P.E \ (X ∩ P.E) = P.E \ X := by
    ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  have hsum : (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X ∩ P.E) (Classical.propDecidable _) (P.rk {i}) 0) =
      ∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiE : i ∈ P.E := P.finite_ground.mem_toFinset.mp hi
    by_cases hiX : i ∈ X
    · have hiXE : i ∈ X ∩ P.E := ⟨hiX, hiE⟩
      simp only [hiXE, hiX, ↓reduceIte]
    · have hiXE : i ∉ X ∩ P.E := fun h ↦ hiX h.1
      simp only [hiXE, hiX, ↓reduceIte]
  rw [hsdiff, hsum]

/-- Unfolded characterization of `Polymatroid.dual` via its ground set and rank function. -/
lemma dual_def (P : Polymatroid α) :
    P.dual.E = P.E ∧ ∀ X, P.dual.rk X = P.rk (P.E \ X) + (∑ i ∈ P.finite_ground.toFinset,
      @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) - P.r :=
  ⟨rfl, P.dual_rk⟩

/-- Subtraction-free rank identity for the natural dual on subsets `X ⊆ P.E`. -/
lemma dual_rk_add_r (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    P.dual.rk X + P.r = P.rk (P.E \ X) + ∑ i ∈ (P.finite_ground.subset hX).toFinset, P.rk {i} := by
  have hle := r_le_rk_sdiff_add_sum_ite P hX
  rw [dual_rk, ← sum_ite_eq_sum_toFinset P hX]
  omega

/-- Subtraction-free rank identity for the natural dual on `Finset` subsets `(S : Set α) ⊆ P.E`. -/
lemma dual_rk_finset_add_r (P : Polymatroid α) {S : Finset α} (hS : (S : Set α) ⊆ P.E) :
    P.dual.rk (S : Set α) + P.r = P.rk (P.E \ S) + ∑ i ∈ S, P.rk {i} := by
  have hto : (P.finite_ground.subset hS).toFinset = S := by
    ext i; rw [(P.finite_ground.subset hS).mem_toFinset, Finset.mem_coe]
  rw [P.dual_rk_add_r hS, hto]

/-- Rank formula for the natural dual on subsets `X ⊆ P.E`. -/
lemma dual_rk_of_subset (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    P.dual.rk X =
      P.rk (P.E \ X) + (∑ i ∈ (P.finite_ground.subset hX).toFinset, P.rk {i}) - P.r := by
  have := P.dual_rk_add_r hX; omega

/-- Subtraction-free total-rank identity:
`P.dual.r + P.r = ∑ i ∈ P.finite_ground.toFinset, P.rk {i}`. -/
lemma dual_r_add_r (P : Polymatroid α) :
    P.dual.r + P.r = ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
  have h := P.dual_rk_add_r Subset.rfl
  rw [Set.sdiff_self, rk_empty, zero_add] at h
  rwa [r_def, dual_ground]

/-- Total rank of the natural dual:
`P.dual.r = (∑ i ∈ P.finite_ground.toFinset, P.rk {i}) - P.r`. -/
lemma dual_r (P : Polymatroid α) :
    P.dual.r = (∑ i ∈ P.finite_ground.toFinset, P.rk {i}) - P.r := by
  have := P.dual_r_add_r; omega

/-- Subtraction-free singleton rank identity in the natural dual for `e ∈ P.E`. -/
lemma dual_rk_singleton_add_r (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    P.dual.rk {e} + P.r = P.rk (P.E \ {e}) + P.rk {e} := by
  have h := P.dual_rk_finset_add_r (S := {e}) (by simpa using he)
  simpa using h

/-- Singleton rank formula in the natural dual for `e ∈ P.E`. -/
lemma dual_rk_singleton (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    P.dual.rk {e} = P.rk (P.E \ {e}) + P.rk {e} - P.r := by
  have := P.dual_rk_singleton_add_r he; omega

/-- Deleting one ground element `e ∈ P.E` in `P.dual` preserves the total rank `P.dual.r`. -/
lemma dual_rk_sdiff_singleton (P : Polymatroid α) {e : α} (he : e ∈ P.E) :
    P.dual.rk (P.E \ {e}) = P.dual.r := by
  classical
  have h1 := P.dual_rk_add_r (sdiff_subset : P.E \ {e} ⊆ P.E)
  have h2 := P.dual_r_add_r
  have hsdiff : P.E \ (P.E \ {e}) = {e} := by
    ext x; simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun hx ↦ ⟨hx ▸ he, fun h ↦ h.2 hx⟩⟩
  have hto : P.finite_ground.toFinset =
      insert e (P.finite_ground.subset (sdiff_subset : P.E \ {e} ⊆ P.E)).toFinset := by
    ext x
    rw [P.finite_ground.mem_toFinset, Finset.mem_insert,
      (P.finite_ground.subset sdiff_subset).mem_toFinset, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hx ↦ (em (x = e)).elim Or.inl fun hne ↦ Or.inr ⟨hx, hne⟩,
      fun h ↦ h.elim (fun hx ↦ hx ▸ he) And.left⟩
  have hne : e ∉ (P.finite_ground.subset (sdiff_subset : P.E \ {e} ⊆ P.E)).toFinset := by
    rw [(P.finite_ground.subset sdiff_subset).mem_toFinset]
    exact fun h ↦ h.2 rfl
  rw [hto, Finset.sum_insert hne] at h2
  rw [hsdiff] at h1
  omega

/-- When all ground singletons of a `k`-polymatroid `P` have rank `k`, the natural dual `P.dual`
coincides with the `k`-dual `P.kDual hP`. -/
theorem dual_eq_kDual_of_forall_rk_eq {P : Polymatroid α} {k : ℕ} (hP : P.IsKPolymatroid k)
    (heq : ∀ e ∈ P.E, P.rk {e} = k) : P.dual = P.kDual hP := by
  refine ext rfl fun X hX ↦ ?_
  rw [dual_ground] at hX
  have h1 := P.dual_rk_add_r hX
  have h2 := P.kDual_rk_add_r hP X
  rw [inter_eq_self_of_subset_left hX] at h2
  have hsum : ∑ i ∈ (P.finite_ground.subset hX).toFinset, P.rk {i} = k * X.ncard := by
    have hcongr : ∑ i ∈ (P.finite_ground.subset hX).toFinset, P.rk {i} =
        ∑ _ ∈ (P.finite_ground.subset hX).toFinset, k :=
      Finset.sum_congr rfl fun i hi ↦ heq i (hX ((P.finite_ground.subset hX).mem_toFinset.mp hi))
    rw [hcongr, Finset.sum_const, smul_eq_mul,
      ← ncard_eq_toFinset_card X (P.finite_ground.subset hX), mul_comm]
  omega

end NaturalDual

/-! ### 2. Connectedness, Minor Swap, Isomorphisms, and Matroid Specialization -/

section Structural
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- A polymatroid's natural dual `P.dual` is connected if and only if `P` is connected. -/
theorem dual_connected_iff (P : Polymatroid α) : P.dual.Connected ↔ P.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl, connected_iff_forall_r_lt_rk_add_rk_compl]
  refine forall₂_congr fun X hXE ↦ forall₂_congr fun _ _ ↦ ?_
  have h1 := P.dual_rk_add_r hXE
  have h2 := P.dual_rk_add_r (sdiff_subset : P.E \ X ⊆ P.E)
  have h3 := P.dual_r_add_r
  have hsdiff : P.E \ (P.E \ X) = X := by
    ext e; simp only [mem_sdiff]
    exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun hx ↦ ⟨hXE hx, fun h ↦ h.2 hx⟩⟩
  rw [hsdiff] at h2
  rw [← sum_ite_eq_sum_toFinset P hXE] at h1
  rw [← sum_ite_eq_sum_toFinset P sdiff_subset] at h2
  have hsplit : (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0) +
      (∑ i ∈ P.finite_ground.toFinset,
        @ite ℕ (i ∈ P.E \ X) (Classical.propDecidable _) (P.rk {i}) 0) =
      ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiE : i ∈ P.E := P.finite_ground.mem_toFinset.mp hi
    by_cases hiX : i ∈ X
    · have hnx : i ∉ P.E \ X := fun h ↦ h.2 hiX
      simp only [hiX, hnx, ↓reduceIte, add_zero]
    · have hnx : i ∈ P.E \ X := ⟨hiE, hiX⟩
      simp only [hiX, hnx, ↓reduceIte, zero_add]
  rw [dual_ground]
  omega

/-- Deleting `D` and taking the natural dual equals taking the natural dual and contracting `D`. -/
theorem delete_dual_eq_dual_contract (P : Polymatroid α) (D : Set α) :
    (P.delete D).dual = P.dual.contract D := by
  refine ext (by simp) fun X hX ↦ ?_
  rw [dual_ground, delete_ground] at hX
  let D' := D ∩ P.E
  have hD' : D' ⊆ P.E := inter_subset_right
  have hXE : X ⊆ P.E := hX.trans sdiff_subset
  have hdisj : Disjoint X D' := disjoint_left.mpr fun _ hx hD ↦ (hX hx).2 hD.1
  have hXdel : X ⊆ (P.delete D).E := by rwa [delete_ground]
  have h1 := (P.delete D).dual_rk_add_r hXdel
  have hcon : P.dual.contract D = P.dual.contract D' := by
    rw [← contract_inter_ground P.dual D, dual_ground]
  have h2 := P.dual.contract_rk_add_rk D' X
  have h3 := P.dual_rk_add_r (union_subset hXE hD')
  have h4 := P.dual_rk_add_r hD'
  have hr : (P.delete D).r = P.rk (P.E \ D) := by
    rw [r_def, delete_ground, delete_rk_of_subset P Subset.rfl]
  have hrk1 : (P.delete D).rk ((P.delete D).E \ X) = P.rk (P.E \ (X ∪ D')) := by
    rw [delete_ground, delete_rk_of_subset P sdiff_subset]
    congr 1; ext e; simp only [mem_sdiff, mem_union, D', mem_inter_iff]; tauto
  have hsdiffD : P.E \ D' = P.E \ D := by
    ext e; simp only [mem_sdiff, D', mem_inter_iff]; tauto
  have hsumDel :
      (∑ i ∈ ((P.delete D).finite_ground.subset hXdel).toFinset, (P.delete D).rk {i}) =
        ∑ i ∈ P.finite_ground.toFinset,
          @ite ℕ (i ∈ X) (Classical.propDecidable _) (P.rk {i}) 0 := by
    rw [sum_ite_eq_sum_toFinset P hXE]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiX : i ∈ X := (P.finite_ground.subset hXE).mem_toFinset.mp hi
    exact delete_rk_of_subset P (singleton_subset_iff.mpr (hX hiX))
  rw [hr, hrk1, hsumDel] at h1
  rw [← sum_ite_eq_sum_toFinset P (union_subset hXE hD'), sum_ite_disjoint_union P hdisj] at h3
  rw [← sum_ite_eq_sum_toFinset P hD', hsdiffD] at h4
  rw [hcon]
  omega

/-- The isomorphism between natural duals induced by an isomorphism `e : P.Iso Q`. -/
def Iso.dual (e : P.Iso Q) : P.dual.Iso Q.dual where
  toEquiv := e.toEquiv
  rk_image' := fun X hX ↦ by
    have hX' : X ⊆ P.E := hX
    change Q.dual.rk (e.image X) = P.dual.rk X
    have h1 := Q.dual_rk_add_r (e.image_subset_ground X)
    have h2 := P.dual_rk_add_r hX'
    have hcompl : Q.E \ e.image X = e.image (P.E \ X) := by
      rw [← e.image_ground, ← e.image_sdiff]
    rw [hcompl, e.rk_image, ← e.r_eq] at h1
    have hsum : ∑ y ∈ (Q.finite_ground.subset (e.image_subset_ground X)).toFinset, Q.rk {y} =
        ∑ x ∈ (P.finite_ground.subset hX').toFinset, P.rk {x} := by
      refine (Finset.sum_bij
        (fun x hx ↦ (e.toEquiv ⟨x, hX' ((P.finite_ground.subset hX').mem_toFinset.mp hx)⟩ : β))
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)).symm
      · rw [(Q.finite_ground.subset (e.image_subset_ground X)).mem_toFinset]
        exact ⟨e.toEquiv ⟨x, hX' ((P.finite_ground.subset hX').mem_toFinset.mp hx)⟩,
          ⟨⟨x, hX' ((P.finite_ground.subset hX').mem_toFinset.mp hx)⟩,
            (P.finite_ground.subset hX').mem_toFinset.mp hx, rfl⟩, rfl⟩
      · exact congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext h))
      · obtain ⟨_, ⟨⟨x, hxE⟩, hxX, rfl⟩, hyval⟩ :=
          (Q.finite_ground.subset (e.image_subset_ground X)).mem_toFinset.mp hy
        exact ⟨x, (P.finite_ground.subset hX').mem_toFinset.mpr hxX, hyval⟩
      · have hxE : x ∈ P.E := hX' ((P.finite_ground.subset hX').mem_toFinset.mp hx)
        rw [← e.rk_image {x}, e.image_singleton hxE]
    omega

/-- The image map of `e.dual` agrees with `e.image`. -/
@[simp] lemma Iso.dual_image (e : P.Iso Q) (X : Set α) : e.dual.image X = e.image X := rfl

/-- Isomorphic polymatroids have isomorphic natural duals. -/
lemma IsIso.dual (h : P.IsIso Q) : P.dual.IsIso Q.dual := h.map Iso.dual

end Structural

/-! ### 3. Specialization to Finite Matroids -/

section MatroidDual
variable {α : Type*}

private lemma matroid_rk_singleton_eq_one {M : Matroid α} {e : α} (he : e ∈ M.E)
    (hnl : ¬ M.IsLoop e) : M.rk {e} = 1 := by
  rw [Matroid.rk_def, (M.isNonloop_of_not_isLoop he hnl).eRk_eq]; rfl

private lemma matroid_rk_singleton_eq_zero {M : Matroid α} {e : α} (he : M.IsLoop e) :
    M.rk {e} = 0 := by
  rw [Matroid.rk_def, he.eRk_eq]; rfl

/-- For any loopless finite matroid `M`, the natural dual of `ofMatroid M` equals `ofMatroid M✶`. -/
theorem dual_ofMatroid_of_loopless (M : Matroid α) [M.Finite] [M.Loopless] :
    (ofMatroid M).dual = ofMatroid M✶ := by
  rw [dual_eq_kDual_of_forall_rk_eq (ofMatroid_isKPolymatroid_one M) fun e he ↦
    matroid_rk_singleton_eq_one (by simpa using he) (M.not_isLoop e)]
  exact kDual_ofMatroid M

/-- Rank formula for `(ofMatroid M).dual` when `M` is a finite matroid with a unique loop `e`:
sets avoiding `e` have rank `M✶.rk I`, while sets containing `e` have rank `M✶.rk I - 1`. -/
theorem dual_ofMatroid_rk_of_unique_loop (M : Matroid α) [M.Finite] {e : α} (he : M.IsLoop e)
    (hne : ∀ e' ∈ M.E \ {e}, ¬ M.IsLoop e') {I : Set α} (hI : I ⊆ M.E) :
    (ofMatroid M).dual.rk I =
      @ite ℕ (e ∈ I) (Classical.propDecidable _) (M✶.rk I - 1) (M✶.rk I) := by
  classical
  have hI' : I ⊆ (ofMatroid M).E := by simpa using hI
  have h1 := (ofMatroid M).dual_rk_add_r hI'
  have h2 := M.dual_rk_add_rank hI
  simp only [ofMatroid_ground, ofMatroid_rk, ofMatroid_r] at h1
  let Ifin := ((ofMatroid M).finite_ground.subset hI').toFinset
  have hcard : Ifin.card = I.ncard := (ncard_eq_toFinset_card I _).symm
  by_cases heI : e ∈ I
  · have hemem : e ∈ Ifin := ((ofMatroid M).finite_ground.subset hI').mem_toFinset.mpr heI
    have hsum : ∑ i ∈ Ifin, M.rk {i} = I.ncard - 1 := by
      rw [← Finset.add_sum_erase Ifin (fun i ↦ M.rk {i}) hemem,
        matroid_rk_singleton_eq_zero he, zero_add]
      have hcongr : ∑ i ∈ Ifin.erase e, M.rk {i} = ∑ _ ∈ Ifin.erase e, 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_ne : i ≠ e := (Finset.mem_erase.mp hi).1
        have hiI : i ∈ I := ((ofMatroid M).finite_ground.subset hI').mem_toFinset.mp
          (Finset.mem_erase.mp hi).2
        exact matroid_rk_singleton_eq_one (hI hiI) (hne i ⟨hI hiI, hi_ne⟩)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hemem, hcard]
    have hpos_card : 1 ≤ I.ncard := by
      have hne_zero := ncard_ne_zero_of_mem heI (M.ground_finite.subset hI)
      omega
    have hrk_pos : 1 ≤ M✶.rk I := by
      have hrk_e : M✶.rk {e} = 1 := by
        rw [Matroid.rk_def, he.dual_isColoop.isNonloop.eRk_eq]; rfl
      exact hrk_e ▸ M✶.rk_mono (singleton_subset_iff.mpr heI)
    simp only [heI, ↓reduceIte]
    change (ofMatroid M).dual.rk I + M.rank = M.rk (M.E \ I) + ∑ i ∈ Ifin, M.rk {i} at h1
    rw [hsum] at h1
    omega
  · have hsum : ∑ i ∈ Ifin, M.rk {i} = I.ncard := by
      have hcongr : ∑ i ∈ Ifin, M.rk {i} = ∑ _ ∈ Ifin, 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiI : i ∈ I := ((ofMatroid M).finite_ground.subset hI').mem_toFinset.mp hi
        exact matroid_rk_singleton_eq_one (hI hiI)
          (hne i ⟨hI hiI, fun hie ↦ heI (hie ▸ hiI)⟩)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, hcard]
    simp only [heI, ↓reduceIte]
    change (ofMatroid M).dual.rk I + M.rank = M.rk (M.E \ I) + ∑ i ∈ Ifin, M.rk {i} at h1
    rw [hsum] at h1
    omega

/-- Deleting the unique loop `e` of `M` from `(ofMatroid M).dual` agrees with
`ofMatroid (M✶ ＼ {e})`. -/
theorem dual_ofMatroid_delete_of_unique_loop (M : Matroid α) [M.Finite] {e : α}
    (he : M.IsLoop e) (hne : ∀ e' ∈ M.E \ {e}, ¬ M.IsLoop e') :
    (ofMatroid M).dual.delete {e} = ofMatroid (M✶ ＼ {e}) := by
  refine ext (by simp) fun I hI ↦ ?_
  rw [delete_ground, dual_ground, ofMatroid_ground] at hI
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  rw [delete_rk_of_subset _ (by simp [hI]), ofMatroid_rk,
    dual_ofMatroid_rk_of_unique_loop M he hne (hI.trans sdiff_subset),
    Matroid.delete_rk_eq, Set.sdiff_singleton_eq_self heI]
  simp only [heI, ↓reduceIte]

/-- Contracting the unique loop `e` of `M` from `(ofMatroid M).dual` agrees with
`ofMatroid (M✶ ／ {e})`. -/
theorem dual_ofMatroid_contract_of_unique_loop (M : Matroid α) [M.Finite] {e : α}
    (he : M.IsLoop e) (hne : ∀ e' ∈ M.E \ {e}, ¬ M.IsLoop e') :
    (ofMatroid M).dual.contract {e} = ofMatroid (M✶ ／ {e}) := by
  refine ext (by simp) fun I hI ↦ ?_
  rw [contract_ground, dual_ground, ofMatroid_ground] at hI
  have hIe : I ∪ {e} ⊆ M.E :=
    union_subset (hI.trans sdiff_subset) (singleton_subset_iff.mpr he.mem_ground)
  have h1 := dual_ofMatroid_rk_of_unique_loop M he hne hIe
  have h2 := dual_ofMatroid_rk_of_unique_loop M he hne (singleton_subset_iff.mpr he.mem_ground)
  have hrke : M✶.rk {e} = 1 := by
    rw [Matroid.rk_def, he.dual_isColoop.isNonloop.eRk_eq]; rfl
  have hcon := M✶.contract_rk_add_rk_eq {e} I
  have heIe : e ∈ I ∪ {e} := Or.inr (mem_singleton e)
  have heSing : e ∈ ({e} : Set α) := mem_singleton e
  simp only [heIe, ↓reduceIte] at h1
  simp only [heSing, ↓reduceIte, hrke, Nat.sub_self] at h2
  rw [contract_rk, h1, h2, Nat.sub_zero, ofMatroid_rk]
  omega

end MatroidDual

/-! ### 4. Non-Involutivity, Minor-Swap Failure, and Connectedness Witnesses -/

section Witnesses
variable {α : Type*}

private noncomputable def twoElemAsym (a b : α) : Polymatroid α := by
  classical
  exact ofSetRank {a, b} ((finite_singleton b).insert a)
    (fun X ↦ if b ∈ X then 2 else if a ∈ X then 1 else 0) (by simp)
    (fun X Y hXY _ ↦ by
      by_cases hbX : b ∈ X <;> by_cases haX : a ∈ X <;>
        by_cases hbY : b ∈ Y <;> by_cases haY : a ∈ Y
      all_goals
        simp only [hbX, haX, hbY, haY, ↓reduceIte]
        first | omega | exact absurd (hXY hbX) hbY | exact absurd (hXY haX) haY)
    (fun X Y _ _ ↦ by
      by_cases hbX : b ∈ X <;> by_cases haX : a ∈ X <;>
        by_cases hbY : b ∈ Y <;> by_cases haY : a ∈ Y <;>
        simp [hbX, haX, hbY, haY])

private lemma twoElemAsym_ground (a b : α) : (twoElemAsym a b).E = {a, b} := rfl

private lemma twoElemAsym_r (a b : α) : (twoElemAsym a b).r = 2 := by
  classical
  change (twoElemAsym a b).rk {a, b} = 2
  simp [twoElemAsym]

private lemma twoElemAsym_rk_a {a b : α} (hab : a ≠ b) : (twoElemAsym a b).rk {a} = 1 := by
  classical
  have hba : b ∉ ({a} : Set α) := fun h ↦ hab (mem_singleton_iff.mp h).symm
  simp [twoElemAsym, hba]

private lemma twoElemAsym_rk_b (a b : α) : (twoElemAsym a b).rk {b} = 2 := by
  classical simp [twoElemAsym]

/-- Natural duality is not involutive in general (`P.dual.dual ≠ P`) on any nontrivial carrier. -/
theorem exists_dual_dual_ne (α : Type*) [Nontrivial α] :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.dual.dual ≠ P := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P := twoElemAsym a b
  have ha : a ∈ P.E := mem_insert a {b}
  have hb : b ∈ P.E := mem_insert_of_mem a (mem_singleton b)
  have hto : P.finite_ground.toFinset = {a, b} := by
    ext x; rw [P.finite_ground.mem_toFinset, twoElemAsym_ground]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hPr : P.r = 2 := twoElemAsym_r a b
  have hPa : P.rk {a} = 1 := twoElemAsym_rk_a hab
  have hPb : P.rk {b} = 2 := twoElemAsym_rk_b a b
  have hDualR : P.dual.r = 1 := by
    rw [dual_r, hto, Finset.sum_pair hab, hPa, hPb, hPr]
    rfl
  have hDualA : P.dual.rk {a} = 1 := by
    have hsdiff : P.E \ {a} = {b} := by
      ext x; rw [twoElemAsym_ground]; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩
    rw [dual_rk_singleton P ha, hsdiff, hPa, hPb, hPr]
  have hDualB : P.dual.rk {b} = 1 := by
    have hsdiff : P.E \ {b} = {a} := by
      ext x; rw [twoElemAsym_ground]; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hab⟩⟩
    rw [dual_rk_singleton P hb, hsdiff, hPa, hPb, hPr]
  have hDualTo : P.dual.finite_ground.toFinset = {a, b} := by
    ext x; rw [P.dual.finite_ground.mem_toFinset, dual_ground, twoElemAsym_ground]
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hDualDualR : P.dual.dual.r = 1 := by
    rw [dual_r, hDualTo, Finset.sum_pair hab, hDualA, hDualB, hDualR]
    rfl
  refine ⟨P, ⟨a, ha⟩, fun h ↦ ?_⟩
  have hr := congr_arg Polymatroid.r h
  rw [hDualDualR, hPr] at hr
  omega

/-- Contracting `C` before taking the natural dual need not equal deleting `C` after taking the
natural dual (`(P.contract C).dual ≠ P.dual.delete C`). -/
theorem exists_contract_dual_ne_dual_delete (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (C : Set α),
      C ⊆ P.E ∧ C.Nonempty ∧ (P.contract C).dual ≠ P.dual.delete C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P := twoElemAsym a b
  have ha : a ∈ P.E := mem_insert a {b}
  have hb : b ∈ P.E := mem_insert_of_mem a (mem_singleton b)
  have hPr : P.r = 2 := twoElemAsym_r a b
  have hPa : P.rk {a} = 1 := twoElemAsym_rk_a hab
  have hPb : P.rk {b} = 2 := twoElemAsym_rk_b a b
  have hPab : P.rk {a, b} = 2 := by rw [← twoElemAsym_ground a b, rk_ground, hPr]
  have haSub : {a} ⊆ (P.contract {b}).E := by
    rw [contract_ground, twoElemAsym_ground]
    exact singleton_subset_iff.mpr ⟨mem_insert a {b}, hab⟩
  have hConA : (P.contract {b}).rk {a} = 0 := by
    rw [contract_rk, show ({a} ∪ {b} : Set α) = {a, b} from rfl, hPab, hPb, Nat.sub_self]
  have hConDualA : (P.contract {b}).dual.rk {a} = 0 := by
    have h := (P.contract {b}).dual_rk_singleton (singleton_subset_iff.mp haSub)
    have hle := (P.contract {b}).rk_le_r ((P.contract {b}).E \ {a})
    rw [hConA] at h
    omega
  have hDelDualA : (P.dual.delete {b}).rk {a} = 1 := by
    have haDel : {a} ⊆ P.dual.E \ {b} := by
      rw [dual_ground, twoElemAsym_ground]
      exact singleton_subset_iff.mpr ⟨mem_insert a {b}, hab⟩
    have hsdiff : P.E \ {a} = {b} := by
      ext x; rw [twoElemAsym_ground]; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩
    rw [delete_rk_of_subset _ haDel, dual_rk_singleton P ha, hsdiff, hPa, hPb, hPr]
  refine ⟨P, {b}, singleton_subset_iff.mpr hb, singleton_nonempty b, fun h ↦ ?_⟩
  have hrk := congr_arg (fun R : Polymatroid α ↦ R.rk {a}) h
  rw [hConDualA, hDelDualA] at hrk
  omega

/-- Non-vacuity and non-tautology witnesses for connectedness of `P.dual` on any nontrivial
carrier `α`. -/
theorem exists_dual_connected_and_not_connected (α : Type*) [Nontrivial α] :
    (∃ P : Polymatroid α, 2 ≤ P.E.ncard ∧ P.dual.Connected) ∧
      (∃ Q : Polymatroid α, Q.E.Nonempty ∧ ¬ Q.dual.Connected) := by
  obtain ⟨P, hcard, hP⟩ := exists_connected α
  obtain ⟨Q, hQne, hQ⟩ := exists_not_connected α
  exact ⟨⟨P, hcard, (dual_connected_iff P).mpr hP⟩,
    ⟨Q, hQne, fun h ↦ hQ ((dual_connected_iff Q).mp h)⟩⟩

end Witnesses

end Polymatroid
