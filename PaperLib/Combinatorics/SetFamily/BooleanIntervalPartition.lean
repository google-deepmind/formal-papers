module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Boolean Intervals, Boolean Interval Partitions, and Interval Equivalences

This module develops Boolean intervals `Set.boolInterval U V` in the power-set lattice `Set E`,
the enumeration `3 ^ |E|` of nonempty Boolean intervals via ternary indicator maps `E → Fin 3`,
Boolean interval partitions `Set.IsBooleanIntervalPartition` together with canonical block endpoint
selectors `Set.lowerPart` and `Set.upperPart`, the finite-ground-set cryptomorphism with
interval-convex equivalence relations `Set.IsBooleanIntervalEquiv`, and concrete `4`-block and
`5`-block partition witnesses on `Fin 3`. All results are established under standard Lean axioms.

## Main declarations

- `Set.boolInterval`, `Set.IsBooleanInterval`, `Set.boolIntervalEquivFunFin3`,
  `Set.natCard_isBooleanInterval_eq_three_pow`, `Set.card_isBooleanInterval_eq_three_pow`:
  Boolean intervals `[U, V]` in `Set E`, endpoint recovery from `⋂₀ B` and `⋃₀ B`, and the
  `3 ^ Fintype.card E` enumeration.
- `Set.IsBooleanIntervalPartition`, `Set.lowerPart`, `Set.upperPart`,
  `Set.existsUnique_mem_of_isBooleanIntervalPartition`: Boolean interval partitions of `Set E` and
  canonical lower and upper block endpoint selectors.
- `Set.IsBooleanIntervalEquiv`, `Set.IsBooleanIntervalPartition.isBooleanIntervalEquiv`,
  `Set.IsBooleanIntervalEquiv.isBooleanIntervalPartition`, `Set.booleanIntervalPartitionEquiv`:
  cryptomorphism between Boolean interval partitions and interval-convex equivalence relations on
  finite ground sets.
- `Set.fourBlockPartitionFin3`, `Set.fiveBlockPartitionFin3`, `Set.natCard_isBooleanInterval_fin3`:
  concrete `4`-block and `5`-block Boolean interval partitions and the count `27` on `Fin 3`.

## References

* Darij Grinberg, *The Elser nuclei sum revisited*, arXiv:2009.11527 (2020) (source licensed
  under CC0 1.0).
-/

public section

namespace Set

/-! ### Boolean Intervals and Endpoint Recovery -/

section BooleanIntervals

variable {E : Type*}

/-- The *Boolean interval* `[U, V]` of all subsets `F : Set E` satisfying `U ⊆ F` and `F ⊆ V`. -/
def boolInterval (U V : Set E) : Set (Set E) := Set.Icc U V

/-- Definitional equality for `Set.boolInterval`. -/
theorem boolInterval_def (U V : Set E) : boolInterval U V = Set.Icc U V := by rfl

/-- Membership characterization for `Set.boolInterval`. -/
@[simp, grind =]
theorem mem_boolInterval_iff {U V F : Set E} : F ∈ boolInterval U V ↔ U ⊆ F ∧ F ⊆ V := by
  rw [boolInterval_def]; exact Iff.rfl

/-- When `U ⊆ V`, `U ∈ Set.boolInterval U V`. -/
theorem left_mem_boolInterval {U V : Set E} (hUV : U ⊆ V) : U ∈ boolInterval U V :=
  mem_boolInterval_iff.mpr ⟨Subset.rfl, hUV⟩

/-- When `U ⊆ V`, `V ∈ Set.boolInterval U V`. -/
theorem right_mem_boolInterval {U V : Set E} (hUV : U ⊆ V) : V ∈ boolInterval U V :=
  mem_boolInterval_iff.mpr ⟨hUV, Subset.rfl⟩

/-- When `U ⊆ V`, `⋂₀ Set.boolInterval U V = U`. -/
@[simp]
theorem sInter_boolInterval {U V : Set E} (hUV : U ⊆ V) : ⋂₀ boolInterval U V = U := by
  change sInf (Set.Icc U V) = U
  exact csInf_Icc hUV

/-- When `U ⊆ V`, `⋃₀ Set.boolInterval U V = V`. -/
@[simp]
theorem sUnion_boolInterval {U V : Set E} (hUV : U ⊆ V) : ⋃₀ boolInterval U V = V := by
  change sSup (Set.Icc U V) = V
  exact csSup_Icc hUV

/-- Nonempty Boolean intervals determine their endpoints uniquely. -/
theorem boolInterval_eq_boolInterval_iff {U₁ V₁ U₂ V₂ : Set E} (h₁ : U₁ ⊆ V₁) (h₂ : U₂ ⊆ V₂) :
    boolInterval U₁ V₁ = boolInterval U₂ V₂ ↔ U₁ = U₂ ∧ V₁ = V₂ := by
  refine ⟨fun hEq ↦ ⟨?_, ?_⟩, fun ⟨hU, hV⟩ ↦ hU ▸ hV ▸ rfl⟩
  · simpa only [sInter_boolInterval h₁, sInter_boolInterval h₂] using congrArg sInter hEq
  · simpa only [sUnion_boolInterval h₁, sUnion_boolInterval h₂] using congrArg sUnion hEq

/-- If `¬ U ⊆ V`, then `Set.boolInterval U V` is empty. -/
theorem boolInterval_eq_empty_of_not_subset {U V : Set E} (h : ¬ U ⊆ V) :
    boolInterval U V = ∅ := by
  ext F
  simp only [mem_boolInterval_iff, mem_empty_iff_false, iff_false]
  exact fun ⟨hUF, hFV⟩ ↦ h (hUF.trans hFV)

/-- The intersection of two closed Boolean intervals is the displayed closed interval, which may
be empty. It is nonempty precisely when the union of the lower endpoints is contained in the
intersection of the upper endpoints. -/
theorem boolInterval_inter (U₁ V₁ U₂ V₂ : Set E) :
    boolInterval U₁ V₁ ∩ boolInterval U₂ V₂ = boolInterval (U₁ ∪ U₂) (V₁ ∩ V₂) := by
  ext F
  simp only [mem_inter_iff, mem_boolInterval_iff, union_subset_iff, subset_inter_iff]
  tauto

/-- A family `B : Set (Set E)` is a *Boolean interval* if `B = boolInterval U V` for some
`U ⊆ V`. -/
def IsBooleanInterval (B : Set (Set E)) : Prop := ∃ U V, U ⊆ V ∧ boolInterval U V = B

/-- Definitional equality for `Set.IsBooleanInterval`. -/
theorem isBooleanInterval_def (B : Set (Set E)) :
    IsBooleanInterval B = (∃ U V, U ⊆ V ∧ boolInterval U V = B) := by rfl

/-- Logical characterization of `Set.IsBooleanInterval`. -/
@[grind =]
theorem isBooleanInterval_iff {B : Set (Set E)} :
    IsBooleanInterval B ↔ ∃ U V, U ⊆ V ∧ boolInterval U V = B := by
  rw [isBooleanInterval_def]

/-- When `U ⊆ V`, `Set.boolInterval U V` satisfies `Set.IsBooleanInterval`. -/
theorem isBooleanInterval_boolInterval {U V : Set E} (hUV : U ⊆ V) :
    IsBooleanInterval (boolInterval U V) :=
  isBooleanInterval_iff.mpr ⟨U, V, hUV, rfl⟩

/-- Every Boolean interval is nonempty. -/
theorem IsBooleanInterval.nonempty {B : Set (Set E)} (hB : IsBooleanInterval B) : B.Nonempty := by
  obtain ⟨U, V, hUV, rfl⟩ := isBooleanInterval_iff.mp hB
  exact ⟨U, left_mem_boolInterval hUV⟩

/-- Every Boolean interval contains `⋂₀ B`. -/
theorem IsBooleanInterval.sInter_mem {B : Set (Set E)} (hB : IsBooleanInterval B) :
    ⋂₀ B ∈ B := by
  obtain ⟨U, V, hUV, rfl⟩ := isBooleanInterval_iff.mp hB
  rw [sInter_boolInterval hUV]
  exact left_mem_boolInterval hUV

/-- Every Boolean interval contains `⋃₀ B`. -/
theorem IsBooleanInterval.sUnion_mem {B : Set (Set E)} (hB : IsBooleanInterval B) :
    ⋃₀ B ∈ B := by
  obtain ⟨U, V, hUV, rfl⟩ := isBooleanInterval_iff.mp hB
  rw [sUnion_boolInterval hUV]
  exact right_mem_boolInterval hUV

/-- For every Boolean interval `B`, `⋂₀ B ⊆ ⋃₀ B`. -/
theorem IsBooleanInterval.sInter_subset_sUnion {B : Set (Set E)} (hB : IsBooleanInterval B) :
    ⋂₀ B ⊆ ⋃₀ B :=
  sInter_subset_of_mem hB.sUnion_mem

/-- A Boolean interval equals `boolInterval (⋂₀ B) (⋃₀ B)`. -/
theorem IsBooleanInterval.eq_boolInterval {B : Set (Set E)} (hB : IsBooleanInterval B) :
    boolInterval (⋂₀ B) (⋃₀ B) = B := by
  obtain ⟨U, V, hUV, rfl⟩ := isBooleanInterval_iff.mp hB
  rw [sInter_boolInterval hUV, sUnion_boolInterval hUV]

/-- Two Boolean intervals with equal intersections and unions coincide. -/
theorem IsBooleanInterval.ext_endpoints {B₁ B₂ : Set (Set E)} (h₁ : IsBooleanInterval B₁)
    (h₂ : IsBooleanInterval B₂) (hInter : ⋂₀ B₁ = ⋂₀ B₂) (hUnion : ⋃₀ B₁ = ⋃₀ B₂) :
    B₁ = B₂ := by
  rw [← h₁.eq_boolInterval, ← h₂.eq_boolInterval, hInter, hUnion]

end BooleanIntervals

/-! ### Enumeration of Boolean Intervals -/

section Enumeration

private lemma boolIntervalEquivFunFin3_left_inv {E : Type*}
    (B : {B : Set (Set E) // IsBooleanInterval B}) :
    boolInterval
      {x | @ite _ (x ∈ ⋂₀ B.val) (Classical.propDecidable _) (0 : Fin 3)
        (@ite _ (x ∈ ⋃₀ B.val) (Classical.propDecidable _) 1 2) = 0}
      {x | @ite _ (x ∈ ⋂₀ B.val) (Classical.propDecidable _) (0 : Fin 3)
          (@ite _ (x ∈ ⋃₀ B.val) (Classical.propDecidable _) 1 2) = 0 ∨
        @ite _ (x ∈ ⋂₀ B.val) (Classical.propDecidable _) (0 : Fin 3)
          (@ite _ (x ∈ ⋃₀ B.val) (Classical.propDecidable _) 1 2) = 1} = B.val := by
  classical
  obtain ⟨U, V, hUV, hBeq⟩ := isBooleanInterval_iff.mp B.property
  rw [← hBeq, sInter_boolInterval hUV, sUnion_boolInterval hUV]
  have hU :
      {x | @ite _ (x ∈ U) (Classical.propDecidable _) (0 : Fin 3)
        (@ite _ (x ∈ V) (Classical.propDecidable _) 1 2) = 0} = U := by
    ext x
    simp only [mem_ofPred_eq]
    by_cases hxU : x ∈ U
    · simp [hxU]
    · by_cases hxV : x ∈ V <;> simp [hxU, hxV]
  have hV :
      {x | @ite _ (x ∈ U) (Classical.propDecidable _) (0 : Fin 3)
          (@ite _ (x ∈ V) (Classical.propDecidable _) 1 2) = 0 ∨
        @ite _ (x ∈ U) (Classical.propDecidable _) (0 : Fin 3)
          (@ite _ (x ∈ V) (Classical.propDecidable _) 1 2) = 1} = V := by
    ext x
    simp only [mem_ofPred_eq]
    by_cases hxU : x ∈ U
    · simp [hxU, hUV hxU]
    · by_cases hxV : x ∈ V <;> simp [hxU, hxV]
  rw [hU, hV]

private lemma boolIntervalEquivFunFin3_right_inv {E : Type*} (f : E → Fin 3) :
    (fun x ↦
      @ite _ (x ∈ ⋂₀ boolInterval {x | f x = 0} {x | f x = 0 ∨ f x = 1})
        (Classical.propDecidable _) (0 : Fin 3)
        (@ite _ (x ∈ ⋃₀ boolInterval {x | f x = 0} {x | f x = 0 ∨ f x = 1})
          (Classical.propDecidable _) 1 2)) = f := by
  classical
  have hsub : {x | f x = 0} ⊆ {x | f x = 0 ∨ f x = 1} := fun _ hx ↦ Or.inl hx
  rw [sInter_boolInterval hsub, sUnion_boolInterval hsub]
  ext x
  simp only [mem_ofPred_eq]
  have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hcases (f x) with h | h | h <;> simp [h]

/-- Canonical equivalence between Boolean intervals on `E` and functions `E → Fin 3`, sending
`B = [U, V]` to the ternary indicator mapping `U` to `0`, `V \ U` to `1`, and `Vᶜ` to `2`. -/
noncomputable def boolIntervalEquivFunFin3 (E : Type*) :
    {B : Set (Set E) // IsBooleanInterval B} ≃ (E → Fin 3) where
  toFun B x :=
    @ite _ (x ∈ ⋂₀ B.val) (Classical.propDecidable _) 0
      (@ite _ (x ∈ ⋃₀ B.val) (Classical.propDecidable _) 1 2)
  invFun f := ⟨boolInterval {x | f x = 0} {x | f x = 0 ∨ f x = 1},
    isBooleanInterval_boolInterval fun _ hx ↦ Or.inl hx⟩
  left_inv B := Subtype.ext (boolIntervalEquivFunFin3_left_inv B)
  right_inv f := boolIntervalEquivFunFin3_right_inv f

/-- Definitional equality for `Set.boolIntervalEquivFunFin3`. -/
theorem boolIntervalEquivFunFin3_def (E : Type*)
    (B : {B : Set (Set E) // IsBooleanInterval B}) :
    boolIntervalEquivFunFin3 E B = fun x ↦
      @ite _ (x ∈ ⋂₀ B.val) (Classical.propDecidable _) 0
        (@ite _ (x ∈ ⋃₀ B.val) (Classical.propDecidable _) 1 2) := by rfl

/-- Pointwise evaluation of `Set.boolIntervalEquivFunFin3`. -/
@[simp, grind =]
theorem boolIntervalEquivFunFin3_apply (E : Type*)
    (B : {B : Set (Set E) // IsBooleanInterval B}) (x : E)
    [Decidable (x ∈ ⋂₀ B.val)] [Decidable (x ∈ ⋃₀ B.val)] :
    boolIntervalEquivFunFin3 E B x =
      if x ∈ ⋂₀ B.val then 0 else if x ∈ ⋃₀ B.val then 1 else 2 := by
  rw [boolIntervalEquivFunFin3_def]
  dsimp only
  split_ifs <;> simp_all

/-- The ternary indicator of a Boolean interval takes value `0` iff `x ∈ ⋂₀ B`. -/
theorem boolIntervalEquivFunFin3_apply_eq_zero_iff {E : Type*}
    (B : {B : Set (Set E) // IsBooleanInterval B}) (x : E) :
    boolIntervalEquivFunFin3 E B x = 0 ↔ x ∈ ⋂₀ B.val := by
  classical
  rw [boolIntervalEquivFunFin3_apply]
  split_ifs with hx1 hx2 <;> simp [hx1]

/-- The ternary indicator of a Boolean interval takes value `1` iff `x ∉ ⋂₀ B` and `x ∈ ⋃₀ B`. -/
theorem boolIntervalEquivFunFin3_apply_eq_one_iff {E : Type*}
    (B : {B : Set (Set E) // IsBooleanInterval B}) (x : E) :
    boolIntervalEquivFunFin3 E B x = 1 ↔ x ∉ ⋂₀ B.val ∧ x ∈ ⋃₀ B.val := by
  classical
  rw [boolIntervalEquivFunFin3_apply]
  split_ifs <;> simp_all

/-- The ternary indicator of a Boolean interval takes value `2` iff `x ∉ ⋃₀ B`. -/
theorem boolIntervalEquivFunFin3_apply_eq_two_iff {E : Type*}
    (B : {B : Set (Set E) // IsBooleanInterval B}) (x : E) :
    boolIntervalEquivFunFin3 E B x = 2 ↔ x ∉ ⋃₀ B.val := by
  classical
  rw [boolIntervalEquivFunFin3_apply]
  split_ifs with hx1 hx2
  · simp [show x ∈ ⋃₀ B.val from B.property.sInter_subset_sUnion hx1]
  · simp [hx2]
  · simp [hx2]

/-- Inverse evaluation of `Set.boolIntervalEquivFunFin3`. -/
@[simp, grind =]
theorem boolIntervalEquivFunFin3_symm_apply (E : Type*) (f : E → Fin 3) :
    ((boolIntervalEquivFunFin3 E).symm f).val =
      boolInterval {x | f x = 0} {x | f x = 0 ∨ f x = 1} := by rfl

end Enumeration

section EnumerationCard

/-- There are `3 ^ Fintype.card E` Boolean intervals on a finite ground type `E` (in `Nat.card`).
-/
theorem natCard_isBooleanInterval_eq_three_pow (E : Type*) [Fintype E] :
    Nat.card {B : Set (Set E) // IsBooleanInterval B} = 3 ^ Fintype.card E := by
  classical
  rw [Nat.card_congr (boolIntervalEquivFunFin3 E), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- There are `3 ^ Fintype.card E` Boolean intervals on a finite ground type `E` (in
`Fintype.card`). -/
theorem card_isBooleanInterval_eq_three_pow (E : Type*) [Fintype E]
    [Fintype {B : Set (Set E) // IsBooleanInterval B}] :
    Fintype.card {B : Set (Set E) // IsBooleanInterval B} = 3 ^ Fintype.card E := by
  classical
  rw [Fintype.card_congr (boolIntervalEquivFunFin3 E), Fintype.card_fun, Fintype.card_fin]

end EnumerationCard

/-! ### Boolean Interval Partitions and Block Endpoint Selectors -/

section BooleanIntervalPartition

variable {E : Type*}

/-- A collection `P : Set (Set (Set E))` is a *Boolean interval partition* of `Set E` if every
block `B ∈ P` is a Boolean interval, `P` is pairwise disjoint, and `⋃₀ P = Set.univ`. -/
def IsBooleanIntervalPartition (P : Set (Set (Set E))) : Prop :=
  (∀ B ∈ P, IsBooleanInterval B) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

/-- Definitional equality for `Set.IsBooleanIntervalPartition`. -/
theorem isBooleanIntervalPartition_def (P : Set (Set (Set E))) :
    IsBooleanIntervalPartition P =
      ((∀ B ∈ P, IsBooleanInterval B) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ) := by rfl

/-- Logical characterization of `Set.IsBooleanIntervalPartition`. -/
@[grind =]
theorem isBooleanIntervalPartition_iff {P : Set (Set (Set E))} :
    IsBooleanIntervalPartition P ↔
      (∀ B ∈ P, IsBooleanInterval B) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ := by
  rw [isBooleanIntervalPartition_def]

/-- Every block of a Boolean interval partition is a Boolean interval. -/
theorem IsBooleanIntervalPartition.isBooleanInterval {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) {B : Set (Set E)} (hB : B ∈ P) :
    IsBooleanInterval B :=
  (isBooleanIntervalPartition_iff.mp hP).1 B hB

/-- The blocks of a Boolean interval partition are pairwise disjoint. -/
theorem IsBooleanIntervalPartition.pairwiseDisjoint {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) : P.PairwiseDisjoint id :=
  (isBooleanIntervalPartition_iff.mp hP).2.1

/-- The blocks of a Boolean interval partition cover `Set.univ`. -/
theorem IsBooleanIntervalPartition.sUnion_eq {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) : ⋃₀ P = Set.univ :=
  (isBooleanIntervalPartition_iff.mp hP).2.2

/-- In a Boolean interval partition `P`, every `F : Set E` belongs to a unique block `B ∈ P`. -/
theorem existsUnique_mem_of_isBooleanIntervalPartition {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) (F : Set E) : ∃! B, B ∈ P ∧ F ∈ B := by
  obtain ⟨B, hBP, hFB⟩ := hP.sUnion_eq ▸ mem_univ F
  exact ⟨B, ⟨hBP, hFB⟩, fun B' ⟨hB'P, hFB'⟩ ↦ hP.pairwiseDisjoint.elim_set hB'P hBP F hFB' hFB⟩

/-- The lower endpoint of the block of `P` containing `F : Set E`. -/
def lowerPart (P : Set (Set (Set E))) (F : Set E) : Set E := ⋂₀ (⋃₀ {B ∈ P | F ∈ B})

/-- Definitional equality for `Set.lowerPart`. -/
theorem lowerPart_def (P : Set (Set (Set E))) (F : Set E) :
    lowerPart P F = ⋂₀ (⋃₀ {B ∈ P | F ∈ B}) := by rfl

/-- The upper endpoint of the block of `P` containing `F : Set E`. -/
def upperPart (P : Set (Set (Set E))) (F : Set E) : Set E := ⋃₀ (⋃₀ {B ∈ P | F ∈ B})

/-- Definitional equality for `Set.upperPart`. -/
theorem upperPart_def (P : Set (Set (Set E))) (F : Set E) :
    upperPart P F = ⋃₀ (⋃₀ {B ∈ P | F ∈ B}) := by rfl

private lemma sUnion_blocks_containing_eq {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) {B : Set (Set E)} {F : Set E}
    (hB : B ∈ P) (hFB : F ∈ B) : ⋃₀ {B' ∈ P | F ∈ B'} = B := by
  ext G
  simp only [mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨B', ⟨hB'P, hFB'⟩, hGB'⟩ ↦
      (hP.pairwiseDisjoint.elim_set hB'P hB F hFB' hFB) ▸ hGB',
    fun hGB ↦ ⟨B, ⟨hB, hFB⟩, hGB⟩⟩

/-- In a Boolean interval partition `P`, `lowerPart P F ⊆ F`. -/
theorem IsBooleanIntervalPartition.lowerPart_subset {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) (F : Set E) : lowerPart P F ⊆ F := by
  obtain ⟨B, ⟨hBP, hFB⟩, -⟩ := existsUnique_mem_of_isBooleanIntervalPartition hP F
  rw [lowerPart_def, sUnion_blocks_containing_eq hP hBP hFB]
  exact sInter_subset_of_mem hFB

/-- In a Boolean interval partition `P`, `F ⊆ upperPart P F`. -/
theorem IsBooleanIntervalPartition.subset_upperPart {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) (F : Set E) : F ⊆ upperPart P F := by
  obtain ⟨B, ⟨hBP, hFB⟩, -⟩ := existsUnique_mem_of_isBooleanIntervalPartition hP F
  rw [upperPart_def, sUnion_blocks_containing_eq hP hBP hFB]
  exact subset_sUnion_of_mem hFB

/-- In a Boolean interval partition `P`, `lowerPart P F ⊆ upperPart P F`. -/
theorem IsBooleanIntervalPartition.lowerPart_subset_upperPart {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) (F : Set E) : lowerPart P F ⊆ upperPart P F :=
  (hP.lowerPart_subset F).trans (hP.subset_upperPart F)

/-- In a Boolean interval partition `P`, the unique block containing `F` is
`boolInterval (lowerPart P F) (upperPart P F)`. -/
theorem IsBooleanIntervalPartition.boolInterval_lowerPart_upperPart_mem {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) (F : Set E) :
    boolInterval (lowerPart P F) (upperPart P F) ∈ P := by
  obtain ⟨B, ⟨hBP, hFB⟩, -⟩ := existsUnique_mem_of_isBooleanIntervalPartition hP F
  rw [lowerPart_def, upperPart_def, sUnion_blocks_containing_eq hP hBP hFB,
    (hP.isBooleanInterval hBP).eq_boolInterval]
  exact hBP

/-- If `F` lies in `B = boolInterval U V ∈ P` (`U ⊆ V`), then `lowerPart P F = U`. -/
theorem IsBooleanIntervalPartition.lowerPart_eq_of_mem {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) {B : Set (Set E)} (hB : B ∈ P) {U V : Set E}
    (hUV : U ⊆ V) (hBeq : B = boolInterval U V) {F : Set E} (hFB : F ∈ B) :
    lowerPart P F = U := by
  rw [lowerPart_def, sUnion_blocks_containing_eq hP hB hFB, hBeq, sInter_boolInterval hUV]

/-- If `F` lies in `B = boolInterval U V ∈ P` (`U ⊆ V`), then `upperPart P F = V`. -/
theorem IsBooleanIntervalPartition.upperPart_eq_of_mem {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) {B : Set (Set E)} (hB : B ∈ P) {U V : Set E}
    (hUV : U ⊆ V) (hBeq : B = boolInterval U V) {F : Set E} (hFB : F ∈ B) :
    upperPart P F = V := by
  rw [upperPart_def, sUnion_blocks_containing_eq hP hB hFB, hBeq, sUnion_boolInterval hUV]

/-- Membership in `boolInterval (lowerPart P F) (upperPart P F)` holds iff `F` and `G` lie in the
same block of `P`. -/
theorem IsBooleanIntervalPartition.mem_boolInterval_lowerPart_upperPart_iff
    {P : Set (Set (Set E))} (hP : IsBooleanIntervalPartition P) {F G : Set E} :
    G ∈ boolInterval (lowerPart P F) (upperPart P F) ↔ ∃ B ∈ P, F ∈ B ∧ G ∈ B := by
  obtain ⟨B, ⟨hBP, hFB⟩, -⟩ := existsUnique_mem_of_isBooleanIntervalPartition hP F
  rw [lowerPart_def, upperPart_def, sUnion_blocks_containing_eq hP hBP hFB,
    (hP.isBooleanInterval hBP).eq_boolInterval]
  exact ⟨fun hG ↦ ⟨B, hBP, hFB, hG⟩,
    fun ⟨B', hB'P, hFB', hGB'⟩ ↦ (hP.pairwiseDisjoint.elim_set hB'P hBP F hFB' hFB) ▸ hGB'⟩

/-- Every `G` in the block of `F` shares the same lower endpoint `lowerPart P G = lowerPart P F`. -/
theorem IsBooleanIntervalPartition.lowerPart_eq_of_mem_lowerPart_upperPart
    {P : Set (Set (Set E))} (hP : IsBooleanIntervalPartition P) {F G : Set E}
    (hG : G ∈ boolInterval (lowerPart P F) (upperPart P F)) :
    lowerPart P G = lowerPart P F :=
  hP.lowerPart_eq_of_mem (hP.boolInterval_lowerPart_upperPart_mem F)
    (hP.lowerPart_subset_upperPart F) rfl hG

/-- Every `G` in the block of `F` shares the same upper endpoint `upperPart P G = upperPart P F`. -/
theorem IsBooleanIntervalPartition.upperPart_eq_of_mem_lowerPart_upperPart
    {P : Set (Set (Set E))} (hP : IsBooleanIntervalPartition P) {F G : Set E}
    (hG : G ∈ boolInterval (lowerPart P F) (upperPart P F)) :
    upperPart P G = upperPart P F :=
  hP.upperPart_eq_of_mem (hP.boolInterval_lowerPart_upperPart_mem F)
    (hP.lowerPart_subset_upperPart F) rfl hG

/-- The blocks `boolInterval (lowerPart P F) (upperPart P F)` as `F` varies over `Set E` recover
`P`. -/
theorem IsBooleanIntervalPartition.sUnion_range_boolInterval_lowerPart_upperPart
    {P : Set (Set (Set E))} (hP : IsBooleanIntervalPartition P) :
    Set.range (fun F ↦ boolInterval (lowerPart P F) (upperPart P F)) = P := by
  ext B
  refine ⟨?_, fun hBP ↦ ?_⟩
  · rintro ⟨F, rfl⟩
    exact hP.boolInterval_lowerPart_upperPart_mem F
  · obtain ⟨U, V, hUV, rfl⟩ := isBooleanInterval_iff.mp (hP.isBooleanInterval hBP)
    refine ⟨U, ?_⟩
    dsimp only
    rw [hP.lowerPart_eq_of_mem hBP hUV rfl (left_mem_boolInterval hUV),
      hP.upperPart_eq_of_mem hBP hUV rfl (left_mem_boolInterval hUV)]

/-! ### Boolean Interval Equivalence Relations and Cryptomorphism -/

/-- A relation `r : Set E → Set E → Prop` is a *Boolean interval equivalence* if it is an
equivalence relation whose classes satisfy `r U V → U ∩ V ⊆ I → I ⊆ U ∪ V → r U I`. -/
def IsBooleanIntervalEquiv (r : Set E → Set E → Prop) : Prop :=
  Equivalence r ∧ ∀ U V I, r U V → U ∩ V ⊆ I → I ⊆ U ∪ V → r U I

/-- Definitional equality for `Set.IsBooleanIntervalEquiv`. -/
theorem isBooleanIntervalEquiv_def (r : Set E → Set E → Prop) :
    IsBooleanIntervalEquiv r =
      (Equivalence r ∧ ∀ U V I, r U V → U ∩ V ⊆ I → I ⊆ U ∪ V → r U I) := by rfl

/-- Logical characterization of `Set.IsBooleanIntervalEquiv`. -/
@[grind =]
theorem isBooleanIntervalEquiv_iff {r : Set E → Set E → Prop} :
    IsBooleanIntervalEquiv r ↔
      Equivalence r ∧ ∀ U V I, r U V → U ∩ V ⊆ I → I ⊆ U ∪ V → r U I := by
  rw [isBooleanIntervalEquiv_def]

/-- The same-block relation of a Boolean interval partition is a Boolean interval equivalence. -/
theorem IsBooleanIntervalPartition.isBooleanIntervalEquiv {P : Set (Set (Set E))}
    (hP : IsBooleanIntervalPartition P) :
    IsBooleanIntervalEquiv (fun U V ↦ ∃ B ∈ P, U ∈ B ∧ V ∈ B) := by
  rw [isBooleanIntervalEquiv_iff]
  refine ⟨⟨fun U ↦ ?_, fun ⟨B, hB, hU, hV⟩ ↦ ⟨B, hB, hV, hU⟩, ?_⟩, ?_⟩
  · obtain ⟨B, ⟨hB, hU⟩, -⟩ := existsUnique_mem_of_isBooleanIntervalPartition hP U
    exact ⟨B, hB, hU, hU⟩
  · rintro U V W ⟨B₁, hB₁, hU, hV₁⟩ ⟨B₂, hB₂, hV₂, hW⟩
    exact ⟨B₁, hB₁, hU, (hP.pairwiseDisjoint.elim_set hB₁ hB₂ V hV₁ hV₂) ▸ hW⟩
  · rintro U V I ⟨B, hB, hU, hV⟩ hsub1 hsub2
    obtain ⟨A, C, _, rfl⟩ := isBooleanInterval_iff.mp (hP.isBooleanInterval hB)
    rw [mem_boolInterval_iff] at hU hV
    exact ⟨boolInterval A C, hB, mem_boolInterval_iff.mpr hU,
      mem_boolInterval_iff.mpr ⟨(subset_inter hU.1 hV.1).trans hsub1,
        hsub2.trans (union_subset hU.2 hV.2)⟩⟩

private lemma sInter_mem_of_finite_of_inter {B : Set (Set E)} [Finite E]
    (hne : B.Nonempty) (hinter : ∀ ⦃X Y : Set E⦄, X ∈ B → Y ∈ B → X ∩ Y ∈ B) : ⋂₀ B ∈ B := by
  refine Set.Finite.induction_on_subset
    (motive := fun T _ ↦ T.Nonempty → T ⊆ B → ⋂₀ T ∈ B)
    B B.toFinite (fun h _ ↦ (not_nonempty_empty h).elim) ?_ hne Subset.rfl
  intro a t _ _ _ ih _ hatB
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using hatB (mem_insert a ∅)
  · rw [sInter_insert]
    exact hinter (hatB (mem_insert a t)) (ih ht (fun x hx ↦ hatB (mem_insert_of_mem a hx)))

private lemma sUnion_mem_of_finite_of_union {B : Set (Set E)} [Finite E]
    (hne : B.Nonempty) (hunion : ∀ ⦃X Y : Set E⦄, X ∈ B → Y ∈ B → X ∪ Y ∈ B) : ⋃₀ B ∈ B := by
  refine Set.Finite.induction_on_subset
    (motive := fun T _ ↦ T.Nonempty → T ⊆ B → ⋃₀ T ∈ B)
    B B.toFinite (fun h _ ↦ (not_nonempty_empty h).elim) ?_ hne Subset.rfl
  intro a t _ _ _ ih _ hatB
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using hatB (mem_insert a ∅)
  · rw [sUnion_insert]
    exact hunion (hatB (mem_insert a t)) (ih ht (fun x hx ↦ hatB (mem_insert_of_mem a hx)))

/-- On a finite ground type `E`, the equivalence classes of any Boolean interval equivalence form a
Boolean interval partition of `Set E`. -/
theorem IsBooleanIntervalEquiv.isBooleanIntervalPartition [Finite E]
    {r : Set E → Set E → Prop} (hr : IsBooleanIntervalEquiv r) :
    IsBooleanIntervalPartition (Set.range (fun U : Set E ↦ {V : Set E | r U V})) := by
  have hr' := isBooleanIntervalEquiv_iff.mp hr
  rw [isBooleanIntervalPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨U₀, rfl⟩
    let B : Set (Set E) := {V : Set E | r U₀ V}
    have hBne : B.Nonempty := ⟨U₀, hr'.1.refl U₀⟩
    have hU_mem : ⋂₀ B ∈ B := sInter_mem_of_finite_of_inter hBne fun X Y hX hY ↦
      hr'.1.trans hX (hr'.2 X Y (X ∩ Y) (hr'.1.trans (hr'.1.symm hX) hY)
        Subset.rfl (inter_subset_left.trans subset_union_left))
    have hV_mem : ⋃₀ B ∈ B := sUnion_mem_of_finite_of_union hBne fun X Y hX hY ↦
      hr'.1.trans hX (hr'.2 X Y (X ∪ Y) (hr'.1.trans (hr'.1.symm hX) hY)
        (inter_subset_left.trans subset_union_left) Subset.rfl)
    refine isBooleanInterval_iff.mpr ⟨⋂₀ B, ⋃₀ B,
      (sInter_subset_of_mem (hr'.1.refl U₀)).trans (subset_sUnion_of_mem (hr'.1.refl U₀)), ?_⟩
    ext I
    rw [mem_boolInterval_iff]
    refine ⟨fun ⟨hUI, hIV⟩ ↦ ?_,
      fun hIB ↦ ⟨sInter_subset_of_mem hIB, subset_sUnion_of_mem hIB⟩⟩
    exact hr'.1.trans hU_mem (hr'.2 (⋂₀ B) (⋃₀ B) I
      (hr'.1.trans (hr'.1.symm hU_mem) hV_mem) (inter_subset_left.trans hUI)
      (hIV.trans subset_union_right))
  · rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩ hne
    rw [Function.onFun, id, disjoint_left]
    intro W hW₁ hW₂
    apply hne
    ext V
    exact ⟨fun h ↦ hr'.1.trans hW₂ (hr'.1.trans (hr'.1.symm hW₁) h),
      fun h ↦ hr'.1.trans hW₁ (hr'.1.trans (hr'.1.symm hW₂) h)⟩
  · ext U
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
    exact ⟨U, hr'.1.refl U⟩

/-- On a finite ground type `E`, Boolean interval partitions of `Set E` are in canonical bijection
with interval-convex equivalence relations on `Set E`. -/
def booleanIntervalPartitionEquiv [Finite E] :
    {P : Set (Set (Set E)) // IsBooleanIntervalPartition P} ≃
      {r : Set E → Set E → Prop // IsBooleanIntervalEquiv r} where
  toFun P := ⟨fun U V ↦ ∃ B ∈ P.val, U ∈ B ∧ V ∈ B, P.property.isBooleanIntervalEquiv⟩
  invFun r :=
    ⟨Set.range (fun U : Set E ↦ {V : Set E | r.val U V}), r.property.isBooleanIntervalPartition⟩
  left_inv P := by
    ext B
    simp only [mem_range]
    refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun hBP ↦ ?_⟩
    · obtain ⟨B₀, ⟨hB₀P, hUB₀⟩, -⟩ := existsUnique_mem_of_isBooleanIntervalPartition P.property U
      have hBeq : B₀ = B := by
        rw [← hU]; ext V
        exact ⟨fun hVB₀ ↦ ⟨B₀, hB₀P, hUB₀, hVB₀⟩,
          fun ⟨B₁, hB₁P, hUB₁, hVB₁⟩ ↦
            (P.property.pairwiseDisjoint.elim_set hB₁P hB₀P U hUB₁ hUB₀) ▸ hVB₁⟩
      exact hBeq ▸ hB₀P
    · obtain ⟨U, hUB⟩ := (P.property.isBooleanInterval hBP).nonempty
      refine ⟨U, ?_⟩
      ext V
      exact ⟨fun ⟨B', hB'P, hUB', hVB'⟩ ↦
          (P.property.pairwiseDisjoint.elim_set hB'P hBP U hUB' hUB) ▸ hVB',
        fun hVB ↦ ⟨B, hBP, hUB, hVB⟩⟩
  right_inv r := by
    have hr' := isBooleanIntervalEquiv_iff.mp r.property
    ext U V
    refine ⟨fun ⟨B, ⟨W, hW⟩, hU, hV⟩ ↦ ?_,
      fun hUV ↦ ⟨{W | r.val U W}, ⟨U, rfl⟩, hr'.1.refl U, hUV⟩⟩
    rw [← hW] at hU hV
    exact hr'.1.trans (hr'.1.symm hU) hV

/-- Underlying relation of `Set.booleanIntervalPartitionEquiv`. -/
theorem booleanIntervalPartitionEquiv_val_def [Finite E]
    (P : {P : Set (Set (Set E)) // IsBooleanIntervalPartition P}) :
    (booleanIntervalPartitionEquiv P).val = fun U V ↦ ∃ B ∈ P.val, U ∈ B ∧ V ∈ B := by rfl

/-- Forward application of `Set.booleanIntervalPartitionEquiv`. -/
@[simp, grind =]
theorem booleanIntervalPartitionEquiv_apply [Finite E]
    (P : {P : Set (Set (Set E)) // IsBooleanIntervalPartition P}) (U V : Set E) :
    (booleanIntervalPartitionEquiv P).val U V ↔ ∃ B ∈ P.val, U ∈ B ∧ V ∈ B := by
  rw [booleanIntervalPartitionEquiv_val_def]

/-- Inverse application of `Set.booleanIntervalPartitionEquiv`. -/
@[simp, grind =]
theorem booleanIntervalPartitionEquiv_symm_apply [Finite E]
    (r : {r : Set E → Set E → Prop // IsBooleanIntervalEquiv r}) :
    (booleanIntervalPartitionEquiv.symm r).val =
      Set.range (fun U : Set E ↦ {V : Set E | r.val U V}) := by rfl

end BooleanIntervalPartition

/-! ### Concrete `Fin 3` Witnesses -/

section Witnesses

private lemma fin3_subset_eq_cases (F : Set (Fin 3)) :
    F = ∅ ∨ F = {0} ∨ F = {1} ∨ F = {2} ∨
      F = {0, 1} ∨ F = {0, 2} ∨ F = {1, 2} ∨ F = Set.univ := by
  by_cases h0 : (0 : Fin 3) ∈ F <;>
    by_cases h1 : (1 : Fin 3) ∈ F <;>
    by_cases h2 : (2 : Fin 3) ∈ F
  · right; right; right; right; right; right; right
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · left; ext x; fin_cases x <;> simp [h0, h1, h2]

private lemma fin3_forall_iff (P : Fin 3 → Prop) : (∀ x : Fin 3, P x) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ x ↦ by fin_cases x <;> assumption⟩

private lemma boolInterval_fin3_eq_of_cases {U V : Set (Fin 3)} (B : Set (Set (Fin 3)))
    (h : ∀ F, F ∈ boolInterval U V ↔ F ∈ B) : boolInterval U V = B :=
  Set.ext h

/-- The 4-block Boolean interval partition on `Fin 3`:
`{ {∅}, {{0}, {0, 2}}, {{2}}, {{1}, {0, 1}, {1, 2}, Set.univ} }`. -/
def fourBlockPartitionFin3 : Set (Set (Set (Fin 3))) :=
  {{∅}, {{0}, {0, 2}}, {{2}}, {{1}, {0, 1}, {1, 2}, Set.univ}}

/-- Definitional equality for `Set.fourBlockPartitionFin3`. -/
theorem fourBlockPartitionFin3_def :
    fourBlockPartitionFin3 =
      {{∅}, {{0}, {0, 2}}, {{2}}, {{1}, {0, 1}, {1, 2}, Set.univ}} := by rfl

/-- Membership characterization for `Set.fourBlockPartitionFin3`. -/
@[simp, grind =]
theorem mem_fourBlockPartitionFin3_iff {B : Set (Set (Fin 3))} :
    B ∈ fourBlockPartitionFin3 ↔
      B = {∅} ∨ B = {{0}, {0, 2}} ∨ B = {{2}} ∨
        B = {{1}, {0, 1}, {1, 2}, Set.univ} := by
  rw [fourBlockPartitionFin3_def]; exact Iff.rfl

/-- `fourBlockPartitionFin3` is a Boolean interval partition of `Set (Fin 3)`. -/
theorem isBooleanIntervalPartition_fourBlockPartitionFin3 :
    IsBooleanIntervalPartition fourBlockPartitionFin3 := by
  rw [isBooleanIntervalPartition_iff]
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, ?_⟩
  · rw [mem_fourBlockPartitionFin3_iff] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact isBooleanInterval_iff.mpr
        ⟨∅, ∅, Subset.rfl, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨{0}, {0, 2}, fun x hx ↦ by simp_all, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨{2}, {2}, Subset.rfl, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨{1}, Set.univ, subset_univ _, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
  · rw [mem_fourBlockPartitionFin3_iff] at hB₁ hB₂
    rw [Function.onFun, id, disjoint_left]
    intro F hF₁ hF₂
    rcases hB₁ with rfl | rfl | rfl | rfl <;> rcases hB₂ with rfl | rfl | rfl | rfl
    all_goals first
      | exact hne rfl
      | (simp only [mem_insert_iff, mem_singleton_iff] at hF₁ hF₂
         rcases hF₁ with rfl | rfl | rfl | rfl <;>
           simp [Set.ext_iff, fin3_forall_iff] at hF₂)
  · ext F
    simp only [mem_sUnion, mem_fourBlockPartitionFin3_iff, mem_univ, iff_true]
    rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{∅}, Or.inl rfl, by simp⟩
    · exact ⟨{{0}, {0, 2}}, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨{{1}, {0, 1}, {1, 2}, Set.univ}, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
    · exact ⟨{{2}}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨{{1}, {0, 1}, {1, 2}, Set.univ}, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
    · exact ⟨{{0}, {0, 2}}, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨{{1}, {0, 1}, {1, 2}, Set.univ}, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
    · exact ⟨{{1}, {0, 1}, {1, 2}, Set.univ}, Or.inr (Or.inr (Or.inr rfl)), by simp⟩

/-- `fourBlockPartitionFin3` has exactly `4` blocks. -/
theorem ncard_fourBlockPartitionFin3 : fourBlockPartitionFin3.ncard = 4 := by
  have h1 : ({∅} : Set (Set (Fin 3))) ∉
      ({{{0}, {0, 2}}, {{2}}, {{1}, {0, 1}, {1, 2}, Set.univ}} : Set (Set (Set (Fin 3)))) := by
    rintro (h | h | h)
    · have hmem : (∅ : Set (Fin 3)) ∈ ({{0}, {0, 2}} : Set (Set (Fin 3))) := h ▸ rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
    · have hmem : (∅ : Set (Fin 3)) ∈ ({{2}} : Set (Set (Fin 3))) := h ▸ rfl
      simp [Set.ext_iff] at hmem
    · have hmem : (∅ : Set (Fin 3)) ∈ ({{1}, {0, 1}, {1, 2}, Set.univ} : Set (Set (Fin 3))) :=
        h ▸ rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
  have h2 : ({{0}, {0, 2}} : Set (Set (Fin 3))) ∉
      ({{{2}}, {{1}, {0, 1}, {1, 2}, Set.univ}} : Set (Set (Set (Fin 3)))) := by
    rintro (h | h)
    · have hmem : ({0} : Set (Fin 3)) ∈ ({{2}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff] at hmem
    · have hmem : ({0} : Set (Fin 3)) ∈ ({{1}, {0, 1}, {1, 2}, Set.univ} : Set (Set (Fin 3))) :=
        h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
  have h3 : ({{2}} : Set (Set (Fin 3))) ∉
      ({{{1}, {0, 1}, {1, 2}, Set.univ}} : Set (Set (Set (Fin 3)))) := by
    intro h
    have hmem : ({2} : Set (Fin 3)) ∈ ({{1}, {0, 1}, {1, 2}, Set.univ} : Set (Set (Fin 3))) :=
      (mem_singleton_iff.mp h) ▸ rfl
    simp [Set.ext_iff, fin3_forall_iff] at hmem
  rw [fourBlockPartitionFin3_def, ncard_insert_of_notMem h1, ncard_insert_of_notMem h2,
    ncard_insert_of_notMem h3, ncard_singleton]

/-- The 5-block Boolean interval partition on `Fin 3`:
`{ {∅, {0}}, {{2}, {0, 2}}, {{1}, {1, 2}}, {{0, 1}}, {Set.univ} }`. -/
def fiveBlockPartitionFin3 : Set (Set (Set (Fin 3))) :=
  {{∅, {0}}, {{2}, {0, 2}}, {{1}, {1, 2}}, {{0, 1}}, {Set.univ}}

/-- Definitional equality for `Set.fiveBlockPartitionFin3`. -/
theorem fiveBlockPartitionFin3_def :
    fiveBlockPartitionFin3 =
      {{∅, {0}}, {{2}, {0, 2}}, {{1}, {1, 2}}, {{0, 1}}, {Set.univ}} := by rfl

/-- Membership characterization for `Set.fiveBlockPartitionFin3`. -/
@[simp, grind =]
theorem mem_fiveBlockPartitionFin3_iff {B : Set (Set (Fin 3))} :
    B ∈ fiveBlockPartitionFin3 ↔
      B = {∅, {0}} ∨ B = {{2}, {0, 2}} ∨ B = {{1}, {1, 2}} ∨
        B = {{0, 1}} ∨ B = {Set.univ} := by
  rw [fiveBlockPartitionFin3_def]; exact Iff.rfl

/-- `fiveBlockPartitionFin3` is a Boolean interval partition of `Set (Fin 3)`. -/
theorem isBooleanIntervalPartition_fiveBlockPartitionFin3 :
    IsBooleanIntervalPartition fiveBlockPartitionFin3 := by
  rw [isBooleanIntervalPartition_iff]
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, ?_⟩
  · rw [mem_fiveBlockPartitionFin3_iff] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl
    · exact isBooleanInterval_iff.mpr
        ⟨∅, {0}, empty_subset _, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨{2}, {0, 2}, fun x hx ↦ by simp_all, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨{1}, {1, 2}, fun x hx ↦ by simp_all, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨{0, 1}, {0, 1}, Subset.rfl, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
    · exact isBooleanInterval_iff.mpr
        ⟨Set.univ, Set.univ, Subset.rfl, boolInterval_fin3_eq_of_cases _ fun F ↦ by
          rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Set.ext_iff, Set.subset_def, fin3_forall_iff]⟩
  · rw [mem_fiveBlockPartitionFin3_iff] at hB₁ hB₂
    rw [Function.onFun, id, disjoint_left]
    intro F hF₁ hF₂
    rcases hB₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases hB₂ with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hne rfl
      | (simp only [mem_insert_iff, mem_singleton_iff] at hF₁ hF₂
         rcases hF₁ with rfl | rfl <;> simp [Set.ext_iff, fin3_forall_iff] at hF₂)
  · ext F
    simp only [mem_sUnion, mem_fiveBlockPartitionFin3_iff, mem_univ, iff_true]
    rcases fin3_subset_eq_cases F with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{∅, {0}}, Or.inl rfl, by simp⟩
    · exact ⟨{∅, {0}}, Or.inl rfl, by simp⟩
    · exact ⟨{{1}, {1, 2}}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨{{2}, {0, 2}}, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨{{0, 1}}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
    · exact ⟨{{2}, {0, 2}}, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨{{1}, {1, 2}}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨{Set.univ}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩

/-- `fiveBlockPartitionFin3` has exactly `5` blocks. -/
theorem ncard_fiveBlockPartitionFin3 : fiveBlockPartitionFin3.ncard = 5 := by
  have h1 : ({∅, {0}} : Set (Set (Fin 3))) ∉
      ({{{2}, {0, 2}}, {{1}, {1, 2}}, {{0, 1}}, {Set.univ}} : Set (Set (Set (Fin 3)))) := by
    rintro (h | h | h | h)
    · have hmem : (∅ : Set (Fin 3)) ∈ ({{2}, {0, 2}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
    · have hmem : (∅ : Set (Fin 3)) ∈ ({{1}, {1, 2}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
    · have hmem : (∅ : Set (Fin 3)) ∈ ({{0, 1}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
    · have hmem : (∅ : Set (Fin 3)) ∈ ({Set.univ} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff] at hmem
  have h2 : ({{2}, {0, 2}} : Set (Set (Fin 3))) ∉
      ({{{1}, {1, 2}}, {{0, 1}}, {Set.univ}} : Set (Set (Set (Fin 3)))) := by
    rintro (h | h | h)
    · have hmem : ({2} : Set (Fin 3)) ∈ ({{1}, {1, 2}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff] at hmem
    · have hmem : ({2} : Set (Fin 3)) ∈ ({{0, 1}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
    · have hmem : ({2} : Set (Fin 3)) ∈ ({Set.univ} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
  have h3 : ({{1}, {1, 2}} : Set (Set (Fin 3))) ∉
      ({{{0, 1}}, {Set.univ}} : Set (Set (Set (Fin 3)))) := by
    rintro (h | h)
    · have hmem : ({1} : Set (Fin 3)) ∈ ({{0, 1}} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff] at hmem
    · have hmem : ({1} : Set (Fin 3)) ∈ ({Set.univ} : Set (Set (Fin 3))) := h ▸ Or.inl rfl
      simp [Set.ext_iff, fin3_forall_iff] at hmem
  have h4 : ({{0, 1}} : Set (Set (Fin 3))) ∉
      ({{Set.univ}} : Set (Set (Set (Fin 3)))) := by
    intro h
    have hmem : ({0, 1} : Set (Fin 3)) ∈ ({Set.univ} : Set (Set (Fin 3))) :=
      (mem_singleton_iff.mp h) ▸ rfl
    simp [Set.ext_iff, fin3_forall_iff] at hmem
  rw [fiveBlockPartitionFin3_def, ncard_insert_of_notMem h1, ncard_insert_of_notMem h2,
    ncard_insert_of_notMem h3, ncard_insert_of_notMem h4, ncard_singleton]

/-- There are `27` Boolean intervals on `Fin 3`. -/
theorem natCard_isBooleanInterval_fin3 :
    Nat.card {B : Set (Set (Fin 3)) // IsBooleanInterval B} = 27 := by
  rw [natCard_isBooleanInterval_eq_three_pow, Fintype.card_fin]
  rfl

end Witnesses

end Set
