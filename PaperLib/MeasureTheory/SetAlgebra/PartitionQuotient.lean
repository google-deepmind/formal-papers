module

public import PaperLib.MeasureTheory.SetAlgebra.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partition Algebras, Quotient Set Functions, and Refinement Sums

This module builds the finite-partition quotient machinery on top of
`PaperLib.MeasureTheory.SetAlgebra.Basic` for a set algebra `(α, ℬ)` and finite partitions
`P : Finpartition S`:

- **Partition lifting and refinement maps**: `MeasureTheory.partitionLift` sends `A : Set P.parts`
  to the union `⋃ p ∈ A, p.1`, forming an order-preserving Boolean homomorphism into `Set α`
  (`partitionLift_union`, `partitionLift_inter`, `partitionLift_sdiff`, `partitionLift_compl`,
  `partitionLift_subset_iff`, `partitionLift_strictMono`), and `MeasureTheory.partitionRefineMap`
  sends parts of a refinement `Q ≤ P` to their containing parts in `P`.
- **Partition algebras**: `MeasureTheory.partitionAlgebra` (`ℬ_𝒬 = Set.range (partitionLift P)`),
  showing `isSetAlgebra_partitionAlgebra` on `Set.univ`, inclusion in `ℬ` for measurable
  partitions (`partitionAlgebra_subset`), and enlargement under refinement
  (`partitionAlgebra_mono`).
- **Quotient set functions**: `MeasureTheory.partitionQuotient` (`φ / 𝒬`), preserving
  vanishing at `∅`, `MonotoneOn`, `AntitoneOn`, `IsBoundedOn`, `supNormOn` bounds,
  `IsSubmodularOn`, `IsSupermodularOn`, `IsModularOn`, and finitariness of submodularity on set
  algebras (`isSubmodularOn_iff_forall_partitionQuotient`).
- **Refinement sums**: `MeasureTheory.partitionSum` (`∑ A ∈ P.parts, φ A`), finite disjoint
  subadditivity (`le_sum_of_pairwiseDisjoint_of_isSubmodularOn`), refinement monotonicity
  `MeasureTheory.partitionSum_le_of_le`, and exact equality for modular functions
  (`IsModularOn.partitionSum_eq`).

## Main declarations

- `MeasureTheory.partitionLift`, `MeasureTheory.partitionLift_def`,
  `MeasureTheory.partitionLift_mem`, `MeasureTheory.partitionLift_subset_iff`,
  `MeasureTheory.partitionLift_injective`, `MeasureTheory.partitionLift_strictMono`.
- `MeasureTheory.partitionRefineMap`, `MeasureTheory.subset_partitionRefineMap`,
  `MeasureTheory.partitionRefineMap_eq_iff`, `MeasureTheory.partitionRefineMap_surjective`,
  `MeasureTheory.partitionLift_preimage_partitionRefineMap`.
- `MeasureTheory.partitionAlgebra`, `MeasureTheory.partitionAlgebra_def`,
  `MeasureTheory.mem_partitionAlgebra_iff`, `MeasureTheory.isSetAlgebra_partitionAlgebra`,
  `MeasureTheory.partitionAlgebra_subset`, `MeasureTheory.partitionAlgebra_mono`.
- `MeasureTheory.partitionQuotient`, `MeasureTheory.partitionQuotient_def`,
  `MeasureTheory.partitionQuotient_apply`, `MeasureTheory.supNormOn_partitionQuotient_eq`,
  `MeasureTheory.supNormOn_partitionQuotient_le`,
  `MeasureTheory.supNormOn_partitionQuotient_le_of_le`,
  `MeasureTheory.isSubmodularOn_partitionQuotient_iff`,
  `MeasureTheory.exists_isAlgebraPartition_pair`,
  `MeasureTheory.isSubmodularOn_iff_forall_partitionQuotient`.
- `MeasureTheory.partitionSum`, `MeasureTheory.partitionSum_def`,
  `MeasureTheory.le_sum_of_pairwiseDisjoint_of_isSubmodularOn`, `MeasureTheory.le_partitionSum`,
  `MeasureTheory.partitionSum_le_of_le`, `MeasureTheory.IsModularOn.partitionSum_eq`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Finset

namespace MeasureTheory

variable {α : Type*}

/-! ### Partition Lifting and Refinement Maps -/

/-- Union of a subset `A : Set P.parts` of parts of `P : Finpartition S`. -/
def partitionLift {S : Set α} (P : Finpartition S) (A : Set P.parts) : Set α :=
  ⋃ p ∈ A, p.val

/-- Definitional unfolding of `MeasureTheory.partitionLift`. -/
theorem partitionLift_def {S : Set α} (P : Finpartition S) (A : Set P.parts) :
    partitionLift P A = ⋃ p ∈ A, p.val := rfl

@[simp]
theorem partitionLift_empty {S : Set α} (P : Finpartition S) : partitionLift P ∅ = ∅ := by
  simp [partitionLift_def]

@[simp]
theorem partitionLift_singleton {S : Set α} (P : Finpartition S) (p : P.parts) :
    partitionLift P {p} = p.val := by
  simp [partitionLift_def]

@[simp]
theorem partitionLift_univ {S : Set α} (P : Finpartition S) : partitionLift P Set.univ = S := by
  ext x
  simp only [partitionLift_def, Set.mem_iUnion, Set.mem_univ, exists_true_left]
  constructor
  · rintro ⟨p, hxp⟩
    exact P.le p.property hxp
  · intro hx
    have hx' : x ∈ P.parts.sup id := P.sup_parts.symm ▸ hx
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hx'
    obtain ⟨p, hp, hxp⟩ := hx'
    exact ⟨⟨p, hp⟩, hxp⟩

@[simp]
theorem partitionLift_union {S : Set α} (P : Finpartition S) (A B : Set P.parts) :
    partitionLift P (A ∪ B) = partitionLift P A ∪ partitionLift P B := by
  ext x
  simp only [partitionLift_def, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨p, hpA | hpB, hxp⟩
    · exact Or.inl ⟨p, hpA, hxp⟩
    · exact Or.inr ⟨p, hpB, hxp⟩
  · rintro (⟨p, hpA, hxp⟩ | ⟨p, hpB, hxp⟩)
    · exact ⟨p, Or.inl hpA, hxp⟩
    · exact ⟨p, Or.inr hpB, hxp⟩

@[simp]
theorem partitionLift_inter {S : Set α} (P : Finpartition S) (A B : Set P.parts) :
    partitionLift P (A ∩ B) = partitionLift P A ∩ partitionLift P B := by
  ext x
  simp only [partitionLift_def, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨p, ⟨hpA, hpB⟩, hxp⟩
    exact ⟨⟨p, hpA, hxp⟩, ⟨p, hpB, hxp⟩⟩
  · rintro ⟨⟨p, hpA, hxp⟩, ⟨q, hqB, hxq⟩⟩
    have hpq : p = q :=
      Subtype.ext (P.disjoint.elim p.property q.property (Set.not_disjoint_iff.mpr ⟨x, hxp, hxq⟩))
    exact ⟨p, ⟨hpA, hpq ▸ hqB⟩, hxp⟩

@[simp]
theorem partitionLift_sdiff {S : Set α} (P : Finpartition S) (A B : Set P.parts) :
    partitionLift P (A \ B) = partitionLift P A \ partitionLift P B := by
  ext x
  simp only [partitionLift_def, Set.mem_iUnion, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨p, ⟨hpA, hpB⟩, hxp⟩
    refine ⟨⟨p, hpA, hxp⟩, fun ⟨q, hqB, hxq⟩ ↦ ?_⟩
    have hpq : p = q :=
      Subtype.ext (P.disjoint.elim p.property q.property (Set.not_disjoint_iff.mpr ⟨x, hxp, hxq⟩))
    exact hpB (hpq ▸ hqB)
  · rintro ⟨⟨p, hpA, hxp⟩, hnot⟩
    exact ⟨p, ⟨hpA, fun hpB ↦ hnot ⟨p, hpB, hxp⟩⟩, hxp⟩

@[simp]
theorem partitionLift_compl (P : Finpartition (Set.univ : Set α)) (A : Set P.parts) :
    partitionLift P Aᶜ = (partitionLift P A)ᶜ := by
  rw [Set.compl_eq_univ_sdiff, partitionLift_sdiff, partitionLift_univ,
    ← Set.compl_eq_univ_sdiff]

/-- Subset monotonicity equivalence for `MeasureTheory.partitionLift`. -/
@[simp]
theorem partitionLift_subset_iff {S : Set α} (P : Finpartition S) {A B : Set P.parts} :
    partitionLift P A ⊆ partitionLift P B ↔ A ⊆ B := by
  constructor
  · intro h p hpA
    have hpne : p.val ≠ ∅ := P.ne_bot p.property
    obtain ⟨x, hxp⟩ := Set.ne_empty_iff_nonempty.mp hpne
    have hxB : x ∈ partitionLift P B := h (Set.mem_iUnion₂.mpr ⟨p, hpA, hxp⟩)
    obtain ⟨q, hqB, hxq⟩ := Set.mem_iUnion₂.mp hxB
    have hpq : p = q :=
      Subtype.ext (P.disjoint.elim p.property q.property (Set.not_disjoint_iff.mpr ⟨x, hxp, hxq⟩))
    exact hpq ▸ hqB
  · intro h x hx
    obtain ⟨p, hpA, hxp⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨p, h hpA, hxp⟩

/-- Equality equivalence for `MeasureTheory.partitionLift`. -/
@[simp]
theorem partitionLift_inj {S : Set α} (P : Finpartition S) {A B : Set P.parts} :
    partitionLift P A = partitionLift P B ↔ A = B :=
  ⟨fun h ↦ Set.Subset.antisymm
      ((partitionLift_subset_iff P).mp h.subset)
      ((partitionLift_subset_iff P).mp h.superset),
   congrArg (partitionLift P)⟩

/-- `MeasureTheory.partitionLift P` is injective. -/
theorem partitionLift_injective {S : Set α} (P : Finpartition S) :
    Function.Injective (partitionLift P) := fun _ _ h ↦ (partitionLift_inj P).mp h

/-- `MeasureTheory.partitionLift P` is strictly monotone. -/
theorem partitionLift_strictMono {S : Set α} (P : Finpartition S) :
    StrictMono (partitionLift P) := fun _ _ h ↦
  ssubset_iff_subset_ne.mpr
    ⟨(partitionLift_subset_iff P).mpr h.subset,
      fun heq ↦ h.ne ((partitionLift_inj P).mp heq)⟩

/-- `MeasureTheory.partitionLift P` is monotone. -/
theorem partitionLift_mono {S : Set α} (P : Finpartition S) :
    Monotone (partitionLift P) :=
  (partitionLift_strictMono P).monotone

/-- Every `partitionLift P A` of a measurable partition belongs to `ℬ` when `ℬ` is a set
algebra. -/
theorem partitionLift_mem {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) (A : Set P.parts) :
    partitionLift P A ∈ ℬ := by
  classical
  have hfin : A.Finite := Set.toFinite A
  have heq : partitionLift P A = ⋃ p ∈ hfin.toFinset, p.val := by
    ext x
    simp [partitionLift_def]
  rw [heq]
  exact hℬ.biUnion_mem _ fun p _ ↦ hP.mem p.property

/-- Maps each part `q` of a refinement `Q ≤ P` to the unique part of `P` containing it. -/
noncomputable def partitionRefineMap {S : Set α} {Q P : Finpartition S} (hQP : Q ≤ P)
    (q : Q.parts) : P.parts :=
  ⟨(hQP q.property).choose, (hQP q.property).choose_spec.1⟩

/-- Each fine part is contained in its image under `MeasureTheory.partitionRefineMap`. -/
theorem subset_partitionRefineMap {S : Set α} {Q P : Finpartition S} (hQP : Q ≤ P)
    (q : Q.parts) : q.val ⊆ (partitionRefineMap hQP q).val :=
  (hQP q.property).choose_spec.2

/-- `partitionRefineMap hQP q = p` iff `q.1 ⊆ p.1`. -/
@[simp]
theorem partitionRefineMap_eq_iff {S : Set α} {Q P : Finpartition S} (hQP : Q ≤ P)
    {q : Q.parts} {p : P.parts} :
    partitionRefineMap hQP q = p ↔ q.val ⊆ p.val := by
  refine ⟨fun h ↦ h ▸ subset_partitionRefineMap hQP q, fun hqp ↦ Subtype.ext ?_⟩
  exact P.disjoint.elim (partitionRefineMap hQP q).property p.property <|
    let ⟨x, hxq⟩ := Set.ne_empty_iff_nonempty.mp (Q.ne_bot q.property)
    Set.not_disjoint_iff.mpr ⟨x, subset_partitionRefineMap hQP q hxq, hqp hxq⟩

/-- `MeasureTheory.partitionRefineMap` is surjective whenever `Q ≤ P`. -/
theorem partitionRefineMap_surjective {S : Set α} {Q P : Finpartition S} (hQP : Q ≤ P) :
    Function.Surjective (partitionRefineMap hQP) := fun p ↦ by
  obtain ⟨q, hq, hqp⟩ := Finpartition.exists_le_of_le hQP p.property
  exact ⟨⟨q, hq⟩, (partitionRefineMap_eq_iff hQP).mpr hqp⟩

/-- Pulling back `A : Set P.parts` along `partitionRefineMap` preserves `partitionLift`. -/
theorem partitionLift_preimage_partitionRefineMap {S : Set α} {Q P : Finpartition S}
    (hQP : Q ≤ P) (A : Set P.parts) :
    partitionLift Q (partitionRefineMap hQP ⁻¹' A) = partitionLift P A := by
  ext x
  simp only [partitionLift_def, Set.mem_iUnion, Set.mem_preimage, exists_prop]
  constructor
  · rintro ⟨q, hq, hxq⟩
    exact ⟨partitionRefineMap hQP q, hq, subset_partitionRefineMap hQP q hxq⟩
  · rintro ⟨p, hpA, hxp⟩
    have hxS : x ∈ S := P.le p.property hxp
    rw [← Q.sup_parts, Finset.sup_set_eq_biUnion] at hxS
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hxS
    have hqp : partitionRefineMap hQP ⟨q, hq⟩ = p := by
      rw [partitionRefineMap_eq_iff]
      intro y hy
      have hsub := subset_partitionRefineMap hQP ⟨q, hq⟩
      have hdisj : (partitionRefineMap hQP ⟨q, hq⟩).val = p.val :=
        P.disjoint.elim (partitionRefineMap hQP ⟨q, hq⟩).property p.property
          (Set.not_disjoint_iff.mpr ⟨x, hsub hxq, hxp⟩)
      exact hdisj ▸ hsub hy
    exact ⟨⟨q, hq⟩, hqp ▸ hpA, hxq⟩

/-! ### Partition Algebras -/

/-- The finite algebra `ℬ_𝒬` of unions of parts of `P : Finpartition S`. -/
def partitionAlgebra (S : Set α) (P : Finpartition S) : Set (Set α) :=
  Set.range (partitionLift P)

/-- Definitional unfolding of `MeasureTheory.partitionAlgebra`. -/
theorem partitionAlgebra_def (S : Set α) (P : Finpartition S) :
    partitionAlgebra S P = Set.range (partitionLift P) := rfl

/-- Membership characterization for `MeasureTheory.partitionAlgebra`. -/
@[simp, grind =]
theorem mem_partitionAlgebra_iff {S : Set α} (P : Finpartition S) (X : Set α) :
    X ∈ partitionAlgebra S P ↔ ∃ A : Set P.parts, partitionLift P A = X := Iff.rfl

/-- `∅` belongs to every partition algebra. -/
theorem empty_mem_partitionAlgebra {S : Set α} (P : Finpartition S) :
    ∅ ∈ partitionAlgebra S P :=
  ⟨∅, partitionLift_empty P⟩

/-- `S` belongs to `partitionAlgebra S P`. -/
theorem self_mem_partitionAlgebra {S : Set α} (P : Finpartition S) :
    S ∈ partitionAlgebra S P :=
  ⟨Set.univ, partitionLift_univ P⟩

/-- `partitionAlgebra S P` is closed under binary union. -/
theorem union_mem_partitionAlgebra {S : Set α} (P : Finpartition S) {X Y : Set α}
    (hX : X ∈ partitionAlgebra S P) (hY : Y ∈ partitionAlgebra S P) :
    X ∪ Y ∈ partitionAlgebra S P := by
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨B, rfl⟩ := hY
  exact ⟨A ∪ B, partitionLift_union P A B⟩

/-- `partitionAlgebra S P` is closed under binary intersection. -/
theorem inter_mem_partitionAlgebra {S : Set α} (P : Finpartition S) {X Y : Set α}
    (hX : X ∈ partitionAlgebra S P) (hY : Y ∈ partitionAlgebra S P) :
    X ∩ Y ∈ partitionAlgebra S P := by
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨B, rfl⟩ := hY
  exact ⟨A ∩ B, partitionLift_inter P A B⟩

/-- `partitionAlgebra S P` is closed under set difference. -/
theorem sdiff_mem_partitionAlgebra {S : Set α} (P : Finpartition S) {X Y : Set α}
    (hX : X ∈ partitionAlgebra S P) (hY : Y ∈ partitionAlgebra S P) :
    X \ Y ∈ partitionAlgebra S P := by
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨B, rfl⟩ := hY
  exact ⟨A \ B, partitionLift_sdiff P A B⟩

/-- Every part of `P` belongs to `partitionAlgebra S P`. -/
theorem parts_subset_partitionAlgebra {S : Set α} (P : Finpartition S) :
    (P.parts : Set (Set α)) ⊆ partitionAlgebra S P := fun p hp ↦
  ⟨{⟨p, hp⟩}, partitionLift_singleton P ⟨p, hp⟩⟩

/-- For a partition `P` of `Set.univ`, `partitionAlgebra Set.univ P` is a set algebra. -/
theorem isSetAlgebra_partitionAlgebra (P : Finpartition (Set.univ : Set α)) :
    IsSetAlgebra (partitionAlgebra Set.univ P) where
  empty_mem := empty_mem_partitionAlgebra P
  compl_mem := by
    rintro _ ⟨A, rfl⟩
    exact ⟨Aᶜ, partitionLift_compl P A⟩
  union_mem _ _ := union_mem_partitionAlgebra P

/-- For a measurable partition `P`, `partitionAlgebra S P ⊆ ℬ`. -/
theorem partitionAlgebra_subset {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) :
    partitionAlgebra S P ⊆ ℬ := by
  rintro _ ⟨A, rfl⟩
  exact partitionLift_mem hℬ hP A

/-- Refining a partition enlarges its partition algebra: `Q ≤ P → partitionAlgebra S P ⊆ ...`. -/
theorem partitionAlgebra_mono {S : Set α} {Q P : Finpartition S} (hQP : Q ≤ P) :
    partitionAlgebra S P ⊆ partitionAlgebra S Q := by
  rintro _ ⟨A, rfl⟩
  exact ⟨partitionRefineMap hQP ⁻¹' A, partitionLift_preimage_partitionRefineMap hQP A⟩

/-! ### Quotient Set Functions and Finitary Equivalences -/

/-- The quotient set function `φ / 𝒬` induced by `P : Finpartition S` on `Set P.parts`. -/
def partitionQuotient {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) (A : Set P.parts) : ℝ :=
  φ (partitionLift P A)

/-- Definitional unfolding of `MeasureTheory.partitionQuotient`. -/
theorem partitionQuotient_def {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    partitionQuotient P φ = fun A ↦ φ (partitionLift P A) := rfl

/-- Evaluation formula for `MeasureTheory.partitionQuotient`. -/
@[simp, grind =]
theorem partitionQuotient_apply {S : Set α} (P : Finpartition S) (φ : Set α → ℝ)
    (A : Set P.parts) : partitionQuotient P φ A = φ (partitionLift P A) := rfl

/-- `partitionQuotient P φ` vanishes at `∅` whenever `φ ∅ = 0`. -/
theorem partitionQuotient_empty {S : Set α} (P : Finpartition S) {φ : Set α → ℝ}
    (h0 : φ ∅ = 0) : partitionQuotient P φ ∅ = 0 := by
  simp [h0]

/-- `partitionQuotient P φ Set.univ` equals `φ S`. -/
theorem partitionQuotient_univ {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    partitionQuotient P φ Set.univ = φ S := by
  simp

/-- `partitionQuotient P` commutes with pointwise negation. -/
theorem partitionQuotient_neg {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    partitionQuotient P (-φ) = -partitionQuotient P φ := rfl

/-- `partitionQuotient P` commutes with pointwise addition. -/
theorem partitionQuotient_add {S : Set α} (P : Finpartition S) (φ ψ : Set α → ℝ) :
    partitionQuotient P (φ + ψ) = partitionQuotient P φ + partitionQuotient P ψ := rfl

/-- `partitionQuotient P` commutes with pointwise subtraction. -/
theorem partitionQuotient_sub {S : Set α} (P : Finpartition S) (φ ψ : Set α → ℝ) :
    partitionQuotient P (φ - ψ) = partitionQuotient P φ - partitionQuotient P ψ := rfl

/-- `partitionQuotient P` commutes with scalar multiplication. -/
theorem partitionQuotient_smul {S : Set α} (P : Finpartition S) (c : ℝ) (φ : Set α → ℝ) :
    partitionQuotient P (c • φ) = c • partitionQuotient P φ := rfl

/-- Pullback along a refinement `Q ≤ P` expresses `partitionQuotient P φ` inside
`partitionQuotient Q φ`. -/
theorem partitionQuotient_eq_of_le {S : Set α} {Q P : Finpartition S} (hQP : Q ≤ P)
    (φ : Set α → ℝ) (A : Set P.parts) :
    partitionQuotient P φ A = partitionQuotient Q φ (partitionRefineMap hQP ⁻¹' A) := by
  simp [partitionLift_preimage_partitionRefineMap]

/-- `partitionQuotient P φ` is monotone iff `φ` is monotone on `partitionAlgebra S P`. -/
theorem monotoneOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    MonotoneOn (partitionQuotient P φ) Set.univ ↔ MonotoneOn φ (partitionAlgebra S P) := by
  constructor
  · rintro h _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hAB
    exact h (Set.mem_univ A) (Set.mem_univ B) ((partitionLift_subset_iff P).mp hAB)
  · intro h A _ B _ hAB
    exact h ⟨A, rfl⟩ ⟨B, rfl⟩ ((partitionLift_subset_iff P).mpr hAB)

/-- Pulling back a monotone function along a measurable partition yields a monotone quotient. -/
theorem MonotoneOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hmono : MonotoneOn φ ℬ) : MonotoneOn (partitionQuotient P φ) Set.univ :=
  (monotoneOn_partitionQuotient_iff P φ).mpr
    (hmono.mono (partitionAlgebra_subset hℬ hP))

/-- `partitionQuotient P φ` is antitone iff `φ` is antitone on `partitionAlgebra S P`. -/
theorem antitoneOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    AntitoneOn (partitionQuotient P φ) Set.univ ↔ AntitoneOn φ (partitionAlgebra S P) := by
  constructor
  · rintro h _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hAB
    exact h (Set.mem_univ A) (Set.mem_univ B) ((partitionLift_subset_iff P).mp hAB)
  · intro h A _ B _ hAB
    exact h ⟨A, rfl⟩ ⟨B, rfl⟩ ((partitionLift_subset_iff P).mpr hAB)

/-- Pulling back an antitone function along a measurable partition yields an antitone quotient. -/
theorem AntitoneOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hanti : AntitoneOn φ ℬ) : AntitoneOn (partitionQuotient P φ) Set.univ :=
  (antitoneOn_partitionQuotient_iff P φ).mpr
    (hanti.mono (partitionAlgebra_subset hℬ hP))

/-- Boundedness equivalence between `partitionQuotient P φ` and `φ` on `partitionAlgebra S P`. -/
theorem isBoundedOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    IsBoundedOn Set.univ (partitionQuotient P φ) ↔ IsBoundedOn (partitionAlgebra S P) φ := by
  rw [isBoundedOn_iff, isBoundedOn_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by rintro _ ⟨A, rfl⟩; exact hb A (Set.mem_univ A)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun A _ ↦ hb _ ⟨A, rfl⟩⟩

/-- Pulling back a bounded set function along a measurable partition yields a bounded quotient. -/
theorem IsBoundedOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hbdd : IsBoundedOn ℬ φ) : IsBoundedOn Set.univ (partitionQuotient P φ) :=
  (isBoundedOn_partitionQuotient_iff P φ).mpr (hbdd.mono (partitionAlgebra_subset hℬ hP))

/-- Exact equality between `supNormOn Set.univ (partitionQuotient P φ)` and
`supNormOn (partitionAlgebra S P) φ`. -/
theorem supNormOn_partitionQuotient_eq {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    supNormOn Set.univ (partitionQuotient P φ) = supNormOn (partitionAlgebra S P) φ := by
  have himg : (fun A : Set P.parts ↦ |partitionQuotient P φ A|) '' Set.univ =
      (fun X : Set α ↦ |φ X|) '' partitionAlgebra S P := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, mem_partitionAlgebra_iff,
      partitionQuotient_apply]
    exact ⟨fun ⟨A, hA⟩ ↦ ⟨partitionLift P A, ⟨A, rfl⟩, hA⟩,
      fun ⟨_, ⟨A, rfl⟩, hA⟩ ↦ ⟨A, hA⟩⟩
  rw [supNormOn_def, supNormOn_def, himg]

/-- The quotient sup-norm is bounded above by the ambient sup-norm for measurable partitions. -/
theorem supNormOn_partitionQuotient_le {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hbdd : IsBoundedOn ℬ φ) :
    supNormOn Set.univ (partitionQuotient P φ) ≤ supNormOn ℬ φ := by
  rw [supNormOn_partitionQuotient_eq]
  exact supNormOn_mono (partitionAlgebra_subset hℬ hP) hbdd

/-- Refining a partition does not decrease the quotient sup-norm. -/
theorem supNormOn_partitionQuotient_le_of_le {S : Set α} {Q P : Finpartition S}
    (hQP : Q ≤ P) {φ : Set α → ℝ} (hbdd : IsBoundedOn Set.univ (partitionQuotient Q φ)) :
    supNormOn Set.univ (partitionQuotient P φ) ≤ supNormOn Set.univ (partitionQuotient Q φ) := by
  rw [supNormOn_partitionQuotient_eq, supNormOn_partitionQuotient_eq]
  exact supNormOn_mono (partitionAlgebra_mono hQP)
    ((isBoundedOn_partitionQuotient_iff Q φ).mp hbdd)

/-- Submodularity equivalence between `partitionQuotient P φ` and `φ` on `partitionAlgebra S P`. -/
theorem isSubmodularOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    IsSubmodularOn Set.univ (partitionQuotient P φ) ↔ IsSubmodularOn (partitionAlgebra S P) φ := by
  rw [isSubmodularOn_iff, isSubmodularOn_iff]
  constructor
  · rintro h _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    simpa only [partitionQuotient_apply, ← partitionLift_union, ← partitionLift_inter] using
      h (Set.mem_univ A) (Set.mem_univ B)
  · intro h A _ B _
    simpa only [partitionQuotient_apply, partitionLift_union, partitionLift_inter] using
      h ⟨A, rfl⟩ ⟨B, rfl⟩

/-- Supermodularity equivalence between `partitionQuotient P φ` and `φ` on
`partitionAlgebra S P`. -/
theorem isSupermodularOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    IsSupermodularOn Set.univ (partitionQuotient P φ) ↔
      IsSupermodularOn (partitionAlgebra S P) φ := by
  rw [← isSubmodularOn_neg_iff, ← partitionQuotient_neg,
    isSubmodularOn_partitionQuotient_iff P (-φ), isSubmodularOn_neg_iff]

/-- Modularity equivalence between `partitionQuotient P φ` and `φ` on `partitionAlgebra S P`. -/
theorem isModularOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    IsModularOn Set.univ (partitionQuotient P φ) ↔ IsModularOn (partitionAlgebra S P) φ := by
  simp only [isModularOn_iff_isSubmodularOn_and_isSupermodularOn,
    isSubmodularOn_partitionQuotient_iff, isSupermodularOn_partitionQuotient_iff]

/-- Pulling back a submodular function along a measurable partition yields a submodular
quotient. -/
theorem IsSubmodularOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) : IsSubmodularOn Set.univ (partitionQuotient P φ) :=
  (isSubmodularOn_partitionQuotient_iff P φ).mpr
    (hsub.mono (partitionAlgebra_subset hℬ hP))

/-- Pulling back a supermodular function along a measurable partition yields a supermodular
quotient. -/
theorem IsSupermodularOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hsup : IsSupermodularOn ℬ φ) : IsSupermodularOn Set.univ (partitionQuotient P φ) :=
  (isSupermodularOn_partitionQuotient_iff P φ).mpr
    (hsup.mono (partitionAlgebra_subset hℬ hP))

/-- Pulling back a modular function along a measurable partition yields a modular quotient. -/
theorem IsModularOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (hmod : IsModularOn ℬ φ) : IsModularOn Set.univ (partitionQuotient P φ) :=
  (isModularOn_partitionQuotient_iff P φ).mpr
    (hmod.mono (partitionAlgebra_subset hℬ hP))

/-- Any two sets `A, B ∈ ℬ` in a set algebra belong to the partition algebra of a finite
measurable partition of `Set.univ`. -/
theorem exists_isAlgebraPartition_pair {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) :
    ∃ P : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ P ∧ A ∈ partitionAlgebra Set.univ P ∧
        B ∈ partitionAlgebra Set.univ P := by
  let Q : Fin 4 → Set α
    | 0 => A ∩ B
    | 1 => A \ B
    | 2 => B \ A
    | 3 => (A ∪ B)ᶜ
  have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint Q := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Q, Function.onFun, Set.disjoint_left]
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin 4)), Q i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · exact ⟨0, hxA, hxB⟩
    · exact ⟨1, hxA, hxB⟩
    · exact ⟨2, hxB, hxA⟩
    · exact ⟨3, by simp [Q, hxA, hxB]⟩
  let P := Finpartition.ofIndexed Finset.univ Q hdisj hcov
  have hP : IsAlgebraPartition ℬ P := by
    refine isAlgebraPartition_ofIndexed Finset.univ Q hdisj hcov fun i _ ↦ ?_
    fin_cases i
    · exact hℬ.inter_mem hA hB
    · exact hℬ.sdiff_mem hA hB
    · exact hℬ.sdiff_mem hB hA
    · exact hℬ.compl_mem (hℬ.union_mem hA hB)
  have hmemQ : ∀ i : Fin 4, Q i ∈ partitionAlgebra Set.univ P := fun i ↦ by
    by_cases hi : Q i = ∅
    · rw [hi]; exact empty_mem_partitionAlgebra P
    · refine parts_subset_partitionAlgebra P ?_
      exact (Finpartition.mem_ofIndexed_parts Finset.univ Q hdisj hcov).mpr
        ⟨hi, i, Finset.mem_univ i, rfl⟩
  have hA_mem : A ∈ partitionAlgebra Set.univ P := by
    have hAu : A = Q 0 ∪ Q 1 := by ext x; simp [Q]
    rw [hAu]
    exact union_mem_partitionAlgebra P (hmemQ 0) (hmemQ 1)
  have hB_mem : B ∈ partitionAlgebra Set.univ P := by
    have hBu : B = Q 0 ∪ Q 2 := by ext x; simp [Q]; tauto
    rw [hBu]
    exact union_mem_partitionAlgebra P (hmemQ 0) (hmemQ 2)
  exact ⟨P, hP, hA_mem, hB_mem⟩

/-- Submodularity on a set algebra `ℬ` is finitary: it holds iff every measurable finite
partition quotient `partitionQuotient P φ` is submodular. -/
theorem isSubmodularOn_iff_forall_partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set α → ℝ) :
    IsSubmodularOn ℬ φ ↔
      ∀ P : Finpartition (Set.univ : Set α),
        IsAlgebraPartition ℬ P → IsSubmodularOn Set.univ (partitionQuotient P φ) := by
  constructor
  · intro h P hP
    exact h.partitionQuotient hℬ hP
  · intro h A hA B hB
    obtain ⟨P, hP, hAP, hBP⟩ := exists_isAlgebraPartition_pair hℬ hA hB
    exact (isSubmodularOn_partitionQuotient_iff P φ).mp (h P hP) hAP hBP

/-! ### Partition Sums and Refinement Monotonicity -/

/-- Sum of `φ` over the parts of a finite partition `P : Finpartition S`. -/
def partitionSum {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) : ℝ :=
  ∑ A ∈ P.parts, φ A

/-- Definitional unfolding of `MeasureTheory.partitionSum`. -/
theorem partitionSum_def {S : Set α} (P : Finpartition S) (φ : Set α → ℝ) :
    partitionSum P φ = ∑ A ∈ P.parts, φ A := rfl

/-- Finite disjoint subadditivity of a submodular function on a set algebra with `φ ∅ = 0`. -/
theorem le_sum_of_pairwiseDisjoint_of_isSubmodularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0)
    (F : Finset (Set α)) (hFℬ : ∀ A ∈ F, A ∈ ℬ)
    (hdisj : (F : Set (Set α)).PairwiseDisjoint id) :
    φ (⋃ A ∈ F, A) ≤ ∑ A ∈ F, φ A := by
  classical
  induction F using Finset.induction with
  | empty =>
    simp [h0]
  | insert B F hBF ih =>
    have hB : B ∈ ℬ := hFℬ B (Finset.mem_insert_self B F)
    have hF : ∀ A ∈ F, A ∈ ℬ := fun A hA ↦ hFℬ A (Finset.mem_insert_of_mem hA)
    have hFdisj : (F : Set (Set α)).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert B F))
    have hUℬ : (⋃ A ∈ F, A) ∈ ℬ := hℬ.biUnion_mem F hF
    have hBU : B ∩ (⋃ A ∈ F, A) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false,
        iff_false, not_and, not_exists]
      intro hxB A hAF hxA
      have hne : B ≠ A := fun h ↦ hBF (h ▸ hAF)
      have hdj := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self B F))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hAF)) hne
      exact Set.disjoint_left.mp hdj hxB hxA
    have hs := hsub hB hUℬ
    rw [hBU, h0, add_zero] at hs
    have hih := ih hF hFdisj
    have huni : (⋃ A ∈ insert B F, A) = B ∪ ⋃ A ∈ F, A := by
      ext x; simp [Finset.mem_insert]
    rw [huni, Finset.sum_insert hBF]
    linarith

/-- For a submodular set function with `φ ∅ = 0`, `φ S ≤ partitionSum P φ`. -/
theorem le_partitionSum {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) {S : Set α} {P : Finpartition S}
    (hP : IsAlgebraPartition ℬ P) : φ S ≤ partitionSum P φ := by
  have hS : (⋃ A ∈ P.parts, A) = S :=
    (Finset.sup_set_eq_biUnion P.parts id).symm.trans P.sup_parts
  rw [partitionSum_def]
  calc φ S = φ (⋃ A ∈ P.parts, A) := by rw [hS]
    _ ≤ ∑ A ∈ P.parts, φ A :=
      le_sum_of_pairwiseDisjoint_of_isSubmodularOn hℬ hsub h0 P.parts (fun _ hA ↦ hP.mem hA)
        P.supIndep.pairwiseDisjoint

/-- Refining a measurable finite partition does not decrease `partitionSum` when `φ` is
submodular on `ℬ` with `φ ∅ = 0`. -/
theorem partitionSum_le_of_le {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) {S : Set α} {Q P : Finpartition S}
    (hQP : Q ≤ P) (hQ : IsAlgebraPartition ℬ Q) :
    partitionSum P φ ≤ partitionSum Q φ := by
  classical
  have hP : IsAlgebraPartition ℬ P := hQ.of_le hℬ hQP
  rw [partitionSum_def, partitionSum_def]
  have hfib : ∑ B ∈ Q.parts, φ B =
      ∑ A ∈ P.parts.attach, ∑ B ∈ Q.parts.attach with partitionRefineMap hQP B = A, φ B.val := by
    have hQatt : ∑ B ∈ Q.parts.attach, φ B.val = ∑ B ∈ Q.parts, φ B :=
      Finset.sum_attach Q.parts (fun B ↦ φ B)
    rw [← hQatt]
    exact (Finset.sum_fiberwise Finset.univ (partitionRefineMap hQP) (fun B ↦ φ B.val)).symm
  rw [hfib, ← Finset.sum_attach P.parts (fun A ↦ φ A)]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  let F : Finset (Set α) :=
    (Q.parts.attach.filter (fun B ↦ partitionRefineMap hQP B = A)).image Subtype.val
  have hFsum : ∑ B ∈ Q.parts.attach with partitionRefineMap hQP B = A, φ B.val = ∑ B ∈ F, φ B := by
    rw [Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)]
  have hFℬ : ∀ B ∈ F, B ∈ ℬ := by
    intro B hB
    rw [Finset.mem_image] at hB
    obtain ⟨B', _, rfl⟩ := hB
    exact hQ.mem B'.property
  have hFdisj : (F : Set (Set α)).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    obtain ⟨b₁, _, rfl⟩ := hB₁
    obtain ⟨b₂, _, rfl⟩ := hB₂
    exact Q.disjoint b₁.property b₂.property hne
  have hUeq : (⋃ B ∈ F, B) = A.val := by
    ext x
    simp only [F, Set.mem_iUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
      true_and, exists_prop]
    constructor
    · rintro ⟨B, ⟨b, hb, rfl⟩, hxB⟩
      have hsubA : b.val ⊆ A.val := (partitionRefineMap_eq_iff hQP).mp hb
      exact hsubA hxB
    · intro hxA
      have hxS : x ∈ S := P.le A.property hxA
      rw [← Q.sup_parts, Finset.sup_set_eq_biUnion] at hxS
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hxS
      refine ⟨B, ⟨⟨B, hB⟩, ?_, rfl⟩, hxB⟩
      rw [partitionRefineMap_eq_iff]
      obtain ⟨A', hA', hBA'⟩ := hQP hB
      have hAA' : A.val = A' :=
        P.disjoint.elim A.property hA' (Set.not_disjoint_iff.mpr ⟨x, hxA, hBA' hxB⟩)
      exact hAA' ▸ hBA'
  rw [hFsum]
  calc φ A.val = φ (⋃ B ∈ F, B) := by rw [hUeq]
    _ ≤ ∑ B ∈ F, φ B := le_sum_of_pairwiseDisjoint_of_isSubmodularOn hℬ hsub h0 F hFℬ hFdisj

/-- A modular function with `φ ∅ = 0` satisfies `partitionSum P φ = φ S` on every measurable
partition `P : Finpartition S`. -/
theorem IsModularOn.partitionSum_eq {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hmod : IsModularOn ℬ φ) (h0 : φ ∅ = 0) {S : Set α} {P : Finpartition S}
    (hP : IsAlgebraPartition ℬ P) : partitionSum P φ = φ S := by
  apply le_antisymm
  · have hneg := le_partitionSum hℬ hmod.neg.isSubmodularOn (by simp [h0]) hP
    simp only [partitionSum_def, Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
    exact hneg
  · exact le_partitionSum hℬ hmod.isSubmodularOn h0 hP

end MeasureTheory
