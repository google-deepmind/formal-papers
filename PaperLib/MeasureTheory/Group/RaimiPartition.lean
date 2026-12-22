module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Measurable Finite Partitions, Raimi Partitions, and Strong Raimi Partitions

This module defines finite indexed measurable partitions (`MeasureTheory.IsMeasurableFinPartition`),
Raimi partitions (`MeasureTheory.IsRaimiPartition`), and strong Raimi partitions
(`MeasureTheory.IsStrongRaimiPartition`) on an arbitrary measurable space equipped with a measure
`μ` and an indexed family of self-maps `R : ι → X → X`.

## Main declarations

- `MeasureTheory.IsMeasurableFinPartition`: finite indexed measurable partitions `E : Fin r → Set X`
  with `isMeasurableFinPartition_def`, `isMeasurableFinPartition_iff`,
  `IsMeasurableFinPartition.measurableSet`, `IsMeasurableFinPartition.pairwise_disjoint`,
  `IsMeasurableFinPartition.disjoint`, `IsMeasurableFinPartition.iUnion_eq`, and
  `IsMeasurableFinPartition.pos_of_nonempty`.
- `MeasureTheory.IsRaimiPartition`: Raimi `r`-partitions with respect to a measure `μ` and map
  family `R : ι → X → X`, with `isRaimiPartition_def`, `isRaimiPartition_iff`,
  `IsRaimiPartition.isMeasurableFinPartition`, `IsRaimiPartition.exists_image_inter_pos`, and
  `IsRaimiPartition.map_measurableEquiv`.
- `MeasureTheory.IsStrongRaimiPartition`: strong single-set Raimi partitions with
  `isStrongRaimiPartition_def`, `isStrongRaimiPartition_iff`,
  `IsStrongRaimiPartition.isMeasurableFinPartition`,
  `IsStrongRaimiPartition.exists_image_inter_pos`, and
  `IsStrongRaimiPartition.isRaimiPartition`.
- `MeasureTheory.isStrongRaimiPartition_single_of_exists_id` and
  `MeasureTheory.not_isRaimiPartition_of_measure_zero`: positive `1`-partition and null-piece
  obstruction witnesses.

## References

* Dung The Tran, *Raimi's theorem for manifolds with circle symmetry*, arXiv:2512.08676 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set

namespace MeasureTheory

/-! ### Finite Indexed Measurable Partitions -/

section MeasurableFinPartition

variable {X : Type*} [MeasurableSpace X]

/-- A finite tuple `E : Fin r → Set X` is a *measurable finite partition* of `X` if each piece
`E i` is measurable, the pieces are pairwise disjoint, and their union equals `Set.univ`. -/
def IsMeasurableFinPartition {r : ℕ} (E : Fin r → Set X) : Prop :=
  (∀ i, MeasurableSet (E i)) ∧ Pairwise (Disjoint on E) ∧ ⋃ i, E i = Set.univ

/-- Equational unfolding of `IsMeasurableFinPartition`. -/
theorem isMeasurableFinPartition_def {r : ℕ} (E : Fin r → Set X) :
    IsMeasurableFinPartition E =
      ((∀ i, MeasurableSet (E i)) ∧ Pairwise (Disjoint on E) ∧ ⋃ i, E i = Set.univ) := by
  with_unfolding_all rfl

/-- Logical characterization of `IsMeasurableFinPartition`. -/
@[simp, grind =]
theorem isMeasurableFinPartition_iff {r : ℕ} {E : Fin r → Set X} :
    IsMeasurableFinPartition E ↔
      (∀ i, MeasurableSet (E i)) ∧ Pairwise (Disjoint on E) ∧ ⋃ i, E i = Set.univ := by
  with_unfolding_all exact Iff.rfl

/-- Every piece of a measurable finite partition is measurable. -/
theorem IsMeasurableFinPartition.measurableSet {r : ℕ} {E : Fin r → Set X}
    (hE : IsMeasurableFinPartition E) (i : Fin r) : MeasurableSet (E i) :=
  (isMeasurableFinPartition_iff.mp hE).1 i

/-- The pieces of a measurable finite partition are pairwise disjoint. -/
theorem IsMeasurableFinPartition.pairwise_disjoint {r : ℕ} {E : Fin r → Set X}
    (hE : IsMeasurableFinPartition E) : Pairwise (Disjoint on E) :=
  (isMeasurableFinPartition_iff.mp hE).2.1

/-- Distinct pieces of a measurable finite partition are disjoint. -/
theorem IsMeasurableFinPartition.disjoint {r : ℕ} {E : Fin r → Set X}
    (hE : IsMeasurableFinPartition E) {i j : Fin r} (hij : i ≠ j) : Disjoint (E i) (E j) :=
  hE.pairwise_disjoint hij

/-- The union of the pieces of a measurable finite partition equals `Set.univ`. -/
theorem IsMeasurableFinPartition.iUnion_eq {r : ℕ} {E : Fin r → Set X}
    (hE : IsMeasurableFinPartition E) : ⋃ i, E i = Set.univ :=
  (isMeasurableFinPartition_iff.mp hE).2.2

/-- Every measurable finite partition of a nonempty measurable space has `0 < r`. -/
theorem IsMeasurableFinPartition.pos_of_nonempty [Nonempty X] {r : ℕ} {E : Fin r → Set X}
    (hE : IsMeasurableFinPartition E) : 0 < r := by
  have hx : Classical.arbitrary X ∈ ⋃ i, E i := by
    rw [hE.iUnion_eq]
    exact Set.mem_univ _
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
  exact i.pos

/-- The single-piece partition `fun _ : Fin 1 ↦ Set.univ` is a measurable finite partition. -/
theorem isMeasurableFinPartition_single :
    IsMeasurableFinPartition (fun _ : Fin 1 ↦ (Set.univ : Set X)) := by
  rw [isMeasurableFinPartition_iff]
  refine ⟨fun _ ↦ MeasurableSet.univ, fun i j hij ↦ ?_, Set.iUnion_const Set.univ⟩
  exact False.elim (hij (Fin.eq_zero i |>.trans (Fin.eq_zero j).symm))

/-- Every measurable set `A` and its complement form a measurable `2`-partition `![A, Aᶜ]`. -/
theorem isMeasurableFinPartition_compl {A : Set X} (hA : MeasurableSet A) :
    IsMeasurableFinPartition ![A, Aᶜ] := by
  rw [isMeasurableFinPartition_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i
    · exact hA
    · exact hA.compl
  · fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact False.elim (hij rfl)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ A
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

end MeasurableFinPartition

/-! ### Raimi Partitions and Strong Raimi Partitions -/

section RaimiPartitions

variable {X ι : Type*} [MeasurableSpace X]

/-- A finite tuple `E : Fin r → Set X` is a *Raimi partition* of `(X, μ)` with respect to a family
of maps `R : ι → X → X` if `E` is a measurable finite partition and for every integer `t ≥ 1` and
every measurable cover `F : Fin t → Set X` of `X`, there exist an index `m₀ : Fin t` and a
parameter `θ₀ : ι` such that `0 < μ (R θ₀ '' F m₀ ∩ E i)` for every `i : Fin r`. -/
def IsRaimiPartition (μ : Measure X) (R : ι → X → X) {r : ℕ} (E : Fin r → Set X) : Prop :=
  IsMeasurableFinPartition E ∧
    ∀ (t : ℕ), 1 ≤ t → ∀ F : Fin t → Set X,
      (∀ m, MeasurableSet (F m)) → (Set.univ ⊆ ⋃ m, F m) →
        ∃ (m₀ : Fin t) (θ₀ : ι), ∀ i, 0 < μ (R θ₀ '' F m₀ ∩ E i)

/-- Equational unfolding of `IsRaimiPartition`. -/
theorem isRaimiPartition_def (μ : Measure X) (R : ι → X → X) {r : ℕ} (E : Fin r → Set X) :
    IsRaimiPartition μ R E =
      (IsMeasurableFinPartition E ∧
        ∀ (t : ℕ), 1 ≤ t → ∀ F : Fin t → Set X,
          (∀ m, MeasurableSet (F m)) → (Set.univ ⊆ ⋃ m, F m) →
            ∃ (m₀ : Fin t) (θ₀ : ι), ∀ i, 0 < μ (R θ₀ '' F m₀ ∩ E i)) := by
  with_unfolding_all rfl

/-- Logical characterization of `IsRaimiPartition`. -/
@[simp, grind =]
theorem isRaimiPartition_iff {μ : Measure X} {R : ι → X → X} {r : ℕ} {E : Fin r → Set X} :
    IsRaimiPartition μ R E ↔
      IsMeasurableFinPartition E ∧
        ∀ (t : ℕ), 1 ≤ t → ∀ F : Fin t → Set X,
          (∀ m, MeasurableSet (F m)) → (Set.univ ⊆ ⋃ m, F m) →
            ∃ (m₀ : Fin t) (θ₀ : ι), ∀ i, 0 < μ (R θ₀ '' F m₀ ∩ E i) := by
  with_unfolding_all exact Iff.rfl

/-- Every Raimi partition is a measurable finite partition. -/
theorem IsRaimiPartition.isMeasurableFinPartition {μ : Measure X} {R : ι → X → X} {r : ℕ}
    {E : Fin r → Set X} (hE : IsRaimiPartition μ R E) : IsMeasurableFinPartition E :=
  (isRaimiPartition_iff.mp hE).1

/-- Elimination principle for `IsRaimiPartition` applied to a finite measurable cover of `X`. -/
theorem IsRaimiPartition.exists_image_inter_pos {μ : Measure X} {R : ι → X → X} {r : ℕ}
    {E : Fin r → Set X} (hE : IsRaimiPartition μ R E) {t : ℕ} (ht : 1 ≤ t) (F : Fin t → Set X)
    (hF_meas : ∀ m, MeasurableSet (F m)) (hF_cov : Set.univ ⊆ ⋃ m, F m) :
    ∃ (m₀ : Fin t) (θ₀ : ι), ∀ i, 0 < μ (R θ₀ '' F m₀ ∩ E i) :=
  (isRaimiPartition_iff.mp hE).2 t ht F hF_meas hF_cov

/-- Transport of a Raimi partition along an equivariant measurable equivalence `e : X ≃ᵐ Y`. -/
theorem IsRaimiPartition.map_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} {R : ι → X → X} {S : ι → Y → Y} (e : X ≃ᵐ Y)
    (he_equiv : ∀ θ x, e (R θ x) = S θ (e x)) {r : ℕ} {E : Fin r → Set X}
    (hE : IsRaimiPartition μ R E) :
    IsRaimiPartition (μ.map e) S (fun i ↦ e '' E i) := by
  rw [isRaimiPartition_iff]
  refine ⟨?_, fun t ht F hF_meas hF_cov ↦ ?_⟩
  · rw [isMeasurableFinPartition_iff]
    refine ⟨fun i ↦ e.measurableEmbedding.measurableSet_image.mpr
        (hE.isMeasurableFinPartition.measurableSet i),
      fun i j hij ↦ ?_, ?_⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      exact Set.disjoint_left.mp (hE.isMeasurableFinPartition.disjoint hij) hx₁
        (e.injective heq ▸ hx₂)
    · ext y
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      have hmem : e.symm y ∈ ⋃ i, E i := by
        rw [hE.isMeasurableFinPartition.iUnion_eq]
        exact Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
  · obtain ⟨m₀, θ₀, hpos⟩ := hE.exists_image_inter_pos ht (fun m ↦ e ⁻¹' F m)
      (fun m ↦ e.measurable (hF_meas m)) (fun x _ ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hF_cov (Set.mem_univ (e x)))
        exact Set.mem_iUnion.mpr ⟨m, hm⟩)
    refine ⟨m₀, θ₀, fun i ↦ ?_⟩
    have hpre_eq : e ⁻¹' (S θ₀ '' F m₀ ∩ e '' E i) = R θ₀ '' (e ⁻¹' F m₀) ∩ E i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, ⟨z, hz, hzx⟩⟩
        refine ⟨⟨e.symm y, by simpa using hy, e.injective ?_⟩, e.injective hzx ▸ hz⟩
        rw [he_equiv, e.apply_symm_apply, hyx]
      · rintro ⟨⟨x', hx', hx'x⟩, hxE⟩
        refine ⟨⟨e x', hx', ?_⟩, ⟨x, hxE, rfl⟩⟩
        rw [← he_equiv, hx'x]
    obtain ⟨t', ht'_sub, ht'_meas, ht'_eq⟩ :=
      exists_measurable_superset (S θ₀ '' F m₀ ∩ e '' E i) (μ := μ.map e)
    have hle : μ (R θ₀ '' (e ⁻¹' F m₀) ∩ E i) ≤ (μ.map e) (S θ₀ '' F m₀ ∩ e '' E i) := by
      calc
        μ (R θ₀ '' (e ⁻¹' F m₀) ∩ E i) = μ (e ⁻¹' (S θ₀ '' F m₀ ∩ e '' E i)) := by rw [hpre_eq]
        _ ≤ μ (e ⁻¹' t') := measure_mono (Set.preimage_mono ht'_sub)
        _ = (μ.map e) t' := (Measure.map_apply e.measurable ht'_meas).symm
        _ = (μ.map e) (S θ₀ '' F m₀ ∩ e '' E i) := ht'_eq
    exact (hpos i).trans_le hle

/-- A finite tuple `E : Fin r → Set X` is a *strong Raimi partition* of `(X, μ)` with respect to a
family of maps `R : ι → X → X` if `E` is a measurable finite partition and for every measurable set
`F ⊆ X` of positive measure `0 < μ F`, there exists a parameter `θ₀ : ι` such that
`0 < μ (R θ₀ '' F ∩ E i)` for every `i : Fin r`. -/
def IsStrongRaimiPartition (μ : Measure X) (R : ι → X → X) {r : ℕ} (E : Fin r → Set X) : Prop :=
  IsMeasurableFinPartition E ∧
    ∀ F : Set X, MeasurableSet F → 0 < μ F → ∃ θ₀ : ι, ∀ i, 0 < μ (R θ₀ '' F ∩ E i)

/-- Equational unfolding of `IsStrongRaimiPartition`. -/
theorem isStrongRaimiPartition_def (μ : Measure X) (R : ι → X → X) {r : ℕ} (E : Fin r → Set X) :
    IsStrongRaimiPartition μ R E =
      (IsMeasurableFinPartition E ∧
        ∀ F : Set X, MeasurableSet F → 0 < μ F → ∃ θ₀ : ι, ∀ i, 0 < μ (R θ₀ '' F ∩ E i)) := by
  with_unfolding_all rfl

/-- Logical characterization of `IsStrongRaimiPartition`. -/
@[simp, grind =]
theorem isStrongRaimiPartition_iff {μ : Measure X} {R : ι → X → X} {r : ℕ} {E : Fin r → Set X} :
    IsStrongRaimiPartition μ R E ↔
      IsMeasurableFinPartition E ∧
        ∀ F : Set X, MeasurableSet F → 0 < μ F → ∃ θ₀ : ι, ∀ i, 0 < μ (R θ₀ '' F ∩ E i) := by
  with_unfolding_all exact Iff.rfl

/-- Every strong Raimi partition is a measurable finite partition. -/
theorem IsStrongRaimiPartition.isMeasurableFinPartition {μ : Measure X} {R : ι → X → X} {r : ℕ}
    {E : Fin r → Set X} (hE : IsStrongRaimiPartition μ R E) : IsMeasurableFinPartition E :=
  (isStrongRaimiPartition_iff.mp hE).1

/-- Elimination principle for `IsStrongRaimiPartition` on a measurable set of positive measure. -/
theorem IsStrongRaimiPartition.exists_image_inter_pos {μ : Measure X} {R : ι → X → X} {r : ℕ}
    {E : Fin r → Set X} (hE : IsStrongRaimiPartition μ R E) {F : Set X}
    (hF_meas : MeasurableSet F) (hF_pos : 0 < μ F) :
    ∃ θ₀ : ι, ∀ i, 0 < μ (R θ₀ '' F ∩ E i) :=
  (isStrongRaimiPartition_iff.mp hE).2 F hF_meas hF_pos

/-- Whenever `0 < μ Set.univ` (in particular for any probability measure `μ`), every strong Raimi
partition is a Raimi partition: by finite subadditivity, any finite measurable cover of `X` contains
at least one member of positive measure. -/
theorem IsStrongRaimiPartition.isRaimiPartition {μ : Measure X} {R : ι → X → X} {r : ℕ}
    {E : Fin r → Set X} (hE : IsStrongRaimiPartition μ R E) (hμ : 0 < μ Set.univ) :
    IsRaimiPartition μ R E := by
  rw [isRaimiPartition_iff]
  refine ⟨hE.isMeasurableFinPartition, fun t _ F hF_meas hF_cov ↦ ?_⟩
  have hpos : ∃ m₀ : Fin t, 0 < μ (F m₀) := by
    by_contra! hzero
    have huniv : μ Set.univ ≤ 0 := calc
      μ Set.univ ≤ μ (⋃ m, F m) := measure_mono hF_cov
      _ ≤ ∑ m : Fin t, μ (F m) := measure_iUnion_fintype_le μ F
      _ = 0 := Finset.sum_eq_zero fun m _ ↦ nonpos_iff_eq_zero.mp (hzero m)
    exact lt_irrefl 0 (hμ.trans_le huniv)
  obtain ⟨m₀, hm₀⟩ := hpos
  obtain ⟨θ₀, hθ₀⟩ := hE.exists_image_inter_pos (hF_meas m₀) hm₀
  exact ⟨m₀, θ₀, hθ₀⟩

/-- Transport of a strong Raimi partition along an equivariant measurable equivalence
`e : X ≃ᵐ Y`. -/
theorem IsStrongRaimiPartition.map_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} {R : ι → X → X} {S : ι → Y → Y} (e : X ≃ᵐ Y)
    (he_equiv : ∀ θ x, e (R θ x) = S θ (e x)) {r : ℕ} {E : Fin r → Set X}
    (hE : IsStrongRaimiPartition μ R E) :
    IsStrongRaimiPartition (μ.map e) S (fun i ↦ e '' E i) := by
  rw [isStrongRaimiPartition_iff]
  refine ⟨?_, fun F hF_meas hF_pos ↦ ?_⟩
  · rw [isMeasurableFinPartition_iff]
    refine ⟨fun i ↦ e.measurableEmbedding.measurableSet_image.mpr
        (hE.isMeasurableFinPartition.measurableSet i),
      fun i j hij ↦ ?_, ?_⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      exact Set.disjoint_left.mp (hE.isMeasurableFinPartition.disjoint hij) hx₁
        (e.injective heq ▸ hx₂)
    · ext y
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      have hmem : e.symm y ∈ ⋃ i, E i := by
        rw [hE.isMeasurableFinPartition.iUnion_eq]
        exact Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
  · have hpre_pos : 0 < μ (e ⁻¹' F) := by
      rwa [← Measure.map_apply e.measurable hF_meas]
    obtain ⟨θ₀, hθ₀⟩ := hE.exists_image_inter_pos (e.measurable hF_meas) hpre_pos
    refine ⟨θ₀, fun i ↦ ?_⟩
    have hpre_eq : e ⁻¹' (S θ₀ '' F ∩ e '' E i) = R θ₀ '' (e ⁻¹' F) ∩ E i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, ⟨z, hz, hzx⟩⟩
        refine ⟨⟨e.symm y, by simpa using hy, e.injective ?_⟩, e.injective hzx ▸ hz⟩
        rw [he_equiv, e.apply_symm_apply, hyx]
      · rintro ⟨⟨x', hx', hx'x⟩, hxE⟩
        refine ⟨⟨e x', hx', ?_⟩, ⟨x, hxE, rfl⟩⟩
        rw [← he_equiv, hx'x]
    obtain ⟨t', ht'_sub, ht'_meas, ht'_eq⟩ :=
      exists_measurable_superset (S θ₀ '' F ∩ e '' E i) (μ := μ.map e)
    have hle : μ (R θ₀ '' (e ⁻¹' F) ∩ E i) ≤ (μ.map e) (S θ₀ '' F ∩ e '' E i) := by
      calc
        μ (R θ₀ '' (e ⁻¹' F) ∩ E i) = μ (e ⁻¹' (S θ₀ '' F ∩ e '' E i)) := by rw [hpre_eq]
        _ ≤ μ (e ⁻¹' t') := measure_mono (Set.preimage_mono ht'_sub)
        _ = (μ.map e) t' := (Measure.map_apply e.measurable ht'_meas).symm
        _ = (μ.map e) (S θ₀ '' F ∩ e '' E i) := ht'_eq
    exact (hθ₀ i).trans_le hle

/-- Whenever `R` contains the identity map (`∃ θ₀, R θ₀ = id`), the trivial single-piece partition
`fun _ : Fin 1 ↦ Set.univ` is a strong Raimi `1`-partition of `(X, μ)`. -/
theorem isStrongRaimiPartition_single_of_exists_id {μ : Measure X} {R : ι → X → X}
    (h_id : ∃ θ₀ : ι, R θ₀ = id) :
    IsStrongRaimiPartition μ R (fun _ : Fin 1 ↦ (Set.univ : Set X)) := by
  rw [isStrongRaimiPartition_iff]
  refine ⟨isMeasurableFinPartition_single, fun F _ hF_pos ↦ ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := h_id
  refine ⟨θ₀, fun _ ↦ ?_⟩
  simpa [hθ₀] using hF_pos

/-- No tuple `E : Fin r → Set X` having a null piece `μ (E i₀) = 0` can be a Raimi partition with
respect to any transformation family `R : ι → X → X`. -/
theorem not_isRaimiPartition_of_measure_zero {μ : Measure X} {R : ι → X → X} {r : ℕ}
    {E : Fin r → Set X} {i₀ : Fin r} (hi₀ : μ (E i₀) = 0) :
    ¬ IsRaimiPartition μ R E := by
  intro hE
  obtain ⟨_, θ₀, hpos⟩ := hE.exists_image_inter_pos (t := 1) le_rfl (fun _ ↦ Set.univ)
    (fun _ ↦ MeasurableSet.univ) (fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩)
  have hle : μ (R θ₀ '' Set.univ ∩ E i₀) ≤ μ (E i₀) := measure_mono Set.inter_subset_right
  have h0 : (0 : ENNReal) < 0 := (hpos i₀).trans_le (hle.trans_eq hi₀)
  exact lt_irrefl 0 h0

end RaimiPartitions

end MeasureTheory
