module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Cost.Partition

/-!
# Dyadic and Multiscale Partition Wasserstein Bounds

This module develops deterministic multiscale and dyadic partition upper bounds for the
`p`-Wasserstein distance between equal-mass finite measures and probability measures, together with
the bounded-diameter `W_p`--`W_1` interpolation inequality:

1. **Multiscale and dyadic partitions** (`MeasureTheory.IsMultiscalePartition`,
   `MeasureTheory.IsDyadicPartition`): finite nested measurable partitions `{Q k i}_{i : ι k}`
   with diameter bounds `ediam (Q k i) ≤ ENNReal.ofReal (r k)` (or `δ ^ k * diam(univ)` for
   dyadic partitions), and the canonical level-`0` extension
   `MeasureTheory.isMultiscalePartition_of_isDyadicPartition`.
2. **Multiscale Wasserstein bound**
   (`MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition`,
   `MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition'`,
   `MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition`): recursive cell-by-cell
   matching from fine to coarse scales bounds `W_p(μ, ν) ^ p` by the finest-scale diameter term
   plus `1/2` times the scale-weighted `ℓ¹` mass discrepancies across levels `1 ≤ k ≤ kStar`.
3. **Dyadic Weed–Bach bound** (`MeasureTheory.wassersteinEDist_rpow_le_of_isDyadicPartition`,
   `MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition`): specialization of the multiscale
   bound to dyadic partitions on bounded pseudometric spaces (Proposition 1 of Weed and Bach,
   2019, scaled by `diam(X)`).
4. **Bounded-diameter `W_p`--`W_1` comparison**
   (`MeasureTheory.wassersteinEDist_rpow_le_ediam_rpow_mul_wassersteinEDist_one`,
   `MeasureTheory.wassersteinEDist_le_ediam_rpow_mul_wassersteinEDist_one`,
   `MeasureTheory.wassersteinDist_le_diam_rpow_mul_wassersteinDist_one`): for `1 ≤ p < ∞` and
   equal-mass finite measures on a bounded pseudometric space,
   `W_p(μ, ν) ≤ diam(X) ^ (1 - 1/p) * W_1(μ, ν) ^ (1/p)`.
5. **Non-vacuity and sharpness witnesses**: exact attainment and multiscale evaluation on finite
   subspaces of `ℝ` (`Fin 2` / `Fin 4` index levels), and
   `MeasureTheory.exists_counterexample_unscaled_dyadic_diam` showing that replacing
   `δ ^ k * diam(X)` by unscaled `δ ^ k` breaks the `diam(X) ^ p`-scaled dyadic bound.

## Main declarations

- `MeasureTheory.IsMultiscalePartition`, `MeasureTheory.isMultiscalePartition_def`,
  `MeasureTheory.isMultiscalePartition_iff`,
  `MeasureTheory.IsMultiscalePartition.level_zero_nonempty`,
  `MeasureTheory.IsMultiscalePartition.level_zero_subsingleton`,
  `MeasureTheory.IsMultiscalePartition.level_zero_card`,
  `MeasureTheory.IsMultiscalePartition.level_zero_eq_univ`,
  `MeasureTheory.IsMultiscalePartition.diam_univ_le`,
  `MeasureTheory.IsMultiscalePartition.of_le`, `MeasureTheory.IsMultiscalePartition.nested_le`.
- `MeasureTheory.IsDyadicPartition`, `MeasureTheory.isDyadicPartition_def`,
  `MeasureTheory.isDyadicPartition_iff`, `MeasureTheory.dyadicLevelIndex`,
  `MeasureTheory.dyadicLevelCell`, `MeasureTheory.dyadicLevelCell_zero`,
  `MeasureTheory.dyadicLevelCell_succ`, `MeasureTheory.dyadicLevelRadius`,
  `MeasureTheory.dyadicLevelRadius_def`, `MeasureTheory.dyadicLevelRadius_zero`,
  `MeasureTheory.isMultiscalePartition_of_isDyadicPartition`.
- `MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition`,
  `MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition'`,
  `MeasureTheory.wassersteinEDist_ne_top_of_isMultiscalePartition`,
  `MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition`,
  `MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition'`.
- `MeasureTheory.wassersteinEDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq`,
  `MeasureTheory.wassersteinEDist_rpow_le_of_isDyadicPartition`,
  `MeasureTheory.wassersteinEDist_rpow_le_of_isDyadicPartition'`,
  `MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq`,
  `MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition`,
  `MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition'`.
- `MeasureTheory.wassersteinEDist_rpow_le_ediam_rpow_mul_wassersteinEDist_one`,
  `MeasureTheory.wassersteinEDist_le_ediam_rpow_mul_wassersteinEDist_one`,
  `MeasureTheory.wassersteinDist_le_diam_rpow_mul_wassersteinDist_one`,
  `MeasureTheory.wassersteinEDist_toReal_le_diam_rpow_mul_wassersteinEDist_one_toReal`.
- `MeasureTheory.exists_dyadicPartition_finTwo_sharp_witness`,
  `MeasureTheory.exists_dyadicPartition_finFour_positive_witness`,
  `MeasureTheory.exists_counterexample_unscaled_dyadic_diam`.

## References

* Erik Lager, Gilles Mordant, Amit Moscovich, *Quantifying the noise sensitivity of the
  Wasserstein metric for images*, arXiv:2510.01015 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory

universe v

/-! ### 1. Multiscale and dyadic partitions -/

section Partitions

/-- A finite nested multiscale measurable partition of `X` of depth `kStar` with scale radii `r`,
having a single cell at level `0` and nested measurable disjoint partitions covering `Set.univ` at
each level `k ≤ kStar`. -/
structure IsMultiscalePartition {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (kStar : ℕ) (ι : ℕ → Type*) [∀ k, Fintype (ι k)] (Q : ∀ k, ι k → Set X)
    (r : ℕ → ℝ) : Prop where
  /-- Every cell at level `k ≤ kStar` is measurable. -/
  measurable_cell : ∀ k ≤ kStar, ∀ i, MeasurableSet (Q k i)
  /-- Cells at each level `k ≤ kStar` are pairwise disjoint. -/
  pairwise_disjoint : ∀ k ≤ kStar, Pairwise (Disjoint on Q k)
  /-- Cells at each level `k ≤ kStar` cover `Set.univ`. -/
  iUnion_eq_univ : ∀ k ≤ kStar, (⋃ i, Q k i) = Set.univ
  /-- Level `0` has a unique cell index. -/
  level_zero_unique : Nonempty (Unique (ι 0))
  /-- The scale radii `r k` are nonnegative for `k ≤ kStar`. -/
  r_nonneg : ∀ k ≤ kStar, 0 ≤ r k
  /-- Each cell at level `k ≤ kStar` has extended diameter at most `ENNReal.ofReal (r k)`. -/
  diam_le : ∀ k ≤ kStar, ∀ i, Metric.ediam (Q k i) ≤ ENNReal.ofReal (r k)
  /-- Adjacent levels are nested: every cell at level `k + 1` is either contained in or disjoint
  from every cell at level `k`, for `k < kStar`. -/
  nested : ∀ k < kStar, ∀ (i : ι (k + 1)) (j : ι k),
    Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j)

/-- Equivalence characterizing `MeasureTheory.IsMultiscalePartition`. -/
theorem isMultiscalePartition_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (kStar : ℕ) (ι : ℕ → Type*) [∀ k, Fintype (ι k)] (Q : ∀ k, ι k → Set X) (r : ℕ → ℝ) :
    IsMultiscalePartition kStar ι Q r ↔
      (∀ k ≤ kStar, ∀ i, MeasurableSet (Q k i)) ∧
        (∀ k ≤ kStar, Pairwise (Disjoint on Q k)) ∧
        (∀ k ≤ kStar, (⋃ i, Q k i) = Set.univ) ∧
        Nonempty (Unique (ι 0)) ∧
        (∀ k ≤ kStar, 0 ≤ r k) ∧
        (∀ k ≤ kStar, ∀ i, Metric.ediam (Q k i) ≤ ENNReal.ofReal (r k)) ∧
        (∀ k < kStar, ∀ (i : ι (k + 1)) (j : ι k),
          Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j)) :=
  ⟨fun h ↦ ⟨h.measurable_cell, h.pairwise_disjoint, h.iUnion_eq_univ, h.level_zero_unique,
      h.r_nonneg, h.diam_le, h.nested⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Definitional characterization of `MeasureTheory.IsMultiscalePartition`. -/
theorem isMultiscalePartition_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (kStar : ℕ) (ι : ℕ → Type*) [∀ k, Fintype (ι k)] (Q : ∀ k, ι k → Set X) (r : ℕ → ℝ) :
    IsMultiscalePartition kStar ι Q r =
      ((∀ k ≤ kStar, ∀ i, MeasurableSet (Q k i)) ∧
        (∀ k ≤ kStar, Pairwise (Disjoint on Q k)) ∧
        (∀ k ≤ kStar, (⋃ i, Q k i) = Set.univ) ∧
        Nonempty (Unique (ι 0)) ∧
        (∀ k ≤ kStar, 0 ≤ r k) ∧
        (∀ k ≤ kStar, ∀ i, Metric.ediam (Q k i) ≤ ENNReal.ofReal (r k)) ∧
        (∀ k < kStar, ∀ (i : ι (k + 1)) (j : ι k),
          Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j))) :=
  propext (isMultiscalePartition_iff kStar ι Q r)

namespace IsMultiscalePartition

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {kStar : ℕ} {ι : ℕ → Type*}
  [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}

/-- The level-`0` index type of a multiscale partition is nonempty. -/
theorem level_zero_nonempty (hP : IsMultiscalePartition kStar ι Q r) : Nonempty (ι 0) :=
  let ⟨_⟩ := hP.level_zero_unique; inferInstance

/-- The level-`0` index type of a multiscale partition is a subsingleton. -/
theorem level_zero_subsingleton (hP : IsMultiscalePartition kStar ι Q r) : Subsingleton (ι 0) :=
  let ⟨_⟩ := hP.level_zero_unique; inferInstance

/-- The level-`0` index type of a multiscale partition has cardinality `1`. -/
theorem level_zero_card (hP : IsMultiscalePartition kStar ι Q r) : Fintype.card (ι 0) = 1 :=
  let ⟨_⟩ := hP.level_zero_unique; Fintype.card_unique

/-- Every level-`0` cell of a multiscale partition equals `Set.univ`. -/
theorem level_zero_eq_univ (hP : IsMultiscalePartition kStar ι Q r) (i : ι 0) :
    Q 0 i = Set.univ := by
  have _ : Subsingleton (ι 0) := hP.level_zero_subsingleton
  have hx : ∀ x, x ∈ ⋃ j, Q 0 j := fun x ↦ by
    rw [hP.iUnion_eq_univ 0 (Nat.zero_le kStar)]
    exact mem_univ x
  ext x
  refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hx x)
  rwa [Subsingleton.elim j i] at hj

/-- The extended diameter of the whole space is at most `ENNReal.ofReal (r 0)`. -/
theorem diam_univ_le (hP : IsMultiscalePartition kStar ι Q r) :
    Metric.ediam (Set.univ : Set X) ≤ ENNReal.ofReal (r 0) := by
  obtain ⟨i₀⟩ := hP.level_zero_nonempty
  simpa only [hP.level_zero_eq_univ i₀] using hP.diam_le 0 (Nat.zero_le kStar) i₀

/-- Restricting a multiscale partition of depth `kStar` to any smaller depth `m ≤ kStar`. -/
theorem of_le (hP : IsMultiscalePartition kStar ι Q r) {m : ℕ} (hm : m ≤ kStar) :
    IsMultiscalePartition m ι Q r where
  measurable_cell k hk := hP.measurable_cell k (hk.trans hm)
  pairwise_disjoint k hk := hP.pairwise_disjoint k (hk.trans hm)
  iUnion_eq_univ k hk := hP.iUnion_eq_univ k (hk.trans hm)
  level_zero_unique := hP.level_zero_unique
  r_nonneg k hk := hP.r_nonneg k (hk.trans hm)
  diam_le k hk := hP.diam_le k (hk.trans hm)
  nested k hk := hP.nested k (hk.trans_le hm)

/-- Transitive nestedness across arbitrary levels `k ≤ m ≤ kStar`: every cell at level `m` is
either contained in or disjoint from every cell at level `k`. -/
theorem nested_le (hP : IsMultiscalePartition kStar ι Q r) {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ kStar) (i : ι m) (j : ι k) :
    Q m i ⊆ Q k j ∨ Disjoint (Q m i) (Q k j) := by
  induction m, hkm using Nat.le_induction with
  | base =>
      by_cases hij : i = j
      · exact Or.inl (hij ▸ Subset.rfl)
      · exact Or.inr (hP.pairwise_disjoint k hm hij)
  | succ m hkm ih =>
      rcases eq_empty_or_nonempty (Q (m + 1) i) with h_empty | ⟨x, hx⟩
      · exact Or.inl (h_empty ▸ empty_subset _)
      · have hx_cov : x ∈ ⋃ l : ι m, Q m l := by
          rw [hP.iUnion_eq_univ m (Nat.le_of_succ_le hm)]; exact mem_univ x
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx_cov
        have hstep : Q (m + 1) i ⊆ Q m l := by
          rcases hP.nested m (Nat.lt_of_succ_le hm) i l with hsub | hdisj
          · exact hsub
          · exact False.elim (hdisj.notMem_of_mem_left hx hl)
        rcases ih (Nat.le_of_succ_le hm) l with hsub | hdisj
        · exact Or.inl (hstep.trans hsub)
        · exact Or.inr (hdisj.mono_left hstep)

end IsMultiscalePartition

/-- A finite nested dyadic partition of a bounded pseudometric space `X` of depth `kStar ≥ 1`
with contraction ratio `δ ∈ [0, 1)`, where cells at level `k` (`1 ≤ k ≤ kStar`) have extended
diameter at most `ENNReal.ofReal (δ ^ k * Metric.diam (Set.univ : Set X))`. -/
structure IsDyadicPartition {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [MeasurableSpace X] (kStar : ℕ) (ι : ℕ → Type*) [∀ k, Fintype (ι k)]
    (Q : ∀ k, ι k → Set X) (δ : ℝ) : Prop where
  /-- Depth `kStar` is at least `1`. -/
  one_le_kStar : 1 ≤ kStar
  /-- The contraction ratio `δ` is nonnegative. -/
  delta_nonneg : 0 ≤ δ
  /-- The contraction ratio `δ` is strictly less than `1`. -/
  delta_lt_one : δ < 1
  /-- Every cell at level `1 ≤ k ≤ kStar` is measurable. -/
  measurable_cell : ∀ k, 1 ≤ k → k ≤ kStar → ∀ i, MeasurableSet (Q k i)
  /-- Cells at each level `1 ≤ k ≤ kStar` are pairwise disjoint. -/
  pairwise_disjoint : ∀ k, 1 ≤ k → k ≤ kStar → Pairwise (Disjoint on Q k)
  /-- Cells at each level `1 ≤ k ≤ kStar` cover `Set.univ`. -/
  iUnion_eq_univ : ∀ k, 1 ≤ k → k ≤ kStar → (⋃ i, Q k i) = Set.univ
  /-- Each cell at level `1 ≤ k ≤ kStar` has extended diameter at most
  `ENNReal.ofReal (δ ^ k * Metric.diam (Set.univ : Set X))`. -/
  diam_le : ∀ k, 1 ≤ k → k ≤ kStar → ∀ i,
    Metric.ediam (Q k i) ≤ ENNReal.ofReal (δ ^ k * Metric.diam (Set.univ : Set X))
  /-- Adjacent levels are nested for `1 ≤ k < kStar`. -/
  nested : ∀ k, 1 ≤ k → k < kStar → ∀ (i : ι (k + 1)) (j : ι k),
    Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j)

/-- Equivalence characterizing `MeasureTheory.IsDyadicPartition`. -/
theorem isDyadicPartition_iff {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [MeasurableSpace X] (kStar : ℕ) (ι : ℕ → Type*) [∀ k, Fintype (ι k)]
    (Q : ∀ k, ι k → Set X) (δ : ℝ) :
    IsDyadicPartition kStar ι Q δ ↔
      1 ≤ kStar ∧ 0 ≤ δ ∧ δ < 1 ∧
        (∀ k, 1 ≤ k → k ≤ kStar → ∀ i, MeasurableSet (Q k i)) ∧
        (∀ k, 1 ≤ k → k ≤ kStar → Pairwise (Disjoint on Q k)) ∧
        (∀ k, 1 ≤ k → k ≤ kStar → (⋃ i, Q k i) = Set.univ) ∧
        (∀ k, 1 ≤ k → k ≤ kStar → ∀ i,
          Metric.ediam (Q k i) ≤ ENNReal.ofReal (δ ^ k * Metric.diam (Set.univ : Set X))) ∧
        (∀ k, 1 ≤ k → k < kStar → ∀ (i : ι (k + 1)) (j : ι k),
          Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j)) :=
  ⟨fun h ↦ ⟨h.one_le_kStar, h.delta_nonneg, h.delta_lt_one, h.measurable_cell,
      h.pairwise_disjoint, h.iUnion_eq_univ, h.diam_le, h.nested⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Definitional characterization of `MeasureTheory.IsDyadicPartition`. -/
theorem isDyadicPartition_def {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [MeasurableSpace X] (kStar : ℕ) (ι : ℕ → Type*) [∀ k, Fintype (ι k)]
    (Q : ∀ k, ι k → Set X) (δ : ℝ) :
    IsDyadicPartition kStar ι Q δ =
      (1 ≤ kStar ∧ 0 ≤ δ ∧ δ < 1 ∧
        (∀ k, 1 ≤ k → k ≤ kStar → ∀ i, MeasurableSet (Q k i)) ∧
        (∀ k, 1 ≤ k → k ≤ kStar → Pairwise (Disjoint on Q k)) ∧
        (∀ k, 1 ≤ k → k ≤ kStar → (⋃ i, Q k i) = Set.univ) ∧
        (∀ k, 1 ≤ k → k ≤ kStar → ∀ i,
          Metric.ediam (Q k i) ≤ ENNReal.ofReal (δ ^ k * Metric.diam (Set.univ : Set X))) ∧
        (∀ k, 1 ≤ k → k < kStar → ∀ (i : ι (k + 1)) (j : ι k),
          Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j))) :=
  propext (isDyadicPartition_iff kStar ι Q δ)

/-- Level-indexed family extending `ι` with `PUnit` at level `0`. -/
def dyadicLevelIndex (ι : ℕ → Type v) : ℕ → Type v
  | 0 => PUnit
  | k + 1 => ι (k + 1)

/-- Finiteness of `MeasureTheory.dyadicLevelIndex ι k` at every scale level `k`. -/
instance instFintypeDyadicLevelIndex (ι : ℕ → Type v) [∀ k, Fintype (ι k)] (k : ℕ) :
    Fintype (dyadicLevelIndex ι k) :=
  match k with
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => inferInstanceAs (Fintype (ι (k + 1)))

/-- Uniqueness of the root cell index `MeasureTheory.dyadicLevelIndex ι 0` at level `0`. -/
instance instUniqueDyadicLevelIndexZero (ι : ℕ → Type v) :
    Unique (dyadicLevelIndex ι 0) :=
  inferInstanceAs (Unique PUnit)

/-- Cell family extending `Q` with `Set.univ` at level `0`. -/
def dyadicLevelCell {X : Type*} {ι : ℕ → Type v} (Q : ∀ k, ι k → Set X) :
    ∀ k, dyadicLevelIndex ι k → Set X
  | 0, _ => Set.univ
  | k + 1, i => Q (k + 1) i

@[simp, grind =]
theorem dyadicLevelCell_zero {X : Type*} {ι : ℕ → Type v} (Q : ∀ k, ι k → Set X)
    (i : dyadicLevelIndex ι 0) :
    dyadicLevelCell Q 0 i = Set.univ := rfl

@[simp, grind =]
theorem dyadicLevelCell_succ {X : Type*} {ι : ℕ → Type v} (Q : ∀ k, ι k → Set X)
    (k : ℕ) (i : ι (k + 1)) :
    dyadicLevelCell Q (k + 1) i = Q (k + 1) i := rfl

/-- Dyadic scale radii `δ ^ k * Metric.diam (Set.univ : Set X)`. -/
def dyadicLevelRadius (X : Type*) [PseudoMetricSpace X] (δ : ℝ) (k : ℕ) : ℝ :=
  δ ^ k * Metric.diam (Set.univ : Set X)

/-- Definitional equation for `MeasureTheory.dyadicLevelRadius`. -/
theorem dyadicLevelRadius_def (X : Type*) [PseudoMetricSpace X] (δ : ℝ) (k : ℕ) :
    dyadicLevelRadius X δ k = δ ^ k * Metric.diam (Set.univ : Set X) := rfl

@[simp, grind =]
theorem dyadicLevelRadius_zero (X : Type*) [PseudoMetricSpace X] (δ : ℝ) :
    dyadicLevelRadius X δ 0 = Metric.diam (Set.univ : Set X) := by
  simp [dyadicLevelRadius]

/-- Extending a dyadic partition at level `0` by `{Set.univ}` indexed by `PUnit` with radius
`Metric.diam (Set.univ : Set X)` produces a `MeasureTheory.IsMultiscalePartition`. -/
theorem isMultiscalePartition_of_isDyadicPartition {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] [MeasurableSpace X] {kStar : ℕ} {ι : ℕ → Type v} [∀ k, Fintype (ι k)]
    {Q : ∀ k, ι k → Set X} {δ : ℝ} (hD : IsDyadicPartition kStar ι Q δ) :
    IsMultiscalePartition kStar (dyadicLevelIndex ι) (dyadicLevelCell Q)
      (dyadicLevelRadius X δ) where
  measurable_cell k hk := by
    cases k with
    | zero => intro _; exact MeasurableSet.univ
    | succ m => exact hD.measurable_cell (m + 1) (Nat.succ_pos m) hk
  pairwise_disjoint k hk := by
    cases k with
    | zero => exact Subsingleton.pairwise
    | succ m => exact hD.pairwise_disjoint (m + 1) (Nat.succ_pos m) hk
  iUnion_eq_univ k hk := by
    cases k with
    | zero =>
        ext x; simp only [mem_iUnion, dyadicLevelCell_zero, mem_univ, iff_true]
        exact ⟨PUnit.unit, trivial⟩
    | succ m => exact hD.iUnion_eq_univ (m + 1) (Nat.succ_pos m) hk
  level_zero_unique := ⟨inferInstance⟩
  r_nonneg k _ := mul_nonneg (pow_nonneg hD.delta_nonneg k) Metric.diam_nonneg
  diam_le k hk := by
    cases k with
    | zero =>
        intro _
        rw [dyadicLevelCell_zero, dyadicLevelRadius_zero, Metric.diam,
          ENNReal.ofReal_toReal (Bornology.IsBounded.all _).ediam_ne_top]
    | succ m => exact hD.diam_le (m + 1) (Nat.succ_pos m) hk
  nested k hk := by
    cases k with
    | zero => intro i j; exact Or.inl (subset_univ _)
    | succ m => exact hD.nested (m + 1) (Nat.succ_pos m) hk

end Partitions

/-! ### 2. Multiscale Wasserstein upper bounds -/

section MultiscaleBounds

private lemma ennreal_sub_add_sub_rev_eq_ofReal_abs {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a - b) + (b - a) = ENNReal.ofReal |a.toReal - b.toReal| := by
  rcases le_total a b with hab | hba
  · rw [tsub_eq_zero_of_le hab, zero_add, abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb hab)),
      neg_sub, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb,
      ENNReal.ofReal_toReal ha]
  · rw [tsub_eq_zero_of_le hba, add_zero, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha hba)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal hb]

private lemma transportCost_edist_rpow_succ_step
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {p : ℝ≥0∞} (hp_pos : 0 < p.toReal)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition (kStar + 1) ι Q r)
    (ih : ∀ (μ ν : Measure X) [IsFiniteMeasure μ], μ Set.univ = ν Set.univ →
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≤
        ENNReal.ofReal (r kStar) ^ p.toReal * μ Set.univ +
          (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
            ENNReal.ofReal (r (k - 1)) ^ p.toReal *
              ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal|)
    (μ ν : Measure X) [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≤
      ENNReal.ofReal (r (kStar + 1)) ^ p.toReal * μ Set.univ +
        (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 (kStar + 1),
          ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ Set.univ⟩
  let n := kStar + 1
  let m : ι n → ℝ≥0∞ := fun i ↦ min (μ (Q n i)) (ν (Q n i))
  let s : ι n → ℝ≥0∞ := fun i ↦ m i / μ (Q n i)
  let t : ι n → ℝ≥0∞ := fun i ↦ m i / ν (Q n i)
  have hs1 (i : ι n) : s i ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_left _ _)
  have ht1 (i : ι n) : t i ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)
  have hsμ (i : ι n) : s i * μ (Q n i) = m i := by
    rcases eq_or_ne (μ (Q n i)) 0 with h0 | h0
    · simp [m, s, h0]
    · exact ENNReal.div_mul_cancel h0 (measure_ne_top _ _)
  have htν (i : ι n) : t i * ν (Q n i) = m i := by
    rcases eq_or_ne (ν (Q n i)) 0 with h0 | h0
    · simp [m, t, h0]
    · exact ENNReal.div_mul_cancel h0 (measure_ne_top _ _)
  let α : ι n → Measure X := fun i ↦ s i • μ.restrict (Q n i)
  let α' : ι n → Measure X := fun i ↦ (1 - s i) • μ.restrict (Q n i)
  let β : ι n → Measure X := fun i ↦ t i • ν.restrict (Q n i)
  let β' : ι n → Measure X := fun i ↦ (1 - t i) • ν.restrict (Q n i)
  let μ₀ : Measure X := ∑ i, α i
  let μ' : Measure X := ∑ i, α' i
  let ν₀ : Measure X := ∑ i, β i
  let ν' : Measure X := ∑ i, β' i
  have hμ_split : μ = μ₀ + μ' :=
    Measure.eq_sum_smul_restrict_add_sum_one_sub_smul_restrict
      (fun i ↦ (hP.measurable_cell n le_rfl i).nullMeasurableSet)
      (hP.pairwise_disjoint n le_rfl).aedisjoint (by rw [hP.iUnion_eq_univ n le_rfl]) hs1
  have hν_split : ν = ν₀ + ν' :=
    Measure.eq_sum_smul_restrict_add_sum_one_sub_smul_restrict
      (fun i ↦ (hP.measurable_cell n le_rfl i).nullMeasurableSet)
      (hP.pairwise_disjoint n le_rfl).aedisjoint (by rw [hP.iUnion_eq_univ n le_rfl]) ht1
  have hα_univ (i : ι n) : α i Set.univ = m i := by rw [Measure.smul_restrict_univ, hsμ]
  have hβ_univ (i : ι n) : β i Set.univ = m i := by rw [Measure.smul_restrict_univ, htν]
  have hα'_univ (i : ι n) : α' i Set.univ = μ (Q n i) - ν (Q n i) := by
    rw [Measure.smul_restrict_univ, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul, hsμ]
    exact tsub_min
  have hβ'_univ (i : ι n) : β' i Set.univ = ν (Q n i) - μ (Q n i) := by
    rw [Measure.smul_restrict_univ, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul, htν]
    dsimp only [m]; rw [min_comm]; exact tsub_min
  have hμ₀_le : μ₀ ≤ μ := hμ_split ▸ Measure.le_add_right le_rfl
  have hμ'_le : μ' ≤ μ := hμ_split ▸ Measure.le_add_left le_rfl
  have hν₀_le : ν₀ ≤ ν := hν_split ▸ Measure.le_add_right le_rfl
  have hν'_le : ν' ≤ ν := hν_split ▸ Measure.le_add_left le_rfl
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ₀_le
  have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hμ'_le
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le ν hν₀_le
  have : IsFiniteMeasure ν' := isFiniteMeasure_of_le ν hν'_le
  have hμ₀ν₀_univ : μ₀ Set.univ = ν₀ Set.univ := by
    simp only [μ₀, ν₀, FunLike.coe_sum, Finset.sum_apply, hα_univ, hβ_univ]
  have hμ'ν'_univ : μ' Set.univ = ν' Set.univ := by
    have htot : μ₀ Set.univ + μ' Set.univ = ν₀ Set.univ + ν' Set.univ := by
      rw [← add_apply, ← add_apply, ← hμ_split, ← hν_split, hmass]
    rwa [hμ₀ν₀_univ, ENNReal.add_right_inj (measure_ne_top ν₀ Set.univ)] at htot
  have hcost_matched :
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ₀ ν₀ ≤
        ENNReal.ofReal (r n) ^ p.toReal * μ Set.univ := by
    have hcell (i : ι n) :
        TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) (α i) (β i) ≤
          ENNReal.ofReal (r n) ^ p.toReal * m i := by
      have : IsFiniteMeasure (α i) :=
        ⟨by rw [hα_univ]; exact (min_le_left _ _).trans_lt (measure_lt_top μ _)⟩
      have hc : ∀ x ∈ Q n i, ∀ y ∈ Q n i,
          edist x y ^ p.toReal ≤ ENNReal.ofReal (r n) ^ p.toReal := fun x hx y hy ↦
        ENNReal.rpow_le_rpow
          ((Metric.edist_le_ediam_of_mem hx hy).trans (hP.diam_le n le_rfl i)) hp_pos.le
      have hQi := hP.measurable_cell n le_rfl i
      refine (TauCeti.transportCost_le_mul_of_ae_mem hQi hQi hc
        (Measure.ae_smul_measure (ae_restrict_mem hQi) _)
        (Measure.ae_smul_measure (ae_restrict_mem hQi) _)
        ((hα_univ i).trans (hβ_univ i).symm)).trans_eq ?_
      rw [hα_univ]
    calc TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ₀ ν₀
        ≤ ∑ i : ι n, TauCeti.transportCost
            (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) (α i) (β i) :=
          TauCeti.transportCost_finset_sum_le Finset.univ _ α β
      _ ≤ ∑ i : ι n, ENNReal.ofReal (r n) ^ p.toReal * m i := Finset.sum_le_sum fun i _ ↦ hcell i
      _ = ENNReal.ofReal (r n) ^ p.toReal * μ₀ Set.univ := by
          rw [← Finset.mul_sum]; simp only [μ₀, FunLike.coe_sum, Finset.sum_apply, hα_univ]
      _ ≤ ENNReal.ofReal (r n) ^ p.toReal * μ Set.univ := by gcongr
  have hμ'_eq : μ' Set.univ = (2 : ℝ≥0∞)⁻¹ *
      ∑ i : ι n, ENNReal.ofReal |(μ (Q n i)).toReal - (ν (Q n i)).toReal| := by
    have htwo : 2 * μ' Set.univ =
        ∑ i : ι n, ENNReal.ofReal |(μ (Q n i)).toReal - (ν (Q n i)).toReal| := by
      calc 2 * μ' Set.univ = μ' Set.univ + ν' Set.univ := by rw [two_mul, hμ'ν'_univ]
        _ = ∑ i : ι n, (α' i Set.univ + β' i Set.univ) := by
            simp only [μ', ν', FunLike.coe_sum, Finset.sum_apply, Finset.sum_add_distrib]
        _ = ∑ i : ι n, ENNReal.ofReal |(μ (Q n i)).toReal - (ν (Q n i)).toReal| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hα'_univ, hβ'_univ]
            exact ennreal_sub_add_sub_rev_eq_ofReal_abs (measure_ne_top μ _) (measure_ne_top ν _)
    rw [← htwo, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]
  have hαβ_cell {k : ℕ} (hk : k ≤ kStar) (j : ι k) (i : ι n) : α i (Q k j) = β i (Q k j) := by
    rcases hP.nested_le (Nat.le_succ_of_le hk) le_rfl i j with hsub | hdisj
    · have hinter : Q k j ∩ Q n i = Q n i := inter_eq_right.2 hsub
      simp only [α, β, smul_apply, Measure.restrict_apply (hP.measurable_cell k
        (Nat.le_succ_of_le hk) j), hinter, smul_eq_mul, hsμ, htν]
    · have hinter : Q k j ∩ Q n i = ∅ := hdisj.symm.inter_eq
      simp only [α, β, smul_apply, Measure.restrict_apply (hP.measurable_cell k
        (Nat.le_succ_of_le hk) j), hinter, measure_empty, smul_eq_mul, mul_zero]
  have hμ'ν'_cell {k : ℕ} (hk : k ≤ kStar) (j : ι k) :
      |(μ' (Q k j)).toReal - (ν' (Q k j)).toReal| = |(μ (Q k j)).toReal - (ν (Q k j)).toReal| := by
    have h₀ : μ₀ (Q k j) = ν₀ (Q k j) := by
      simp only [μ₀, ν₀, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ hαβ_cell hk j i
    have hμ_add : (μ (Q k j)).toReal = (μ₀ (Q k j)).toReal + (μ' (Q k j)).toReal := by
      rw [hμ_split, add_apply, ENNReal.toReal_add (measure_ne_top μ₀ _) (measure_ne_top μ' _)]
    have hν_add : (ν (Q k j)).toReal = (ν₀ (Q k j)).toReal + (ν' (Q k j)).toReal := by
      rw [hν_split, add_apply, ENNReal.toReal_add (measure_ne_top ν₀ _) (measure_ne_top ν' _)]
    rw [hμ_add, hν_add, h₀]; ring_nf
  have hrem_rewrite :
      ENNReal.ofReal (r kStar) ^ p.toReal * μ' Set.univ +
        (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
          ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ' (Q k i)).toReal - (ν' (Q k i)).toReal| =
        (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 (kStar + 1),
          ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
    have hsum_congr :
        ∑ k ∈ Finset.Icc 1 kStar, ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ' (Q k i)).toReal - (ν' (Q k i)).toReal| =
          ∑ k ∈ Finset.Icc 1 kStar, ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun i _ ↦
        congrArg ENNReal.ofReal (hμ'ν'_cell (Finset.mem_Icc.1 hk).2 i)
    rw [hsum_congr, hμ'_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ kStar + 1),
      Nat.add_sub_cancel, mul_add]
    have hswap :
        ENNReal.ofReal (r kStar) ^ p.toReal * ((2 : ℝ≥0∞)⁻¹ *
          ∑ i : ι n, ENNReal.ofReal |(μ (Q n i)).toReal - (ν (Q n i)).toReal|) =
          (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r kStar) ^ p.toReal *
            ∑ i : ι n, ENNReal.ofReal |(μ (Q n i)).toReal - (ν (Q n i)).toReal|) := by ac_rfl
    rw [hswap, add_comm]
  calc TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν
      ≤ TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ₀ ν₀ +
          TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ' ν' := by
        conv_lhs => rw [hμ_split, hν_split]
        exact TauCeti.transportCost_add_le _ μ₀ μ' ν₀ ν'
    _ ≤ ENNReal.ofReal (r n) ^ p.toReal * μ Set.univ +
          (ENNReal.ofReal (r kStar) ^ p.toReal * μ' Set.univ +
            (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar, ENNReal.ofReal (r (k - 1)) ^ p.toReal *
              ∑ i : ι k, ENNReal.ofReal |(μ' (Q k i)).toReal - (ν' (Q k i)).toReal|) :=
        add_le_add hcost_matched (ih μ' ν' hμ'ν'_univ)
    _ = ENNReal.ofReal (r n) ^ p.toReal * μ Set.univ +
          (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 (kStar + 1), ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
        rw [hrem_rewrite]

private lemma transportCost_edist_rpow_le_of_isMultiscalePartition
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r)
    (μ ν : Measure X) [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≤
      ENNReal.ofReal (r kStar) ^ p.toReal * μ Set.univ +
        (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
          ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  induction kStar generalizing μ ν with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, mul_zero,
        add_zero]
      have hc : ∀ x ∈ (Set.univ : Set X), ∀ y ∈ (Set.univ : Set X),
          edist x y ^ p.toReal ≤ ENNReal.ofReal (r 0) ^ p.toReal := fun x hx y hy ↦
        ENNReal.rpow_le_rpow ((Metric.edist_le_ediam_of_mem hx hy).trans hP.diam_univ_le)
          hp_pos.le
      exact TauCeti.transportCost_le_mul_of_ae_mem MeasurableSet.univ MeasurableSet.univ hc
        (ae_of_all _ fun _ ↦ mem_univ _) (ae_of_all _ fun _ ↦ mem_univ _) hmass
  | succ kStar ih =>
      exact transportCost_edist_rpow_succ_step hp_pos hP
        (fun μ' ν' _ hm' ↦ ih (hP.of_le (Nat.le_succ kStar)) μ' ν' hm') μ ν hmass

/-- **Multiscale Wasserstein bound (`ℝ≥0∞`, sharp `1/2` factor)**: for a finite nonzero exponent
`p`, equal-mass finite measures `μ` and `ν`, and a `MeasureTheory.IsMultiscalePartition` of depth
`kStar` with radii `r`, `W_p(μ, ν) ^ p` is bounded by the finest-scale diameter term plus `1/2`
times the scale-weighted `ℓ¹` mass discrepancies over levels `1 ≤ k ≤ kStar`. -/
theorem wassersteinEDist_rpow_le_of_isMultiscalePartition
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      ENNReal.ofReal (r kStar) ^ p.toReal * μ Set.univ +
        (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
          ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 hp μ ν]
  exact transportCost_edist_rpow_le_of_isMultiscalePartition hp0 hp hP μ ν hmass

/-- **Multiscale Wasserstein bound (`ℝ≥0∞`, without `1/2` factor)**: weakened version of
`MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition` dropping the `(2 : ℝ≥0∞)⁻¹`
factor. -/
theorem wassersteinEDist_rpow_le_of_isMultiscalePartition'
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      ENNReal.ofReal (r kStar) ^ p.toReal * μ Set.univ +
        ∑ k ∈ Finset.Icc 1 kStar,
          ENNReal.ofReal (r (k - 1)) ^ p.toReal *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
  refine (wassersteinEDist_rpow_le_of_isMultiscalePartition hd hp0 hp hmass hP).trans ?_
  gcongr
  calc (2 : ℝ≥0∞)⁻¹ * _ ≤ 1 * _ := by gcongr; norm_num
    _ = _ := one_mul _

/-- Finiteness of `TauCeti.wassersteinEDist p μ ν` for equal-mass finite measures admitting a
multiscale partition. -/
theorem wassersteinEDist_ne_top_of_isMultiscalePartition
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r) :
    TauCeti.wassersteinEDist p μ ν ≠ ∞ := by
  have hrhs : ENNReal.ofReal (r kStar) ^ p.toReal * μ Set.univ +
      (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
        ENNReal.ofReal (r (k - 1)) ^ p.toReal *
          ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (measure_ne_top μ _), ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.2 fun k _ ↦
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          ENNReal.ofReal_ne_top) (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.ofReal_ne_top))⟩
  have hpow : TauCeti.wassersteinEDist p μ ν ^ p.toReal ≠ ∞ :=
    ne_top_of_le_ne_top hrhs (wassersteinEDist_rpow_le_of_isMultiscalePartition hd hp0 hp hmass hP)
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp)] at hpow
  exact hpow rfl

private lemma ofReal_multiscale_rhs {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {q : ℝ} (hq : 0 < q) {μ ν : Measure X} [IsFiniteMeasure μ]
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r) :
    ENNReal.ofReal (r kStar) ^ q * μ Set.univ +
        (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
          ENNReal.ofReal (r (k - 1)) ^ q *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| =
      ENNReal.ofReal (r kStar ^ q * (μ Set.univ).toReal +
        2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
          r (k - 1) ^ q * ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  have hterm0 : ENNReal.ofReal (r kStar) ^ q * μ Set.univ =
      ENNReal.ofReal (r kStar ^ q * (μ Set.univ).toReal) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hP.r_nonneg kStar le_rfl) hq.le]
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hP.r_nonneg kStar le_rfl) q)]
  have hsum : ∑ k ∈ Finset.Icc 1 kStar,
      ENNReal.ofReal (r (k - 1)) ^ q *
        ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 kStar,
        r (k - 1) ^ q * ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg
      (Real.rpow_nonneg (hP.r_nonneg (k - 1) (by have := (Finset.mem_Icc.1 hk).2; omega)) q)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hrk : 0 ≤ r (k - 1) := hP.r_nonneg (k - 1) (by have := (Finset.mem_Icc.1 hk).2; omega)
    rw [ENNReal.ofReal_rpow_of_nonneg hrk hq.le,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hrk q)]
  have htwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [hterm0, hsum, htwo, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (hP.r_nonneg kStar le_rfl) q)
      ENNReal.toReal_nonneg) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (Real.rpow_nonneg (hP.r_nonneg (k - 1) (by have := (Finset.mem_Icc.1 hk).2; omega)) q)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))]

/-- **Multiscale Wasserstein bound (`ℝ`, sharp `1/2` factor)**: real-valued form of
`MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition` for any real exponent `0 < q`. -/
theorem wassersteinDist_rpow_le_of_isMultiscalePartition
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {q : ℝ} (hq : 0 < q)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ^ q ≤
      r kStar ^ q * (μ Set.univ).toReal +
        2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
          r (k - 1) ^ q * ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hp : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hfin := wassersteinEDist_ne_top_of_isMultiscalePartition hd hp0 hp hmass hP
  have hbound := wassersteinEDist_rpow_le_of_isMultiscalePartition hd hp0 hp hmass hP
  rw [ENNReal.toReal_ofReal hq.le, ofReal_multiscale_rhs hq hP] at hbound
  conv_lhs at hbound => rw [← ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (Real.rpow_nonneg (hP.r_nonneg kStar le_rfl) q) ENNReal.toReal_nonneg)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (Real.rpow_nonneg (hP.r_nonneg (k - 1) (by have := (Finset.mem_Icc.1 hk).2; omega)) q)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))))).1 hbound

/-- **Multiscale Wasserstein bound (`ℝ`, without `1/2` factor)**: weakened real-valued form of
`MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition` dropping the `2⁻¹` factor. -/
theorem wassersteinDist_rpow_le_of_isMultiscalePartition'
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {q : ℝ} (hq : 0 < q)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {r : ℕ → ℝ}
    (hP : IsMultiscalePartition kStar ι Q r) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ^ q ≤
      r kStar ^ q * (μ Set.univ).toReal +
        ∑ k ∈ Finset.Icc 1 kStar,
          r (k - 1) ^ q * ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
  refine (wassersteinDist_rpow_le_of_isMultiscalePartition hd hq hmass hP).trans ?_
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 kStar,
      r (k - 1) ^ q * ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal| :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (Real.rpow_nonneg (hP.r_nonneg (k - 1) (by have := (Finset.mem_Icc.1 hk).2; omega)) q)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  linarith

end MultiscaleBounds

/-! ### 3. Dyadic Wasserstein bounds (Weed–Bach Proposition 1) -/

section DyadicBounds

private lemma ofReal_dyadicLevelRadius_rpow {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {δ : ℝ} (hδ : 0 ≤ δ) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    ENNReal.ofReal (dyadicLevelRadius X δ k) ^ q =
      Metric.ediam (Set.univ : Set X) ^ q * ENNReal.ofReal δ ^ (q * (k : ℝ)) := by
  rw [dyadicLevelRadius_def, ENNReal.ofReal_mul (pow_nonneg hδ k),
    ENNReal.mul_rpow_of_nonneg _ _ hq, Metric.diam,
    ENNReal.ofReal_toReal (Bornology.IsBounded.all _).ediam_ne_top,
    mul_comm (ENNReal.ofReal (δ ^ k) ^ q), ENNReal.ofReal_pow hδ, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, mul_comm (k : ℝ) q]

/-- **Dyadic Wasserstein bound for equal-mass finite measures (`ℝ≥0∞`, sharp `1/2` factor)**:
specialization of `MeasureTheory.wassersteinEDist_rpow_le_of_isMultiscalePartition` to a
`MeasureTheory.IsDyadicPartition`. -/
theorem wassersteinEDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : IsDyadicPartition kStar ι Q δ) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      Metric.ediam (Set.univ : Set X) ^ p.toReal *
        (ENNReal.ofReal δ ^ (p.toReal * (kStar : ℝ)) * μ Set.univ +
          (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
            ENNReal.ofReal δ ^ (p.toReal * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hP := isMultiscalePartition_of_isDyadicPartition hD
  have hbase := wassersteinEDist_rpow_le_of_isMultiscalePartition hd hp0 hp hmass hP
  have hsum : ∑ k ∈ Finset.Icc 1 kStar,
      ENNReal.ofReal (dyadicLevelRadius X δ (k - 1)) ^ p.toReal *
        ∑ i : dyadicLevelIndex ι k,
          ENNReal.ofReal |(μ (dyadicLevelCell Q k i)).toReal -
            (ν (dyadicLevelCell Q k i)).toReal| =
      Metric.ediam (Set.univ : Set X) ^ p.toReal *
        ∑ k ∈ Finset.Icc 1 kStar,
          ENNReal.ofReal δ ^ (p.toReal * ((k - 1 : ℕ) : ℝ)) *
            ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.1 hk).1)
    rw [ofReal_dyadicLevelRadius_rpow hD.delta_nonneg hp_pos.le, mul_assoc]; rfl
  refine hbase.trans_eq ?_
  rw [ofReal_dyadicLevelRadius_rpow hD.delta_nonneg hp_pos.le, hsum, mul_add, mul_assoc]
  congr 1; ac_rfl

/-- **Weed–Bach dyadic multiscale bound for probability measures (`ℝ≥0∞`, sharp `1/2` factor)**:
for any probability measures `μ, ν` and `MeasureTheory.IsDyadicPartition` of depth `kStar` and
ratio `δ`, `W_p(μ, ν) ^ p` is bounded by `ediam(X) ^ p` times the dyadic scale sum with factor
`2⁻¹`. -/
theorem wassersteinEDist_rpow_le_of_isDyadicPartition
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : IsDyadicPartition kStar ι Q δ) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      Metric.ediam (Set.univ : Set X) ^ p.toReal *
        (ENNReal.ofReal δ ^ (p.toReal * (kStar : ℝ)) +
          (2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
            ENNReal.ofReal δ ^ (p.toReal * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  simpa only [measure_univ (μ := μ), mul_one] using
    wassersteinEDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq hd hp0 hp
      ((measure_univ (μ := μ)).trans (measure_univ (μ := ν)).symm) hD

/-- **Weed–Bach dyadic multiscale bound for probability measures (`ℝ≥0∞`, without `1/2` factor)**:
weakened form dropping the `(2 : ℝ≥0∞)⁻¹` factor. -/
theorem wassersteinEDist_rpow_le_of_isDyadicPartition'
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : IsDyadicPartition kStar ι Q δ) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      Metric.ediam (Set.univ : Set X) ^ p.toReal *
        (ENNReal.ofReal δ ^ (p.toReal * (kStar : ℝ)) +
          ∑ k ∈ Finset.Icc 1 kStar,
            ENNReal.ofReal δ ^ (p.toReal * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, ENNReal.ofReal |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  refine (wassersteinEDist_rpow_le_of_isDyadicPartition hd hp0 hp μ ν hD).trans ?_
  gcongr
  calc (2 : ℝ≥0∞)⁻¹ * _ ≤ 1 * _ := by gcongr; norm_num
    _ = _ := one_mul _

private lemma dyadicLevelRadius_rpow_real {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hδ : 0 ≤ δ) (q : ℝ) (k : ℕ) :
    dyadicLevelRadius X δ k ^ q =
      Metric.diam (Set.univ : Set X) ^ q * δ ^ (q * (k : ℝ)) := by
  rw [dyadicLevelRadius_def, Real.mul_rpow (pow_nonneg hδ k) Metric.diam_nonneg,
    mul_comm ((δ ^ k) ^ q), ← Real.rpow_natCast δ k, ← Real.rpow_mul hδ, mul_comm (k : ℝ) q]

/-- **Dyadic Wasserstein bound for equal-mass finite measures (`ℝ`, sharp `1/2` factor)**:
real-valued form of `MeasureTheory.wassersteinEDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq`
for any real exponent `0 < q`. -/
theorem wassersteinDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {q : ℝ} (hq : 0 < q)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : IsDyadicPartition kStar ι Q δ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ^ q ≤
      Metric.diam (Set.univ : Set X) ^ q *
        (δ ^ (q * (kStar : ℝ)) * (μ Set.univ).toReal +
          2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
            δ ^ (q * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  have hbase := wassersteinDist_rpow_le_of_isMultiscalePartition hd hq hmass
    (isMultiscalePartition_of_isDyadicPartition hD)
  have hsum : ∑ k ∈ Finset.Icc 1 kStar,
      dyadicLevelRadius X δ (k - 1) ^ q *
        ∑ i : dyadicLevelIndex ι k,
          |(μ (dyadicLevelCell Q k i)).toReal - (ν (dyadicLevelCell Q k i)).toReal| =
      Metric.diam (Set.univ : Set X) ^ q *
        ∑ k ∈ Finset.Icc 1 kStar,
          δ ^ (q * ((k - 1 : ℕ) : ℝ)) *
            ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.1 hk).1)
    rw [dyadicLevelRadius_rpow_real hD.delta_nonneg q, mul_assoc]; rfl
  refine hbase.trans_eq ?_
  rw [dyadicLevelRadius_rpow_real hD.delta_nonneg q, hsum, mul_add, mul_assoc]
  congr 1; ring

/-- **Weed–Bach dyadic multiscale bound for probability measures (`ℝ`, sharp `1/2` factor)**: for
any probability measures `μ, ν`, real exponent `0 < q`, and `MeasureTheory.IsDyadicPartition` of
depth `kStar` and ratio `δ`, `W_q(μ, ν) ^ q` is bounded by `diam(X) ^ q` times the dyadic scale
sum with factor `2⁻¹`. -/
theorem wassersteinDist_rpow_le_of_isDyadicPartition
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {q : ℝ} (hq : 0 < q)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : IsDyadicPartition kStar ι Q δ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ^ q ≤
      Metric.diam (Set.univ : Set X) ^ q *
        (δ ^ (q * (kStar : ℝ)) +
          2⁻¹ * ∑ k ∈ Finset.Icc 1 kStar,
            δ ^ (q * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  simpa only [measure_univ (μ := μ), ENNReal.toReal_one, mul_one] using
    wassersteinDist_rpow_le_of_isDyadicPartition_of_measure_univ_eq hd hq
      ((measure_univ (μ := μ)).trans (measure_univ (μ := ν)).symm) hD

/-- **Weed–Bach dyadic multiscale bound for probability measures (`ℝ`, without `1/2` factor)**:
weakened real-valued form dropping the `2⁻¹` factor. -/
theorem wassersteinDist_rpow_le_of_isDyadicPartition'
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {q : ℝ} (hq : 0 < q)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {kStar : ℕ} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {Q : ∀ k, ι k → Set X} {δ : ℝ}
    (hD : IsDyadicPartition kStar ι Q δ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ^ q ≤
      Metric.diam (Set.univ : Set X) ^ q *
        (δ ^ (q * (kStar : ℝ)) +
          ∑ k ∈ Finset.Icc 1 kStar,
            δ ^ (q * ((k - 1 : ℕ) : ℝ)) *
              ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) := by
  refine (wassersteinDist_rpow_le_of_isDyadicPartition hd hq μ ν hD).trans ?_
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 kStar,
      δ ^ (q * ((k - 1 : ℕ) : ℝ)) * ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal| :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg hD.delta_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg Metric.diam_nonneg q)

end DyadicBounds

/-! ### 4. Bounded-diameter `W_p`--`W_1` interpolation -/

section DiamInterpolation

/-- **Bounded-diameter `W_p^p`--`W_1` interpolation (`ℝ≥0∞`)**: on any bounded pseudometric space,
for `1 ≤ p < ∞` and equal-mass finite measures `μ` and `ν`,
`W_p(μ, ν) ^ p ≤ ediam(X) ^ (p - 1) * W_1(μ, ν)`. -/
theorem wassersteinEDist_rpow_le_ediam_rpow_mul_wassersteinEDist_one
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      Metric.ediam (Set.univ : Set X) ^ (p.toReal - 1) * TauCeti.wassersteinEDist 1 μ ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hsub_nonneg : 0 ≤ p.toReal - 1 := sub_nonneg.2 hp_real
  let D : ℝ≥0∞ := Metric.ediam (Set.univ : Set X)
  have hD_top : D ≠ ∞ := (Bornology.IsBounded.all _).ediam_ne_top
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 hp μ ν,
    TauCeti.wassersteinEDist_one_eq_transportCost hd μ ν]
  rcases eq_or_ne (D ^ (p.toReal - 1)) 0 with ha0 | ha0
  · have hD0 : D = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp ha0 with ⟨h0, _⟩ | ⟨h_top, _⟩
      · exact h0
      · exact False.elim (hD_top h_top)
    have hcost0 : (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) = fun _ ↦ 0 := by
      funext z
      have hdz : edist z.1 z.2 = 0 :=
        le_antisymm ((Metric.edist_le_ediam_of_mem (mem_univ z.1) (mem_univ z.2)).trans_eq hD0)
          bot_le
      rw [hdz, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hcost0, TauCeti.transportCost_zero (TauCeti.exists_isCoupling_iff.2 hmass)]
    exact bot_le
  · have ha_top : D ^ (p.toReal - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hsub_nonneg hD_top
    have hmono : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≤
        TauCeti.transportCost (fun z : X × X ↦ D ^ (p.toReal - 1) * edist z.1 z.2) μ ν := by
      refine TauCeti.transportCost_mono fun z ↦ ?_
      have hzD : edist z.1 z.2 ≤ D := Metric.edist_le_ediam_of_mem (mem_univ z.1) (mem_univ z.2)
      calc edist z.1 z.2 ^ p.toReal
          = edist z.1 z.2 ^ (p.toReal - 1 + 1) := by ring_nf
        _ = edist z.1 z.2 ^ (p.toReal - 1) * edist z.1 z.2 ^ (1 : ℝ) :=
            ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 hsub_nonneg zero_le_one
        _ = edist z.1 z.2 ^ (p.toReal - 1) * edist z.1 z.2 := by rw [ENNReal.rpow_one]
        _ ≤ D ^ (p.toReal - 1) * edist z.1 z.2 := by gcongr
    exact hmono.trans_eq (TauCeti.transportCost_const_mul ha0 ha_top)

/-- **Bounded-diameter `W_p`--`W_1` interpolation (`ℝ≥0∞`)**: on any bounded pseudometric space,
for `1 ≤ p < ∞` and equal-mass finite measures `μ` and `ν`,
`W_p(μ, ν) ≤ ediam(X) ^ (1 - 1/p) * W_1(μ, ν) ^ (1/p)`. -/
theorem wassersteinEDist_le_ediam_rpow_mul_wassersteinEDist_one
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist p μ ν ≤
      Metric.ediam (Set.univ : Set X) ^ (1 - p.toReal⁻¹) *
        TauCeti.wassersteinEDist 1 μ ν ^ p.toReal⁻¹ := by
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hinv_nonneg : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 hp_pos.le
  have hpow := ENNReal.rpow_le_rpow
    (wassersteinEDist_rpow_le_ediam_rpow_mul_wassersteinEDist_one hd hp1 hp hmass) hinv_nonneg
  rw [ENNReal.rpow_rpow_inv hp_pos.ne', ENNReal.mul_rpow_of_nonneg _ _ hinv_nonneg] at hpow
  refine hpow.trans_eq ?_
  congr 1; rw [← ENNReal.rpow_mul, sub_mul, mul_inv_cancel₀ hp_pos.ne', one_mul]

private lemma wassersteinEDist_one_ne_top_of_boundedSpace
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ Set.univ⟩
  rw [TauCeti.wassersteinEDist_one_eq_transportCost hd μ ν]
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (Bornology.IsBounded.all (Set.univ : Set X)).ediam_ne_top
      (measure_ne_top μ Set.univ)) ?_
  exact TauCeti.transportCost_le_mul_of_ae_mem (c := fun z : X × X ↦ edist z.1 z.2)
    MeasurableSet.univ MeasurableSet.univ
    (fun x hx y hy ↦ Metric.edist_le_ediam_of_mem (s := Set.univ) hx hy)
    (ae_of_all _ fun _ ↦ mem_univ _) (ae_of_all _ fun _ ↦ mem_univ _) hmass

/-- **Bounded-diameter `W_p`--`W_1` interpolation (`ℝ`, `ℝ≥0∞`-exponent form)**: real-valued form
of `MeasureTheory.wassersteinEDist_le_ediam_rpow_mul_wassersteinEDist_one` for `1 ≤ p < ∞`. -/
theorem wassersteinEDist_toReal_le_diam_rpow_mul_wassersteinEDist_one_toReal
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤
      Metric.diam (Set.univ : Set X) ^ (1 - p.toReal⁻¹) *
        (TauCeti.wassersteinEDist 1 μ ν).toReal ^ p.toReal⁻¹ := by
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hinv_nonneg : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 hp_pos.le
  have h1inv_nonneg : 0 ≤ 1 - p.toReal⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp_real)
  have hW1_fin := wassersteinEDist_one_ne_top_of_boundedSpace hd hmass
  have hD_fin : Metric.ediam (Set.univ : Set X) ≠ ∞ := (Bornology.IsBounded.all _).ediam_ne_top
  have hWp_fin : TauCeti.wassersteinEDist p μ ν ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1inv_nonneg hD_fin)
      (ENNReal.rpow_ne_top_of_nonneg hinv_nonneg hW1_fin))
      (wassersteinEDist_le_ediam_rpow_mul_wassersteinEDist_one hd hp1 hp hmass)
  have hbound := wassersteinEDist_le_ediam_rpow_mul_wassersteinEDist_one hd hp1 hp hmass
  rw [← ENNReal.ofReal_toReal hWp_fin, ← ENNReal.ofReal_toReal hW1_fin,
    ← ENNReal.ofReal_toReal hD_fin, ← Metric.diam,
    ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg h1inv_nonneg,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hinv_nonneg,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg Metric.diam_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))).1 hbound

/-- **Bounded-diameter `W_q`--`W_1` interpolation (`ℝ`, real-exponent form)**: on any bounded
pseudometric space, for `1 ≤ q` and equal-mass finite measures `μ` and `ν`,
`W_q(μ, ν) ≤ diam(X) ^ (1 - 1/q) * W_1(μ, ν) ^ (1/q)`. -/
theorem wassersteinDist_le_diam_rpow_mul_wassersteinDist_one
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {q : ℝ} (hq : 1 ≤ q)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ≤
      Metric.diam (Set.univ : Set X) ^ (1 - q⁻¹) *
        (TauCeti.wassersteinEDist 1 μ ν).toReal ^ q⁻¹ := by
  have hp1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hq)] using
    wassersteinEDist_toReal_le_diam_rpow_mul_wassersteinEDist_one_toReal hd hp1
      ENNReal.ofReal_ne_top hmass

end DiamInterpolation

/-! ### 5. Positive and negative sharpness witnesses -/

section Witnesses

private lemma two_point_ediam_univ {a b : ℝ} (hab : a ≤ b) :
    Metric.ediam (Set.univ : Set ({a, b} : Set ℝ)) = ENNReal.ofReal (b - a) := by
  refine le_antisymm (Metric.ediam_le_of_forall_dist_le fun x _ y _ ↦ ?_) ?_
  · rcases x.property with hx | hx <;> rcases y.property with hy | hy
    all_goals try rw [mem_singleton_iff] at hx
    all_goals try rw [mem_singleton_iff] at hy
    all_goals simp [Subtype.dist_eq, Real.dist_eq, hx, hy, hab, abs_of_nonpos (sub_nonpos.2 hab),
      abs_of_nonneg (sub_nonneg.2 hab)]
  · have hle := Metric.edist_le_ediam_of_mem
      (mem_univ (⟨a, Or.inl rfl⟩ : ({a, b} : Set ℝ)))
      (mem_univ (⟨b, Or.inr rfl⟩ : ({a, b} : Set ℝ)))
    rwa [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab),
      neg_sub] at hle

private lemma two_point_diam_univ {a b : ℝ} (hab : a ≤ b) :
    Metric.diam (Set.univ : Set ({a, b} : Set ℝ)) = b - a := by
  rw [Metric.diam, two_point_ediam_univ hab, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

private abbrev twoFourIndex (k : ℕ) : Type :=
  Fin (if k = 1 then 2 else 4)

private def twoFourCell (x₀ x₁ x₂ x₃ : ({(0 : ℝ), 1 / 4, 3 / 4, 1} : Set ℝ)) :
    (k : ℕ) → twoFourIndex k → Set ({(0 : ℝ), 1 / 4, 3 / 4, 1} : Set ℝ)
  | 1 => fun i : Fin 2 ↦ if i = 0 then {x₀, x₁} else {x₂, x₃}
  | 0 => fun i : Fin 4 ↦ if i = 0 then {x₀} else if i = 1 then {x₁} else if i = 2 then {x₂}
      else {x₃}
  | _ + 2 => fun i : Fin 4 ↦ if i = 0 then {x₀} else if i = 1 then {x₁} else if i = 2 then {x₂}
      else {x₃}

private abbrev oneOneTwoIndex (k : ℕ) : Type :=
  Fin (if k = 3 then 2 else 1)

private def oneOneTwoCell (x₀ x₁ : ({(0 : ℝ), 1 / 4} : Set ℝ)) :
    (k : ℕ) → oneOneTwoIndex k → Set ({(0 : ℝ), 1 / 4} : Set ℝ)
  | 0 => fun _ ↦ Set.univ
  | 1 => fun _ ↦ Set.univ
  | 2 => fun _ ↦ Set.univ
  | 3 => fun i : Fin 2 ↦ if i = 0 then {x₀} else {x₁}
  | _ + 4 => fun _ ↦ Set.univ

private lemma halfDirac_singleton_left {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {a b x : X} (ha : a = x) (hb : b ≠ x) :
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) {x} = (2 : ℝ≥0∞)⁻¹ := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), ha, hb]

private lemma halfDirac_singleton_right {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {a b x : X} (ha : a ≠ x) (hb : b = x) :
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) {x} = (2 : ℝ≥0∞)⁻¹ := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), ha, hb]

private lemma halfDirac_singleton_zero {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {a b x : X} (ha : a ≠ x) (hb : b ≠ x) :
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) {x} = 0 := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), ha, hb]

/-- **Positive witness on a two-point space (`Fin 2` index)**: on `S = ({0, 1} : Set ℝ)`,
the single-level dyadic partition `ι 1 = Fin 2` with `δ = 1/2` and `μ = 1/2 δ_0 + 1/2 δ_1`,
`ν = δ_0` satisfies `MeasureTheory.IsDyadicPartition` and attains equality in
`MeasureTheory.wassersteinDist_le_diam_rpow_mul_wassersteinDist_one` at `q = 2`. -/
theorem exists_dyadicPartition_finTwo_sharp_witness :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k)) (Q : ∀ k, ι k → Set ({(0 : ℝ), 1} : Set ℝ))
      (μ ν : Measure ({(0 : ℝ), 1} : Set ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsDyadicPartition 1 ι Q (1 / 2) ∧
      (TauCeti.wassersteinEDist 2 μ ν).toReal =
        Metric.diam (Set.univ : Set ({(0 : ℝ), 1} : Set ℝ)) ^ (1 - (2 : ℝ)⁻¹) *
          (TauCeti.wassersteinEDist 1 μ ν).toReal ^ (2 : ℝ)⁻¹ ∧
      0 < (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  let S := ({(0 : ℝ), 1} : Set ℝ)
  let x₀ : S := ⟨0, Or.inl rfl⟩
  let x₁ : S := ⟨1, Or.inr rfl⟩
  have hx01 : x₀ ≠ x₁ := by
    intro h; have hval := congrArg Subtype.val h; norm_num [x₀, x₁] at hval
  let ι : ℕ → Type := fun _ ↦ Fin 2
  let Q : ∀ k, ι k → Set S := fun _ i ↦ if i = 0 then {x₀} else {x₁}
  let μ : Measure S := (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁
  let ν : Measure S := Measure.dirac x₀
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, show ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) = 1 from by
      simpa only [one_div] using ENNReal.add_halves 1]⟩
  have hD : IsDyadicPartition 1 ι Q (1 / 2) := by
    refine ⟨le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ i; dsimp only [Q]; split_ifs <;> exact measurableSet_singleton _
    · intro _ _ _ i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [onFun, Q] using Set.disjoint_singleton.2 hx01
      · simpa [onFun, Q] using Set.disjoint_singleton.2 hx01.symm
      · exact absurd rfl hij
    · intro _ _ _; ext y; simp only [mem_iUnion, mem_univ, iff_true]
      rcases y.property with hy0 | hy1
      · exact ⟨0, by simp [Q, show y = x₀ from Subtype.ext hy0]⟩
      · rw [mem_singleton_iff] at hy1
        exact ⟨1, by simp [Q, show y = x₁ from Subtype.ext hy1]⟩
    · intro k hk1 hk2 i
      obtain rfl : k = 1 := Nat.le_antisymm hk2 hk1
      have hdiam0 : Metric.ediam (Q 1 i) = 0 := by
        dsimp only [Q]; split_ifs <;> exact Metric.ediam_singleton
      rw [hdiam0]; exact bot_le
    · intro k hk1 hk2; omega
  have hw_eval (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
      (TauCeti.wassersteinEDist p μ ν).toReal = (2⁻¹ : ℝ) ^ p.toReal⁻¹ := by
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hx_dist : edist x₁ x₀ = 1 := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq]; norm_num [x₀, x₁]
    have hpow : TauCeti.wassersteinEDist p μ ν ^ p.toReal = (2 : ℝ≥0∞)⁻¹ := by
      have hm : Measurable (fun x : S ↦ edist x x₀) := measurable_id.edist measurable_const
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist p μ x₀,
        TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hm.aemeasurable]
      simp only [μ, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_dirac' _ (hm.pow_const _), lintegral_dirac' _ (hm.pow_const _)]
      simp [edist_self, ENNReal.zero_rpow_of_pos hp_pos, hx_dist]
    have hW : TauCeti.wassersteinEDist p μ ν = ((2 : ℝ≥0∞)⁻¹) ^ p.toReal⁻¹ := by
      calc TauCeti.wassersteinEDist p μ ν
          = (TauCeti.wassersteinEDist p μ ν ^ p.toReal) ^ p.toReal⁻¹ :=
            (ENNReal.rpow_rpow_inv hp_pos.ne' _).symm
        _ = ((2 : ℝ≥0∞)⁻¹) ^ p.toReal⁻¹ := by rw [hpow]
    have htwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hW, htwo, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (inv_nonneg.2 hp_pos.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)]
  refine ⟨ι, inferInstance, Q, μ, ν, hμ_prob, inferInstance, hD, ?_, ?_⟩
  · rw [hw_eval 2 two_ne_zero ENNReal.ofNat_ne_top,
      hw_eval 1 one_ne_zero ENNReal.one_ne_top,
      two_point_diam_univ (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  · rw [hw_eval 2 two_ne_zero ENNReal.ofNat_ne_top]; positivity

private lemma isDyadicPartition_twoFour :
    let S := ({(0 : ℝ), 1 / 4, 3 / 4, 1} : Set ℝ)
    let x₀ : S := ⟨0, Or.inl rfl⟩
    let x₁ : S := ⟨1 / 4, Or.inr (Or.inl rfl)⟩
    let x₂ : S := ⟨3 / 4, Or.inr (Or.inr (Or.inl rfl))⟩
    let x₃ : S := ⟨1, Or.inr (Or.inr (Or.inr rfl))⟩
    Metric.diam (Set.univ : Set S) = 1 ∧
      IsDyadicPartition 2 twoFourIndex (twoFourCell x₀ x₁ x₂ x₃) (1 / 2) := by
  intro S x₀ x₁ x₂ x₃
  have hS_diam : Metric.diam (Set.univ : Set S) = 1 := by
    rw [Metric.diam]
    have hed : Metric.ediam (Set.univ : Set S) = 1 := by
      refine le_antisymm ?_ ?_
      · refine (Metric.ediam_le_of_forall_dist_le (C := 1) fun a _ b _ ↦ ?_).trans (by simp)
        have ha : (0 : ℝ) ≤ a.val ∧ a.val ≤ 1 := by
          rcases a.property with h | h | h | h <;> try rw [mem_singleton_iff] at h
          all_goals norm_num [h]
        have hb : (0 : ℝ) ≤ b.val ∧ b.val ≤ 1 := by
          rcases b.property with h | h | h | h <;> try rw [mem_singleton_iff] at h
          all_goals norm_num [h]
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]; constructor <;> linarith
      · have hle := Metric.edist_le_ediam_of_mem (mem_univ x₀) (mem_univ x₃)
        rwa [Subtype.edist_eq, edist_dist, Real.dist_eq,
          show |x₀.val - x₃.val| = 1 from by norm_num [x₀, x₃], ENNReal.ofReal_one] at hle
    rw [hed, ENNReal.toReal_one]
  have hne01 : x₀ ≠ x₁ := by intro h; have := congrArg Subtype.val h; norm_num [x₀, x₁] at this
  have hne02 : x₀ ≠ x₂ := by intro h; have := congrArg Subtype.val h; norm_num [x₀, x₂] at this
  have hne03 : x₀ ≠ x₃ := by intro h; have := congrArg Subtype.val h; norm_num [x₀, x₃] at this
  have hne12 : x₁ ≠ x₂ := by intro h; have := congrArg Subtype.val h; norm_num [x₁, x₂] at this
  have hne13 : x₁ ≠ x₃ := by intro h; have := congrArg Subtype.val h; norm_num [x₁, x₃] at this
  have hne23 : x₂ ≠ x₃ := by intro h; have := congrArg Subtype.val h; norm_num [x₂, x₃] at this
  refine ⟨hS_diam, ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk1 hk2 i; interval_cases k
    · fin_cases i <;> simp [twoFourCell]
    · fin_cases i <;> exact measurableSet_singleton _
  · intro k hk1 hk2 i j hij; interval_cases k
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [onFun, twoFourCell, Set.disjoint_left, hne02, hne03, hne12, hne13]
      · simp [onFun, twoFourCell, Set.disjoint_left, hne02.symm, hne03.symm, hne12.symm,
          hne13.symm]
      · exact absurd rfl hij
    · fin_cases i <;> fin_cases j <;> simp [onFun, twoFourCell] at hij ⊢
      all_goals simp [hne01, hne02, hne03, hne12, hne13, hne23,
        hne01.symm, hne02.symm, hne03.symm, hne12.symm, hne13.symm, hne23.symm]
  · intro k hk1 hk2; interval_cases k
    · ext y; simp only [twoFourCell, mem_univ, iff_true]
      rcases y.property with hy | hy | hy | hy
      · exact mem_iUnion.2 ⟨0, by simp [show y = x₀ from Subtype.ext hy]⟩
      · exact mem_iUnion.2 ⟨0, by simp [show y = x₁ from Subtype.ext hy]⟩
      · exact mem_iUnion.2 ⟨1, by simp [show y = x₂ from Subtype.ext hy]⟩
      · rw [mem_singleton_iff] at hy
        exact mem_iUnion.2 ⟨1, by simp [show y = x₃ from Subtype.ext hy]⟩
    · ext y; simp only [twoFourCell, mem_univ, iff_true]
      rcases y.property with hy | hy | hy | hy
      · exact mem_iUnion.2 ⟨(0 : Fin 4), by simp [show y = x₀ from Subtype.ext hy]⟩
      · exact mem_iUnion.2 ⟨(1 : Fin 4), by simp [show y = x₁ from Subtype.ext hy]⟩
      · exact mem_iUnion.2 ⟨(2 : Fin 4), by simp [show y = x₂ from Subtype.ext hy]⟩
      · rw [mem_singleton_iff] at hy
        exact mem_iUnion.2 ⟨(3 : Fin 4), by simp [show y = x₃ from Subtype.ext hy]⟩
  · intro k hk1 hk2 i; interval_cases k
    · rw [hS_diam]; fin_cases i
      · refine (Metric.ediam_le_of_forall_dist_le (C := 1 / 2) fun a ha b hb ↦ ?_).trans
          (by norm_num)
        dsimp only [twoFourCell] at ha hb
        simp only [Fin.zero_eta, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [Subtype.dist_eq, Real.dist_eq, x₀, x₁] <;> norm_num
      · refine (Metric.ediam_le_of_forall_dist_le (C := 1 / 2) fun a ha b hb ↦ ?_).trans
          (by norm_num)
        dsimp only [twoFourCell] at ha hb
        simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, mem_insert_iff,
          mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [Subtype.dist_eq, Real.dist_eq, x₂, x₃] <;> norm_num
    · have hdiam0 : Metric.ediam (twoFourCell x₀ x₁ x₂ x₃ 2 i) = 0 := by
        fin_cases i <;> exact Metric.ediam_singleton
      rw [hdiam0]; exact bot_le
  · intro k hk1 hk2 i j; obtain rfl : k = 1 := by omega
    fin_cases i <;> fin_cases j
    · exact Or.inl (by simp [twoFourCell])
    · exact Or.inr (by simp [twoFourCell, hne02, hne03])
    · exact Or.inl (by simp [twoFourCell])
    · exact Or.inr (by simp [twoFourCell, hne12, hne13])
    · exact Or.inr (by simp [twoFourCell, hne02.symm, hne12.symm])
    · exact Or.inl (by simp [twoFourCell])
    · exact Or.inr (by simp [twoFourCell, hne03.symm, hne13.symm])
    · exact Or.inl (by simp [twoFourCell])

/-- **Positive witness on a four-point space (`Fin 2` / `Fin 4` dyadic levels)**: on
`S = ({0, 1/4, 3/4, 1} : Set ℝ)` with `δ = 1/2` and `kStar = 2`, the laws
`μ = 1/2 δ_0 + 1/2 δ_{3/4}` and `ν = 1/2 δ_{1/4} + 1/2 δ_1` vanish in level-`1` cell
discrepancy while satisfying `1/16 ≤ W_2(μ, ν)^2 ≤ 5/16` via
`MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition`. -/
theorem exists_dyadicPartition_finFour_positive_witness :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k))
      (Q : ∀ k, ι k → Set ({(0 : ℝ), 1 / 4, 3 / 4, 1} : Set ℝ))
      (μ ν : Measure ({(0 : ℝ), 1 / 4, 3 / 4, 1} : Set ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsDyadicPartition 2 ι Q (1 / 2) ∧
      1 / 16 ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ^ (2 : ℝ) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ^ (2 : ℝ) ≤ 5 / 16 := by
  let S := ({(0 : ℝ), 1 / 4, 3 / 4, 1} : Set ℝ)
  let x₀ : S := ⟨0, Or.inl rfl⟩
  let x₁ : S := ⟨1 / 4, Or.inr (Or.inl rfl)⟩
  let x₂ : S := ⟨3 / 4, Or.inr (Or.inr (Or.inl rfl))⟩
  let x₃ : S := ⟨1, Or.inr (Or.inr (Or.inr rfl))⟩
  let Q := twoFourCell x₀ x₁ x₂ x₃
  let μ : Measure S := (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₂
  let ν : Measure S := (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₃
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, show ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) = 1 from by
      simpa only [one_div] using ENNReal.add_halves 1]⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, show ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) = 1 from by
      simpa only [one_div] using ENNReal.add_halves 1]⟩
  obtain ⟨hS_diam, hD⟩ := isDyadicPartition_twoFour
  have hne01 : x₀ ≠ x₁ := by intro h; have := congrArg Subtype.val h; norm_num [x₀, x₁] at this
  have hne02 : x₀ ≠ x₂ := by intro h; have := congrArg Subtype.val h; norm_num [x₀, x₂] at this
  have hne03 : x₀ ≠ x₃ := by intro h; have := congrArg Subtype.val h; norm_num [x₀, x₃] at this
  have hne12 : x₁ ≠ x₂ := by intro h; have := congrArg Subtype.val h; norm_num [x₁, x₂] at this
  have hne13 : x₁ ≠ x₃ := by intro h; have := congrArg Subtype.val h; norm_num [x₁, x₃] at this
  have hne23 : x₂ ≠ x₃ := by intro h; have := congrArg Subtype.val h; norm_num [x₂, x₃] at this
  have hlower : 1 / 16 ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ^ (2 : ℝ) := by
    have hW_ge : ENNReal.ofReal (1 / 4) ≤ TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν := by
      refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
      have hμ_supp : ∀ᵐ x ∂μ, x = x₀ ∨ x = x₂ := by
        rw [ae_iff]; refine le_antisymm ?_ bot_le
        calc μ {x : S | ¬(x = x₀ ∨ x = x₂)}
            ≤ μ ({x₀, x₂} : Set S)ᶜ := measure_mono fun x hx ↦ by
              simpa [mem_insert_iff, mem_singleton_iff] using hx
          _ = 0 := by
              have hS2 : MeasurableSet ({x₀, x₂} : Set S)ᶜ :=
                (MeasurableSet.insert (measurableSet_singleton _) _).compl
              simp [μ, Measure.dirac_apply' _ hS2]
      have hν_supp : ∀ᵐ y ∂ν, y = x₁ ∨ y = x₃ := by
        rw [ae_iff]; refine le_antisymm ?_ bot_le
        calc ν {y : S | ¬(y = x₁ ∨ y = x₃)}
            ≤ ν ({x₁, x₃} : Set S)ᶜ := measure_mono fun y hy ↦ by
              simpa [mem_insert_iff, mem_singleton_iff] using hy
          _ = 0 := by
              have hS2 : MeasurableSet ({x₁, x₃} : Set S)ᶜ :=
                (MeasurableSet.insert (measurableSet_singleton _) _).compl
              simp [ν, Measure.dirac_apply' _ hS2]
      have hae : ∀ᵐ z ∂π, ENNReal.ofReal (1 / 4) ≤ edist z.1 z.2 := by
        filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae hμ_supp,
          hπ.measurePreserving_snd.quasiMeasurePreserving.ae hν_supp] with z hz1 hz2
        obtain ⟨a, b⟩ := z; dsimp only at hz1 hz2 ⊢
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
          rw [Subtype.edist_eq, edist_dist, Real.dist_eq] <;>
          exact ENNReal.ofReal_le_ofReal (by norm_num [x₀, x₁, x₂, x₃])
      have hconst : eLpNorm (fun _ : S × S ↦ ENNReal.ofReal (1 / 4)) (ENNReal.ofReal 2) π =
          ENNReal.ofReal (1 / 4) := by
        have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
        rw [eLpNorm_const _ (by simp) (IsProbabilityMeasure.ne_zero π)]; simp
      rw [← hconst]
      exact eLpNorm_mono_eNorm_ae aemeasurable_const.aestronglyMeasurable
        (hae.mono fun z hz ↦ by simpa using hz)
    have hfin := wassersteinEDist_ne_top_of_isMultiscalePartition measurable_edist
      (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 2)).ne' ENNReal.ofReal_ne_top
      ((measure_univ (μ := μ)).trans (measure_univ (μ := ν)).symm)
      (isMultiscalePartition_of_isDyadicPartition hD)
    have hreal : 1 / 4 ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal := by
      rw [← ENNReal.ofReal_toReal hfin] at hW_ge
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hW_ge
    calc (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ^ (2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hreal (by norm_num)
  have hupper : (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν).toReal ^ (2 : ℝ) ≤ 5 / 16 := by
    have hb := wassersteinDist_rpow_le_of_isDyadicPartition measurable_edist
      (by norm_num : (0 : ℝ) < 2) μ ν hD
    rw [hS_diam, Real.one_rpow, one_mul, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hb
    refine hb.trans (le_of_eq ?_)
    have hQ10 : μ {x₀, x₁} = (2 : ℝ≥0∞)⁻¹ := by
      simp [μ, Measure.dirac_apply' _ (MeasurableSet.insert (measurableSet_singleton _) _),
        hne02.symm, hne12.symm]
    have hQ11 : μ {x₂, x₃} = (2 : ℝ≥0∞)⁻¹ := by
      simp [μ, Measure.dirac_apply' _ (MeasurableSet.insert (measurableSet_singleton _) _),
        hne02, hne03]
    have hQ10' : ν {x₀, x₁} = (2 : ℝ≥0∞)⁻¹ := by
      simp [ν, Measure.dirac_apply' _ (MeasurableSet.insert (measurableSet_singleton _) _),
        hne03.symm, hne13.symm]
    have hQ11' : ν {x₂, x₃} = (2 : ℝ≥0∞)⁻¹ := by
      simp [ν, Measure.dirac_apply' _ (MeasurableSet.insert (measurableSet_singleton _) _),
        hne12, hne13]
    have hs1 : ∑ i : twoFourIndex 1, |(μ (Q 1 i)).toReal - (ν (Q 1 i)).toReal| = 0 := by
      change ∑ i : Fin 2, _ = 0; rw [Fin.sum_univ_two]
      simp [Q, twoFourCell, hQ10, hQ10', hQ11, hQ11']
    have hs2 : ∑ i : twoFourIndex 2, |(μ (Q 2 i)).toReal - (ν (Q 2 i)).toReal| = 2 := by
      change ∑ i : Fin 4, _ = 2; rw [Fin.sum_univ_four]
      dsimp only [Q, twoFourCell, μ, ν]
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
      rw [halfDirac_singleton_left rfl hne02.symm, halfDirac_singleton_zero hne01.symm hne03.symm,
        halfDirac_singleton_zero hne01 hne12.symm, halfDirac_singleton_left rfl hne13.symm,
        halfDirac_singleton_right hne02 rfl, halfDirac_singleton_zero hne12 hne23.symm,
        halfDirac_singleton_zero hne03 hne23, halfDirac_singleton_right hne13 rfl]
      norm_num
    rw [hs1, hs2]; norm_num
  exact ⟨twoFourIndex, inferInstance, Q, μ, ν, hμ_prob, hν_prob, hD, hlower, hupper⟩

/-- **Negative sharpness witness (unscaled dyadic diameter fails)**: on `S = ({0, 1/4} : Set ℝ)`
with `δ = 1/2`, `kStar = 3`, `Q 1 = {univ}`, `Q 2 = {univ}`, `Q 3 = {{⟨0,_⟩}, {⟨1/4,_⟩}}`,
`μ = Measure.dirac ⟨0,_⟩`, `ν = Measure.dirac ⟨1/4,_⟩`, and `p = 1`, every cell satisfies the
unscaled diameter bound `Metric.ediam (Q k i) ≤ ENNReal.ofReal ((1 / 2) ^ k)`, yet the
`diam(S)`-prefactored Weed–Bach bound evaluates to `5 / 32 < 1 / 4 = W_1(μ, ν)`. -/
theorem exists_counterexample_unscaled_dyadic_diam :
    ∃ (ι : ℕ → Type) (_ : ∀ k, Fintype (ι k))
      (Q : ∀ k, ι k → Set ({(0 : ℝ), 1 / 4} : Set ℝ))
      (μ ν : Measure ({(0 : ℝ), 1 / 4} : Set ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ i, MeasurableSet (Q k i)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → Pairwise (Disjoint on Q k)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → (⋃ i, Q k i) = Set.univ) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ i, Metric.ediam (Q k i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ∧
      (∀ k, 1 ≤ k → k < 3 → ∀ (i : ι (k + 1)) (j : ι k),
        Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j)) ∧
      ¬ IsDyadicPartition 3 ι Q (1 / 2) ∧
      Metric.diam (Set.univ : Set ({(0 : ℝ), 1 / 4} : Set ℝ)) *
        ((1 / 2 : ℝ) ^ 3 + ∑ k ∈ Finset.Icc 1 3, (1 / 2 : ℝ) ^ (k - 1 : ℕ) *
          ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) = 5 / 32 ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 / 4 ∧
      Metric.diam (Set.univ : Set ({(0 : ℝ), 1 / 4} : Set ℝ)) *
        ((1 / 2 : ℝ) ^ 3 + ∑ k ∈ Finset.Icc 1 3, (1 / 2 : ℝ) ^ (k - 1 : ℕ) *
          ∑ i : ι k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) <
        (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  let S := ({(0 : ℝ), 1 / 4} : Set ℝ)
  let x₀ : S := ⟨0, Or.inl rfl⟩
  let x₁ : S := ⟨1 / 4, Or.inr rfl⟩
  have hx01 : x₀ ≠ x₁ := by
    intro h; have hval := congrArg Subtype.val h; norm_num [x₀, x₁] at hval
  let Q := oneOneTwoCell x₀ x₁
  let μ : Measure S := Measure.dirac x₀
  let ν : Measure S := Measure.dirac x₁
  have hS_ediam : Metric.ediam (Set.univ : Set S) = ENNReal.ofReal (1 / 4) := by
    simpa only [sub_zero] using two_point_ediam_univ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hS_diam : Metric.diam (Set.univ : Set S) = 1 / 4 := by
    simpa only [sub_zero] using two_point_diam_univ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hW1 : (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 / 4 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x₀ x₁, Subtype.edist_eq, edist_dist,
      Real.dist_eq]
    norm_num [x₀, x₁]
  have hbound_val :
      Metric.diam (Set.univ : Set S) *
        ((1 / 2 : ℝ) ^ 3 + ∑ k ∈ Finset.Icc 1 3, (1 / 2 : ℝ) ^ (k - 1 : ℕ) *
          ∑ i : oneOneTwoIndex k, |(μ (Q k i)).toReal - (ν (Q k i)).toReal|) = 5 / 32 := by
    rw [hS_diam, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    have h1 : ∑ i : oneOneTwoIndex 1, |(μ (Q 1 i)).toReal - (ν (Q 1 i)).toReal| = 0 := by
      simp [Q, oneOneTwoCell]
    have h2 : ∑ i : oneOneTwoIndex 2, |(μ (Q 2 i)).toReal - (ν (Q 2 i)).toReal| = 0 := by
      simp [Q, oneOneTwoCell]
    have h3 : ∑ i : oneOneTwoIndex 3, |(μ (Q 3 i)).toReal - (ν (Q 3 i)).toReal| = 2 := by
      change ∑ i : Fin 2, _ = 2; rw [Fin.sum_univ_two]
      simp only [Q, oneOneTwoCell, one_ne_zero, ↓reduceIte]
      have hμ0 : μ {x₀} = 1 := by simp [μ]
      have hμ1 : μ {x₁} = 0 := by simp [μ, hx01]
      have hν0 : ν {x₀} = 0 := by simp [ν, hx01.symm]
      have hν1 : ν {x₁} = 1 := by simp [ν]
      rw [hμ0, hμ1, hν0, hν1]; norm_num
    rw [h1, h2, h3]; norm_num
  refine ⟨oneOneTwoIndex, inferInstance, Q, μ, ν, inferInstance, inferInstance, ?_, ?_, ?_, ?_,
      ?_, ?_, hbound_val, hW1, ?_⟩
  · intro k hk1 hk3 i; interval_cases k
    · exact MeasurableSet.univ
    · exact MeasurableSet.univ
    · fin_cases i <;> simp [Q, oneOneTwoCell]
  · intro k hk1 hk3 i j hij; interval_cases k
    · exact absurd (by fin_cases i; fin_cases j; rfl : i = j) hij
    · exact absurd (by fin_cases i; fin_cases j; rfl : i = j) hij
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [onFun, Q, oneOneTwoCell] using Set.disjoint_singleton.2 hx01
      · simpa [onFun, Q, oneOneTwoCell] using Set.disjoint_singleton.2 hx01.symm
      · exact absurd rfl hij
  · intro k hk1 hk3; interval_cases k
    · exact iUnion_eq_univ_iff.2 fun _ ↦ ⟨(0 : Fin 1), mem_univ _⟩
    · exact iUnion_eq_univ_iff.2 fun _ ↦ ⟨(0 : Fin 1), mem_univ _⟩
    · ext y; simp only [Q, oneOneTwoCell, mem_iUnion, mem_univ, iff_true]
      rcases y.property with hy0 | hy1
      · exact ⟨0, by simp [show y = x₀ from Subtype.ext hy0]⟩
      · rw [mem_singleton_iff] at hy1
        exact ⟨1, by simp [show y = x₁ from Subtype.ext hy1]⟩
  · intro k hk1 hk3 i; interval_cases k
    · rw [show Q 1 i = Set.univ from rfl, hS_ediam]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [show Q 2 i = Set.univ from rfl, hS_ediam]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have hdiam0 : Metric.ediam (Q 3 i) = 0 := by fin_cases i <;> simp [Q, oneOneTwoCell]
      rw [hdiam0]; exact bot_le
  · intro k hk1 hk3 i j; interval_cases k
    · exact Or.inl Subset.rfl
    · exact Or.inl (subset_univ _)
  · intro hD
    have hd1 := hD.diam_le 1 le_rfl (by norm_num) (0 : Fin 1)
    rw [show Q 1 (0 : Fin 1) = Set.univ from rfl, hS_ediam, hS_diam] at hd1
    exact absurd ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hd1) (by norm_num)
  · rw [hbound_val, hW1]; norm_num

end Witnesses

end MeasureTheory
