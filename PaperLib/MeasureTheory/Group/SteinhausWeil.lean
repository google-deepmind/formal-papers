module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Asymmetric Steinhaus–Weil Theorems and Null-Measurable Automatic Continuity

Let `G` be a locally compact topological group equipped with its Borel `σ`-algebra and a left Haar
measure `μ` (`MeasureTheory.Measure.IsHaarMeasure μ`). Mathlib proves the classical single-set
Steinhaus theorem (`MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos_ne_top` and
`MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos`) showing that `E / E ∈ 𝓝 1` for Borel sets `E`
of positive measure. Harmonic analysis, ergodic theory, and descriptive group theory require three
further extensions:

1. **Null-measurable symmetric Steinhaus theorems**: extending both the right-quotient neighborhood
   property `E / E ∈ 𝓝 1` (`E * E⁻¹ ∈ 𝓝 1`, `1 ∈ interior (E / E)`) and its left-quotient
   counterpart `E⁻¹ * E ∈ 𝓝 1` (`1 ∈ interior (E⁻¹ * E)`) from Borel sets to `μ`-null-measurable
   subsets `E ⊆ G` under compact inner regularity or regularity of `μ`.
2. **Weil's asymmetric two-set interior theorems**: when multiplication `G × G → G` is product-Borel
   measurable (`MeasurableMul₂ G`) and `μ` is `σ`-finite and regular, Tonelli's theorem on `G × G`
   produces a left shift `x • B` overlapping `A` in positive measure whenever `A, B ⊆ G` are
   `μ`-null-measurable of positive measure (`MeasureTheory.exists_haar_inter_smul_pos`), from which
   `A / B`, `A * B⁻¹`, `A * B`, and `A⁻¹ * B` all have nonempty topological interior.
3. **Zero-or-clopen subgroup dichotomy and Weil–Mackey automatic continuity**: every subgroup
   `H ≤ G` containing a `μ`-null-measurable subset of positive finite measure is clopen, yielding
   the sharp dichotomy `μ H = 0 ∨ IsClopen (H : Set G)` for `μ`-null-measurable subgroups,
   connectedness rigidity `H = ⊤` when `G` is connected and `0 < μ H`, the compact index-volume
   identity `μ Set.univ = H.index * μ H` (`Finite (G ⧸ H)` and `H.FiniteIndex`) when `G` is
   compact, and automatic continuity of every group homomorphism `f : G →* H` into a Lindelöf
   topological group whose open preimages are `μ`-null-measurable.

Finally, we exhibit concrete positive, sharpness, and non-vacuity witnesses on `(ℝ, volume)` and
`ℚ ⊆ ℝ`, including a Hamel additive endomorphism `f : ℝ →+ ℝ` that is neither continuous nor
Lebesgue null-measurable.

## Main declarations

- `MeasureTheory.div_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.one_mem_interior_div_of_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.div_mem_nhds_one_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.one_mem_interior_div_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.div_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite`,
  `MeasureTheory.mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite`,
  `MeasureTheory.one_mem_interior_div_of_nullMeasurableSet_haar_pos_of_sigmaFinite`,
  `MeasureTheory.one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos_of_sigmaFinite`,
  `MeasureTheory.inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.one_mem_interior_inv_mul_of_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite`,
  `MeasureTheory.one_mem_interior_inv_mul_of_nullMeasurableSet_haar_pos_of_sigmaFinite`:
  null-measurable symmetric Steinhaus theorems (`@[to_additive]`).
- `MeasureTheory.exists_haar_inter_smul_pos`,
  `MeasureTheory.nonempty_interior_div_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.nonempty_interior_mul_inv_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.nonempty_interior_mul_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.nonempty_interior_inv_mul_of_nullMeasurableSet_haar_pos`:
  shift-overlap lemma and asymmetric two-set Steinhaus–Weil interior theorems (`@[to_additive]`).
- `MeasureTheory.isOpen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.isClopen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top`,
  `MeasureTheory.haar_subgroup_eq_zero_or_isClopen`,
  `MeasureTheory.haar_subgroup_eq_zero_or_isClopen_of_sigmaFinite`,
  `MeasureTheory.subgroup_eq_top_of_nullMeasurableSet_haar_pos`,
  `MeasureTheory.subgroup_eq_top_of_nullMeasurableSet_haar_pos_of_sigmaFinite`,
  `MeasureTheory.finite_quotient_of_compactSpace_nullMeasurableSet_haar_pos`,
  `MeasureTheory.finiteIndex_subgroup_of_compactSpace_nullMeasurableSet_haar_pos`,
  `MeasureTheory.haar_univ_eq_index_mul_of_compactSpace`:
  zero-or-clopen subgroup dichotomy, connectedness rigidity, and compact index-volume formula
  (`@[to_additive]`).
- `MeasureTheory.continuous_monoidHom_of_nullMeasurableSet_preimage`,
  `MeasureTheory.continuous_monoidHom_of_nullMeasurableSet_preimage_of_sigmaFinite`,
  `MeasureTheory.continuous_monoidHom_of_nullMeasurable`,
  `MeasureTheory.continuous_monoidHom_of_nullMeasurable_of_sigmaFinite`:
  Weil–Mackey automatic continuity of null-measurable homomorphisms (`@[to_additive]`).
- `MeasureTheory.nonempty_interior_Icc_add_Icc`,
  `MeasureTheory.measurableSet_range_ratCast`,
  `MeasureTheory.volume_range_ratCast`,
  `MeasureTheory.interior_range_ratCast_sub_self`,
  `MeasureTheory.exists_addMonoidHom_real_not_continuous_and_not_nullMeasurable`:
  sharpness and separation witnesses on `ℝ` and `ℚ`.

## References

* Tom Meyerovitch, Omri Nisan Solan, *Automatic continuity of Polynomial maps and cocycles*,
  arXiv:2306.15979 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### Private Helpers for Regular Inversion and `σ`-Finite Borel Extraction -/

private theorem measure_neg_null_of_regular_aux {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [hreg : μ.Regular] {s : Set G} :
    μ (-s) = 0 ↔ μ s = 0 := by
  have hreg' : Measure.Regular (α := Multiplicative G) μ := hreg
  exact Measure.measure_inv_null_of_regular (G := Multiplicative G) μ (s := s)

@[to_additive existing]
private theorem measure_inv_null_of_regular_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {s : Set G} :
    μ s⁻¹ = 0 ↔ μ s = 0 :=
  Measure.measure_inv_null_of_regular μ

private theorem quasiMeasurePreserving_neg_of_regular_aux {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] [hreg : μ.Regular] :
    QuasiMeasurePreserving Neg.neg μ μ := by
  have hreg' : Measure.Regular (α := Multiplicative G) μ := hreg
  exact Measure.quasiMeasurePreserving_inv_of_regular (G := Multiplicative G) μ

@[to_additive existing]
private theorem quasiMeasurePreserving_inv_of_regular_aux {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    QuasiMeasurePreserving Inv.inv μ μ :=
  Measure.quasiMeasurePreserving_inv_of_regular μ

private lemma exists_measurable_subset_measure_pos_ne_top_of_sigmaFinite {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {E : Set α}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) :
    ∃ E₀ ⊆ E, MeasurableSet E₀ ∧ 0 < μ E₀ ∧ μ E₀ ≠ ∞ := by
  obtain ⟨B, hBE, hBm, hBae⟩ := hE.exists_measurable_subset_ae_eq
  have hBpos : 0 < μ B := by rwa [measure_congr hBae]
  have hcov : B = ⋃ n : ℕ, B ∩ spanningSets μ n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hpos_union : 0 < μ (⋃ n : ℕ, B ∩ spanningSets μ n) := hcov ▸ hBpos
  have hne : ¬ ∀ n : ℕ, μ (B ∩ spanningSets μ n) = 0 := by
    intro hall
    exact hpos_union.ne' (measure_iUnion_null_iff.mpr hall)
  push Not at hne
  obtain ⟨n, hn⟩ := hne
  refine ⟨B ∩ spanningSets μ n, inter_subset_left.trans hBE,
    hBm.inter (measurableSet_spanningSets μ n), pos_iff_ne_zero.mpr hn, ?_⟩
  exact ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne

/-! ### Null-Measurable Symmetric Steinhaus Theorems -/

section SymmetricSteinhaus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Null-measurable Steinhaus theorem (finite-measure quotient form)**: in a locally compact
topological group `G` equipped with its Borel `σ`-algebra and a left Haar measure `μ` that is inner
regular on finite-measure Borel sets with respect to compact sets, `E / E` is a neighborhood of `1`
for every `μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (finite-measure difference form)**: in a locally compact
additive topological group `G` equipped with its Borel `σ`-algebra and a left additive Haar measure
`μ` that is inner regular on finite-measure Borel sets with respect to compact sets, `E - E` is a
neighborhood of `0` for every `μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and
`μ E ≠ ∞`. -/]
theorem div_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E)
    (hEfin : μ E ≠ ∞) : E / E ∈ 𝓝 (1 : G) := by
  obtain ⟨E₀, hE₀sub, hE₀m, hE₀ae⟩ := hE.exists_measurable_subset_ae_eq
  have hμ : μ E₀ = μ E := measure_congr hE₀ae
  exact Filter.mem_of_superset
    (Measure.div_mem_nhds_one_of_haar_pos_ne_top μ E₀ hE₀m (hμ.symm ▸ hEpos) (hμ.symm ▸ hEfin))
    (div_subset_div hE₀sub hE₀sub)

/-- **Null-measurable Steinhaus theorem (finite-measure right-inverse product form)**: in a locally
compact Borel group `G` with a left Haar measure `μ` inner regular on finite-measure Borel sets,
`E * E⁻¹` is a neighborhood of `1` for every `μ`-null-measurable subset `E ⊆ G` satisfying
`0 < μ E` and `μ E ≠ ∞`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (finite-measure right-negation sum form)**: in a locally
compact Borel additive group `G` with a left additive Haar measure `μ` inner regular on
finite-measure Borel sets, `E + -E` is a neighborhood of `0` for every `μ`-null-measurable subset
`E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/]
theorem mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E)
    (hEfin : μ E ≠ ∞) : E * E⁻¹ ∈ 𝓝 (1 : G) := by
  simpa only [div_eq_mul_inv] using
    div_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top μ hE hEpos hEfin

/-- Under compact inner regularity on finite-measure Borel sets, `1 ∈ interior (E / E)` for every
`μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/
@[to_additive
/-- Under compact inner regularity on finite-measure Borel sets, `0 ∈ interior (E - E)` for every
`μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/]
theorem one_mem_interior_div_of_nullMeasurableSet_haar_pos_ne_top (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E)
    (hEfin : μ E ≠ ∞) : (1 : G) ∈ interior (E / E) :=
  mem_interior_iff_mem_nhds.mpr <|
    div_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top μ hE hEpos hEfin

/-- Under compact inner regularity on finite-measure Borel sets, `1 ∈ interior (E * E⁻¹)` for every
`μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/
@[to_additive
/-- Under compact inner regularity on finite-measure Borel sets, `0 ∈ interior (E + -E)` for every
`μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/]
theorem one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos_ne_top (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] {E : Set G} (hE : NullMeasurableSet E μ)
    (hEpos : 0 < μ E) (hEfin : μ E ≠ ∞) : (1 : G) ∈ interior (E * E⁻¹) :=
  mem_interior_iff_mem_nhds.mpr <|
    mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top μ hE hEpos hEfin

/-- **Null-measurable Steinhaus theorem (inner-regular quotient form)**: in a locally compact
topological group `G` equipped with its Borel `σ`-algebra and an inner-regular left Haar measure
`μ`, `E / E` is a neighborhood of `1` for every `μ`-null-measurable subset `E ⊆ G` with
`0 < μ E`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (inner-regular difference form)**: in a locally compact
additive topological group `G` equipped with its Borel `σ`-algebra and an inner-regular left
additive Haar measure `μ`, `E - E` is a neighborhood of `0` for every `μ`-null-measurable subset
`E ⊆ G` with `0 < μ E`. -/]
theorem div_mem_nhds_one_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegular] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) :
    E / E ∈ 𝓝 (1 : G) := by
  obtain ⟨E₀, hE₀sub, hE₀m, hE₀ae⟩ := hE.exists_measurable_subset_ae_eq
  have hE₀pos : 0 < μ E₀ := by rwa [measure_congr hE₀ae]
  exact Filter.mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos μ E₀ hE₀m hE₀pos)
    (div_subset_div hE₀sub hE₀sub)

/-- **Null-measurable Steinhaus theorem (inner-regular right-inverse product form)**: in a locally
compact Borel group `G` with an inner-regular left Haar measure `μ`, `E * E⁻¹` is a neighborhood of
`1` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (inner-regular right-negation sum form)**: in a locally
compact Borel additive group `G` with an inner-regular left additive Haar measure `μ`, `E + -E` is a
neighborhood of `0` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegular] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) :
    E * E⁻¹ ∈ 𝓝 (1 : G) := by
  simpa only [div_eq_mul_inv] using div_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- For an inner-regular left Haar measure `μ` on a locally compact Borel group `G`,
`1 ∈ interior (E / E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- For an inner-regular left additive Haar measure `μ` on a locally compact Borel additive group
`G`, `0 ∈ interior (E - E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem one_mem_interior_div_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegular] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) :
    (1 : G) ∈ interior (E / E) :=
  mem_interior_iff_mem_nhds.mpr <| div_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- For an inner-regular left Haar measure `μ` on a locally compact Borel group `G`,
`1 ∈ interior (E * E⁻¹)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- For an inner-regular left additive Haar measure `μ` on a locally compact Borel additive group
`G`, `0 ∈ interior (E + -E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegular] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) :
    (1 : G) ∈ interior (E * E⁻¹) :=
  mem_interior_iff_mem_nhds.mpr <| mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- **Null-measurable Steinhaus theorem (`σ`-finite quotient form)**: in a locally compact Borel
group `G` with a `σ`-finite left Haar measure `μ` that is inner regular on finite-measure Borel
sets, `E / E` is a neighborhood of `1` for every `μ`-null-measurable subset `E ⊆ G` with
`0 < μ E`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (`σ`-finite difference form)**: in a locally compact Borel
additive group `G` with a `σ`-finite left additive Haar measure `μ` that is inner regular on
finite-measure Borel sets, `E - E` is a neighborhood of `0` for every `μ`-null-measurable subset
`E ⊆ G` with `0 < μ E`. -/]
theorem div_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) : E / E ∈ 𝓝 (1 : G) :=
  div_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- **Null-measurable Steinhaus theorem (`σ`-finite right-inverse product form)**: in a locally
compact Borel group `G` with a `σ`-finite left Haar measure `μ` inner regular on finite-measure
Borel sets, `E * E⁻¹` is a neighborhood of `1` for every `μ`-null-measurable subset `E ⊆ G` with
`0 < μ E`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (`σ`-finite right-negation sum form)**: in a locally compact
Borel additive group `G` with a `σ`-finite left additive Haar measure `μ` inner regular on
finite-measure Borel sets, `E + -E` is a neighborhood of `0` for every `μ`-null-measurable subset
`E ⊆ G` with `0 < μ E`. -/]
theorem mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) : E * E⁻¹ ∈ 𝓝 (1 : G) :=
  mul_inv_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- Under `σ`-finiteness and compact inner regularity on finite-measure Borel sets,
`1 ∈ interior (E / E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- Under `σ`-finiteness and compact inner regularity on finite-measure Borel sets,
`0 ∈ interior (E - E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem one_mem_interior_div_of_nullMeasurableSet_haar_pos_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) : (1 : G) ∈ interior (E / E) :=
  one_mem_interior_div_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- Under `σ`-finiteness and compact inner regularity on finite-measure Borel sets,
`1 ∈ interior (E * E⁻¹)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- Under `σ`-finiteness and compact inner regularity on finite-measure Borel sets,
`0 ∈ interior (E + -E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) : (1 : G) ∈ interior (E * E⁻¹) :=
  one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- **Null-measurable Steinhaus theorem (finite-measure left-inverse product form)**: in a locally
compact Borel group `G` with a regular left Haar measure `μ`, `E⁻¹ * E` is a neighborhood of `1` for
every `μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and `μ E ≠ ∞`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (finite-measure left-negation sum form)**: in a locally
compact Borel additive group `G` with a regular left additive Haar measure `μ`, `-E + E` is a
neighborhood of `0` for every `μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and
`μ E ≠ ∞`. -/]
theorem inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) (hEfin : μ E ≠ ∞) :
    E⁻¹ * E ∈ 𝓝 (1 : G) := by
  obtain ⟨E₀, hE₀sub, hE₀m, hE₀ae⟩ := hE.exists_measurable_subset_ae_eq
  have hμ : μ E₀ = μ E := measure_congr hE₀ae
  obtain ⟨K, hKE₀, hKc, hKpos⟩ :=
    hE₀m.exists_lt_isCompact_of_ne_top (hμ.symm ▸ hEfin) (hμ.symm ▸ hEpos)
  have hKinv_pos : 0 < μ K⁻¹ :=
    pos_iff_ne_zero.mpr (mt (measure_inv_null_of_regular_aux μ).mp hKpos.ne')
  have hKinv_fin : μ K⁻¹ ≠ ∞ := hKc.inv.measure_lt_top.ne
  obtain ⟨U, hKinvU, hUo, hUlt⟩ :=
    hKc.inv.exists_isOpen_lt_of_lt (μ K⁻¹ + 1) (ENNReal.lt_add_right hKinv_fin one_ne_zero)
  have hUfin : μ U ≠ ∞ := (hUlt.trans_le le_top).ne
  set F : Set G := E₀⁻¹ ∩ U
  have hFm : MeasurableSet F := hE₀m.inv.inter hUo.measurableSet
  have hKF : K⁻¹ ⊆ F := subset_inter (Set.inv_subset_inv.mpr hKE₀) hKinvU
  have hFpos : 0 < μ F := hKinv_pos.trans_le (measure_mono hKF)
  have hFfin : μ F ≠ ∞ := ne_top_of_le_ne_top hUfin (measure_mono inter_subset_right)
  have hFF : F / F ∈ 𝓝 (1 : G) := Measure.div_mem_nhds_one_of_haar_pos_ne_top μ F hFm hFpos hFfin
  have hFsub : F ⊆ E⁻¹ := inter_subset_left.trans (Set.inv_subset_inv.mpr hE₀sub)
  refine Filter.mem_of_superset hFF ?_
  simpa only [div_eq_mul_inv, inv_inv] using div_subset_div hFsub hFsub

/-- For a regular left Haar measure `μ` on a locally compact Borel group `G`,
`1 ∈ interior (E⁻¹ * E)` for every `μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and
`μ E ≠ ∞`. -/
@[to_additive
/-- For a regular left additive Haar measure `μ` on a locally compact Borel additive group `G`,
`0 ∈ interior (-E + E)` for every `μ`-null-measurable subset `E ⊆ G` satisfying `0 < μ E` and
`μ E ≠ ∞`. -/]
theorem one_mem_interior_inv_mul_of_nullMeasurableSet_haar_pos_ne_top (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E)
    (hEfin : μ E ≠ ∞) : (1 : G) ∈ interior (E⁻¹ * E) :=
  mem_interior_iff_mem_nhds.mpr <|
    inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top μ hE hEpos hEfin

/-- **Null-measurable Steinhaus theorem (`σ`-finite left-inverse product form)**: in a locally
compact Borel group `G` with a `σ`-finite regular left Haar measure `μ`, `E⁻¹ * E` is a neighborhood
of `1` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- **Null-measurable Steinhaus theorem (`σ`-finite left-negation sum form)**: in a locally compact
Borel additive group `G` with a `σ`-finite regular left additive Haar measure `μ`, `-E + E` is a
neighborhood of `0` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.Regular] {E : Set G} (hE : NullMeasurableSet E μ)
    (hEpos : 0 < μ E) : E⁻¹ * E ∈ 𝓝 (1 : G) := by
  obtain ⟨E₀, hE₀sub, hE₀m, hE₀pos, hE₀fin⟩ :=
    exists_measurable_subset_measure_pos_ne_top_of_sigmaFinite μ hE hEpos
  exact Filter.mem_of_superset
    (inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top μ hE₀m.nullMeasurableSet hE₀pos
      hE₀fin)
    (mul_subset_mul (Set.inv_subset_inv.mpr hE₀sub) hE₀sub)

/-- For a `σ`-finite regular left Haar measure `μ` on a locally compact Borel group `G`,
`1 ∈ interior (E⁻¹ * E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/
@[to_additive
/-- For a `σ`-finite regular left additive Haar measure `μ` on a locally compact Borel additive
group `G`, `0 ∈ interior (-E + E)` for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E`. -/]
theorem one_mem_interior_inv_mul_of_nullMeasurableSet_haar_pos_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.Regular] {E : Set G} (hE : NullMeasurableSet E μ)
    (hEpos : 0 < μ E) : (1 : G) ∈ interior (E⁻¹ * E) :=
  mem_interior_iff_mem_nhds.mpr <|
    inv_mul_mem_nhds_one_of_nullMeasurableSet_haar_pos_of_sigmaFinite μ hE hEpos

end SymmetricSteinhaus

/-! ### Asymmetric Two-Set Steinhaus–Weil Interior Theorems -/

section AsymmetricSteinhausWeil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]

/-- **Weil's shift-overlap lemma**: in a locally compact Borel group `G` whose multiplication
`G × G → G` is product-Borel measurable, for any `σ`-finite regular left Haar measure `μ` and any
`μ`-null-measurable subsets `A, B ⊆ G` of positive measure, some left translate `x • B` intersects
`A` in a set of strictly positive measure. -/
@[to_additive
/-- **Weil's shift-overlap lemma (additive form)**: in a locally compact Borel additive group `G`
whose addition `G × G → G` is product-Borel measurable, for any `σ`-finite regular left additive
Haar measure `μ` and any `μ`-null-measurable subsets `A, B ⊆ G` of positive measure, some left
translate `x +ᵥ B` intersects `A` in a set of strictly positive measure. -/]
theorem exists_haar_inter_smul_pos (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
    [μ.Regular] {A B : Set G} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hApos : 0 < μ A) (hBpos : 0 < μ B) :
    ∃ x : G, 0 < μ (A ∩ x • B) := by
  obtain ⟨A₀, hA₀sub, hA₀m, hA₀pos, _⟩ :=
    exists_measurable_subset_measure_pos_ne_top_of_sigmaFinite μ hA hApos
  obtain ⟨B₀, hB₀sub, hB₀m, hB₀pos, _⟩ :=
    exists_measurable_subset_measure_pos_ne_top_of_sigmaFinite μ hB hBpos
  let Φ : G → G → ℝ≥0∞ := fun x y ↦ A₀.indicator 1 y * B₀.indicator 1 (x⁻¹ * y)
  have hΦm : Measurable (Function.uncurry Φ) := by
    refine (measurable_one.indicator hA₀m |>.comp measurable_snd).mul ?_
    exact (measurable_one.indicator hB₀m).comp (measurable_fst.inv.mul measurable_snd)
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := μ) hΦm.aemeasurable
  have hlhs : ∀ x : G, ∫⁻ y, Φ x y ∂μ = μ (A₀ ∩ x • B₀) := fun x ↦ by
    have hpt : (fun y ↦ Φ x y) = (A₀ ∩ x • B₀).indicator 1 := by
      ext y
      by_cases hyA : y ∈ A₀
      · by_cases hyB : y ∈ x • B₀
        · have hxB : x⁻¹ * y ∈ B₀ := by
            rcases hyB with ⟨b, hb, rfl⟩
            simpa only [smul_eq_mul, inv_mul_cancel_left] using hb
          simp [Φ, hyA, hyB, hxB]
        · have hxB : x⁻¹ * y ∉ B₀ := fun hxB ↦ hyB ⟨x⁻¹ * y, hxB, by simp [smul_eq_mul]⟩
          simp [Φ, hyA, hyB, hxB]
      · simp [Φ, hyA]
    have hsmul_m : MeasurableSet (x • B₀) := by
      have heq : x • B₀ = (fun y ↦ x⁻¹ * y) ⁻¹' B₀ := by
        ext y
        simp only [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_preimage]
      exact heq ▸ measurable_const_mul x⁻¹ hB₀m
    rw [hpt, lintegral_indicator_one (hA₀m.inter hsmul_m)]
  have hrhs : ∀ y : G, ∫⁻ x, Φ x y ∂μ = A₀.indicator (fun _ ↦ μ B₀⁻¹) y := fun y ↦ by
    by_cases hyA : y ∈ A₀
    · have hpt : (fun x ↦ Φ x y) = ((fun x ↦ y⁻¹ * x) ⁻¹' B₀⁻¹).indicator 1 := by
        ext x
        have hiff : x⁻¹ * y ∈ B₀ ↔ y⁻¹ * x ∈ B₀⁻¹ := by
          rw [Set.mem_inv, mul_inv_rev, inv_inv]
        by_cases hx : x⁻¹ * y ∈ B₀
        · have hx' : y⁻¹ * x ∈ B₀⁻¹ := hiff.mp hx
          simp [Φ, hyA, hx, hx']
        · have hx' : y⁻¹ * x ∉ B₀⁻¹ := mt hiff.mpr hx
          simp [Φ, hyA, hx, hx']
      have hm : MeasurableSet ((fun x ↦ y⁻¹ * x) ⁻¹' B₀⁻¹) := measurable_const_mul y⁻¹ hB₀m.inv
      rw [hpt, lintegral_indicator_one hm, measure_preimage_mul μ y⁻¹ B₀⁻¹, indicator_of_mem hyA]
    · simp [Φ, hyA]
  simp_rw [hlhs, hrhs] at hswap
  rw [lintegral_indicator_const hA₀m] at hswap
  have hB₀inv_pos : 0 < μ B₀⁻¹ :=
    pos_iff_ne_zero.mpr (mt (measure_inv_null_of_regular_aux μ).mp hB₀pos.ne')
  have hprod_pos : 0 < μ B₀⁻¹ * μ A₀ := ENNReal.mul_pos hB₀inv_pos.ne' hA₀pos.ne'
  rw [← hswap] at hprod_pos
  have hne : ¬ ∀ x : G, μ (A₀ ∩ x • B₀) = 0 := by
    intro hall
    simp [hall] at hprod_pos
  push Not at hne
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (pos_iff_ne_zero.mpr hx).trans_le (measure_mono (inter_subset_inter hA₀sub
    (smul_set_mono hB₀sub)))⟩

/-- **Asymmetric two-set Steinhaus–Weil theorem (quotient form)**: in a locally compact Borel group
`G` with product-measurable multiplication and a `σ`-finite regular left Haar measure `μ`, the
pointwise quotient `A / B` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with
`0 < μ A` and `0 < μ B`. -/
@[to_additive
/-- **Asymmetric two-set Steinhaus–Weil theorem (difference form)**: in a locally compact Borel
additive group `G` with product-measurable addition and a `σ`-finite regular left additive Haar
measure `μ`, the pointwise difference `A - B` has nonempty interior whenever `A, B ⊆ G` are
`μ`-null-measurable with `0 < μ A` and `0 < μ B`. -/]
theorem nonempty_interior_div_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [SigmaFinite μ] [μ.Regular] {A B : Set G} (hA : NullMeasurableSet A μ)
    (hB : NullMeasurableSet B μ) (hApos : 0 < μ A) (hBpos : 0 < μ B) :
    (interior (A / B)).Nonempty := by
  obtain ⟨A₀, hA₀sub, hA₀m, hA₀pos, hA₀fin⟩ :=
    exists_measurable_subset_measure_pos_ne_top_of_sigmaFinite μ hA hApos
  obtain ⟨B₀, hB₀sub, hB₀m, hB₀pos, _⟩ :=
    exists_measurable_subset_measure_pos_ne_top_of_sigmaFinite μ hB hBpos
  obtain ⟨x₀, hx₀pos⟩ :=
    exists_haar_inter_smul_pos μ hA₀m.nullMeasurableSet hB₀m.nullMeasurableSet hA₀pos hB₀pos
  set M : Set G := A₀ ∩ x₀ • B₀
  have hMm : MeasurableSet M := hA₀m.inter <| by
    have heq : x₀ • B₀ = (fun y ↦ x₀⁻¹ * y) ⁻¹' B₀ := by
      ext y
      simp only [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_preimage]
    exact heq ▸ measurable_const_mul x₀⁻¹ hB₀m
  have hMfin : μ M ≠ ∞ := ne_top_of_le_ne_top hA₀fin (measure_mono inter_subset_left)
  have hMM : M / M ∈ 𝓝 (1 : G) := Measure.div_mem_nhds_one_of_haar_pos_ne_top μ M hMm hx₀pos hMfin
  have htrans : (· * x₀) '' (M / M) ∈ 𝓝 x₀ := by
    simpa only [one_mul] using (isOpenMap_mul_right x₀).image_mem_nhds hMM
  have hsub : (· * x₀) '' (M / M) ⊆ A / B := by
    rintro _ ⟨_, ⟨u, ⟨huA, -⟩, v, ⟨-, b, hbB, rfl⟩, rfl⟩, rfl⟩
    refine ⟨u, hA₀sub huA, b, hB₀sub hbB, ?_⟩
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨x₀, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset htrans hsub)⟩

/-- **Asymmetric two-set Steinhaus–Weil theorem (right-inverse product form)**: in a locally compact
Borel group `G` with product-measurable multiplication and a `σ`-finite regular left Haar measure
`μ`, `A * B⁻¹` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with `0 < μ A` and
`0 < μ B`. -/
@[to_additive
/-- **Asymmetric two-set Steinhaus–Weil theorem (right-negation sum form)**: in a locally compact
Borel additive group `G` with product-measurable addition and a `σ`-finite regular left additive
Haar measure `μ`, `A + -B` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with
`0 < μ A` and `0 < μ B`. -/]
theorem nonempty_interior_mul_inv_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [SigmaFinite μ] [μ.Regular] {A B : Set G} (hA : NullMeasurableSet A μ)
    (hB : NullMeasurableSet B μ) (hApos : 0 < μ A) (hBpos : 0 < μ B) :
    (interior (A * B⁻¹)).Nonempty := by
  simpa only [div_eq_mul_inv] using
    nonempty_interior_div_of_nullMeasurableSet_haar_pos μ hA hB hApos hBpos

/-- **Asymmetric two-set Steinhaus–Weil theorem (product form)**: in a locally compact Borel group
`G` with product-measurable multiplication and a `σ`-finite regular left Haar measure `μ`, the
pointwise product `A * B` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with
`0 < μ A` and `0 < μ B`. -/
@[to_additive
/-- **Asymmetric two-set Steinhaus–Weil theorem (sum form)**: in a locally compact Borel additive
group `G` with product-measurable addition and a `σ`-finite regular left additive Haar measure `μ`,
the pointwise sum `A + B` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with
`0 < μ A` and `0 < μ B`. -/]
theorem nonempty_interior_mul_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [SigmaFinite μ] [μ.Regular] {A B : Set G} (hA : NullMeasurableSet A μ)
    (hB : NullMeasurableSet B μ) (hApos : 0 < μ A) (hBpos : 0 < μ B) :
    (interior (A * B)).Nonempty := by
  have hBinv : NullMeasurableSet B⁻¹ μ :=
    hB.preimage (quasiMeasurePreserving_inv_of_regular_aux μ)
  have hBinv_pos : 0 < μ B⁻¹ :=
    pos_iff_ne_zero.mpr (mt (measure_inv_null_of_regular_aux μ).mp hBpos.ne')
  simpa only [div_inv_eq_mul] using
    nonempty_interior_div_of_nullMeasurableSet_haar_pos μ hA hBinv hApos hBinv_pos

/-- **Asymmetric two-set Steinhaus–Weil theorem (left-inverse product form)**: in a locally compact
Borel group `G` with product-measurable multiplication and a `σ`-finite regular left Haar measure
`μ`, `A⁻¹ * B` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with `0 < μ A` and
`0 < μ B`. -/
@[to_additive
/-- **Asymmetric two-set Steinhaus–Weil theorem (left-negation sum form)**: in a locally compact
Borel additive group `G` with product-measurable addition and a `σ`-finite regular left additive
Haar measure `μ`, `-A + B` has nonempty interior whenever `A, B ⊆ G` are `μ`-null-measurable with
`0 < μ A` and `0 < μ B`. -/]
theorem nonempty_interior_inv_mul_of_nullMeasurableSet_haar_pos (μ : Measure G) [μ.IsHaarMeasure]
    [SigmaFinite μ] [μ.Regular] {A B : Set G} (hA : NullMeasurableSet A μ)
    (hB : NullMeasurableSet B μ) (hApos : 0 < μ A) (hBpos : 0 < μ B) :
    (interior (A⁻¹ * B)).Nonempty := by
  have hAinv : NullMeasurableSet A⁻¹ μ :=
    hA.preimage (quasiMeasurePreserving_inv_of_regular_aux μ)
  have hAinv_pos : 0 < μ A⁻¹ :=
    pos_iff_ne_zero.mpr (mt (measure_inv_null_of_regular_aux μ).mp hApos.ne')
  exact nonempty_interior_mul_of_nullMeasurableSet_haar_pos μ hAinv hB hAinv_pos hBpos

end AsymmetricSteinhausWeil

/-! ### Zero-or-Clopen Subgroup Dichotomy and Compact Index Formula -/

section SubgroupDichotomy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Any subgroup `H ≤ G` of a locally compact Borel group containing a `μ`-null-measurable subset
`E ⊆ H` of positive finite measure (with `μ` inner regular on finite-measure Borel sets) is open in
`G`. -/
@[to_additive
/-- Any additive subgroup `H ≤ G` of a locally compact Borel additive group containing a
`μ`-null-measurable subset `E ⊆ H` of positive finite measure (with `μ` inner regular on
finite-measure Borel sets) is open in `G`. -/]
theorem isOpen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] (H : Subgroup G) {E : Set G}
    (hEH : E ⊆ (H : Set G)) (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) (hEfin : μ E ≠ ∞) :
    IsOpen (H : Set G) := by
  refine H.isOpen_of_mem_nhds (g := 1) ?_
  filter_upwards [div_mem_nhds_one_of_nullMeasurableSet_haar_pos_ne_top μ hE hEpos hEfin] with g hg
  rcases hg with ⟨a, ha, b, hb, rfl⟩
  exact H.div_mem (hEH ha) (hEH hb)

/-- Any subgroup `H ≤ G` of a locally compact Borel group containing a `μ`-null-measurable subset
`E ⊆ H` of positive finite measure (with `μ` inner regular on finite-measure Borel sets) is both
closed and open in `G`. -/
@[to_additive
/-- Any additive subgroup `H ≤ G` of a locally compact Borel additive group containing a
`μ`-null-measurable subset `E ⊆ H` of positive finite measure (with `μ` inner regular on
finite-measure Borel sets) is both closed and open in `G`. -/]
theorem isClopen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] (H : Subgroup G) {E : Set G}
    (hEH : E ⊆ (H : Set G)) (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) (hEfin : μ E ≠ ∞) :
    IsClopen (H : Set G) := by
  have ho : IsOpen (H : Set G) :=
    isOpen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top μ H hEH hE hEpos hEfin
  exact ⟨H.isClosed_of_isOpen ho, ho⟩

/-- **Zero-or-clopen dichotomy for null-measurable subgroups (inner-regular form)**: for an
inner-regular left Haar measure `μ` on a locally compact Borel group `G`, every `μ`-null-measurable
subgroup `H ≤ G` either has measure `0` or is clopen in `G`. -/
@[to_additive
/-- **Zero-or-clopen dichotomy for null-measurable additive subgroups (inner-regular form)**: for an
inner-regular left additive Haar measure `μ` on a locally compact Borel additive group `G`, every
`μ`-null-measurable additive subgroup `H ≤ G` either has measure `0` or is clopen in `G`. -/]
theorem haar_subgroup_eq_zero_or_isClopen (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]
    (H : Subgroup G) (hH : NullMeasurableSet (H : Set G) μ) :
    μ H = 0 ∨ IsClopen (H : Set G) := by
  by_cases h0 : μ H = 0
  · exact Or.inl h0
  · right
    have ho : IsOpen (H : Set G) := by
      refine H.isOpen_of_mem_nhds (g := 1) ?_
      filter_upwards [div_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hH
        (pos_iff_ne_zero.mpr h0)] with g hg
      rcases hg with ⟨a, ha, b, hb, rfl⟩
      exact H.div_mem ha hb
    exact ⟨H.isClosed_of_isOpen ho, ho⟩

/-- **Zero-or-clopen dichotomy for null-measurable subgroups (`σ`-finite form)**: for a `σ`-finite
left Haar measure `μ` inner regular on finite-measure Borel sets of a locally compact Borel group
`G`, every `μ`-null-measurable subgroup `H ≤ G` either has measure `0` or is clopen in `G`. -/
@[to_additive
/-- **Zero-or-clopen dichotomy for null-measurable additive subgroups (`σ`-finite form)**: for a
`σ`-finite left additive Haar measure `μ` inner regular on finite-measure Borel sets of a locally
compact Borel additive group `G`, every `μ`-null-measurable additive subgroup `H ≤ G` either has
measure `0` or is clopen in `G`. -/]
theorem haar_subgroup_eq_zero_or_isClopen_of_sigmaFinite (μ : Measure G) [μ.IsHaarMeasure]
    [SigmaFinite μ] [μ.InnerRegularCompactLTTop] (H : Subgroup G)
    (hH : NullMeasurableSet (H : Set G) μ) :
    μ H = 0 ∨ IsClopen (H : Set G) :=
  haar_subgroup_eq_zero_or_isClopen μ H hH

/-- **Connectedness rigidity for null-measurable subgroups (inner-regular form)**: on a connected
locally compact Borel group `G` with an inner-regular left Haar measure `μ`, every
`μ`-null-measurable subgroup `H ≤ G` of positive measure equals `⊤`. -/
@[to_additive
/-- **Connectedness rigidity for null-measurable additive subgroups (inner-regular form)**: on a
connected locally compact Borel additive group `G` with an inner-regular left additive Haar measure
`μ`, every `μ`-null-measurable additive subgroup `H ≤ G` of positive measure equals `⊤`. -/]
theorem subgroup_eq_top_of_nullMeasurableSet_haar_pos [ConnectedSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegular] (H : Subgroup G) (hH : NullMeasurableSet (H : Set G) μ)
    (hHpos : 0 < μ H) : H = ⊤ := by
  rcases haar_subgroup_eq_zero_or_isClopen μ H hH with h0 | hcl
  · exact absurd h0 hHpos.ne'
  · exact SetLike.ext' <|
      (isClopen_iff.mp hcl).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨1, H.one_mem⟩)

/-- **Connectedness rigidity for null-measurable subgroups (`σ`-finite form)**: on a connected
locally compact Borel group `G` with a `σ`-finite left Haar measure `μ` inner regular on
finite-measure Borel sets, every `μ`-null-measurable subgroup `H ≤ G` of positive measure equals
`⊤`. -/
@[to_additive
/-- **Connectedness rigidity for null-measurable additive subgroups (`σ`-finite form)**: on a
connected locally compact Borel additive group `G` with a `σ`-finite left additive Haar measure `μ`
inner regular on finite-measure Borel sets, every `μ`-null-measurable additive subgroup `H ≤ G` of
positive measure equals `⊤`. -/]
theorem subgroup_eq_top_of_nullMeasurableSet_haar_pos_of_sigmaFinite [ConnectedSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] (H : Subgroup G)
    (hH : NullMeasurableSet (H : Set G) μ) (hHpos : 0 < μ H) : H = ⊤ :=
  subgroup_eq_top_of_nullMeasurableSet_haar_pos μ H hH hHpos

/-- On a compact topological group `G` equipped with its Borel `σ`-algebra and a left Haar measure
`μ` inner regular on finite-measure Borel sets, the left coset space `G ⧸ H` of any
`μ`-null-measurable subgroup `H ≤ G` with `0 < μ H` is finite. -/
@[to_additive
/-- On a compact additive topological group `G` equipped with its Borel `σ`-algebra and a left
additive Haar measure `μ` inner regular on finite-measure Borel sets, the quotient `G ⧸ H` of any
`μ`-null-measurable additive subgroup `H ≤ G` with `0 < μ H` is finite. -/]
theorem finite_quotient_of_compactSpace_nullMeasurableSet_haar_pos [CompactSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] (H : Subgroup G)
    (hH : NullMeasurableSet (H : Set G) μ) (hHpos : 0 < μ H) : Finite (G ⧸ H) :=
  H.quotient_finite_of_isOpen <|
    isOpen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top μ H subset_rfl hH hHpos
      (measure_lt_top μ (H : Set G)).ne

/-- On a compact Borel group `G` with a left Haar measure `μ` inner regular on finite-measure Borel
sets, every `μ`-null-measurable subgroup `H ≤ G` of positive measure has finite index
`H.FiniteIndex`. -/
@[to_additive
/-- On a compact Borel additive group `G` with a left additive Haar measure `μ` inner regular on
finite-measure Borel sets, every `μ`-null-measurable additive subgroup `H ≤ G` of positive measure
has finite index `H.FiniteIndex`. -/]
theorem finiteIndex_subgroup_of_compactSpace_nullMeasurableSet_haar_pos [CompactSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] (H : Subgroup G)
    (hH : NullMeasurableSet (H : Set G) μ) (hHpos : 0 < μ H) : H.FiniteIndex := by
  have : Finite (G ⧸ H) := finite_quotient_of_compactSpace_nullMeasurableSet_haar_pos μ H hH hHpos
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Compact subgroup index-volume formula**: on a compact topological group `G` equipped with its
Borel `σ`-algebra and a left Haar measure `μ` inner regular on finite-measure Borel sets,
`μ Set.univ = H.index * μ H` for every `μ`-null-measurable subgroup `H ≤ G` with `0 < μ H`. -/
@[to_additive addHaar_univ_eq_index_mul_of_compactSpace
/-- **Compact additive subgroup index-volume formula**: on a compact additive topological group `G`
equipped with its Borel `σ`-algebra and a left additive Haar measure `μ` inner regular on
finite-measure Borel sets, `μ Set.univ = H.index * μ H` for every `μ`-null-measurable additive
subgroup `H ≤ G` with `0 < μ H`. -/]
theorem haar_univ_eq_index_mul_of_compactSpace [CompactSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] (H : Subgroup G) (hH : NullMeasurableSet (H : Set G) μ)
    (hHpos : 0 < μ H) : μ univ = H.index * μ H := by
  have ho : IsOpen (H : Set G) :=
    isOpen_subgroup_of_subset_nullMeasurableSet_haar_pos_ne_top μ H subset_rfl hH hHpos
      (measure_lt_top μ (H : Set G)).ne
  have : H.FiniteIndex :=
    finiteIndex_subgroup_of_compactSpace_nullMeasurableSet_haar_pos μ H hH hHpos
  exact (Subgroup.index_mul_measure H ho.measurableSet μ).symm

end SubgroupDichotomy

/-! ### Weil–Mackey Automatic Continuity of Null-Measurable Homomorphisms -/

section AutomaticContinuity

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LindelofSpace H]

/-- **Weil–Mackey automatic continuity (inner-regular open-preimage form)**: if `G` is a locally
compact Borel group with an inner-regular left Haar measure `μ`, `H` is a Lindelöf topological
group, and `f : G →* H` is a group homomorphism such that `f ⁻¹' U` is `μ`-null-measurable for every
open set `U ⊆ H`, then `f` is continuous on `G`. -/
@[to_additive
/-- **Weil–Mackey automatic continuity (inner-regular additive open-preimage form)**: if `G` is a
locally compact Borel additive group with an inner-regular left additive Haar measure `μ`, `H` is a
Lindelöf additive topological group, and `f : G →+ H` is an additive homomorphism such that
`f ⁻¹' U` is `μ`-null-measurable for every open set `U ⊆ H`, then `f` is continuous on `G`. -/]
theorem continuous_monoidHom_of_nullMeasurableSet_preimage (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegular] {f : G →* H} (hf : ∀ U : Set H, IsOpen U → NullMeasurableSet (f ⁻¹' U) μ) :
    Continuous f := by
  refine continuous_of_tendsto_nhds_one f ?_
  rw [tendsto_def]
  intro W hW
  obtain ⟨V, hV_nhds, hVV⟩ := exists_nhds_split_inv hW
  let V₀ : Set H := interior V
  have hV₀_open : IsOpen V₀ := isOpen_interior
  have h1V₀ : (1 : H) ∈ V₀ := mem_interior_iff_mem_nhds.mpr hV_nhds
  obtain ⟨t, htc, hcover⟩ : ∃ t : Set H, t.Countable ∧ ⋃ y ∈ t, (· * y) '' V₀ = univ := by
    refine countable_cover_nhds (U := fun y ↦ (· * y) '' V₀) fun y ↦ ?_
    exact (isOpenMap_mul_right y V₀ hV₀_open).mem_nhds ⟨1, h1V₀, one_mul y⟩
  have hG_cover : ⋃ y ∈ t, f ⁻¹' ((· * y) '' V₀) = univ := by
    rw [← preimage_iUnion₂, hcover, preimage_univ]
  have huniv_pos : 0 < μ univ := isOpen_univ.measure_pos μ univ_nonempty
  have hne : ¬ ∀ y ∈ t, μ (f ⁻¹' ((· * y) '' V₀)) = 0 := by
    intro hall
    have h0 : μ (⋃ y ∈ t, f ⁻¹' ((· * y) '' V₀)) = 0 :=
      (measure_biUnion_null_iff htc).mpr hall
    rw [hG_cover] at h0
    exact huniv_pos.ne' h0
  push Not at hne
  obtain ⟨y, _, hy_ne⟩ := hne
  have hy_nm : NullMeasurableSet (f ⁻¹' ((· * y) '' V₀)) μ :=
    hf _ (isOpenMap_mul_right y V₀ hV₀_open)
  filter_upwards [div_mem_nhds_one_of_nullMeasurableSet_haar_pos μ hy_nm
    (pos_iff_ne_zero.mpr hy_ne)] with g hg
  rcases hg with ⟨a, ⟨u, hu, hau⟩, b, ⟨v, hv, hbv⟩, rfl⟩
  have huv : u / v ∈ W := hVV u (interior_subset hu) v (interior_subset hv)
  have heq : f (a / b) = u / v := by
    calc f (a / b) = f a / f b := map_div f a b
      _ = (u * y) / (v * y) := by rw [← hau, ← hbv]
      _ = u / v := by
        rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_assoc u y y⁻¹, mul_inv_cancel, mul_one,
          ← div_eq_mul_inv]
  simpa only [mem_preimage, heq] using huv

/-- **Weil–Mackey automatic continuity (`σ`-finite open-preimage form)**: if `G` is a locally
compact Borel group with a `σ`-finite left Haar measure `μ` inner regular on finite-measure Borel
sets, `H` is a Lindelöf topological group, and `f : G →* H` has `μ`-null-measurable preimages of all
open sets in `H`, then `f` is continuous on `G`. -/
@[to_additive
/-- **Weil–Mackey automatic continuity (`σ`-finite additive open-preimage form)**: if `G` is a
locally compact Borel additive group with a `σ`-finite left additive Haar measure `μ` inner regular
on finite-measure Borel sets, `H` is a Lindelöf additive topological group, and `f : G →+ H` has
`μ`-null-measurable preimages of all open sets in `H`, then `f` is continuous on `G`. -/]
theorem continuous_monoidHom_of_nullMeasurableSet_preimage_of_sigmaFinite (μ : Measure G)
    [μ.IsHaarMeasure] [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {f : G →* H}
    (hf : ∀ U : Set H, IsOpen U → NullMeasurableSet (f ⁻¹' U) μ) :
    Continuous f :=
  continuous_monoidHom_of_nullMeasurableSet_preimage μ hf

/-- **Weil–Mackey automatic continuity (inner-regular `NullMeasurable` form)**: every
`μ`-null-measurable group homomorphism `f : G →* H` from a locally compact Borel group `G` with an
inner-regular left Haar measure `μ` into a Lindelöf topological group `H` with measurable open sets
is continuous. -/
@[to_additive
/-- **Weil–Mackey automatic continuity (inner-regular additive `NullMeasurable` form)**: every
`μ`-null-measurable additive group homomorphism `f : G →+ H` from a locally compact Borel additive
group `G` with an inner-regular left additive Haar measure `μ` into a Lindelöf additive topological
group `H` with measurable open sets is continuous. -/]
theorem continuous_monoidHom_of_nullMeasurable [MeasurableSpace H] [OpensMeasurableSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] {f : G →* H} (hf : NullMeasurable f μ) :
    Continuous f :=
  continuous_monoidHom_of_nullMeasurableSet_preimage μ fun _ hU ↦ hf hU.measurableSet

/-- **Weil–Mackey automatic continuity (`σ`-finite `NullMeasurable` form)**: every
`μ`-null-measurable group homomorphism `f : G →* H` from a locally compact Borel group `G` with a
`σ`-finite left Haar measure `μ` inner regular on finite-measure Borel sets into a Lindelöf
topological group `H` with measurable open sets is continuous. -/
@[to_additive
/-- **Weil–Mackey automatic continuity (`σ`-finite additive `NullMeasurable` form)**: every
`μ`-null-measurable additive group homomorphism `f : G →+ H` from a locally compact Borel additive
group `G` with a `σ`-finite left additive Haar measure `μ` inner regular on finite-measure Borel
sets into a Lindelöf additive topological group `H` with measurable open sets is continuous. -/]
theorem continuous_monoidHom_of_nullMeasurable_of_sigmaFinite [MeasurableSpace H]
    [OpensMeasurableSpace H] (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
    [μ.InnerRegularCompactLTTop] {f : G →* H} (hf : NullMeasurable f μ) :
    Continuous f :=
  continuous_monoidHom_of_nullMeasurable μ hf

end AutomaticContinuity

/-! ### Sharpness and Separation Witnesses on `ℝ` and `ℚ` -/

section Witnesses

/-- Positive witness for the asymmetric two-set Steinhaus–Weil theorem on `(ℝ, volume)`: for the
compact positive-measure intervals `[1, 2]` and `[3, 5]`, the sumset `[1, 2] + [3, 5]` has nonempty
interior in `ℝ`. -/
theorem nonempty_interior_Icc_add_Icc :
    (interior (Set.Icc (1 : ℝ) 2 + Set.Icc 3 5)).Nonempty := by
  have hp1 : 0 < volume (Set.Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hp2 : 0 < volume (Set.Icc (3 : ℝ) 5) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact nonempty_interior_add_of_nullMeasurableSet_addHaar_pos volume
    measurableSet_Icc.nullMeasurableSet measurableSet_Icc.nullMeasurableSet hp1 hp2

/-- The rational subset `Set.range ((↑) : ℚ → ℝ)` is Borel measurable in `ℝ`. -/
theorem measurableSet_range_ratCast : MeasurableSet (Set.range ((↑) : ℚ → ℝ)) :=
  (countable_range ((↑) : ℚ → ℝ)).measurableSet

/-- The rational subset `Set.range ((↑) : ℚ → ℝ)` has Lebesgue measure zero in `ℝ`. -/
theorem volume_range_ratCast : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
  (countable_range ((↑) : ℚ → ℝ)).measure_zero volume

/-- Sharpness witness for `0 < μ E` in the symmetric Steinhaus theorem: although
`Set.range ((↑) : ℚ → ℝ)` is a Borel additive subgroup of `ℝ`, its self-difference has empty
interior because its Lebesgue measure vanishes. -/
theorem interior_range_ratCast_sub_self :
    interior (Set.range ((↑) : ℚ → ℝ) - Set.range ((↑) : ℚ → ℝ)) = ∅ := by
  have hsub : Set.range ((↑) : ℚ → ℝ) - Set.range ((↑) : ℚ → ℝ) ⊆ Set.range ((↑) : ℚ → ℝ) := by
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    exact ⟨p - q, by push_cast; rfl⟩
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxQ : x ∈ interior (Set.range ((↑) : ℚ → ℝ)) := interior_mono hsub hx
  have hpos : 0 < volume (interior (Set.range ((↑) : ℚ → ℝ))) :=
    isOpen_interior.measure_pos volume ⟨x, hxQ⟩
  have h0 : volume (interior (Set.range ((↑) : ℚ → ℝ))) = 0 :=
    measure_mono_null interior_subset volume_range_ratCast
  exact hpos.ne' h0

/-- Separation witness for Weil–Mackey automatic continuity on `(ℝ, volume)`: extending `{1, √2}` to
a `ℚ`-basis of `ℝ` yields an additive group homomorphism `f : ℝ →+ ℝ` that is neither continuous nor
Lebesgue null-measurable. -/
theorem exists_addMonoidHom_real_not_continuous_and_not_nullMeasurable :
    ∃ f : ℝ →+ ℝ, ¬ Continuous f ∧ ¬ NullMeasurable f volume := by
  let v : Fin 2 → ℝ := ![1, √2]
  have hli : LinearIndependent ℚ v := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hab' : (a : ℝ) + (b : ℝ) * √2 = 0 := by
      simpa [v, Rat.smul_def] using hab
    by_cases hb : b = 0
    · subst hb
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hab'
      exact ⟨hab', rfl⟩
    · exfalso
      have hsqrt : √2 = ((-a / b : ℚ) : ℝ) := by
        have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
        push_cast
        linarith [eq_div_of_mul_eq hbR (show √2 * (b : ℝ) = -(a : ℝ) by linarith)]
      exact irrational_sqrt_two ⟨-a / b, hsqrt.symm⟩
  let b := Module.Basis.span hli
  let f₀ : Submodule.span ℚ (Set.range v) →ₗ[ℚ] ℝ := b.constr ℚ ![1, 0]
  obtain ⟨F, hF⟩ := f₀.exists_extend
  let f : ℝ →+ ℝ := F.toAddMonoidHom
  have hf1 : F 1 = 1 := by
    have h0 : b 0 = ⟨1, Submodule.subset_span ⟨0, rfl⟩⟩ := by ext; simp [b, v]
    have hf0 : f₀ (b 0) = 1 := by simp [f₀]
    rw [h0] at hf0
    exact (LinearMap.congr_fun hF ⟨1, Submodule.subset_span ⟨0, rfl⟩⟩).trans hf0
  have hfsqrt : f (√2) = 0 := by
    have h1 : b 1 = ⟨√2, Submodule.subset_span ⟨1, rfl⟩⟩ := by ext; simp [b, v]
    have hf1' : f₀ (b 1) = 0 := by simp [f₀]
    rw [h1] at hf1'
    simpa [f] using (LinearMap.congr_fun hF ⟨√2, Submodule.subset_span ⟨1, rfl⟩⟩).trans hf1'
  have hnot_cont : ¬ Continuous f := by
    intro hc
    have hrat : ∀ q : ℚ, f q = q := fun q ↦ by
      have hq := F.map_smul q (1 : ℝ)
      simpa [f, hf1, Rat.smul_def] using hq
    have heq : (f : ℝ → ℝ) = id :=
      DenseRange.equalizer Rat.denseRange_cast hc continuous_id (funext hrat)
    have hsqrt_eq : f (√2) = √2 := congrFun heq (√2)
    rw [hfsqrt] at hsqrt_eq
    exact Real.sqrt_ne_zero'.mpr (by norm_num) hsqrt_eq.symm
  exact ⟨f, hnot_cont, fun hnm ↦
    hnot_cont (continuous_addMonoidHom_of_nullMeasurable volume hnm)⟩

end Witnesses

end MeasureTheory
