/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Robust.YatracosSelection
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.Concentration.EmpiricalL1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Disintegration.Density
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Improper 2-Robust Finite-Class Hypothesis Selection via Cell Projection

This module constructs and analyzes an improper $2$-robust finite-class distribution selector
`ProbabilityTheory.improperCellSelect` on arbitrary countably generated measurable spaces
`(X : Type*) [MeasurableSpace X] [CountablyGenerated X]` with full joint Giry measurability in
both the candidate family `H : Fin m → ProbabilityMeasure X` and the sample `S : Fin n → X`:

1. **Jointly measurable Radon–Nikodym weights**: Uses `ProbabilityTheory.Kernel.density` relative to
   the mixture measure `∑ j, (H j : Measure X)` to define `ProbabilityTheory.cellDensityWeight` in
   `[0, 1]`, jointly measurable on `(Fin m → ProbabilityMeasure X) × X` and satisfying
   `∫ x in A, cellDensityWeight H i x ∂(∑ j, (H j : Measure X)) = (H i : Measure X).real A`.
2. **Quantized density cells and conditional cell measures**: Partitions `X` into `N_grid^m`
   jointly measurable cells `densityCellIdx N_grid H x = c` (`c : Fin m → Fin N_grid`) and builds
   the measurable cell-conditioned measure `ProbabilityTheory.cellProjectMeasure`.
3. **Improper 2-robust selector**: Defines `ProbabilityTheory.improperCellSelect` by weighting the
   cell-conditioned measures with empirical cell event frequencies
   (`ProbabilityTheory.sampleEventFreq`), proves joint Giry measurability
   (`ProbabilityTheory.measurable_improperCellSelect`), the deterministic $2$-robustness bound in
   normalized total variation `(1 / 2 : ℝ) * MeasureTheory.tvDist`
   (`ProbabilityTheory.half_tvDist_improperCellSelect_le_of_l1`), and the high-probability sample
   complexity theorem via Weissman's $\ell_1$ concentration inequality
   (`ProbabilityTheory.improperCellSelect_tvDist_confidence`).
4. **Non-vacuity and sharpness witnesses**: Concrete Boolean witnesses verifying all $2$-robust
   selection guarantees and illustrating strictness of the $n = 0$ boundary fallback.

## Main declarations

- `ProbabilityTheory.cellDensityWeight`, `ProbabilityTheory.cellDensityWeight_nonneg`,
  `ProbabilityTheory.cellDensityWeight_le_one`, `ProbabilityTheory.measurable_cellDensityWeight`,
  `ProbabilityTheory.setIntegral_cellDensityWeight`,
  `ProbabilityTheory.setLIntegral_cellDensityWeight`: jointly measurable bounded candidate
  densities.
- `ProbabilityTheory.densityCellIdx`, `ProbabilityTheory.densityCellIdx_def`,
  `ProbabilityTheory.measurableSet_densityCellIdx_eq`, `ProbabilityTheory.densityCellIdx_bounds`,
  `ProbabilityTheory.cellProjectMeasure`, `ProbabilityTheory.cellProjectMeasure_apply`,
  `ProbabilityTheory.measurable_cellProjectMeasure`: quantized cell partition and measurable
  projections.
- `ProbabilityTheory.improperCellSelect`, `ProbabilityTheory.improperCellSelect_zero`,
  `ProbabilityTheory.improperCellSelect_apply`, `ProbabilityTheory.measurable_improperCellSelect`,
  `ProbabilityTheory.half_tvDist_improperCellSelect_le_of_l1`,
  `ProbabilityTheory.improperCellGridSize`, `ProbabilityTheory.improperCellSampleComplexity`,
  `ProbabilityTheory.improperCellSampleComplexity_pos`,
  `ProbabilityTheory.improperCellSelect_tvDist_confidence`: improper $2$-robust finite-class
  selection and sample complexity guarantee.
- `ProbabilityTheory.exists_nontrivial_improperCellSelect_witness`,
  `ProbabilityTheory.exists_improperCellSelect_sharpness`: non-vacuity and fallback sharpness
  witnesses.
-/

public section

noncomputable section

open MeasureTheory MeasurableSpace Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Jointly measurable candidate weights via kernel density -/

section DensityWeights

variable {X : Type*} [MeasurableSpace X]

private def coordKernel {m : ℕ} (j : Fin m) : Kernel (Fin m → ProbabilityMeasure X) X :=
  (TauCeti.Probability.samplingKernel X).comap (fun H ↦ H j) (measurable_pi_apply j)

private instance instIsMarkovKernel_coordKernel {m : ℕ} (j : Fin m) :
    IsMarkovKernel (coordKernel (X := X) j) := by
  unfold coordKernel
  infer_instance

private lemma coordKernel_apply {m : ℕ} (j : Fin m) (H : Fin m → ProbabilityMeasure X) :
    coordKernel (X := X) j H = (H j : Measure X) := by
  unfold coordKernel
  rw [Kernel.comap_apply]
  exact TauCeti.Probability.samplingKernel_apply (H j)

private def sumKernel (m : ℕ) : Kernel (Fin m → ProbabilityMeasure X) X where
  toFun H := ∑ j : Fin m, (H j : Measure X)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [_root_.sum_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (Measure.measurable_coe hs).comp (measurable_subtypeVal.comp (measurable_pi_apply j))

private lemma sumKernel_apply (m : ℕ) (H : Fin m → ProbabilityMeasure X) :
    sumKernel (X := X) m H = ∑ j : Fin m, (H j : Measure X) :=
  rfl

private instance instIsFiniteKernel_sumKernel (m : ℕ) :
    IsFiniteKernel (sumKernel (X := X) m) := by
  refine ⟨⟨(m : ℝ≥0∞), ENNReal.natCast_lt_top m, fun H ↦ ?_⟩⟩
  rw [sumKernel_apply, _root_.sum_apply]
  simp [measure_univ]

private def coordProdKernel {m : ℕ} (i : Fin m) :
    Kernel (Fin m → ProbabilityMeasure X) (X × Unit) :=
  Kernel.map (coordKernel (X := X) i) (fun x ↦ (x, ()))

private lemma fst_coordProdKernel_le {m : ℕ} (i : Fin m) :
    Kernel.fst (coordProdKernel (X := X) i) ≤ sumKernel (X := X) m := by
  rw [coordProdKernel, Kernel.fst_map_id_prod (coordKernel (X := X) i) measurable_const]
  intro H
  rw [Measure.le_iff]
  intro s _
  rw [coordKernel_apply, sumKernel_apply, _root_.sum_apply]
  exact Finset.single_le_sum (f := fun j ↦ (H j : Measure X) s)
    (fun j _ ↦ zero_le) (Finset.mem_univ i)

private lemma coordProdKernel_real_prod_univ {m : ℕ} (i : Fin m)
    (H : Fin m → ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
    (coordProdKernel (X := X) i H).real (A ×ˢ Set.univ) = (H i : Measure X).real A := by
  have hm : Measurable (fun x : X ↦ (x, ())) := measurable_id.prodMk measurable_const
  rw [coordProdKernel, Measure.real, Kernel.map_apply' _ hm H (hA.prod MeasurableSet.univ)]
  have hpre : (fun x : X ↦ (x, ())) ⁻¹' (A ×ˢ Set.univ) = A := by ext x; simp
  rw [hpre, coordKernel_apply, Measure.real]

private lemma coordProdKernel_prod_univ {m : ℕ} (i : Fin m)
    (H : Fin m → ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
    coordProdKernel (X := X) i H (A ×ˢ Set.univ) = (H i : Measure X) A := by
  have hm : Measurable (fun x : X ↦ (x, ())) := measurable_id.prodMk measurable_const
  rw [coordProdKernel, Kernel.map_apply' _ hm H (hA.prod MeasurableSet.univ)]
  have hpre : (fun x : X ↦ (x, ())) ⁻¹' (A ×ˢ Set.univ) = A := by ext x; simp
  rw [hpre, coordKernel_apply]

variable [CountablyGenerated X]

/-- Jointly measurable bounded density weight of candidate `H i` with respect to the mixture
measure `∑ j, (H j : Measure X)`. -/
def cellDensityWeight {m : ℕ} (H : Fin m → ProbabilityMeasure X) (i : Fin m) (x : X) : ℝ :=
  Kernel.density (coordProdKernel (X := X) i) (sumKernel (X := X) m) H x Set.univ

/-- Nonnegativity of `ProbabilityTheory.cellDensityWeight`. -/
theorem cellDensityWeight_nonneg {m : ℕ} (H : Fin m → ProbabilityMeasure X) (i : Fin m) (x : X) :
    0 ≤ cellDensityWeight H i x :=
  Kernel.density_nonneg (fst_coordProdKernel_le i) H x Set.univ

/-- Pointwise unit upper bound `cellDensityWeight H i x ≤ 1`. -/
theorem cellDensityWeight_le_one {m : ℕ} (H : Fin m → ProbabilityMeasure X) (i : Fin m) (x : X) :
    cellDensityWeight H i x ≤ 1 :=
  Kernel.density_le_one (fst_coordProdKernel_le i) H x Set.univ

/-- Joint measurability of `cellDensityWeight · i ·` on `(Fin m → ProbabilityMeasure X) × X`. -/
theorem measurable_cellDensityWeight {m : ℕ} (i : Fin m) :
    Measurable (fun p : (Fin m → ProbabilityMeasure X) × X ↦
      cellDensityWeight p.1 i p.2) :=
  Kernel.measurable_density (coordProdKernel (X := X) i) (sumKernel (X := X) m) MeasurableSet.univ

/-- Set integral identity: integrating `cellDensityWeight H i` over any measurable set `A` with
respect to `∑ j, (H j : Measure X)` recovers `(H i : Measure X).real A`. -/
theorem setIntegral_cellDensityWeight {m : ℕ} (H : Fin m → ProbabilityMeasure X) (i : Fin m)
    {A : Set X} (hA : MeasurableSet A) :
    ∫ x in A, cellDensityWeight H i x ∂(∑ j : Fin m, (H j : Measure X)) =
      (H i : Measure X).real A := by
  change ∫ x in A, Kernel.density (coordProdKernel (X := X) i) (sumKernel (X := X) m) H x Set.univ
    ∂(sumKernel (X := X) m H) = (H i : Measure X).real A
  rw [Kernel.setIntegral_density (fst_coordProdKernel_le i) H MeasurableSet.univ hA,
    coordProdKernel_real_prod_univ i H hA]

/-- Lebesgue set integral identity for `ENNReal.ofReal (cellDensityWeight H i x)`. -/
theorem setLIntegral_cellDensityWeight {m : ℕ} (H : Fin m → ProbabilityMeasure X) (i : Fin m)
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ x in A, ENNReal.ofReal (cellDensityWeight H i x) ∂(∑ j : Fin m, (H j : Measure X)) =
      (H i : Measure X) A := by
  change ∫⁻ x in A, ENNReal.ofReal
      (Kernel.density (coordProdKernel (X := X) i) (sumKernel (X := X) m) H x Set.univ)
      ∂(sumKernel (X := X) m H) = (H i : Measure X) A
  rw [Kernel.setLIntegral_density (fst_coordProdKernel_le i) H MeasurableSet.univ hA,
    coordProdKernel_prod_univ i H hA]

end DensityWeights

/-! ### 2. Quantized density cells and conditional cell measures -/

section CellPartition

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

/-- Quantized density cell index in `Fin m → Fin N_grid` assigned to `x : X` by candidate
weights `cellDensityWeight H · x`. -/
def densityCellIdx {m : ℕ} (N_grid : ℕ) [NeZero N_grid] (H : Fin m → ProbabilityMeasure X)
    (x : X) : Fin m → Fin N_grid :=
  fun i ↦ ⟨min (N_grid - 1) ⌊cellDensityWeight H i x * (N_grid : ℝ)⌋₊,
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (NeZero.pos N_grid) Nat.zero_lt_one)⟩

/-- Definitional coordinate formula for `ProbabilityTheory.densityCellIdx`. -/
theorem densityCellIdx_def {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (x : X) (i : Fin m) :
    (densityCellIdx N_grid H x i : ℕ) =
      min (N_grid - 1) ⌊cellDensityWeight H i x * (N_grid : ℝ)⌋₊ := by
  unfold densityCellIdx
  rfl

/-- Cell interval localization: `cellDensityWeight H i x` lies in
`[c_i / N_grid, (c_i + 1) / N_grid]` where `c_i = densityCellIdx N_grid H x i`. -/
theorem densityCellIdx_bounds {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (x : X) (i : Fin m) :
    ((densityCellIdx N_grid H x i : ℕ) : ℝ) / (N_grid : ℝ) ≤ cellDensityWeight H i x ∧
      cellDensityWeight H i x ≤ (((densityCellIdx N_grid H x i : ℕ) : ℝ) + 1) / (N_grid : ℝ) := by
  have hN_pos : 0 < N_grid := NeZero.pos N_grid
  have hN_cast_pos : (0 : ℝ) < (N_grid : ℝ) := Nat.cast_pos.mpr hN_pos
  have hw0 : 0 ≤ cellDensityWeight H i x := cellDensityWeight_nonneg H i x
  have hw1 : cellDensityWeight H i x ≤ 1 := cellDensityWeight_le_one H i x
  rw [densityCellIdx_def]
  set k : ℕ := ⌊cellDensityWeight H i x * (N_grid : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ cellDensityWeight H i x * (N_grid : ℝ) :=
    Nat.floor_le (mul_nonneg hw0 hN_cast_pos.le)
  have hlt_k : cellDensityWeight H i x * (N_grid : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hk : k ≤ N_grid - 1
  · rw [min_eq_right hk]
    constructor
    · exact (div_le_iff₀ hN_cast_pos).mpr hk_le
    · exact (le_div_iff₀ hN_cast_pos).mpr hlt_k.le
  · have hge : N_grid - 1 ≤ k := (not_le.mp hk).le
    rw [min_eq_left hge]
    have hsub : ((N_grid - 1 : ℕ) : ℝ) = (N_grid : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hN_pos), Nat.cast_one]
    rw [hsub]
    constructor
    · have hge_real : (N_grid : ℝ) - 1 ≤ (k : ℝ) := by
        rw [← hsub]
        exact Nat.cast_le.mpr hge
      exact (div_le_iff₀ hN_cast_pos).mpr (hge_real.trans hk_le)
    · rw [sub_add_cancel, div_self hN_cast_pos.ne']
      exact hw1

/-- Joint measurability of each cell fiber `{(H, x) | densityCellIdx N_grid H x = c}` on
`(Fin m → ProbabilityMeasure X) × X`. -/
theorem measurableSet_densityCellIdx_eq {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (c : Fin m → Fin N_grid) :
    MeasurableSet {p : (Fin m → ProbabilityMeasure X) × X | densityCellIdx N_grid p.1 p.2 = c} := by
  have h_eq : {p : (Fin m → ProbabilityMeasure X) × X | densityCellIdx N_grid p.1 p.2 = c} =
      ⋂ i : Fin m, (fun p : (Fin m → ProbabilityMeasure X) × X ↦
        min (N_grid - 1) ⌊cellDensityWeight p.1 i p.2 * (N_grid : ℝ)⌋₊) ⁻¹' {(c i).val} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    constructor
    · intro h i
      rw [← h, densityCellIdx_def]
    · intro h
      funext i
      have hi := h i
      rw [← densityCellIdx_def] at hi
      exact Fin.ext hi
  rw [h_eq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hm : Measurable (fun p : (Fin m → ProbabilityMeasure X) × X ↦
      min (N_grid - 1) ⌊cellDensityWeight p.1 i p.2 * (N_grid : ℝ)⌋₊) :=
    (measurable_const.min (Nat.measurable_floor.comp
      ((measurable_cellDensityWeight i).mul measurable_const)))
  exact hm (measurableSet_singleton (c i).val)

private lemma measurableSet_densityCellIdx_single {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (c : Fin m → Fin N_grid) :
    MeasurableSet {x : X | densityCellIdx N_grid H x = c} := by
  have hpre : {x : X | densityCellIdx N_grid H x = c} =
      Prod.mk H ⁻¹' {p : (Fin m → ProbabilityMeasure X) × X |
        densityCellIdx N_grid p.1 p.2 = c} := by
    ext x
    simp
  rw [hpre]
  exact (measurable_const.prodMk measurable_id) (measurableSet_densityCellIdx_eq N_grid c)

private lemma isProbabilityMeasure_cellProject {m : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (c : Fin m → Fin N_grid) :
    IsProbabilityMeasure
      (if (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0 then
        (H 0 : Measure X)
      else
        ((∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c})⁻¹ •
          (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c}) := by
  let μ : Measure X := ∑ j : Fin m, (H j : Measure X)
  let C : Set X := {x | densityCellIdx N_grid H x = c}
  have _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (sumKernel (X := X) m H)
    infer_instance
  by_cases h0 : μ C = 0
  · change IsProbabilityMeasure (if μ C = 0 then (H 0 : Measure X) else _)
    simp only [h0, ↓reduceIte]
    infer_instance
  · change IsProbabilityMeasure (if μ C = 0 then (H 0 : Measure X) else (μ C)⁻¹ • μ.restrict C)
    simp only [h0, ↓reduceIte]
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top μ C)

/-- Conditional restriction of the mixture `∑ j, (H j : Measure X)` onto cell `c`, falling back
to `H 0` on zero-mass cells. -/
def cellProjectMeasure {m : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (c : Fin m → Fin N_grid) : ProbabilityMeasure X :=
  ⟨if (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0 then
      (H 0 : Measure X)
    else
      ((∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c})⁻¹ •
        (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c},
    isProbabilityMeasure_cellProject N_grid H c⟩

/-- Underlying measure identity for `ProbabilityTheory.cellProjectMeasure`. -/
theorem cellProjectMeasure_apply {m : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (c : Fin m → Fin N_grid) :
    (cellProjectMeasure N_grid H c : Measure X) =
      if (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0 then
        (H 0 : Measure X)
      else
        ((∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c})⁻¹ •
          (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c} := by
  unfold cellProjectMeasure
  rfl

private lemma measurable_coord_cell_inter {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (c : Fin m → Fin N_grid) (j : Fin m) {E : Set X} (hE : MeasurableSet E) :
    Measurable (fun H : Fin m → ProbabilityMeasure X ↦
      (H j : Measure X) ({x | densityCellIdx N_grid H x = c} ∩ E)) := by
  have hD : MeasurableSet
      ({p : (Fin m → ProbabilityMeasure X) × X | densityCellIdx N_grid p.1 p.2 = c} ∩
        (Set.univ ×ˢ E)) :=
    (measurableSet_densityCellIdx_eq N_grid c).inter (MeasurableSet.univ.prod hE)
  have hm : Measurable (fun H : Fin m → ProbabilityMeasure X ↦
      coordKernel (X := X) j H
        (Prod.mk H ⁻¹' ({p : (Fin m → ProbabilityMeasure X) × X |
          densityCellIdx N_grid p.1 p.2 = c} ∩ (Set.univ ×ˢ E)))) :=
    Kernel.measurable_kernel_prodMk_left (κ := coordKernel (X := X) j) hD
  have heq : (fun H : Fin m → ProbabilityMeasure X ↦
        (H j : Measure X) ({x | densityCellIdx N_grid H x = c} ∩ E)) =
      fun H ↦ coordKernel (X := X) j H
        (Prod.mk H ⁻¹' ({p : (Fin m → ProbabilityMeasure X) × X |
          densityCellIdx N_grid p.1 p.2 = c} ∩ (Set.univ ×ˢ E))) := by
    ext1 H
    rw [coordKernel_apply]
    congr 1
    ext x
    simp
  rw [heq]
  exact hm

private lemma measurable_sum_cell_inter {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (c : Fin m → Fin N_grid) {E : Set X} (hE : MeasurableSet E) :
    Measurable (fun H : Fin m → ProbabilityMeasure X ↦
      (∑ j : Fin m, (H j : Measure X)) ({x | densityCellIdx N_grid H x = c} ∩ E)) := by
  have heq : (fun H : Fin m → ProbabilityMeasure X ↦
        (∑ j : Fin m, (H j : Measure X)) ({x | densityCellIdx N_grid H x = c} ∩ E)) =
      fun H ↦ ∑ j : Fin m, (H j : Measure X) ({x | densityCellIdx N_grid H x = c} ∩ E) := by
    ext H
    rw [_root_.sum_apply]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_coord_cell_inter N_grid c j hE

/-- Giry measurability of `H ↦ cellProjectMeasure N_grid H c`. -/
theorem measurable_cellProjectMeasure {m : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (c : Fin m → Fin N_grid) :
    Measurable (fun H : Fin m → ProbabilityMeasure X ↦ cellProjectMeasure N_grid H c) := by
  have hF : Measurable (fun H : Fin m → ProbabilityMeasure X ↦
      (cellProjectMeasure N_grid H c : Measure X)) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hm_mass : Measurable (fun H : Fin m → ProbabilityMeasure X ↦
        (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c}) := by
      simpa only [Set.inter_univ] using measurable_sum_cell_inter N_grid c MeasurableSet.univ
    have hm_inter : Measurable (fun H : Fin m → ProbabilityMeasure X ↦
        (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c} E) := by
      have heq_inter : (fun H : Fin m → ProbabilityMeasure X ↦
            (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c} E) =
          fun H ↦ (∑ j : Fin m, (H j : Measure X)) ({x | densityCellIdx N_grid H x = c} ∩ E) := by
        ext1 H
        rw [Measure.restrict_apply hE, Set.inter_comm]
      rw [heq_inter]
      exact measurable_sum_cell_inter N_grid c hE
    have hm_set : MeasurableSet {H : Fin m → ProbabilityMeasure X |
        (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0} :=
      hm_mass (measurableSet_singleton 0)
    have hm_h0 : Measurable (fun H : Fin m → ProbabilityMeasure X ↦ (H 0 : Measure X) E) :=
      (Measure.measurable_coe hE).comp (measurable_subtypeVal.comp (measurable_pi_apply 0))
    have hm_nonzero : Measurable (fun H : Fin m → ProbabilityMeasure X ↦
        ((∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c})⁻¹ *
          (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c} E) :=
      hm_mass.inv.mul hm_inter
    have hm_ite : Measurable (fun H : Fin m → ProbabilityMeasure X ↦
        if (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0 then
          (H 0 : Measure X) E
        else
          ((∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c})⁻¹ *
            (∑ j : Fin m, (H j : Measure X)).restrict {x | densityCellIdx N_grid H x = c} E) :=
      Measurable.ite hm_set hm_h0 hm_nonzero
    have heq_proj : (fun H : Fin m → ProbabilityMeasure X ↦
          (cellProjectMeasure N_grid H c : Measure X) E) =
        fun H ↦ if (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0 then
            (H 0 : Measure X) E
          else
            ((∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c})⁻¹ *
              (∑ j : Fin m, (H j : Measure X)).restrict
                {x | densityCellIdx N_grid H x = c} E := by
      ext1 H
      rw [cellProjectMeasure_apply]
      by_cases h0 : (∑ j : Fin m, (H j : Measure X)) {x | densityCellIdx N_grid H x = c} = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte, smul_apply, smul_eq_mul]
    rw [heq_proj]
    exact hm_ite
  exact hF.subtype_mk

end CellPartition

/-! ### 3. Improper 2-robust selector and sample complexity guarantee -/

section TvHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma abs_measureReal_sub_le_half_tvDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set X} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  have hdir : ∀ (μ' ν' : Measure X) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'],
      μ'.real B - ν'.real B ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ' ν' := by
    intro μ' ν' _ _
    have hc : etvDist μ' ν' ≤
        2 * ENNReal.ofReal ((1 / 2 : ℝ) * MeasureTheory.tvDist μ' ν') := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      norm_num [ofReal_tvDist]
    have hle := (etvDist_le_two_mul_iff (by simp)).mp hc B hB
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν' B, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top ν' B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) tvDist_nonneg)] at hreal
    simpa [measureReal_def] using sub_le_iff_le_add'.mpr hreal
  refine abs_le.mpr ⟨?_, hdir μ ν⟩
  linarith [hdir ν μ, tvDist_comm μ ν]

private lemma half_tvDist_eq_iSup_abs_measureReal_sub (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν =
      ⨆ (B : Set X) (_ : MeasurableSet B), |μ.real B - ν.real B| := by
  have hbdd : BddAbove
      (Set.range fun B : Set X ↦ ⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) := by
    refine ⟨(1 / 2 : ℝ) * MeasureTheory.tvDist μ ν, ?_⟩
    rintro _ ⟨B, rfl⟩
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using abs_measureReal_sub_le_half_tvDist μ ν hB
    · simp [hB]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
    have hhalf : (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν = ν.real s - μ.real s := by
      rw [hs.tvDist_eq, measureReal_compl hs.measurableSet, measureReal_compl hs.measurableSet]
      simp; ring
    have hle_abs : (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν ≤ |μ.real s - ν.real s| := by
      rw [hhalf, abs_sub_comm]
      exact le_abs_self _
    exact hle_abs.trans ((ciSup_pos hs.measurableSet).symm.le.trans (le_ciSup hbdd s))
  · refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using abs_measureReal_sub_le_half_tvDist μ ν hB
    · simp [hB]

end TvHelpers

section ImproperSelector

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

private lemma sum_sampleEventFreq_densityCellIdx {m n : ℕ} (hn : 0 < n) (N_grid : ℕ)
    [NeZero N_grid] (H : Fin m → ProbabilityMeasure X) (S : Fin n → X) :
    ∑ c : Fin m → Fin N_grid,
        sampleEventFreq {x | densityCellIdx N_grid H x = c} S = 1 := by
  simp_rw [sampleEventFreq_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine Eq.trans (congrArg ((n : ℝ)⁻¹ * ·)
      (Finset.sum_congr (g := fun _ : Fin n ↦ (1 : ℝ)) rfl fun r _ ↦ ?_)) ?_
  · simp_rw [Set.mem_ofPred_eq]
    refine (Finset.sum_eq_single (densityCellIdx N_grid H (S r)) (fun b _ hb ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · exact ite_eq_right fun hmem ↦ hb hmem.symm
    · simp only [↓reduceIte]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

private lemma isProbabilityMeasure_improperCellSelect {m n : ℕ} [NeZero m] (N_grid : ℕ)
    [NeZero N_grid] (H : Fin m → ProbabilityMeasure X) (S : Fin n → X) :
    IsProbabilityMeasure
      (if n = 0 then (H 0 : Measure X) else
        ∑ c : Fin m → Fin N_grid,
          ENNReal.ofReal (sampleEventFreq {x | densityCellIdx N_grid H x = c} S) •
            (cellProjectMeasure N_grid H c : Measure X)) := by
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    infer_instance
  · simp only [hn, ↓reduceIte]
    refine ⟨?_⟩
    rw [_root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ sampleEventFreq_nonneg _ S,
      sum_sampleEventFreq_densityCellIdx (Nat.pos_of_ne_zero hn) N_grid H S, ENNReal.ofReal_one]

/-- Improper finite-class hypothesis selector returning a convex combination of cell-conditioned
distributions weighted by empirical cell frequencies (defaulting to `H 0` when `n = 0`). -/
def improperCellSelect {m n : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (S : Fin n → X) : ProbabilityMeasure X :=
  ⟨if n = 0 then (H 0 : Measure X) else
      ∑ c : Fin m → Fin N_grid,
        ENNReal.ofReal (sampleEventFreq {x | densityCellIdx N_grid H x = c} S) •
          (cellProjectMeasure N_grid H c : Measure X),
    isProbabilityMeasure_improperCellSelect N_grid H S⟩

/-- Empty-sample reduction for `ProbabilityTheory.improperCellSelect`. -/
@[simp]
theorem improperCellSelect_zero {m : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (S : Fin 0 → X) :
    improperCellSelect N_grid H S = H 0 := by
  ext1
  unfold improperCellSelect
  simp

/-- Underlying measure identity for `ProbabilityTheory.improperCellSelect` when `0 < n`. -/
theorem improperCellSelect_apply {m n : ℕ} [NeZero m] (hn : 0 < n) (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (S : Fin n → X) :
    (improperCellSelect N_grid H S : Measure X) =
      ∑ c : Fin m → Fin N_grid,
        ENNReal.ofReal (sampleEventFreq {x | densityCellIdx N_grid H x = c} S) •
          (cellProjectMeasure N_grid H c : Measure X) := by
  unfold improperCellSelect
  simp [hn.ne']

/-- Joint Giry measurability of `improperCellSelect N_grid` on
`(Fin m → ProbabilityMeasure X) × (Fin n → X)`. -/
theorem measurable_improperCellSelect {m n : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid] :
    Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
      improperCellSelect N_grid p.1 p.2) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h_eq : (fun p : (Fin m → ProbabilityMeasure X) × (Fin 0 → X) ↦
        improperCellSelect N_grid p.1 p.2) = fun p ↦ p.1 0 := by
      ext1 p
      exact improperCellSelect_zero N_grid p.1 p.2
    rw [h_eq]
    exact (measurable_pi_apply 0).comp measurable_fst
  · have hF : Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
        (improperCellSelect N_grid p.1 p.2 : Measure X)) := by
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      have heq : (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
            (improperCellSelect N_grid p.1 p.2 : Measure X) E) =
          fun p ↦ ∑ c : Fin m → Fin N_grid,
            ENNReal.ofReal (sampleEventFreq {x | densityCellIdx N_grid p.1 x = c} p.2) *
              (cellProjectMeasure N_grid p.1 c : Measure X) E := by
        ext p
        rw [improperCellSelect_apply hn, _root_.sum_apply]
        simp only [smul_apply, smul_eq_mul]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
      have hm_freq : Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
          sampleEventFreq {x | densityCellIdx N_grid p.1 x = c} p.2) := by
        simp_rw [sampleEventFreq_def]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
        have hm_cell : MeasurableSet {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
            p.2 r ∈ {x | densityCellIdx N_grid p.1 x = c}} := by
          have hpre : {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
                p.2 r ∈ {x | densityCellIdx N_grid p.1 x = c}} =
              (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦ (p.1, p.2 r)) ⁻¹'
                {q | densityCellIdx N_grid q.1 q.2 = c} := by
            ext p
            simp
          rw [hpre]
          have hf : Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
              (p.1, p.2 r)) :=
            measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd)
          exact hf (measurableSet_densityCellIdx_eq N_grid c)
        exact measurable_const.ite hm_cell measurable_const
      have hm_proj : Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
          (cellProjectMeasure N_grid p.1 c : Measure X) E) :=
        (Measure.measurable_coe hE).comp (measurable_subtypeVal.comp
          ((measurable_cellProjectMeasure N_grid c).comp measurable_fst))
      exact hm_freq.ennreal_ofReal.mul hm_proj
    exact hF.subtype_mk

private lemma sum_measureReal_cell_eq {m : ℕ} (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) :
    ∑ c : Fin m → Fin N_grid, μ.real (E ∩ {x | densityCellIdx N_grid H x = c}) = μ.real E := by
  have h_disj : Pairwise (Function.onFun Disjoint fun c : Fin m → Fin N_grid ↦
      E ∩ {x | densityCellIdx N_grid H x = c}) := by
    intro c₁ c₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have h_union : (⋃ c : Fin m → Fin N_grid, E ∩ {x | densityCellIdx N_grid H x = c}) = E := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩
  conv_rhs => rw [← h_union, measureReal_iUnion_fintype h_disj
    fun c ↦ hE.inter (measurableSet_densityCellIdx_single N_grid H c)]

private lemma abs_sum_mul_le_half_l1 {ι : Type*} [Fintype ι] {a u : ι → ℝ}
    (ha : ∑ c : ι, a c = 0) (hu : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1) :
    |∑ c : ι, a c * u c| ≤ (1 / 2 : ℝ) * ∑ c : ι, |a c| := by
  have h2 : 2 * ∑ c : ι, a c * u c = ∑ c : ι, a c * (2 * u c - 1) := by
    rw [Finset.mul_sum]
    calc
      ∑ c : ι, 2 * (a c * u c) = ∑ c : ι, (a c * (2 * u c - 1) + a c) :=
        Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ c : ι, a c * (2 * u c - 1)) + ∑ c : ι, a c := Finset.sum_add_distrib
      _ = ∑ c : ι, a c * (2 * u c - 1) := by rw [ha, add_zero]
  have habs2 : |2 * ∑ c : ι, a c * u c| ≤ ∑ c : ι, |a c| := by
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
    have huc : |2 * u c - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hu c).1], by linarith [(hu c).2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left huc (abs_nonneg (a c))
  rw [abs_mul, abs_of_pos two_pos] at habs2
  linarith

private lemma cell_osc_term_le {m : ℕ} [NeZero m] (N_grid : ℕ) [NeZero N_grid]
    (H : Fin m → ProbabilityMeasure X) (i : Fin m) {E : Set X} (hE : MeasurableSet E)
    (c : Fin m → Fin N_grid) :
    |(H i : Measure X).real {x | densityCellIdx N_grid H x = c} *
        (cellProjectMeasure N_grid H c : Measure X).real E -
        (H i : Measure X).real (E ∩ {x | densityCellIdx N_grid H x = c})| ≤
      (1 / (4 * (N_grid : ℝ))) *
        (∑ j : Fin m, (H j : Measure X)).real {x | densityCellIdx N_grid H x = c} := by
  let μ : Measure X := ∑ j : Fin m, (H j : Measure X)
  let C : Set X := {x | densityCellIdx N_grid H x = c}
  have hC : MeasurableSet C := measurableSet_densityCellIdx_single N_grid H c
  have hμ_fin : IsFiniteMeasure μ := by
    change IsFiniteMeasure (sumKernel (X := X) m H)
    infer_instance
  have hHi_le : (H i : Measure X) ≤ μ := Measure.le_iff.mpr fun s _ ↦ by
    change (H i : Measure X) s ≤ (∑ j : Fin m, (H j : Measure X)) s
    rw [_root_.sum_apply]
    exact Finset.single_le_sum (f := fun j ↦ (H j : Measure X) s)
      (fun j _ ↦ zero_le) (Finset.mem_univ i)
  have hN_pos : (0 : ℝ) < (N_grid : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_grid)
  by_cases h0 : μ C = 0
  · have hHiC : (H i : Measure X) C = 0 := nonpos_iff_eq_zero.mp ((hHi_le C).trans_eq h0)
    have hHiEC : (H i : Measure X) (E ∩ C) = 0 :=
      measure_mono_null Set.inter_subset_right hHiC
    change |(H i : Measure X).real C * (cellProjectMeasure N_grid H c : Measure X).real E -
        (H i : Measure X).real (E ∩ C)| ≤ _
    simp only [Measure.real, hHiC, hHiEC, ENNReal.toReal_zero, zero_mul, sub_zero, abs_zero]
    positivity
  · have hμ_pos : 0 < μ.real C :=
      ENNReal.toReal_pos h0 (measure_ne_top μ C)
    let u : ℝ := μ.real (E ∩ C)
    let v : ℝ := μ.real (C \ E)
    have hu_nn : 0 ≤ u := measureReal_nonneg
    have hv_nn : 0 ≤ v := measureReal_nonneg
    have huv : μ.real C = u + v := by
      have hdisj : Disjoint (E ∩ C) (C \ E) :=
        Set.disjoint_left.mpr fun _ ⟨hE1, _⟩ ⟨_, hE2⟩ ↦ hE2 hE1
      have hunion : (E ∩ C) ∪ (C \ E) = C := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [← hunion, measureReal_union hdisj (hC.diff hE)]
    have hproj_E : (cellProjectMeasure N_grid H c : Measure X).real E = u / (u + v) := by
      rw [cellProjectMeasure_apply]
      change (if μ C = 0 then (H 0 : Measure X) else (μ C)⁻¹ • μ.restrict C).real E = u / (u + v)
      simp only [h0, ↓reduceIte, Measure.real, smul_apply, smul_eq_mul,
        Measure.restrict_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [← Measure.real, ← Measure.real, huv, div_eq_inv_mul]
    let x : ℝ := (H i : Measure X).real (E ∩ C)
    let y : ℝ := (H i : Measure X).real (C \ E)
    have hHiC_eq : (H i : Measure X).real C = x + y := by
      have hdisj : Disjoint (E ∩ C) (C \ E) :=
        Set.disjoint_left.mpr fun _ ⟨hE1, _⟩ ⟨_, hE2⟩ ↦ hE2 hE1
      have hunion : (E ∩ C) ∪ (C \ E) = C := by
        ext z; by_cases hz : z ∈ E <;> simp [hz]
      rw [← hunion, measureReal_union hdisj (hC.diff hE)]
    let a : ℝ := ((c i : ℕ) : ℝ) / (N_grid : ℝ)
    let b : ℝ := (((c i : ℕ) : ℝ) + 1) / (N_grid : ℝ)
    have hba : b - a = 1 / (N_grid : ℝ) := by dsimp [a, b]; ring
    have hw_bounds : ∀ z ∈ C, a ≤ cellDensityWeight H i z ∧ cellDensityWeight H i z ≤ b := by
      intro z hz
      have hzc : densityCellIdx N_grid H z = c := hz
      have hbd := densityCellIdx_bounds N_grid H z i
      rwa [hzc] at hbd
    have hint_w : Integrable (cellDensityWeight H i) μ :=
      Integrable.of_mem_Icc 0 1
        ((measurable_cellDensityWeight i).comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun z ↦ ⟨cellDensityWeight_nonneg H i z, cellDensityWeight_le_one H i z⟩)
    have hx_bounds : a * u ≤ x ∧ x ≤ b * u := by
      have hx_int : x = ∫ z in E ∩ C, cellDensityWeight H i z ∂μ :=
        (setIntegral_cellDensityWeight H i (hE.inter hC)).symm
      rw [hx_int]
      constructor
      · have hconst := setIntegral_const (μ := μ) (s := E ∩ C) a
        rw [smul_eq_mul, mul_comm] at hconst
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
          hint_w.integrableOn (hE.inter hC) fun z hz ↦ (hw_bounds z hz.2).1
      · have hconst := setIntegral_const (μ := μ) (s := E ∩ C) b
        rw [smul_eq_mul, mul_comm] at hconst
        rw [← hconst]
        exact setIntegral_mono_on hint_w.integrableOn
          (integrableOn_const (hs := measure_ne_top μ _)) (hE.inter hC) fun z hz ↦
          (hw_bounds z hz.2).2
    have hy_bounds : a * v ≤ y ∧ y ≤ b * v := by
      have hy_int : y = ∫ z in C \ E, cellDensityWeight H i z ∂μ :=
        (setIntegral_cellDensityWeight H i (hC.diff hE)).symm
      rw [hy_int]
      constructor
      · have hconst := setIntegral_const (μ := μ) (s := C \ E) a
        rw [smul_eq_mul, mul_comm] at hconst
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
          hint_w.integrableOn (hC.diff hE) fun z hz ↦ (hw_bounds z hz.1).1
      · have hconst := setIntegral_const (μ := μ) (s := C \ E) b
        rw [smul_eq_mul, mul_comm] at hconst
        rw [← hconst]
        exact setIntegral_mono_on hint_w.integrableOn
          (integrableOn_const (hs := measure_ne_top μ _)) (hC.diff hE) fun z hz ↦
          (hw_bounds z hz.1).2
    have huv_pos : 0 < u + v := huv ▸ hμ_pos
    have hdiff_eq : (H i : Measure X).real C * (cellProjectMeasure N_grid H c : Measure X).real E -
        (H i : Measure X).real (E ∩ C) = (y * u - x * v) / (u + v) := by
      rw [hHiC_eq, hproj_E]
      change (x + y) * (u / (u + v)) - x = (y * u - x * v) / (u + v)
      field_simp [huv_pos.ne']
      ring
    have hyuxv_upper : y * u - x * v ≤ (b - a) * (u * v) := by
      nlinarith [hy_bounds.2, hx_bounds.1]
    have hyuxv_lower : -((b - a) * (u * v)) ≤ y * u - x * v := by
      nlinarith [hy_bounds.1, hx_bounds.2]
    have habs_num : |y * u - x * v| ≤ (1 / (N_grid : ℝ)) * (u * v) := by
      rw [← hba]
      exact abs_le.mpr ⟨hyuxv_lower, hyuxv_upper⟩
    have huv_quad : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
    have hdiv_quad : u * v / (u + v) ≤ (u + v) / 4 := by
      rw [div_le_div_iff₀ huv_pos four_pos]
      linarith
    rw [show {x | densityCellIdx N_grid H x = c} = C from rfl, hdiff_eq, abs_div,
      abs_of_pos huv_pos, huv]
    calc
      |y * u - x * v| / (u + v) ≤ ((1 / (N_grid : ℝ)) * (u * v)) / (u + v) :=
        div_le_div_of_nonneg_right habs_num huv_pos.le
      _ = (1 / (N_grid : ℝ)) * (u * v / (u + v)) := by ring
      _ ≤ (1 / (N_grid : ℝ)) * ((u + v) / 4) :=
        mul_le_mul_of_nonneg_left hdiv_quad (by positivity)
      _ = (1 / (4 * (N_grid : ℝ))) * (u + v) := by ring

/-- Deterministic $2$-robustness inequality for `improperCellSelect`: for every `n > 0`, candidate
family `H`, target distribution `p`, and candidate index `i`, normalized total variation
`(1 / 2 : ℝ) * MeasureTheory.tvDist` satisfies the
`2 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H i) p) + m / (4 * N_grid) + (1 / 2) * L₁` bound. -/
theorem half_tvDist_improperCellSelect_le_of_l1 {m n : ℕ} [NeZero m] (hn : 0 < n) (N_grid : ℕ)
    [NeZero N_grid] (H : Fin m → ProbabilityMeasure X) (S : Fin n → X) (p : ProbabilityMeasure X)
    (i : Fin m) :
    (1 / 2 : ℝ) *
        MeasureTheory.tvDist (improperCellSelect N_grid H S : Measure X) (p : Measure X) ≤
      2 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X)) +
        (m : ℝ) / (4 * (N_grid : ℝ)) +
        (1 / 2 : ℝ) * ∑ c : Fin m → Fin N_grid,
          |sampleEventFreq {x | densityCellIdx N_grid H x = c} S -
            (p : Measure X).real {x | densityCellIdx N_grid H x = c}| := by
  rw [half_tvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun E ↦ ?_
  by_cases hE : MeasurableSet E
  · simp only [ciSup_pos hE]
    let C : (Fin m → Fin N_grid) → Set X := fun c ↦ {x | densityCellIdx N_grid H x = c}
    have hC_meas : ∀ c, MeasurableSet (C c) := fun c ↦
      measurableSet_densityCellIdx_single N_grid H c
    let L : (Fin m → Fin N_grid) → ℝ := fun c ↦ sampleEventFreq (C c) S
    let p_c : (Fin m → Fin N_grid) → ℝ := fun c ↦ (p : Measure X).real (C c)
    let h_c : (Fin m → Fin N_grid) → ℝ := fun c ↦ (H i : Measure X).real (C c)
    let μ_c : (Fin m → Fin N_grid) → ℝ := fun c ↦ (cellProjectMeasure N_grid H c : Measure X).real E
    have hq_eq : (improperCellSelect N_grid H S : Measure X).real E = ∑ c, L c * μ_c c := by
      rw [improperCellSelect_apply hn, Measure.real, _root_.sum_apply,
        ENNReal.toReal_sum fun c _ ↦ by simp only [smul_apply, smul_eq_mul]; finiteness]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sampleEventFreq_nonneg _ S), L, C, μ_c, Measure.real]
    have hsum_L : ∑ c, L c = 1 := sum_sampleEventFreq_densityCellIdx hn N_grid H S
    have hsum_p : ∑ c, p_c c = 1 := by
      have h1 := sum_measureReal_cell_eq N_grid H (p : Measure X) MeasurableSet.univ
      simpa only [Set.univ_inter, probReal_univ] using h1
    have ht1 : |∑ c, (L c - p_c c) * μ_c c| ≤ (1 / 2 : ℝ) * ∑ c, |L c - p_c c| := by
      refine abs_sum_mul_le_half_l1 ?_ fun c ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
      rw [Finset.sum_sub_distrib, hsum_L, hsum_p, sub_self]
    let Bp : Finset (Fin m → Fin N_grid) := Finset.univ.filter fun c ↦ h_c c ≤ p_c c
    let Bm : Finset (Fin m → Fin N_grid) := Finset.univ.filter fun c ↦ p_c c < h_c c
    have hμc_mem : ∀ c, 0 ≤ μ_c c ∧ μ_c c ≤ 1 := fun c ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    have hp_h_disj : ∀ (B : Finset (Fin m → Fin N_grid)),
        ∑ c ∈ B, (p_c c - h_c c) =
          (p : Measure X).real (⋃ c ∈ B, C c) - (H i : Measure X).real (⋃ c ∈ B, C c) := by
      intro B
      have hdisj : (B : Set (Fin m → Fin N_grid)).PairwiseDisjoint C := fun c₁ _ c₂ _ hne ↦
        Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
      rw [measureReal_biUnion_finset hdisj (fun c _ ↦ hC_meas c),
        measureReal_biUnion_finset hdisj (fun c _ ↦ hC_meas c), Finset.sum_sub_distrib]
    have ht2_upper : ∑ c, (p_c c - h_c c) * μ_c c ≤
        (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X) := by
      have hsum_le : ∑ c, (p_c c - h_c c) * μ_c c ≤ ∑ c ∈ Bp, (p_c c - h_c c) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ h_c c ≤ p_c c)]
        have h1 : ∑ c ∈ Bp, (p_c c - h_c c) * μ_c c ≤ ∑ c ∈ Bp, (p_c c - h_c c) :=
          Finset.sum_le_sum fun c hc ↦
            mul_le_of_le_one_right (sub_nonneg.mpr (Finset.mem_filter.mp hc).2) (hμc_mem c).2
        have h2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ h_c c ≤ p_c c),
            (p_c c - h_c c) * μ_c c ≤ 0 :=
          Finset.sum_nonpos fun c hc ↦
            mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (not_le.mp (Finset.mem_filter.mp hc).2).le) (hμc_mem c).1
        linarith
      refine hsum_le.trans ?_
      rw [hp_h_disj Bp, tvDist_comm]
      exact (le_abs_self _).trans
        (abs_measureReal_sub_le_half_tvDist (p : Measure X) (H i : Measure X)
          (Finset.measurableSet_biUnion Bp fun c _ ↦ hC_meas c))
    have ht2_lower : -((1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X)) ≤
        ∑ c, (p_c c - h_c c) * μ_c c := by
      have hneg : ∑ c, (h_c c - p_c c) * μ_c c ≤
          (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X) := by
        have hsum_le : ∑ c, (h_c c - p_c c) * μ_c c ≤ ∑ c ∈ Bm, (h_c c - p_c c) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ p_c c < h_c c)]
          have h1 : ∑ c ∈ Bm, (h_c c - p_c c) * μ_c c ≤ ∑ c ∈ Bm, (h_c c - p_c c) :=
            Finset.sum_le_sum fun c hc ↦
              mul_le_of_le_one_right (sub_nonneg.mpr (Finset.mem_filter.mp hc).2.le) (hμc_mem c).2
          have h2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ p_c c < h_c c),
              (h_c c - p_c c) * μ_c c ≤ 0 :=
            Finset.sum_nonpos fun c hc ↦
              mul_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.mpr (not_lt.mp (Finset.mem_filter.mp hc).2)) (hμc_mem c).1
          linarith
        refine hsum_le.trans ?_
        have hdisj : (Bm : Set (Fin m → Fin N_grid)).PairwiseDisjoint C := fun c₁ _ c₂ _ hne ↦
          Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
        have h_eq : ∑ c ∈ Bm, (h_c c - p_c c) =
            (H i : Measure X).real (⋃ c ∈ Bm, C c) - (p : Measure X).real (⋃ c ∈ Bm, C c) := by
          rw [measureReal_biUnion_finset hdisj (fun c _ ↦ hC_meas c),
            measureReal_biUnion_finset hdisj (fun c _ ↦ hC_meas c), Finset.sum_sub_distrib]
        rw [h_eq]
        exact (le_abs_self _).trans
          (abs_measureReal_sub_le_half_tvDist (H i : Measure X) (p : Measure X)
            (Finset.measurableSet_biUnion Bm fun c _ ↦ hC_meas c))
      linarith [show ∑ c, (h_c c - p_c c) * μ_c c = -(∑ c, (p_c c - h_c c) * μ_c c) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring]
    have ht2 : |∑ c, (p_c c - h_c c) * μ_c c| ≤
        (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X) :=
      abs_le.mpr ⟨ht2_lower, ht2_upper⟩
    have ht3 : |∑ c, h_c c * μ_c c - (H i : Measure X).real E| ≤
        (m : ℝ) / (4 * (N_grid : ℝ)) := by
      have hHiE : (H i : Measure X).real E = ∑ c, (H i : Measure X).real (E ∩ C c) :=
        (sum_measureReal_cell_eq N_grid H (H i : Measure X) hE).symm
      rw [hHiE, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun c _ ↦ cell_osc_term_le N_grid H i hE c).trans ?_
      rw [← Finset.mul_sum]
      have hdisj : Pairwise (Function.onFun Disjoint C) := fun c₁ c₂ hne ↦ by
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro x h1 h2
        exact hne (h1.symm.trans h2)
      have hunion : (⋃ c, C c) = Set.univ := by
        ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨_, rfl⟩
      have hμ_sum : ∑ c : Fin m → Fin N_grid,
          (∑ j : Fin m, (H j : Measure X)).real (C c) = (m : ℝ) := by
        have _ : IsFiniteMeasure (∑ j : Fin m, (H j : Measure X)) := by
          change IsFiniteMeasure (sumKernel (X := X) m H)
          infer_instance
        rw [← measureReal_iUnion_fintype hdisj hC_meas, hunion, Measure.real, _root_.sum_apply]
        simp [measure_univ]
      rw [hμ_sum]
      ring_nf; rfl
    have ht4 : |(H i : Measure X).real E - (p : Measure X).real E| ≤
        (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X) :=
      abs_measureReal_sub_le_half_tvDist (H i : Measure X) (p : Measure X) hE
    have hsplit : (improperCellSelect N_grid H S : Measure X).real E - (p : Measure X).real E =
        (∑ c, (L c - p_c c) * μ_c c) + (∑ c, (p_c c - h_c c) * μ_c c) +
          (∑ c, h_c c * μ_c c - (H i : Measure X).real E) +
          ((H i : Measure X).real E - (p : Measure X).real E) := by
      rw [hq_eq]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have habs : |(∑ c, (L c - p_c c) * μ_c c) + (∑ c, (p_c c - h_c c) * μ_c c) +
        (∑ c, h_c c * μ_c c - (H i : Measure X).real E) +
        ((H i : Measure X).real E - (p : Measure X).real E)| ≤
        |∑ c, (L c - p_c c) * μ_c c| + |∑ c, (p_c c - h_c c) * μ_c c| +
          |∑ c, h_c c * μ_c c - (H i : Measure X).real E| +
          |(H i : Measure X).real E - (p : Measure X).real E| := by
      calc
        |_| ≤ |∑ c, (L c - p_c c) * μ_c c + ∑ c, (p_c c - h_c c) * μ_c c +
              (∑ c, h_c c * μ_c c - (H i : Measure X).real E)| +
            |(H i : Measure X).real E - (p : Measure X).real E| := abs_add_le _ _
        _ ≤ |∑ c, (L c - p_c c) * μ_c c + ∑ c, (p_c c - h_c c) * μ_c c| +
              |∑ c, h_c c * μ_c c - (H i : Measure X).real E| +
              |(H i : Measure X).real E - (p : Measure X).real E| := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    linarith
  · simp only [ciSup_neg hE, Real.sSup_empty]
    have h0 : 0 ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X) :=
      mul_nonneg (by norm_num) tvDist_nonneg
    have h1 : 0 ≤ (m : ℝ) / (4 * (N_grid : ℝ)) := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ c : Fin m → Fin N_grid,
        |sampleEventFreq {x | densityCellIdx N_grid H x = c} S -
          (p : Measure X).real {x | densityCellIdx N_grid H x = c}| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith

/-- Grid quantization parameter `max 1 ⌈m / (2 * ε)⌉` ensuring cell oscillation error
`m / (4 * N_grid) ≤ ε / 2`. -/
def improperCellGridSize (m : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((m : ℝ) / (2 * ε)))

/-- Definitional formula for `ProbabilityTheory.improperCellGridSize`. -/
theorem improperCellGridSize_def (m : ℕ) (ε : ℝ) :
    improperCellGridSize m ε = max 1 (Nat.ceil ((m : ℝ) / (2 * ε))) := by
  unfold improperCellGridSize
  rfl

/-- `ProbabilityTheory.improperCellGridSize` is always positive. -/
theorem improperCellGridSize_pos (m : ℕ) (ε : ℝ) : 0 < improperCellGridSize m ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Every `ProbabilityTheory.improperCellGridSize` is nonzero. -/
instance instNeZero_improperCellGridSize (m : ℕ) (ε : ℝ) :
    NeZero (improperCellGridSize m ε) :=
  ⟨(improperCellGridSize_pos m ε).ne'⟩

/-- Sample complexity sufficient for `improperCellSelect` to satisfy the improper $2$-robustness
bound with additive error `ε` and confidence `1 - δ`. -/
def improperCellSampleComplexity (m : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * (((improperCellGridSize m ε : ℝ) ^ m) * Real.log 2 + Real.log (1 / δ)) /
    ε ^ 2))

/-- Definitional formula for `ProbabilityTheory.improperCellSampleComplexity`. -/
theorem improperCellSampleComplexity_def (m : ℕ) (ε δ : ℝ) :
    improperCellSampleComplexity m ε δ =
      max 1 (Nat.ceil (2 * (((improperCellGridSize m ε : ℝ) ^ m) * Real.log 2 +
        Real.log (1 / δ)) / ε ^ 2)) := by
  unfold improperCellSampleComplexity
  rfl

/-- `ProbabilityTheory.improperCellSampleComplexity` is always positive. -/
theorem improperCellSampleComplexity_pos (m : ℕ) (ε δ : ℝ) :
    0 < improperCellSampleComplexity m ε δ :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- **Improper 2-robust finite-class hypothesis selection guarantee.** For any nonempty finite
family `H : Fin m → ProbabilityMeasure X`, any distribution `p : ProbabilityMeasure X`, any
`ε > 0`, `0 < δ ≤ 1`, and sample size `n ≥ improperCellSampleComplexity m ε δ`, with probability
at least `1 - δ` over `S ~ p^n`, `(1 / 2) * tvDist (improperCellSelect
(improperCellGridSize m ε) H S) p ≤ 2 * ((1 / 2) * tvDist (H i) p) + ε`
holds simultaneously for all `i : Fin m`. -/
theorem improperCellSelect_tvDist_confidence {m n : ℕ} [NeZero m]
    (H : Fin m → ProbabilityMeasure X) (p : ProbabilityMeasure X) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : improperCellSampleComplexity m ε δ ≤ n) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure X)).real
      {S : Fin n → X | ∀ i : Fin m,
        (1 / 2 : ℝ) *
            MeasureTheory.tvDist
              (improperCellSelect (improperCellGridSize m ε) H S : Measure X)
              (p : Measure X) ≤
          2 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X)) + ε} := by
  classical
  let N_grid : ℕ := improperCellGridSize m ε
  have hn_pos : 0 < n := (improperCellSampleComplexity_pos m ε δ).trans_le hn
  let μ : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p : Measure X)
  let _ : MeasurableSpace (Fin m → Fin N_grid) := ⊤
  let _ : MeasurableSingletonClass (Fin m → Fin N_grid) := ⟨fun _ ↦ trivial⟩
  let fcell : X → Fin m → Fin N_grid := fun x ↦ densityCellIdx N_grid H x
  have hfcell_meas : Measurable fcell := by
    refine measurable_to_countable' fun c ↦ ?_
    change MeasurableSet {x : X | densityCellIdx N_grid H x = c}
    exact measurableSet_densityCellIdx_single N_grid H c
  let Y : Fin n → (Fin n → X) → (Fin m → Fin N_grid) := fun k S ↦ fcell (S k)
  have hY_meas : ∀ k, AEMeasurable (Y k) μ := fun k ↦
    (hfcell_meas.comp (measurable_pi_apply k)).aemeasurable
  have hY_indep : iIndepFun Y μ :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ fcell) fun _ ↦ hfcell_meas
  let p₀ : (Fin m → Fin N_grid) → ℝ := fun c ↦
    (p : Measure X).real {x | densityCellIdx N_grid H x = c}
  have hlaw : ∀ k c, μ.real {S : Fin n → X | Y k S = c} = p₀ c := fun k c ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ (p : Measure X)) k
    have hpre : {S : Fin n → X | Y k S = c} =
        Function.eval k ⁻¹' {x | densityCellIdx N_grid H x = c} := rfl
    rw [hpre, hmp.measureReal_preimage
      (measurableSet_densityCellIdx_single N_grid H c).nullMeasurableSet]
  have hweiss := weissman_l1_confidence hn_pos hY_meas hY_indep hlaw hδ0 hδ1
  have hcard : (Fintype.card (Fin m → Fin N_grid) : ℝ) = (N_grid : ℝ) ^ m := by
    simp [Fintype.card_fin]
  have hn_real : 2 * (((N_grid : ℝ) ^ m) * Real.log 2 + Real.log (1 / δ)) / ε ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr ((le_max_right _ _).trans hn))
  have hrad_le : Real.sqrt (2 * ((Fintype.card (Fin m → Fin N_grid) : ℝ) * Real.log 2 +
      Real.log (1 / δ)) / (n : ℝ)) ≤ ε := by
    rw [hcard, Real.sqrt_le_iff]
    refine ⟨hε.le, ?_⟩
    have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ hn_cast_pos]
    have hmul := mul_le_mul_of_nonneg_right hn_real (sq_nonneg ε)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')] at hmul
    linarith
  have hN_grid_ge : (m : ℝ) / (2 * ε) ≤ (N_grid : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr (le_max_right _ _))
  have hosc_le : (m : ℝ) / (4 * (N_grid : ℝ)) ≤ ε / 2 := by
    have hN_cast_pos : (0 : ℝ) < (N_grid : ℝ) := Nat.cast_pos.mpr (improperCellGridSize_pos m ε)
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity)).mp hN_grid_ge
    linarith
  refine hweiss.trans (measureReal_mono fun S hS i ↦ ?_)
  have hl1 : ∑ c : Fin m → Fin N_grid,
      |sampleEventFreq {x | densityCellIdx N_grid H x = c} S -
        (p : Measure X).real {x | densityCellIdx N_grid H x = c}| ≤ ε := by
    have heq : ∑ c : Fin m → Fin N_grid,
        |sampleEventFreq {x | densityCellIdx N_grid H x = c} S -
          (p : Measure X).real {x | densityCellIdx N_grid H x = c}| =
        empiricalL1Dist Y p₀ S := by
      rw [empiricalL1Dist_def]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hev : empiricalFreq Y S c =
          sampleEventFreq {x | densityCellIdx N_grid H x = c} S := by
        simp only [empiricalFreq_def, sampleEventFreq_def]
        congr 2
        ext r
        by_cases h : densityCellIdx N_grid H (S r) = c <;> simp [Y, fcell, h]
      rw [hev]
    rw [heq]
    exact (hS : empiricalL1Dist Y p₀ S ≤ _).trans hrad_le
  have hdet := half_tvDist_improperCellSelect_le_of_l1 hn_pos N_grid H S p i
  linarith

end ImproperSelector

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Nontrivial active witness on `Bool`.** Exhibits a two-candidate family on `Bool`, a
non-degenerate mixture `p` distinct from both candidates, `ε = 1 / 2`, `δ = 1 / 4`, and
`n = improperCellSampleComplexity 2 (1 / 2) (1 / 4)` where `improperCellSelect` is jointly
measurable and satisfies the $2$-robustness confidence bound. -/
theorem exists_nontrivial_improperCellSelect_witness :
    ∃ (H : Fin 2 → ProbabilityMeasure Bool) (p : ProbabilityMeasure Bool) (n : ℕ),
      0 < n ∧
      (∀ i : Fin 2,
        0 < (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure Bool) (p : Measure Bool)) ∧
      Measurable (fun q : (Fin 2 → ProbabilityMeasure Bool) × (Fin n → Bool) ↦
        improperCellSelect (improperCellGridSize 2 (1 / 2)) q.1 q.2) ∧
      1 - (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure Bool)).real
        {S : Fin n → Bool | ∀ i : Fin 2,
          (1 / 2 : ℝ) *
              MeasureTheory.tvDist
                (improperCellSelect (improperCellGridSize 2 (1 / 2)) H S : Measure Bool)
                (p : Measure Bool) ≤
            2 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure Bool) (p : Measure Bool)) +
              1 / 2} := by
  let q₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let q₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  let H : Fin 2 → ProbabilityMeasure Bool := ![q₀, q₁]
  let pM : Measure Bool := ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac false +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac true
  have hp_prob : IsProbabilityMeasure pM := ⟨by
    simp only [pM, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let p : ProbabilityMeasure Bool := ⟨pM, hp_prob⟩
  let n : ℕ := improperCellSampleComplexity 2 (1 / 2) (1 / 4)
  refine ⟨H, p, n, improperCellSampleComplexity_pos 2 (1 / 2) (1 / 4), fun i ↦ ?_,
    measurable_improperCellSelect _, ?_⟩
  · fin_cases i
    · have h0 : (p : Measure Bool).real {false} = 1 / 2 := by
        simp [p, pM, Measure.real]
      change 0 < (1 / 2 : ℝ) * MeasureTheory.tvDist (Measure.dirac false) (p : Measure Bool)
      rw [tvDist_dirac_left, h0]
      norm_num
    · have h1 : (p : Measure Bool).real {true} = 1 / 2 := by
        simp [p, pM, Measure.real]
      change 0 < (1 / 2 : ℝ) * MeasureTheory.tvDist (Measure.dirac true) (p : Measure Bool)
      rw [tvDist_dirac_left, h1]
      norm_num
  · exact improperCellSelect_tvDist_confidence H p
      (ε := (1 / 2 : ℝ)) (δ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num) le_rfl

/-- **Sample-size sharpness witness on `Bool`.** When `n = 0`, `improperCellSelect` reduces to the
fallback `H 0`, incurring normalized total variation distance `1` against `H 1` on
`![δ_false, δ_true]` and demonstrating necessity of `0 < n` in
`half_tvDist_improperCellSelect_le_of_l1`. -/
theorem exists_improperCellSelect_sharpness :
    ∃ (H : Fin 2 → ProbabilityMeasure Bool) (p : ProbabilityMeasure Bool),
      p = H 1 ∧
      (1 / 2 : ℝ) *
          MeasureTheory.tvDist (improperCellSelect 1 H Fin.elim0 : Measure Bool)
            (p : Measure Bool) =
        1 := by
  let q₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let q₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  refine ⟨![q₀, q₁], q₁, rfl, ?_⟩
  rw [improperCellSelect_zero]
  change (1 / 2 : ℝ) * MeasureTheory.tvDist (Measure.dirac false) (Measure.dirac true) = 1
  simp [tvDist_dirac_left]

end Witnesses

end ProbabilityTheory

end
