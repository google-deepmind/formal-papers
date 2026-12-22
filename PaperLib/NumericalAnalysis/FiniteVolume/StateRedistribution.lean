module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Weighted State Redistribution for Cut-Cell Finite Volumes

Finite-volume theory for Berger–Giuliani weighted state redistribution (SRD) on
cut-cell meshes over arbitrary finite-cell index types `ι` and real modules `E`
(`[AddCommMonoid E] [Module ℝ E]`, zero proxy structs):

1. **Weighted neighborhood averages, redistribution, and conservation**
: `weightedNeighborhoodVol`,
   `neighborhoodAvg`, `stateRedistribute`, linearity and constant-state preservation, scalar
   `[lo, hi]` bounds (`neighborhoodAvg_mem_Icc`, `stateRedistribute_mem_Icc`,
   `stateRedistribute_neighborhoodAvg_mem_Icc`), and exact discrete conservation
   (`sum_smul_stateRedistribute`, `sum_smul_stateRedistribute_neighborhoodAvg`,
   `sum_mul_stateRedistribute_neighborhoodAvg`).
2. **Threshold redistribution weights** (
 ): `thresholdRedistWeight` with singleton reduction,
   unit-sum partition of unity (`sum_thresholdRedistWeight_eq_one`), `[0, 1]` bounds on
   `[0, αTarget]` (`thresholdRedistWeight_nonneg`, `thresholdRedistWeight_le_one`), shutoff at
   `α j = αTarget` (`thresholdRedistWeight_eq_zero_of_eq_target`), and 2- and 3-cell formulas
   (`thresholdRedistWeight_two`, `thresholdRedistWeight_three`).
3. **Rest neighborhood averages and linear advection update decomposition**
: `restStateRedistribute` and
   `restNeighborhoodAvg` handling `w i j = 1` cleanly
   (`restStateRedistribute_eq_zero_of_one_sub_eq_zero`, `smul_restNeighborhoodAvg`,
   `stateRedistribute_eq_add_smul_restNeighborhoodAvg`), scalar `[lo, hi]` bounds
   (`restNeighborhoodAvg_mem_Icc`), neighborhood-average advection decomposition
   (`sum_smul_advectStep_eq`, `neighborhoodAvg_advectStep_eq`,
   `neighborhoodAvg_advectStep_eq_restAvg`), and invariant-domain `[lo, hi]` stability
   (`neighborhoodAvg_advectStep_mem_Icc`).
4. **Cut-cell realization and sharpness witnesses**: positive
   1D merge-right witness on `Fin 2` (`fin2MergeRight_threshold_witness`) and negative separation
   witnesses (`exists_not_conservation_of_sum_ne_one`,
   `exists_thresholdRedistWeight_neg_of_gt_target`,
   `exists_nonmonotone_unguarded_weight_vs_threshold`).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `weightedNeighborhoodVol`, `weightedNeighborhoodVol_def`,
  `weightedNeighborhoodVol_zero_vol`, `weightedNeighborhoodVol_zero_weight`,
  `weightedNeighborhoodVol_nonneg`, `weightedNeighborhoodVol_pos`, `neighborhoodAvg`,
  `neighborhoodAvg_def`, `neighborhoodAvg_zero`, `weightedNeighborhoodVol_smul_neighborhoodAvg`,
  `neighborhoodAvg_const`, `neighborhoodAvg_add`, `neighborhoodAvg_smul`, `stateRedistribute`,
  `stateRedistribute_def`, `stateRedistribute_zero`, `stateRedistribute_const`,
  `stateRedistribute_add`, `stateRedistribute_smul`, `neighborhoodAvg_mem_Icc`,
  `stateRedistribute_mem_Icc`, `stateRedistribute_neighborhoodAvg_mem_Icc`,
  `sum_smul_stateRedistribute`, `sum_smul_stateRedistribute_neighborhoodAvg`,
  `sum_mul_stateRedistribute_neighborhoodAvg`, `thresholdRedistWeight`, `thresholdRedistWeight_def`,
  `thresholdRedistWeight_of_notMem`, `thresholdRedistWeight_of_mem_ne`,
  `thresholdRedistWeight_self`, `thresholdRedistWeight_singleton`,
  `sum_thresholdRedistWeight_eq_one`, `thresholdRedistWeight_nonneg`,
  `thresholdRedistWeight_le_one`, `thresholdRedistWeight_eq_zero_of_eq_target`,
  `thresholdRedistWeight_two`, `thresholdRedistWeight_three`, `restStateRedistribute`,
  `restStateRedistribute_def`, `restStateRedistribute_zero`, `restNeighborhoodAvg`,
  `restNeighborhoodAvg_def`, `restNeighborhoodAvg_zero`,
  `restStateRedistribute_eq_zero_of_one_sub_eq_zero`,
  `stateRedistribute_eq_add_restStateRedistribute`,
  `stateRedistribute_eq_add_restStateRedistribute_of_notMem`, `smul_restNeighborhoodAvg`,
  `stateRedistribute_eq_add_smul_restNeighborhoodAvg`,
  `stateRedistribute_eq_add_smul_restNeighborhoodAvg_of_notMem`, `restNeighborhoodAvg_of_notMem`,
  `restNeighborhoodAvg_mem_Icc`, `sum_smul_advectStep_eq`, `neighborhoodAvg_advectStep_eq`,
  `neighborhoodAvg_advectStep_eq_restAvg`, `neighborhoodAvg_advectStep_mem_Icc`,
  `fin2MergeRight_threshold_witness`, `exists_not_conservation_of_sum_ne_one`,
  `exists_thresholdRedistWeight_neg_of_gt_target`,
  `exists_nonmonotone_unguarded_weight_vs_threshold`.

## References

* Marsha Berger, Andrew Giuliani, *A new provably stable weighted state redistribution
  algorithm*, arXiv:2308.16332 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Weighted Neighborhood Averages, State Redistribution, and Conservation -/

section NeighborhoodAndRedistribution

variable {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Weighted volume $\widehat{V}_j = \sum_{m \in M_j} w_{m, j} V_m$ of the merging
neighborhood `M j` under cell volumes `V` and redistribution weights `w`. -/
def weightedNeighborhoodVol (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) : ℝ :=
  ∑ m ∈ M j, w m j * V m

/-- Definitional unfolding of `weightedNeighborhoodVol`. -/
theorem weightedNeighborhoodVol_def (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) :
    weightedNeighborhoodVol M w V j = ∑ m ∈ M j, w m j * V m := rfl

/-- Zero cell volumes give zero weighted neighborhood volume. -/
@[simp, grind =]
theorem weightedNeighborhoodVol_zero_vol (M : ι → Finset ι) (w : ι → ι → ℝ) (j : ι) :
    weightedNeighborhoodVol M w (fun _ ↦ 0) j = 0 := by
  simp [weightedNeighborhoodVol_def]

/-- Zero redistribution weights give zero weighted neighborhood volume. -/
@[simp, grind =]
theorem weightedNeighborhoodVol_zero_weight (M : ι → Finset ι) (V : ι → ℝ) (j : ι) :
    weightedNeighborhoodVol M (fun _ _ ↦ 0) V j = 0 := by
  simp [weightedNeighborhoodVol_def]

/-- Nonnegativity of `weightedNeighborhoodVol` under nonnegative weights and volumes. -/
theorem weightedNeighborhoodVol_nonneg {M : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι}
    (hw : ∀ m ∈ M j, 0 ≤ w m j) (hV : ∀ m ∈ M j, 0 ≤ V m) :
    0 ≤ weightedNeighborhoodVol M w V j :=
  Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw m hm) (hV m hm)

/-- Strict positivity of `weightedNeighborhoodVol` when weights and volumes on `M j` are
nonnegative and at least one cell `m₀ ∈ M j` has strictly positive weight and volume. -/
theorem weightedNeighborhoodVol_pos {M : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι}
    (hw : ∀ m ∈ M j, 0 ≤ w m j) (hV : ∀ m ∈ M j, 0 ≤ V m)
    {m₀ : ι} (hm₀ : m₀ ∈ M j) (hw₀ : 0 < w m₀ j) (hV₀ : 0 < V m₀) :
    0 < weightedNeighborhoodVol M w V j := by
  rw [weightedNeighborhoodVol_def]
  exact lt_of_lt_of_le (mul_pos hw₀ hV₀)
    (Finset.single_le_sum (fun m hm ↦ mul_nonneg (hw m hm) (hV m hm)) hm₀)

/-- Volume-weighted neighborhood average
$\widehat{Q}_j = \widehat{V}_j^{-1} \sum_{m \in M_j} (w_{m, j} V_m) \cdot U_m$. -/
noncomputable def neighborhoodAvg (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ)
    (U : ι → E) (j : ι) : E :=
  (weightedNeighborhoodVol M w V j)⁻¹ • ∑ m ∈ M j, (w m j * V m) • U m

/-- Definitional unfolding of `neighborhoodAvg`. -/
theorem neighborhoodAvg_def (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ) (U : ι → E) (j : ι) :
    neighborhoodAvg M w V U j =
      (weightedNeighborhoodVol M w V j)⁻¹ • ∑ m ∈ M j, (w m j * V m) • U m := rfl

/-- The neighborhood average of the zero state field vanishes. -/
@[simp, grind =]
theorem neighborhoodAvg_zero (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) :
    neighborhoodAvg M w V (fun _ ↦ (0 : E)) j = 0 := by
  simp [neighborhoodAvg_def]

/-- Clearing the inverse weighted neighborhood volume when `weightedNeighborhoodVol M w V j ≠ 0`. -/
theorem weightedNeighborhoodVol_smul_neighborhoodAvg {M : ι → Finset ι} {w : ι → ι → ℝ}
    {V : ι → ℝ} {j : ι} (hV : weightedNeighborhoodVol M w V j ≠ 0) (U : ι → E) :
    weightedNeighborhoodVol M w V j • neighborhoodAvg M w V U j =
      ∑ m ∈ M j, (w m j * V m) • U m := by
  rw [neighborhoodAvg_def, smul_smul, mul_inv_cancel₀ hV, one_smul]

/-- Constant-state preservation of `neighborhoodAvg` whenever `weightedNeighborhoodVol M w V j ≠ 0`.
-/
theorem neighborhoodAvg_const {M : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι}
    (hV : weightedNeighborhoodVol M w V j ≠ 0) (c : E) :
    neighborhoodAvg M w V (fun _ ↦ c) j = c := by
  rw [neighborhoodAvg_def, ← Finset.sum_smul, ← weightedNeighborhoodVol_def, smul_smul,
    inv_mul_cancel₀ hV, one_smul]

/-- Additivity of `neighborhoodAvg` in the cell state field. -/
theorem neighborhoodAvg_add (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ)
    (U₁ U₂ : ι → E) (j : ι) :
    neighborhoodAvg M w V (fun m ↦ U₁ m + U₂ m) j =
      neighborhoodAvg M w V U₁ j + neighborhoodAvg M w V U₂ j := by
  simp only [neighborhoodAvg_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `neighborhoodAvg` in the cell state field. -/
theorem neighborhoodAvg_smul (M : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ)
    (c : ℝ) (U : ι → E) (j : ι) :
    neighborhoodAvg M w V (fun m ↦ c • U m) j = c • neighborhoodAvg M w V U j := by
  simp only [neighborhoodAvg_def, smul_comm _ c, ← Finset.smul_sum]

/-- State redistribution operator $U_i = \sum_{j \in W_i} w_{i, j} \cdot Q_j$. -/
def stateRedistribute (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (i : ι) : E :=
  ∑ j ∈ W i, w i j • Q j

/-- Definitional unfolding of `stateRedistribute`. -/
theorem stateRedistribute_def (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (i : ι) :
    stateRedistribute W w Q i = ∑ j ∈ W i, w i j • Q j := rfl

/-- State redistribution of the zero neighborhood field vanishes. -/
@[simp, grind =]
theorem stateRedistribute_zero (W : ι → Finset ι) (w : ι → ι → ℝ) (i : ι) :
    stateRedistribute W w (fun _ ↦ (0 : E)) i = 0 := by
  simp [stateRedistribute_def]

/-- Constant-state reproduction of `stateRedistribute` when weights on `W i` sum to `1`. -/
theorem stateRedistribute_const {W : ι → Finset ι} {w : ι → ι → ℝ} {i : ι}
    (hw : ∑ j ∈ W i, w i j = 1) (c : E) :
    stateRedistribute W w (fun _ ↦ c) i = c := by
  rw [stateRedistribute_def, ← Finset.sum_smul, hw, one_smul]

/-- Additivity of `stateRedistribute` in the neighborhood state field. -/
theorem stateRedistribute_add (W : ι → Finset ι) (w : ι → ι → ℝ) (Q₁ Q₂ : ι → E) (i : ι) :
    stateRedistribute W w (fun j ↦ Q₁ j + Q₂ j) i =
      stateRedistribute W w Q₁ i + stateRedistribute W w Q₂ i := by
  simp only [stateRedistribute_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `stateRedistribute` in the neighborhood state field. -/
theorem stateRedistribute_smul (W : ι → Finset ι) (w : ι → ι → ℝ) (c : ℝ) (Q : ι → E) (i : ι) :
    stateRedistribute W w (fun j ↦ c • Q j) i = c • stateRedistribute W w Q i := by
  simp only [stateRedistribute_def, smul_comm _ c, ← Finset.smul_sum]

private lemma inv_sum_mul_mem_Icc {s : Finset ι} {a f : ι → ℝ} {lo hi : ℝ}
    (ha : ∀ m ∈ s, 0 ≤ a m) (hpos : 0 < ∑ m ∈ s, a m) (hf : ∀ m ∈ s, f m ∈ Set.Icc lo hi) :
    (∑ m ∈ s, a m)⁻¹ * ∑ m ∈ s, a m * f m ∈ Set.Icc lo hi := by
  have hinv : 0 ≤ (∑ m ∈ s, a m)⁻¹ := (inv_pos.mpr hpos).le
  have hlo : (∑ m ∈ s, a m) * lo ≤ ∑ m ∈ s, a m * f m := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hf m hm).1 (ha m hm)
  have hhi : ∑ m ∈ s, a m * f m ≤ (∑ m ∈ s, a m) * hi := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hf m hm).2 (ha m hm)
  refine ⟨?_, ?_⟩
  · calc lo = (∑ m ∈ s, a m)⁻¹ * ((∑ m ∈ s, a m) * lo) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (∑ m ∈ s, a m)⁻¹ * ∑ m ∈ s, a m * f m := mul_le_mul_of_nonneg_left hlo hinv
  · calc (∑ m ∈ s, a m)⁻¹ * ∑ m ∈ s, a m * f m
        ≤ (∑ m ∈ s, a m)⁻¹ * ((∑ m ∈ s, a m) * hi) := mul_le_mul_of_nonneg_left hhi hinv
      _ = hi := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Scalar convex-interval preservation (`[lo, hi]`) for `neighborhoodAvg`. -/
theorem neighborhoodAvg_mem_Icc {M : ι → Finset ι} {w : ι → ι → ℝ} {V U : ι → ℝ} {j : ι}
    {lo hi : ℝ} (hw : ∀ m ∈ M j, 0 ≤ w m j) (hV : ∀ m ∈ M j, 0 ≤ V m)
    (hpos : 0 < weightedNeighborhoodVol M w V j) (hU : ∀ m ∈ M j, U m ∈ Set.Icc lo hi) :
    neighborhoodAvg M w V U j ∈ Set.Icc lo hi := by
  rw [neighborhoodAvg_def, weightedNeighborhoodVol_def]
  simp only [smul_eq_mul]
  exact inv_sum_mul_mem_Icc (fun m hm ↦ mul_nonneg (hw m hm) (hV m hm)) hpos hU

/-- Scalar convex-interval preservation (`[lo, hi]`) for `stateRedistribute`. -/
theorem stateRedistribute_mem_Icc {W : ι → Finset ι} {w : ι → ι → ℝ} {Q : ι → ℝ} {i : ι}
    {lo hi : ℝ} (hw : ∀ j ∈ W i, 0 ≤ w i j) (hsum : ∑ j ∈ W i, w i j = 1)
    (hQ : ∀ j ∈ W i, Q j ∈ Set.Icc lo hi) :
    stateRedistribute W w Q i ∈ Set.Icc lo hi := by
  have h := inv_sum_mul_mem_Icc hw (by linarith : 0 < ∑ j ∈ W i, w i j) hQ
  simpa only [stateRedistribute_def, smul_eq_mul, hsum, inv_one, one_mul] using h

/-- Composite scalar convex-interval preservation (`[lo, hi]`) for `stateRedistribute` applied
to `neighborhoodAvg`. -/
theorem stateRedistribute_neighborhoodAvg_mem_Icc {W M : ι → Finset ι} {w : ι → ι → ℝ}
    {V U : ι → ℝ} {i : ι} {lo hi : ℝ} (hw_W : ∀ j ∈ W i, 0 ≤ w i j)
    (hsum : ∑ j ∈ W i, w i j = 1) (hw_M : ∀ j ∈ W i, ∀ m ∈ M j, 0 ≤ w m j)
    (hV : ∀ j ∈ W i, ∀ m ∈ M j, 0 ≤ V m)
    (hpos : ∀ j ∈ W i, 0 < weightedNeighborhoodVol M w V j)
    (hU : ∀ j ∈ W i, ∀ m ∈ M j, U m ∈ Set.Icc lo hi) :
    stateRedistribute W w (neighborhoodAvg M w V U) i ∈ Set.Icc lo hi :=
  stateRedistribute_mem_Icc hw_W hsum fun j hj ↦
    neighborhoodAvg_mem_Icc (hw_M j hj) (hV j hj) (hpos j hj) (hU j hj)

/-- Adjoint sum identity between cell redistribution and neighborhood volume weighting under
reciprocity `∀ i j, j ∈ W i ↔ i ∈ M j`. -/
theorem sum_smul_stateRedistribute [Fintype ι] {W M : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ}
    (hrec : ∀ i j, j ∈ W i ↔ i ∈ M j) (Q : ι → E) :
    ∑ i : ι, V i • stateRedistribute W w Q i =
      ∑ j : ι, weightedNeighborhoodVol M w V j • Q j := by
  classical
  simp only [stateRedistribute_def, weightedNeighborhoodVol_def, Finset.smul_sum]
  calc
    ∑ i : ι, ∑ j ∈ W i, V i • (w i j • Q j)
      = ∑ i : ι, ∑ j : ι, if j ∈ W i then (V i * w i j) • Q j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun j _ ↦ smul_smul (V i) (w i j) (Q j)
    _ = ∑ j : ι, ∑ i : ι, if i ∈ M j then (w i j * V i) • Q j else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          simp only [hrec i j, mul_comm (V i) (w i j)]
    _ = ∑ j : ι, (∑ i ∈ M j, w i j * V i) • Q j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Exact discrete conservation** of weighted state redistribution on any finite index set `ι`
and real module `E`. -/
theorem sum_smul_stateRedistribute_neighborhoodAvg [Fintype ι] {W M : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} (hrec : ∀ i j, j ∈ W i ↔ i ∈ M j)
    (hsum : ∀ i, ∑ j ∈ W i, w i j = 1) (hV : ∀ j, weightedNeighborhoodVol M w V j ≠ 0)
    (U : ι → E) :
    ∑ i : ι, V i • stateRedistribute W w (neighborhoodAvg M w V U) i = ∑ m : ι, V m • U m := by
  classical
  rw [sum_smul_stateRedistribute hrec]
  simp_rw [weightedNeighborhoodVol_smul_neighborhoodAvg (hV _)]
  calc
    ∑ j : ι, ∑ m ∈ M j, (w m j * V m) • U m
      = ∑ j : ι, ∑ m : ι, if m ∈ M j then (w m j * V m) • U m else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ m : ι, ∑ j : ι, if j ∈ W m then (w m j * V m) • U m else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [hrec m j]
    _ = ∑ m : ι, ((∑ j ∈ W m, w m j) * V m) • U m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
    _ = ∑ m : ι, V m • U m :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hsum m, one_mul]

/-- Scalar specialization of `sum_smul_stateRedistribute_neighborhoodAvg` on `E = ℝ`. -/
theorem sum_mul_stateRedistribute_neighborhoodAvg [Fintype ι] {W M : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} (hrec : ∀ i j, j ∈ W i ↔ i ∈ M j)
    (hsum : ∀ i, ∑ j ∈ W i, w i j = 1) (hV : ∀ j, weightedNeighborhoodVol M w V j ≠ 0)
    (U : ι → ℝ) :
    ∑ i : ι, V i * stateRedistribute W w (neighborhoodAvg M w V U) i = ∑ m : ι, V m * U m := by
  simpa only [smul_eq_mul] using sum_smul_stateRedistribute_neighborhoodAvg hrec hsum hV U

private lemma smul_advect_cell {inflow : ι → Finset ι} {α : ι → ℝ} {lam : ι → ι → ℝ}
    {U : ι → E} {i : ι} (hα : α i ≠ 0) (u_hat : E)
    (hu : u_hat = (1 - (∑ k ∈ inflow i, lam i k) / α i) • U i +
      ∑ k ∈ inflow i, (lam i k / α i) • U k) (w_ij : ℝ) :
    (w_ij * α i) • u_hat =
      (w_ij * (α i - ∑ k ∈ inflow i, lam i k)) • U i +
        w_ij • ∑ k ∈ inflow i, lam i k • U k := by
  rw [hu, smul_add, smul_smul, mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hα,
    Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mul_assoc, mul_div_cancel₀ _ hα, ← smul_smul]

/-- Sum-form linear advection update identity clearing volume fractions `α i ≠ 0` on `M j`. -/
theorem sum_smul_advectStep_eq {M inflow : ι → Finset ι} {w α : ι → ℝ}
    {lam : ι → ι → ℝ} {U U_hat : ι → E} {j : ι} (hα : ∀ i ∈ M j, α i ≠ 0)
    (hU_hat : ∀ i ∈ M j,
      U_hat i = (1 - (∑ k ∈ inflow i, lam i k) / α i) • U i +
        ∑ k ∈ inflow i, (lam i k / α i) • U k) :
    ∑ i ∈ M j, (w i * α i) • U_hat i =
      ∑ i ∈ M j, (w i * (α i - ∑ k ∈ inflow i, lam i k)) • U i +
        ∑ i ∈ M j, w i • ∑ k ∈ inflow i, lam i k • U k := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ smul_advect_cell (hα i hi) (U_hat i) (hU_hat i hi) (w i)

/-- Neighborhood-average advection update identity in terms of cell averages `U`. -/
theorem neighborhoodAvg_advectStep_eq {M inflow : ι → Finset ι} {w : ι → ι → ℝ} {α : ι → ℝ}
    {lam : ι → ι → ℝ} {U U_hat : ι → E} {j : ι}
    (hV : weightedNeighborhoodVol M w α j ≠ 0) (hα : ∀ i ∈ M j, α i ≠ 0)
    (hU_hat : ∀ i ∈ M j,
      U_hat i = (1 - (∑ k ∈ inflow i, lam i k) / α i) • U i +
        ∑ k ∈ inflow i, (lam i k / α i) • U k) :
    weightedNeighborhoodVol M w α j • neighborhoodAvg M w α U_hat j =
      ∑ i ∈ M j, (w i j * (α i - ∑ k ∈ inflow i, lam i k)) • U i +
        ∑ i ∈ M j, w i j • ∑ k ∈ inflow i, lam i k • U k := by
  rw [weightedNeighborhoodVol_smul_neighborhoodAvg hV]
  exact sum_smul_advectStep_eq hα hU_hat

end NeighborhoodAndRedistribution

/-! ### 2. Threshold Redistribution Weights -/

section ThresholdWeights

variable {ι : Type*} [DecidableEq ι]

/-- Volume-fraction threshold redistribution weight $w_{i, j}$: equals
$\frac{1}{|W_i \setminus \{i\}|}(1 - \alpha_j / \alpha_{\mathrm{target}})$ on
$j \in W_i \setminus \{i\}$, complements to $1$ at $j = i \in W_i$, and vanishes outside $W_i$. -/
noncomputable def thresholdRedistWeight (W : ι → Finset ι) (α : ι → ℝ) (αTarget : ℝ)
    (i j : ι) : ℝ :=
  if j ∈ W i then
    if j = i then
      1 - ∑ k ∈ (W i).erase i, (1 / (((W i).erase i).card : ℝ)) * (1 - α k / αTarget)
    else
      (1 / (((W i).erase i).card : ℝ)) * (1 - α j / αTarget)
  else 0

/-- Definitional unfolding of `thresholdRedistWeight`. -/
theorem thresholdRedistWeight_def (W : ι → Finset ι) (α : ι → ℝ) (αTarget : ℝ) (i j : ι) :
    thresholdRedistWeight W α αTarget i j =
      if j ∈ W i then
        if j = i then
          1 - ∑ k ∈ (W i).erase i, (1 / (((W i).erase i).card : ℝ)) * (1 - α k / αTarget)
        else
          (1 / (((W i).erase i).card : ℝ)) * (1 - α j / αTarget)
      else 0 := rfl

/-- `thresholdRedistWeight` vanishes outside the update set `W i`. -/
@[simp, grind =]
theorem thresholdRedistWeight_of_notMem {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ} {i j : ι}
    (hj : j ∉ W i) : thresholdRedistWeight W α αTarget i j = 0 := by
  simp [thresholdRedistWeight_def, hj]

/-- Evaluation of `thresholdRedistWeight` at an off-diagonal neighbor `j ∈ W i` (`j ≠ i`). -/
theorem thresholdRedistWeight_of_mem_ne {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ} {i j : ι}
    (hj : j ∈ W i) (hne : j ≠ i) :
    thresholdRedistWeight W α αTarget i j =
      (1 / (((W i).erase i).card : ℝ)) * (1 - α j / αTarget) := by
  simp [thresholdRedistWeight_def, hj, hne]

/-- Evaluation of `thresholdRedistWeight` on the diagonal `j = i` when `i ∈ W i`. -/
theorem thresholdRedistWeight_self {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ} {i : ι}
    (hi : i ∈ W i) :
    thresholdRedistWeight W α αTarget i i =
      1 - ∑ k ∈ (W i).erase i, (1 / (((W i).erase i).card : ℝ)) * (1 - α k / αTarget) := by
  simp [thresholdRedistWeight_def, hi]

/-- When `W i = {i}`, the diagonal threshold weight equals `1`. -/
theorem thresholdRedistWeight_singleton {W : ι → Finset ι} (α : ι → ℝ) (αTarget : ℝ) {i : ι}
    (hW : W i = {i}) : thresholdRedistWeight W α αTarget i i = 1 := by
  simp [thresholdRedistWeight_def, hW]

/-- Conservation unit-sum identity: whenever `i ∈ W i`, threshold weights on `W i` sum to `1`. -/
theorem sum_thresholdRedistWeight_eq_one {W : ι → Finset ι} (α : ι → ℝ) (αTarget : ℝ) {i : ι}
    (hi : i ∈ W i) :
    ∑ j ∈ W i, thresholdRedistWeight W α αTarget i j = 1 := by
  rw [← Finset.add_sum_erase (W i) _ hi, thresholdRedistWeight_self hi]
  have hrest :
      ∑ j ∈ (W i).erase i, thresholdRedistWeight W α αTarget i j =
        ∑ k ∈ (W i).erase i, (1 / (((W i).erase i).card : ℝ)) * (1 - α k / αTarget) :=
    Finset.sum_congr rfl fun j hj ↦
      thresholdRedistWeight_of_mem_ne (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rw [hrest, sub_add_cancel]

/-- Nonnegativity of `thresholdRedistWeight` when `i ∈ W i`, `0 < αTarget`, and every off-diagonal
neighbor volume fraction satisfies `α k ∈ Set.Icc 0 αTarget`. -/
theorem thresholdRedistWeight_nonneg {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ} {i : ι}
    (hi : i ∈ W i) (hαTarget : 0 < αTarget) (hα : ∀ k ∈ (W i).erase i, α k ∈ Set.Icc 0 αTarget)
    (j : ι) :
    0 ≤ thresholdRedistWeight W α αTarget i j := by
  by_cases hj : j ∈ W i
  · by_cases hji : j = i
    · subst hji
      rw [thresholdRedistWeight_self hi, sub_nonneg]
      by_cases he : ((W j).erase j).Nonempty
      · have hcard : (0 : ℝ) < (((W j).erase j).card : ℝ) := Nat.cast_pos.mpr he.card_pos
        calc
          ∑ k ∈ (W j).erase j, (1 / (((W j).erase j).card : ℝ)) * (1 - α k / αTarget)
            ≤ ∑ _k ∈ (W j).erase j, 1 / (((W j).erase j).card : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk0 : 0 ≤ α k / αTarget := div_nonneg (hα k hk).1 hαTarget.le
              exact mul_le_of_le_one_right (by positivity) (by linarith)
          _ = (((W j).erase j).card : ℝ) * (1 / (((W j).erase j).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := mul_one_div_cancel hcard.ne'
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
        norm_num
    · rw [thresholdRedistWeight_of_mem_ne hj hji]
      have hdiv : α j / αTarget ≤ 1 :=
        (div_le_one hαTarget).mpr (hα j (Finset.mem_erase.mpr ⟨hji, hj⟩)).2
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hdiv)
  · rw [thresholdRedistWeight_of_notMem hj]

/-- Upper bound `thresholdRedistWeight W α αTarget i j ≤ 1` under the hypotheses of
`thresholdRedistWeight_nonneg`. -/
theorem thresholdRedistWeight_le_one {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ} {i : ι}
    (hi : i ∈ W i) (hαTarget : 0 < αTarget) (hα : ∀ k ∈ (W i).erase i, α k ∈ Set.Icc 0 αTarget)
    (j : ι) :
    thresholdRedistWeight W α αTarget i j ≤ 1 := by
  by_cases hj : j ∈ W i
  · calc
      thresholdRedistWeight W α αTarget i j
        ≤ ∑ m ∈ W i, thresholdRedistWeight W α αTarget i m :=
          Finset.single_le_sum (fun m _ ↦ thresholdRedistWeight_nonneg hi hαTarget hα m) hj
      _ = 1 := sum_thresholdRedistWeight_eq_one α αTarget hi
  · rw [thresholdRedistWeight_of_notMem hj]
    norm_num

/-- Continuous shutoff: for `j ≠ i` and `αTarget ≠ 0`, `α j = αTarget` forces
`thresholdRedistWeight W α αTarget i j = 0`. -/
theorem thresholdRedistWeight_eq_zero_of_eq_target {W : ι → Finset ι} {α : ι → ℝ} {αTarget : ℝ}
    {i j : ι} (hne : j ≠ i) (hαTarget : αTarget ≠ 0) (hα : α j = αTarget) :
    thresholdRedistWeight W α αTarget i j = 0 := by
  by_cases hj : j ∈ W i
  · rw [thresholdRedistWeight_of_mem_ne hj hne, hα, div_self hαTarget, sub_self, mul_zero]
  · rw [thresholdRedistWeight_of_notMem hj]

/-- Closed-form threshold weights on a 2-cell update set `W i = {i, j}` (`j ≠ i`). -/
theorem thresholdRedistWeight_two {W : ι → Finset ι} (α : ι → ℝ) (αTarget : ℝ) {i j : ι}
    (hW : W i = {i, j}) (hne : j ≠ i) :
    thresholdRedistWeight W α αTarget i j = 1 - α j / αTarget ∧
      thresholdRedistWeight W α αTarget i i = α j / αTarget := by
  have herase : (W i).erase i = {j} := by
    rw [hW, Finset.erase_insert (Finset.notMem_singleton.mpr hne.symm)]
  constructor
  · rw [thresholdRedistWeight_of_mem_ne (by simp [hW]) hne, herase]
    simp
  · rw [thresholdRedistWeight_self (by simp [hW]), herase]
    simp

/-- Closed-form threshold weights on a 3-cell update set `W i = {i, j₁, j₂}` with pairwise
distinct cells `i, j₁, j₂`. -/
theorem thresholdRedistWeight_three {W : ι → Finset ι} (α : ι → ℝ) (αTarget : ℝ) {i j₁ j₂ : ι}
    (hW : W i = {i, j₁, j₂}) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i) (h12 : j₁ ≠ j₂) :
    thresholdRedistWeight W α αTarget i j₁ = (1 / 2 : ℝ) * (1 - α j₁ / αTarget) ∧
      thresholdRedistWeight W α αTarget i j₂ = (1 / 2 : ℝ) * (1 - α j₂ / αTarget) ∧
      thresholdRedistWeight W α αTarget i i = (α j₁ + α j₂) / (2 * αTarget) := by
  have herase : (W i).erase i = {j₁, j₂} := by
    rw [hW, Finset.erase_insert (by simp [h1.symm, h2.symm])]
  have hcard : (((W i).erase i).card : ℝ) = 2 := by
    rw [herase, Finset.card_pair h12]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [thresholdRedistWeight_of_mem_ne (by simp [hW]) h1, hcard]
  · rw [thresholdRedistWeight_of_mem_ne (by simp [hW]) h2, hcard]
  · rw [thresholdRedistWeight_self (by simp [hW]), hcard, herase, Finset.sum_pair h12]
    ring

end ThresholdWeights

/-! ### 3. Rest Neighborhood Averages and Linear Advection Decomposition -/

section RestNeighborhoodAndAdvection

variable {ι : Type*} [DecidableEq ι] {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Rest redistribution sum $\sum_{m \in W_i \setminus \{j\}} w_{i, m} \cdot Q_m$. -/
def restStateRedistribute (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (j i : ι) : E :=
  ∑ m ∈ (W i).erase j, w i m • Q m

/-- Definitional unfolding of `restStateRedistribute`. -/
theorem restStateRedistribute_def (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (j i : ι) :
    restStateRedistribute W w Q j i = ∑ m ∈ (W i).erase j, w i m • Q m := rfl

/-- `restStateRedistribute` vanishes on the zero neighborhood field. -/
@[simp, grind =]
theorem restStateRedistribute_zero (W : ι → Finset ι) (w : ι → ι → ℝ) (j i : ι) :
    restStateRedistribute W w (fun _ ↦ (0 : E)) j i = 0 := by
  simp [restStateRedistribute_def]

/-- Rest neighborhood average
$\widetilde{Q}_{j, i} = (1 - w_{i, j})^{-1} \sum_{m \in W_i \setminus \{j\}} w_{i, m} \cdot Q_m$. -/
noncomputable def restNeighborhoodAvg (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E)
    (j i : ι) : E :=
  (1 - w i j)⁻¹ • restStateRedistribute W w Q j i

/-- Definitional unfolding of `restNeighborhoodAvg`. -/
theorem restNeighborhoodAvg_def (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (j i : ι) :
    restNeighborhoodAvg W w Q j i = (1 - w i j)⁻¹ • restStateRedistribute W w Q j i := rfl

/-- `restNeighborhoodAvg` vanishes on the zero neighborhood field. -/
@[simp, grind =]
theorem restNeighborhoodAvg_zero (W : ι → Finset ι) (w : ι → ι → ℝ) (j i : ι) :
    restNeighborhoodAvg W w (fun _ ↦ (0 : E)) j i = 0 := by
  simp [restNeighborhoodAvg_def]

/-- When weights on `W i` are nonnegative and sum to `1` with `j ∈ W i` and `1 - w i j = 0`,
all remaining weights vanish and `restStateRedistribute W w Q j i = 0`. -/
theorem restStateRedistribute_eq_zero_of_one_sub_eq_zero {W : ι → Finset ι} {w : ι → ι → ℝ}
    {j i : ι} (hw_nn : ∀ m ∈ W i, 0 ≤ w i m) (hsum : ∑ m ∈ W i, w i m = 1) (hj : j ∈ W i)
    (h1 : 1 - w i j = 0) (Q : ι → E) :
    restStateRedistribute W w Q j i = 0 := by
  have hsum_erase : ∑ m ∈ (W i).erase j, w i m = 0 := by
    have hsplit := Finset.add_sum_erase (W i) (fun m ↦ w i m) hj
    linarith
  have hzero : ∀ m ∈ (W i).erase j, w i m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ hw_nn m (Finset.mem_of_mem_erase hm)).mp hsum_erase
  rw [restStateRedistribute_def]
  exact Finset.sum_eq_zero fun m hm ↦ by rw [hzero m hm, zero_smul]

/-- Decomposition of `stateRedistribute` at `j ∈ W i` into `w i j • Q j` plus
`restStateRedistribute`. -/
theorem stateRedistribute_eq_add_restStateRedistribute {W : ι → Finset ι} {w : ι → ι → ℝ}
    {j i : ι} (hj : j ∈ W i) (Q : ι → E) :
    stateRedistribute W w Q i = w i j • Q j + restStateRedistribute W w Q j i := by
  rw [stateRedistribute_def, restStateRedistribute_def, ← Finset.add_sum_erase (W i) _ hj]

/-- Decomposition of `stateRedistribute` when `j ∉ W i` and `w i j = 0`. -/
theorem stateRedistribute_eq_add_restStateRedistribute_of_notMem {W : ι → Finset ι}
    {w : ι → ι → ℝ} {j i : ι} (hj : j ∉ W i) (hwj : w i j = 0) (Q : ι → E) :
    stateRedistribute W w Q i = w i j • Q j + restStateRedistribute W w Q j i := by
  rw [stateRedistribute_def, restStateRedistribute_def, Finset.erase_eq_of_notMem hj, hwj,
    zero_smul, zero_add]

/-- Clearing `(1 - w i j)⁻¹` in `restNeighborhoodAvg` for `j ∈ W i` (including `w i j = 1`). -/
theorem smul_restNeighborhoodAvg {W : ι → Finset ι} {w : ι → ι → ℝ} {j i : ι}
    (hw_nn : ∀ m ∈ W i, 0 ≤ w i m) (hsum : ∑ m ∈ W i, w i m = 1) (hj : j ∈ W i) (Q : ι → E) :
    (1 - w i j) • restNeighborhoodAvg W w Q j i = restStateRedistribute W w Q j i := by
  by_cases h1 : 1 - w i j = 0
  · rw [h1, zero_smul, restStateRedistribute_eq_zero_of_one_sub_eq_zero hw_nn hsum hj h1]
  · rw [restNeighborhoodAvg_def, smul_smul, mul_inv_cancel₀ h1, one_smul]

/-- Decomposition of `stateRedistribute W w Q i` at `j ∈ W i` into `Q j` and
`restNeighborhoodAvg W w Q j i`, valid even when `w i j = 1`. -/
theorem stateRedistribute_eq_add_smul_restNeighborhoodAvg {W : ι → Finset ι} {w : ι → ι → ℝ}
    {j i : ι} (hw_nn : ∀ m ∈ W i, 0 ≤ w i m) (hsum : ∑ m ∈ W i, w i m = 1) (hj : j ∈ W i)
    (Q : ι → E) :
    stateRedistribute W w Q i = w i j • Q j + (1 - w i j) • restNeighborhoodAvg W w Q j i := by
  rw [stateRedistribute_eq_add_restStateRedistribute hj, smul_restNeighborhoodAvg hw_nn hsum hj]

/-- Decomposition of `stateRedistribute W w Q i` when `j ∉ W i` and `w i j = 0`. -/
theorem stateRedistribute_eq_add_smul_restNeighborhoodAvg_of_notMem {W : ι → Finset ι}
    {w : ι → ι → ℝ} {j i : ι} (hj : j ∉ W i) (hwj : w i j = 0) (Q : ι → E) :
    stateRedistribute W w Q i = w i j • Q j + (1 - w i j) • restNeighborhoodAvg W w Q j i := by
  rw [stateRedistribute_eq_add_restStateRedistribute_of_notMem hj hwj, restNeighborhoodAvg_def,
    hwj, sub_zero, inv_one, one_smul, one_smul]

/-- When `j ∉ W i` and `w i j = 0`, `restNeighborhoodAvg` coincides with `stateRedistribute`. -/
theorem restNeighborhoodAvg_of_notMem {W : ι → Finset ι} {w : ι → ι → ℝ} {j i : ι}
    (hj : j ∉ W i) (hwj : w i j = 0) (Q : ι → E) :
    restNeighborhoodAvg W w Q j i = stateRedistribute W w Q i := by
  rw [restNeighborhoodAvg_def, restStateRedistribute_def, Finset.erase_eq_of_notMem hj, hwj,
    sub_zero, inv_one, one_smul, stateRedistribute_def]

/-- Scalar convex-interval preservation (`[lo, hi]`) for `restNeighborhoodAvg`. -/
theorem restNeighborhoodAvg_mem_Icc {W : ι → Finset ι} {w : ι → ι → ℝ} {Q : ι → ℝ} {j i : ι}
    {lo hi : ℝ} (hw : ∀ m ∈ (W i).erase j, 0 ≤ w i m) (hsum : ∑ m ∈ W i, w i m = 1)
    (hj : j ∈ W i) (hpos : 0 < 1 - w i j) (hQ : ∀ m ∈ (W i).erase j, Q m ∈ Set.Icc lo hi) :
    restNeighborhoodAvg W w Q j i ∈ Set.Icc lo hi := by
  have hsum_erase : ∑ m ∈ (W i).erase j, w i m = 1 - w i j := by
    have hsplit := Finset.add_sum_erase (W i) (fun m ↦ w i m) hj
    linarith
  have h := inv_sum_mul_mem_Icc hw (hsum_erase.symm ▸ hpos) hQ
  simpa only [restNeighborhoodAvg_def, restStateRedistribute_def, hsum_erase, smul_eq_mul] using h

private lemma stateRedistribute_decomp_at {W : ι → Finset ι} {w : ι → ι → ℝ} {j : ι}
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp : ∀ m, j ∉ W m → w m j = 0) (Q : ι → E) (m : ι) :
    stateRedistribute W w Q m = w m j • Q j + (1 - w m j) • restNeighborhoodAvg W w Q j m := by
  by_cases hm : j ∈ W m
  · exact stateRedistribute_eq_add_smul_restNeighborhoodAvg (hw_nn m) (hsum m) hm Q
  · exact stateRedistribute_eq_add_smul_restNeighborhoodAvg_of_notMem hm (hsupp m hm) Q

/-- **Neighborhood-average linear advection decomposition**: expands `U_hat` on `M j` into the
central neighborhood average `Q j`, rest neighborhood averages on `M j`, and rest neighborhood
averages of inflow neighbors, handling degenerate `w m j = 1` weights without assuming `w m j ≠ 1`.
-/
theorem neighborhoodAvg_advectStep_eq_restAvg {W M inflow : ι → Finset ι} {w : ι → ι → ℝ}
    {α : ι → ℝ} {lam : ι → ι → ℝ} {Q U_hat : ι → E} {j : ι}
    (hV : weightedNeighborhoodVol M w α j ≠ 0) (hα : ∀ i ∈ M j, α i ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp : ∀ m, j ∉ W m → w m j = 0)
    (hU_hat : ∀ i ∈ M j,
      U_hat i = (1 - (∑ k ∈ inflow i, lam i k) / α i) • stateRedistribute W w Q i +
        ∑ k ∈ inflow i, (lam i k / α i) • stateRedistribute W w Q k) :
    weightedNeighborhoodVol M w α j • neighborhoodAvg M w α U_hat j =
      (∑ i ∈ M j, (w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
          w i j * ∑ k ∈ inflow i, w k j * lam i k)) • Q j +
        ∑ i ∈ M j, ((w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k)) •
          restNeighborhoodAvg W w Q j i +
        ∑ i ∈ M j, w i j • ∑ k ∈ inflow i, (lam i k * (1 - w k j)) •
          restNeighborhoodAvg W w Q j k := by
  rw [neighborhoodAvg_advectStep_eq hV hα hU_hat]
  have hU := stateRedistribute_decomp_at hw_nn hsum hsupp Q
  have h1 :
      ∑ i ∈ M j, (w i j * (α i - ∑ k ∈ inflow i, lam i k)) • stateRedistribute W w Q i =
        (∑ i ∈ M j, w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k)) • Q j +
          ∑ i ∈ M j, ((w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k)) •
            restNeighborhoodAvg W w Q j i := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hU i]; module
  have h2 :
      ∑ i ∈ M j, w i j • ∑ k ∈ inflow i, lam i k • stateRedistribute W w Q k =
        (∑ i ∈ M j, w i j * ∑ k ∈ inflow i, w k j * lam i k) • Q j +
          ∑ i ∈ M j, w i j • ∑ k ∈ inflow i, (lam i k * (1 - w k j)) •
            restNeighborhoodAvg W w Q j k := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hin :
        ∑ k ∈ inflow i, lam i k • stateRedistribute W w Q k =
          (∑ k ∈ inflow i, w k j * lam i k) • Q j +
            ∑ k ∈ inflow i, (lam i k * (1 - w k j)) • restNeighborhoodAvg W w Q j k := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hU k]; module
    rw [hin, smul_add, smul_smul]
  rw [h1, h2, Finset.sum_add_distrib, add_smul]
  ac_rfl

end RestNeighborhoodAndAdvection

section AdvectInvariantDomain

/-- Scalar invariant-domain (`[lo, hi]`) stability for `neighborhoodAvg` across an advection step:
whenever the effective multipliers in `neighborhoodAvg_advectStep_eq_restAvg` are all nonnegative
and every prior neighborhood state `Q m` lies in `[lo, hi]`, the updated neighborhood average
remains in `[lo, hi]`. -/
theorem neighborhoodAvg_advectStep_mem_Icc {ι : Type*} {W M inflow : ι → Finset ι}
    {w : ι → ι → ℝ} {α : ι → ℝ} {lam : ι → ι → ℝ} {Q U_hat : ι → ℝ} {j : ι} {lo hi : ℝ}
    (hV : 0 < weightedNeighborhoodVol M w α j) (hα : ∀ i ∈ M j, α i ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp : ∀ m, j ∉ W m → w m j = 0)
    (hU_hat : ∀ i ∈ M j,
      U_hat i = (1 - (∑ k ∈ inflow i, lam i k) / α i) * stateRedistribute W w Q i +
        ∑ k ∈ inflow i, (lam i k / α i) * stateRedistribute W w Q k)
    (hcQ : 0 ≤ ∑ i ∈ M j, (w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
      w i j * ∑ k ∈ inflow i, w k j * lam i k))
    (hcR : ∀ i ∈ M j, 0 ≤ (w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k))
    (hcK : ∀ i ∈ M j, ∀ k ∈ inflow i, 0 ≤ w i j * (lam i k * (1 - w k j)))
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg M w α U_hat j ∈ Set.Icc lo hi := by
  classical
  have hU_hat' : ∀ i ∈ M j,
      U_hat i = (1 - (∑ k ∈ inflow i, lam i k) / α i) • stateRedistribute W w Q i +
        ∑ k ∈ inflow i, (lam i k / α i) • stateRedistribute W w Q k :=
    fun i hi ↦ by simpa only [smul_eq_mul] using hU_hat i hi
  let cQ : ℝ := ∑ i ∈ M j, (w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
    w i j * ∑ k ∈ inflow i, w k j * lam i k)
  let cR : ι → ℝ := fun i ↦ (w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k)
  let cK : ι → ι → ℝ := fun i k ↦ w i j * (lam i k * (1 - w k j))
  have heq : weightedNeighborhoodVol M w α j * neighborhoodAvg M w α U_hat j =
      cQ * Q j + ∑ i ∈ M j, cR i * restNeighborhoodAvg W w Q j i +
        ∑ i ∈ M j, w i j * ∑ k ∈ inflow i, (lam i k * (1 - w k j)) *
          restNeighborhoodAvg W w Q j k := by
    have h0 := neighborhoodAvg_advectStep_eq_restAvg hV.ne' hα hw_nn hsum hsupp hU_hat'
    simpa only [smul_eq_mul] using h0
  have hsum_coeff :
      cQ + ∑ i ∈ M j, cR i + ∑ i ∈ M j, ∑ k ∈ inflow i, cK i k =
        weightedNeighborhoodVol M w α j := by
    rw [weightedNeighborhoodVol_def]
    have hK_eq : ∑ i ∈ M j, ∑ k ∈ inflow i, cK i k =
        ∑ i ∈ M j, w i j * ∑ k ∈ inflow i, lam i k * (1 - w k j) :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hK_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam : ∑ k ∈ inflow i, w k j * lam i k + ∑ k ∈ inflow i, lam i k * (1 - w k j) =
        ∑ k ∈ inflow i, lam i k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp only [cR]
    calc (w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) + w i j * ∑ k ∈ inflow i, w k j * lam i k) +
          (w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k) +
          w i j * ∑ k ∈ inflow i, lam i k * (1 - w k j)
        = w i j * (α i - ∑ k ∈ inflow i, lam i k) +
            w i j * (∑ k ∈ inflow i, w k j * lam i k +
              ∑ k ∈ inflow i, lam i k * (1 - w k j)) := by ring
      _ = w i j * α i := by rw [hlam]; ring
  have hbound : ∀ m {c : ℝ}, 0 ≤ c → (1 - w m j = 0 → c = 0) →
      c * lo ≤ c * restNeighborhoodAvg W w Q j m ∧
        c * restNeighborhoodAvg W w Q j m ≤ c * hi := by
    intro m c hc hdeg
    by_cases h1 : 1 - w m j = 0
    · simp [hdeg h1]
    · have hwm_le : w m j ≤ 1 := by
        by_cases hm : j ∈ W m
        · exact (Finset.single_le_sum (hw_nn m) hm).trans_eq (hsum m)
        · rw [hsupp m hm]; norm_num
      have hpos1 : 0 < 1 - w m j := lt_of_le_of_ne (sub_nonneg.mpr hwm_le) (Ne.symm h1)
      have hmem : restNeighborhoodAvg W w Q j m ∈ Set.Icc lo hi := by
        by_cases hm : j ∈ W m
        · exact restNeighborhoodAvg_mem_Icc (fun l hl ↦ hw_nn m l (Finset.mem_of_mem_erase hl))
            (hsum m) hm hpos1 (fun l _ ↦ hQ l)
        · rw [restNeighborhoodAvg_of_notMem hm (hsupp m hm)]
          exact stateRedistribute_mem_Icc (hw_nn m) (hsum m) fun l _ ↦ hQ l
      exact ⟨mul_le_mul_of_nonneg_left hmem.1 hc, mul_le_mul_of_nonneg_left hmem.2 hc⟩
  have hR_b := fun i hi ↦ hbound i (hcR i hi) fun h1 ↦ by
    have hw1 : w i j = 1 := by linarith
    simp only [hw1]; ring
  have hK_b := fun i hi k hk ↦ hbound k (hcK i hi k hk) fun h1 ↦ by
    simp only [h1]; ring
  have hR_lo : (∑ i ∈ M j, cR i) * lo ≤ ∑ i ∈ M j, cR i * restNeighborhoodAvg W w Q j i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hR_b i hi).1
  have hR_hi : ∑ i ∈ M j, cR i * restNeighborhoodAvg W w Q j i ≤ (∑ i ∈ M j, cR i) * hi := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hR_b i hi).2
  have hK_lo : (∑ i ∈ M j, ∑ k ∈ inflow i, cK i k) * lo ≤
      ∑ i ∈ M j, w i j * ∑ k ∈ inflow i, (lam i k * (1 - w k j)) *
        restNeighborhoodAvg W w Q j k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    simpa only [cK, mul_assoc] using (hK_b i hi k hk).1
  have hK_hi : ∑ i ∈ M j, w i j * ∑ k ∈ inflow i, (lam i k * (1 - w k j)) *
        restNeighborhoodAvg W w Q j k ≤
      (∑ i ∈ M j, ∑ k ∈ inflow i, cK i k) * hi := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    simpa only [cK, mul_assoc] using (hK_b i hi k hk).2
  have hprod_lo : weightedNeighborhoodVol M w α j * lo ≤
      weightedNeighborhoodVol M w α j * neighborhoodAvg M w α U_hat j := by
    rw [heq, ← hsum_coeff, add_mul, add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hQ j).1 hcQ) hR_lo) hK_lo
  have hprod_hi : weightedNeighborhoodVol M w α j * neighborhoodAvg M w α U_hat j ≤
      weightedNeighborhoodVol M w α j * hi := by
    rw [heq, ← hsum_coeff, add_mul, add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hQ j).2 hcQ) hR_hi) hK_hi
  exact ⟨le_of_mul_le_mul_left hprod_lo hV, le_of_mul_le_mul_left hprod_hi hV⟩

end AdvectInvariantDomain

/-! ### 4. Cut-Cell Realization and Sharpness Witnesses -/

section Witnesses

/-- Positive 1D cut-cell witness on `Fin 2`: a small cut cell `0` of volume fraction
`α₀ ∈ (0, 1/2)` merging right into full cell `1` (`αTarget = 1/2`) yields exact threshold
weights, strictly positive weighted neighborhood volumes, exact discrete conservation, and
convex-interval boundedness for every profile `U : Fin 2 → ℝ`. -/
theorem fin2MergeRight_threshold_witness {α₀ : ℝ} (h0 : 0 < α₀) (hhalf : α₀ < 1 / 2)
    (U : Fin 2 → ℝ) {lo hi : ℝ} (hU0 : U 0 ∈ Set.Icc lo hi) (hU1 : U 1 ∈ Set.Icc lo hi) :
    let W : Fin 2 → Finset (Fin 2) := fun i ↦ if i = 0 then {0} else {0, 1}
    let M : Fin 2 → Finset (Fin 2) := fun j ↦ if j = 0 then {0, 1} else {1}
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then α₀ else 1
    let w := thresholdRedistWeight W α (1 / 2)
    (w 0 0 = 1 ∧ w 0 1 = 0 ∧ w 1 0 = 1 - 2 * α₀ ∧ w 1 1 = 2 * α₀) ∧
      (weightedNeighborhoodVol M w α 0 = 1 - α₀ ∧
        weightedNeighborhoodVol M w α 1 = 2 * α₀) ∧
      (∑ i : Fin 2, α i * stateRedistribute W w (neighborhoodAvg M w α U) i =
        ∑ m : Fin 2, α m * U m) ∧
      (∀ i : Fin 2, stateRedistribute W w (neighborhoodAvg M w α U) i ∈ Set.Icc lo hi) := by
  dsimp only
  set W : Fin 2 → Finset (Fin 2) := fun i ↦ if i = 0 then {0} else {0, 1}
  set M : Fin 2 → Finset (Fin 2) := fun j ↦ if j = 0 then {0, 1} else {1}
  set α : Fin 2 → ℝ := fun i ↦ if i = 0 then α₀ else 1
  set w := thresholdRedistWeight W α (1 / 2)
  have hW0 : W 0 = {0} := by simp [W]
  have hW1 : W 1 = {1, 0} := by ext k; fin_cases k <;> simp [W]
  have hw00 : w 0 0 = 1 := thresholdRedistWeight_singleton α (1 / 2) hW0
  have hw01 : w 0 1 = 0 := thresholdRedistWeight_of_notMem (by simp [W])
  have htwo := thresholdRedistWeight_two α (1 / 2) hW1 (by decide : (0 : Fin 2) ≠ 1)
  have hw10 : w 1 0 = 1 - 2 * α₀ := by
    have h := htwo.1; simp only [α, ↓reduceIte] at h; linarith
  have hw11 : w 1 1 = 2 * α₀ := by
    have h := htwo.2; simp only [α, ↓reduceIte] at h; linarith
  have hV0 : weightedNeighborhoodVol M w α 0 = 1 - α₀ := by
    rw [weightedNeighborhoodVol_def, show M 0 = {0, 1} from by simp [M],
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hw00, hw10]
    simp [α]; ring
  have hV1 : weightedNeighborhoodVol M w α 1 = 2 * α₀ := by
    rw [weightedNeighborhoodVol_def, show M 1 = {1} from by simp [M],
      Finset.sum_singleton, hw11]
    simp [α]
  have hrec : ∀ i j : Fin 2, j ∈ W i ↔ i ∈ M j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W, M]
  have hsum : ∀ i : Fin 2, ∑ j ∈ W i, w i j = 1 := fun i ↦ by
    fin_cases i <;> exact sum_thresholdRedistWeight_eq_one α (1 / 2) (by simp [W])
  have hV_pos : ∀ j : Fin 2, 0 < weightedNeighborhoodVol M w α j := fun j ↦ by
    fin_cases j
    · simpa [hV0] using (by linarith : (0 : ℝ) < 1 - α₀)
    · simpa [hV1] using (by linarith : (0 : ℝ) < 2 * α₀)
  have hcons := sum_mul_stateRedistribute_neighborhoodAvg hrec hsum (fun j ↦ (hV_pos j).ne') U
  have hmem : ∀ i : Fin 2, stateRedistribute W w (neighborhoodAvg M w α U) i ∈ Set.Icc lo hi := by
    have hα_nn : ∀ k : Fin 2, 0 ≤ α k := fun k ↦ by fin_cases k <;> simp [α, h0.le]
    have hw_nn : ∀ i j : Fin 2, 0 ≤ w i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hw00, hw01, hw10, hw11] <;> linarith
    have hU : ∀ m : Fin 2, U m ∈ Set.Icc lo hi := fun m ↦ by fin_cases m <;> assumption
    intro i
    exact stateRedistribute_neighborhoodAvg_mem_Icc (fun j _ ↦ hw_nn i j) (hsum i)
      (fun j _ m _ ↦ hw_nn m j) (fun j _ m _ ↦ hα_nn m) (fun j _ ↦ hV_pos j)
      (fun j _ m _ ↦ hU m)
  exact ⟨⟨hw00, hw01, hw10, hw11⟩, ⟨hV0, hV1⟩, hcons, hmem⟩

/-- Negative separation witness: dropping `∀ i, ∑ j ∈ W i, w i j = 1` breaks exact discrete
conservation on `Fin 2` even under reciprocity and strictly positive neighborhood volumes. -/
theorem exists_not_conservation_of_sum_ne_one :
    ∃ (W M : Fin 2 → Finset (Fin 2)) (w : Fin 2 → Fin 2 → ℝ) (V U : Fin 2 → ℝ),
      (∀ i j, j ∈ W i ↔ i ∈ M j) ∧
      (∀ j, 0 < weightedNeighborhoodVol M w V j) ∧
      ∑ i : Fin 2, V i * stateRedistribute W w (neighborhoodAvg M w V U) i ≠
        ∑ m : Fin 2, V m * U m := by
  refine ⟨fun i ↦ if i = 0 then {0} else {0, 1},
    fun j ↦ if j = 0 then {0, 1} else {1},
    fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 / 2 else 1 / 4),
    fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro j; fin_cases j <;> simp [weightedNeighborhoodVol_def]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [stateRedistribute_def, neighborhoodAvg_def, weightedNeighborhoodVol_def]
    norm_num

/-- Negative separation witness: `thresholdRedistWeight` becomes strictly negative whenever an
off-diagonal neighbor has volume fraction strictly exceeding `αTarget`. -/
theorem exists_thresholdRedistWeight_neg_of_gt_target :
    ∃ (W : Fin 2 → Finset (Fin 2)) (α : Fin 2 → ℝ) (αTarget : ℝ) (i j : Fin 2),
      0 < αTarget ∧ i ∈ W i ∧ j ∈ (W i).erase i ∧ αTarget < α j ∧
      thresholdRedistWeight W α αTarget i j < 0 := by
  refine ⟨fun _ ↦ {0, 1}, fun k ↦ if k = 0 then 3 / 4 else 1, 1 / 2, 1, 0,
    by norm_num, by simp, by simp, by norm_num, ?_⟩
  rw [thresholdRedistWeight_of_mem_ne (by simp) (by decide)]
  norm_num

/-- Negative separation witness on `Fin 3`: an unguarded off-diagonal weight `w₁₀ = 1/8` gives a
strictly negative central advection coefficient `-1/24 < 0`, whereas `thresholdRedistWeight`
(`w₁₀ = 1/2`) yields `+1/12 > 0`. -/
theorem exists_nonmonotone_unguarded_weight_vs_threshold :
    let M : Fin 3 → Finset (Fin 3) := fun _ ↦ {0, 1}
    let inflow : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 0 then {2} else {0, 2}
    let α : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1
    let lam : Fin 3 → Fin 3 → ℝ := fun i k ↦
      if i = 0 then 1 / 3 else if k = 0 then 1 / 3 else 2 / 3
    let wBad : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if j = 0 then (if i = 0 then 1 else if i = 1 then 1 / 8 else 0) else 0
    let W : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else if i = 1 then {0, 1} else {2}
    let wThresh := thresholdRedistWeight W α (1 / 2)
    (∑ i ∈ M 0, (wBad i 0 ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
        wBad i 0 * ∑ k ∈ inflow i, wBad k 0 * lam i k)) < 0 ∧
      0 < (∑ i ∈ M 0, (wThresh i 0 ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
        wThresh i 0 * ∑ k ∈ inflow i, wThresh k 0 * lam i k)) := by
  dsimp only
  set W : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else if i = 1 then {0, 1} else {2}
  set α : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1
  have hW0 : W 0 = {0} := by simp [W]
  have hW1 : W 1 = {1, 0} := by ext k; fin_cases k <;> simp [W]
  have hW2 : W 2 = {2} := by simp [W]
  have ht00 : thresholdRedistWeight W α (1 / 2) 0 0 = 1 :=
    thresholdRedistWeight_singleton α (1 / 2) hW0
  have ht10 : thresholdRedistWeight W α (1 / 2) 1 0 = 1 / 2 := by
    have h := (thresholdRedistWeight_two α (1 / 2) hW1 (by decide : (0 : Fin 3) ≠ 1)).1
    simp only [α, ↓reduceIte] at h; linarith
  have ht20 : thresholdRedistWeight W α (1 / 2) 2 0 = 0 :=
    thresholdRedistWeight_of_notMem (by simp [hW2])
  have hpair : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({0, 1} : Finset (Fin 3)), f i = f 0 + f 1 :=
    fun f ↦ Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)
  have hpair02 : ∀ f : Fin 3 → ℝ, ∑ k ∈ ({0, 2} : Finset (Fin 3)), f k = f 0 + f 2 :=
    fun f ↦ Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)
  constructor
  · rw [hpair]; simp [hpair02]; norm_num
  · rw [hpair]
    simp only [Finset.sum_singleton, Fin.isValue, Fin.reduceEq, ↓reduceIte, hpair02]
    rw [ht00, ht10, ht20]
    norm_num

end Witnesses

end NumericalAnalysis.FiniteVolume
