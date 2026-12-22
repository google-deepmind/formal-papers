/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Non-Harmonic Laplacian Spectral Moments, Smallest Positive Eigenvalue, and 1D Interval Graphs

This module develops two reusable components of spectral and geometric graph theory on top of
`Mathlib.Combinatorics.SimpleGraph.LapMatrix`, `Mathlib.Analysis.Matrix.Spectrum`,
`Mathlib.Analysis.Matrix.PosDef`, and `PaperLib.Combinatorics.SpectralGraph.BoxProduct`:

1. **Non-harmonic Laplacian spectrum, degree-only spectral moments, and smallest positive
   eigenvalue**: for any finite simple graph `G : SimpleGraph V`, analyzes the strictly positive
   eigenvalues of the combinatorial Laplacian `G.lapMatrix ℝ`, defines the positive eigenvalue
   count `SimpleGraph.posEigenvalueCount`, the non-harmonic spectral mean
   `SimpleGraph.laplacianSpectralMean`, variance `SimpleGraph.laplacianSpectralVariance`,
   standard deviation `SimpleGraph.laplacianSpectralStdDev`, and smallest strictly positive
   eigenvalue `SimpleGraph.laplacianMinPosEigenvalue`. Proves exact degree-only trace formulas
   for the first and second spectral moments, nonnegativity and positivity criteria, bridges to
   `SimpleGraph.algebraicConnectivity` on connected graphs and across connected components, and
   graph isomorphism invariance (`SimpleGraph.Iso`).
2. **One-dimensional unit-interval (proximity) graphs and closed-form Betti-0**: defines the
   proximity graph `SimpleGraph.intervalGraph pos r` on any index type `ι` with vertex positions
   `pos : ι → ℝ` and threshold radius `r : ℝ`, establishes filtration monotonicity and antitone
   component counts, proves the closed-form Betti-0 gap-counting formula for strictly increasing
   finite point clouds `Fin (m + 1) → ℝ` (and general `Fin n`), characterizes negative, small, and
   large radius regimes, and links component counts to the nullspace dimension of
   `(intervalGraph pos r).lapMatrix ℝ`.
3. **Concrete `[Nontrivial]` witnesses**: evaluates Betti-0 on `![1, 3, 8]` across all three
   radius regimes and computes all spectral summaries on `K₂`, edgeless `⊥` on `Fin 2`, and `P₃`
   (giving a strictly positive standard-deviation witness).

## Main declarations

- **Non-harmonic Laplacian eigenvalues & traces**: `SimpleGraph.lapMatrix_eigenvalues_nonneg`,
  `SimpleGraph.posEigenvalueCount`, `SimpleGraph.posEigenvalueCount_def`,
  `SimpleGraph.posEigenvalueCount_eq_rank`,
  `SimpleGraph.posEigenvalueCount_eq_card_sub_card_connectedComponent`,
  `SimpleGraph.posEigenvalueCount_eq_zero_iff`,
  `SimpleGraph.posEigenvalueCount_eq_zero_iff_forall_degree_eq_zero`,
  `SimpleGraph.posEigenvalueCount_bot`,
  `SimpleGraph.trace_lapMatrix_eq_sum_degree`, `SimpleGraph.sum_posEigenvalues_eq_trace`,
  `SimpleGraph.sum_posEigenvalues_eq_sum_degree`,
  `SimpleGraph.trace_lapMatrix_sq_eq_sum_degree_sq_add_degree`,
  `SimpleGraph.sum_posEigenvalues_sq_eq_trace_sq`,
  `SimpleGraph.sum_posEigenvalues_sq_eq_sum_degree_sq_add_degree`.
- **Non-harmonic spectral moments**: `SimpleGraph.laplacianSpectralMean`,
  `SimpleGraph.laplacianSpectralMean_def`, `SimpleGraph.laplacianSpectralMean_of_count_eq_zero`,
  `SimpleGraph.laplacianSpectralMean_bot`,
  `SimpleGraph.laplacianSpectralMean_eq_sum_degree_div`,
  `SimpleGraph.laplacianSpectralMean_nonneg`,
  `SimpleGraph.laplacianSpectralMean_pos_of_posEigenvalueCount_pos`,
  `SimpleGraph.laplacianSpectralVariance`, `SimpleGraph.laplacianSpectralVariance_def`,
  `SimpleGraph.laplacianSpectralVariance_of_count_eq_zero`,
  `SimpleGraph.laplacianSpectralVariance_bot`,
  `SimpleGraph.laplacianSpectralVariance_eq_degree_formula`,
  `SimpleGraph.laplacianSpectralVariance_nonneg`,
  `SimpleGraph.laplacianSpectralStdDev`, `SimpleGraph.laplacianSpectralStdDev_def`,
  `SimpleGraph.laplacianSpectralStdDev_of_count_eq_zero`,
  `SimpleGraph.laplacianSpectralStdDev_bot`,
  `SimpleGraph.laplacianSpectralStdDev_eq_degree_formula`,
  `SimpleGraph.laplacianSpectralStdDev_nonneg`.
- **Smallest positive Laplacian eigenvalue & component bridge**:
  `SimpleGraph.laplacianMinPosEigenvalue`, `SimpleGraph.laplacianMinPosEigenvalue_def`,
  `SimpleGraph.laplacianMinPosEigenvalue_of_count_eq_zero`,
  `SimpleGraph.laplacianMinPosEigenvalue_bot`,
  `SimpleGraph.laplacianMinPosEigenvalue_nonneg`,
  `SimpleGraph.laplacianMinPosEigenvalue_pos_iff`,
  `SimpleGraph.laplacianMinPosEigenvalue_le_of_pos`,
  `SimpleGraph.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue`,
  `SimpleGraph.laplacianMinPosEigenvalue_le_laplacianSpectralMean`,
  `SimpleGraph.Connected.laplacianMinPosEigenvalue_eq_algebraicConnectivity`,
  `SimpleGraph.laplacianMinPosEigenvalue_eq_inf'_connectedComponent`,
  `SimpleGraph.laplacianMinPosEigenvalue_eq_inf'_connectedComponent_minPos`.
- **Isomorphism invariance**: `SimpleGraph.Iso.charpoly_lapMatrix_eq`,
  `SimpleGraph.Iso.posEigenvalueCount_eq`, `SimpleGraph.Iso.laplacianSpectralMean_eq`,
  `SimpleGraph.Iso.laplacianSpectralVariance_eq`, `SimpleGraph.Iso.laplacianSpectralStdDev_eq`,
  `SimpleGraph.Iso.laplacianMinPosEigenvalue_eq`.
- **One-dimensional unit-interval graphs**: `SimpleGraph.intervalGraph`,
  `SimpleGraph.intervalGraph_def`, `SimpleGraph.intervalGraph_adj`,
  `SimpleGraph.instDecidableRelIntervalGraphAdj`, `SimpleGraph.intervalGraph_mono`,
  `SimpleGraph.intervalGraph_eq_bot_of_neg`,
  `SimpleGraph.card_connectedComponent_intervalGraph_anti`,
  `SimpleGraph.card_connectedComponent_intervalGraph_isEmpty`,
  `SimpleGraph.card_connectedComponent_intervalGraph_strictMono_succ`,
  `SimpleGraph.card_connectedComponent_intervalGraph_strictMono`,
  `SimpleGraph.card_connectedComponent_intervalGraph_of_lt_gaps`,
  `SimpleGraph.card_connectedComponent_intervalGraph_of_gaps_le`,
  `SimpleGraph.finrank_ker_toLin'_lapMatrix_intervalGraph`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.card_connectedComponent_intervalGraph_three_witness`,
  `SimpleGraph.laplacianMoments_top_fin_two_witness`,
  `SimpleGraph.laplacianMoments_bot_fin_two_witness`,
  `SimpleGraph.laplacianMoments_pathGraph_three_witness`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Non-Harmonic Laplacian Spectrum and Exact Degree-Only Trace Formulas -/

section NonHarmonicTraces

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every real eigenvalue of the combinatorial graph Laplacian `G.lapMatrix ℝ` is nonnegative. -/
theorem lapMatrix_eigenvalues_nonneg (i : V) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
  (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i

/-- The number of strictly positive eigenvalues (counted with multiplicity) of `G.lapMatrix ℝ`. -/
noncomputable def posEigenvalueCount : ℕ :=
  (Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).card

/-- Definitional unfolding of `SimpleGraph.posEigenvalueCount`. -/
theorem posEigenvalueCount_def :
    G.posEigenvalueCount =
      (Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).card :=
  rfl

private lemma filter_pos_eigenvalues_eq_filter_ne_zero :
    (Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i) =
      (Finset.univ.filter fun i : V ↦ (G.isHermitian_lapMatrix ℝ).eigenvalues i ≠ 0) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (G.lapMatrix_eigenvalues_nonneg i) h.symm⟩

/-- The number of strictly positive Laplacian eigenvalues equals the matrix rank of
`G.lapMatrix ℝ`. -/
theorem posEigenvalueCount_eq_rank :
    G.posEigenvalueCount = (G.lapMatrix ℝ).rank := by
  rw [posEigenvalueCount_def, filter_pos_eigenvalues_eq_filter_ne_zero,
    (G.isHermitian_lapMatrix ℝ).rank_eq_card_non_zero_eigs, Fintype.card_subtype]

/-- The number of strictly positive Laplacian eigenvalues equals `|V| - β₀(G)`, the number of
vertices minus the number of connected components of `G`. -/
theorem posEigenvalueCount_eq_card_sub_card_connectedComponent :
    G.posEigenvalueCount = Fintype.card V - Fintype.card G.ConnectedComponent := by
  rw [posEigenvalueCount_eq_rank]
  have hrank :
      (G.lapMatrix ℝ).rank = Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).mulVecLin) := by
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col]
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).mulVecLin
  rw [Module.finrank_pi, ← hrank,
    ← G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix] at hrn
  omega

/-- A finite simple graph has no strictly positive Laplacian eigenvalues if and only if it is
edgeless (`G = ⊥`). -/
theorem posEigenvalueCount_eq_zero_iff :
    G.posEigenvalueCount = 0 ↔ G = ⊥ := by
  rw [posEigenvalueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    have hall : (G.isHermitian_lapMatrix ℝ).eigenvalues = 0 := by
      ext i
      exact le_antisymm (not_lt.mp (h (Finset.mem_univ i))) (G.lapMatrix_eigenvalues_nonneg i)
    have hL0 : G.lapMatrix ℝ = 0 := (G.isHermitian_lapMatrix ℝ).eigenvalues_eq_zero_iff.mp hall
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hne : u ≠ v := huv.ne
    have hentry := congrArg (fun M : Matrix V V ℝ ↦ M u v) hL0
    simp [lapMatrix, degMatrix, hne, adjMatrix_apply, huv] at hentry
  · intro hbot i _
    have hL0 : G.lapMatrix ℝ = 0 := by
      ext u v
      have hnot : ¬ G.Adj u v := by rw [hbot]; exact id
      by_cases huv : u = v
      · subst huv
        have hdeg0 : G.degree u = 0 := by
          rw [degree_eq_zero]; intro w hw; rw [hbot] at hw; exact hw
        simp [lapMatrix, degMatrix, hdeg0, adjMatrix_apply]
      · simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hnot]
    have hall : (G.isHermitian_lapMatrix ℝ).eigenvalues = 0 :=
      (G.isHermitian_lapMatrix ℝ).eigenvalues_eq_zero_iff.mpr hL0
    have hi : (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0 := congrFun hall i
    linarith

/-- A finite simple graph has no strictly positive Laplacian eigenvalues if and only if every vertex
has degree `0`. -/
theorem posEigenvalueCount_eq_zero_iff_forall_degree_eq_zero :
    G.posEigenvalueCount = 0 ↔ ∀ v : V, G.degree v = 0 := by
  rw [posEigenvalueCount_eq_zero_iff]
  constructor
  · intro hbot v
    rw [degree_eq_zero]
    intro w hw
    rw [hbot] at hw
    exact hw
  · intro hdeg
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hu0 : G.degree u = 0 := hdeg u
    omega

/-- The edgeless graph `⊥` has zero strictly positive Laplacian eigenvalues. -/
@[simp]
theorem posEigenvalueCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).posEigenvalueCount = 0 :=
  (posEigenvalueCount_eq_zero_iff (⊥ : SimpleGraph V)).mpr rfl

/-- The trace of `G.lapMatrix ℝ` equals the sum of vertex degrees `∑ v, (G.degree v : ℝ)`. -/
theorem trace_lapMatrix_eq_sum_degree :
    (G.lapMatrix ℝ).trace = ∑ v : V, (G.degree v : ℝ) := by
  simp [Matrix.trace, lapMatrix, degMatrix, adjMatrix_apply]

/-- The sum of the strictly positive Laplacian eigenvalues equals the trace `(G.lapMatrix ℝ).trace`.
-/
theorem sum_posEigenvalues_eq_trace :
    ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
      (G.isHermitian_lapMatrix ℝ).eigenvalues i = (G.lapMatrix ℝ).trace := by
  rw [(G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  exact le_antisymm hi (G.lapMatrix_eigenvalues_nonneg i)

/-- The sum of the strictly positive Laplacian eigenvalues equals `∑ v, (G.degree v : ℝ)`. -/
theorem sum_posEigenvalues_eq_sum_degree :
    ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
      (G.isHermitian_lapMatrix ℝ).eigenvalues i = ∑ v : V, (G.degree v : ℝ) := by
  rw [sum_posEigenvalues_eq_trace, trace_lapMatrix_eq_sum_degree]

/-- The trace of `(G.lapMatrix ℝ) ^ 2` equals `∑ v, ((G.degree v : ℝ) ^ 2 + (G.degree v : ℝ))`. -/
theorem trace_lapMatrix_sq_eq_sum_degree_sq_add_degree :
    (G.lapMatrix ℝ * G.lapMatrix ℝ).trace =
      ∑ v : V, ((G.degree v : ℝ) ^ 2 + (G.degree v : ℝ)) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  have hsplit :
      ∑ w : V, G.lapMatrix ℝ v w * G.lapMatrix ℝ w v =
        (G.lapMatrix ℝ v v) ^ 2 +
          ∑ w ∈ Finset.univ.erase v, G.lapMatrix ℝ v w * G.lapMatrix ℝ w v := by
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ G.lapMatrix ℝ v w * G.lapMatrix ℝ w v)
      (Finset.mem_univ v), sq]
  rw [hsplit]
  have hdiag : G.lapMatrix ℝ v v = (G.degree v : ℝ) := by
    simp [lapMatrix, degMatrix, adjMatrix_apply]
  rw [hdiag]
  congr 1
  have hoff :
      ∑ w ∈ Finset.univ.erase v, G.lapMatrix ℝ v w * G.lapMatrix ℝ w v =
        ∑ w : V, if G.Adj v w then (1 : ℝ) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ if G.Adj v w then (1 : ℝ) else 0)
      (Finset.mem_univ v), ite_eq_right_iff.mpr (fun h ↦ False.elim (G.loopless.irrefl v h)),
      zero_add]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    have hne' : v ≠ w := hne.symm
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, hne, hne',
      ↓reduceIte, zero_sub, adjMatrix_apply, G.adj_comm w v]
    split_ifs <;> norm_num
  rw [hoff, ← G.degree_eq_sum_if_adj]

/-- For any real Hermitian matrix `A`, `(A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2`. -/
private lemma trace_mul_self_eq_sum_eigenvalues_sq {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : V, (hA.eigenvalues i) ^ 2 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAA : A * A = U * (D * D) * star U := by
    calc
      A * A = (U * D * star U) * (U * D * star U) := by rw [← hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  calc
    (A * A).trace = (U * (D * D) * star U).trace := by rw [hAA]
    _ = (star U * (U * (D * D))).trace := Matrix.trace_mul_comm _ _
    _ = ((star U * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
    _ = (D * D).trace := by rw [hUstarU, Matrix.one_mul]
    _ = (Matrix.diagonal fun i ↦ (hA.eigenvalues i) ^ 2).trace := by
      simp [D, Matrix.diagonal_mul_diagonal, sq]
    _ = ∑ i : V, (hA.eigenvalues i) ^ 2 := Matrix.trace_diagonal _

/-- The sum of squares of strictly positive Laplacian eigenvalues equals
`(G.lapMatrix ℝ * G.lapMatrix ℝ).trace`. -/
theorem sum_posEigenvalues_sq_eq_trace_sq :
    ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
      ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 =
      (G.lapMatrix ℝ * G.lapMatrix ℝ).trace := by
  rw [trace_mul_self_eq_sum_eigenvalues_sq (G.isHermitian_lapMatrix ℝ)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  have h0 : (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0 :=
    le_antisymm hi (G.lapMatrix_eigenvalues_nonneg i)
  simp [h0]

/-- The sum of squares of strictly positive Laplacian eigenvalues equals
`(∑ v, (G.degree v : ℝ) ^ 2) + ∑ v, (G.degree v : ℝ)`. -/
theorem sum_posEigenvalues_sq_eq_sum_degree_sq_add_degree :
    ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
      ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 =
      (∑ v : V, (G.degree v : ℝ) ^ 2) + ∑ v : V, (G.degree v : ℝ) := by
  rw [sum_posEigenvalues_sq_eq_trace_sq, trace_lapMatrix_sq_eq_sum_degree_sq_add_degree,
    Finset.sum_add_distrib]

end NonHarmonicTraces

/-! ### 2. Non-Harmonic Laplacian Spectral Mean, Variance, and Standard Deviation -/

section SpectralMoments

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The mean of the strictly positive eigenvalues of `G.lapMatrix ℝ` (totalized to `0` when
`G.posEigenvalueCount = 0`). -/
noncomputable def laplacianSpectralMean : ℝ :=
  if G.posEigenvalueCount = 0 then 0
  else
    (∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
      (G.isHermitian_lapMatrix ℝ).eigenvalues i) / (G.posEigenvalueCount : ℝ)

/-- Definitional unfolding of `SimpleGraph.laplacianSpectralMean`. -/
theorem laplacianSpectralMean_def :
    G.laplacianSpectralMean =
      if G.posEigenvalueCount = 0 then 0
      else
        (∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
          (G.isHermitian_lapMatrix ℝ).eigenvalues i) / (G.posEigenvalueCount : ℝ) :=
  rfl

/-- Totalized-value guard: `G.laplacianSpectralMean = 0` whenever `G.posEigenvalueCount = 0`. -/
theorem laplacianSpectralMean_of_count_eq_zero (h : G.posEigenvalueCount = 0) :
    G.laplacianSpectralMean = 0 := by
  rw [laplacianSpectralMean_def, ite_eq_left_iff]
  exact fun hn ↦ False.elim (hn h)

/-- The edgeless graph `⊥` has non-harmonic Laplacian spectral mean `0`. -/
@[simp]
theorem laplacianSpectralMean_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).laplacianSpectralMean = 0 :=
  laplacianSpectralMean_of_count_eq_zero _ posEigenvalueCount_bot

/-- Exact degree-only formula for the non-harmonic Laplacian spectral mean: whenever
`0 < G.posEigenvalueCount`, `G.laplacianSpectralMean = (∑ v, (G.degree v : ℝ)) / m`. -/
theorem laplacianSpectralMean_eq_sum_degree_div (hpos : 0 < G.posEigenvalueCount) :
    G.laplacianSpectralMean = (∑ v : V, (G.degree v : ℝ)) / (G.posEigenvalueCount : ℝ) := by
  rw [laplacianSpectralMean_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.ne' h)),
    G.sum_posEigenvalues_eq_sum_degree]

/-- The non-harmonic Laplacian spectral mean is always nonnegative. -/
theorem laplacianSpectralMean_nonneg : 0 ≤ G.laplacianSpectralMean := by
  by_cases h0 : G.posEigenvalueCount = 0
  · rw [G.laplacianSpectralMean_of_count_eq_zero h0]
  · rw [G.laplacianSpectralMean_eq_sum_degree_div (Nat.pos_of_ne_zero h0)]
    positivity

/-- When `0 < G.posEigenvalueCount`, the non-harmonic Laplacian spectral mean is strictly positive.
-/
theorem laplacianSpectralMean_pos_of_posEigenvalueCount_pos (hpos : 0 < G.posEigenvalueCount) :
    0 < G.laplacianSpectralMean := by
  rw [laplacianSpectralMean_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.ne' h))]
  have hne : (Finset.univ.filter fun i : V ↦
      0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).Nonempty :=
    Finset.card_pos.mp hpos
  have hsum_pos :
      0 < ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
        (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
    Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2) hne
  exact div_pos hsum_pos (Nat.cast_pos.mpr hpos)

/-- The population variance of the strictly positive eigenvalues of `G.lapMatrix ℝ` (totalized to
`0` when `G.posEigenvalueCount = 0`). -/
noncomputable def laplacianSpectralVariance : ℝ :=
  if G.posEigenvalueCount = 0 then 0
  else
    (∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
      ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) / (G.posEigenvalueCount : ℝ) -
      G.laplacianSpectralMean ^ 2

/-- Definitional unfolding of `SimpleGraph.laplacianSpectralVariance`. -/
theorem laplacianSpectralVariance_def :
    G.laplacianSpectralVariance =
      if G.posEigenvalueCount = 0 then 0
      else
        (∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
          ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) / (G.posEigenvalueCount : ℝ) -
          G.laplacianSpectralMean ^ 2 :=
  rfl

/-- Totalized-value guard: `G.laplacianSpectralVariance = 0` whenever `G.posEigenvalueCount = 0`.
-/
theorem laplacianSpectralVariance_of_count_eq_zero (h : G.posEigenvalueCount = 0) :
    G.laplacianSpectralVariance = 0 := by
  rw [laplacianSpectralVariance_def, ite_eq_left_iff]
  exact fun hn ↦ False.elim (hn h)

/-- The edgeless graph `⊥` has non-harmonic Laplacian spectral variance `0`. -/
@[simp]
theorem laplacianSpectralVariance_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).laplacianSpectralVariance = 0 :=
  laplacianSpectralVariance_of_count_eq_zero _ posEigenvalueCount_bot

/-- Exact degree-only formula for the non-harmonic Laplacian spectral variance when
`0 < G.posEigenvalueCount`. -/
theorem laplacianSpectralVariance_eq_degree_formula (hpos : 0 < G.posEigenvalueCount) :
    G.laplacianSpectralVariance =
      ((∑ v : V, (G.degree v : ℝ) ^ 2) + ∑ v : V, (G.degree v : ℝ)) /
        (G.posEigenvalueCount : ℝ) -
        ((∑ v : V, (G.degree v : ℝ)) / (G.posEigenvalueCount : ℝ)) ^ 2 := by
  rw [laplacianSpectralVariance_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.ne' h)),
    G.sum_posEigenvalues_sq_eq_sum_degree_sq_add_degree,
    G.laplacianSpectralMean_eq_sum_degree_div hpos]

/-- Centered-square identity for the non-harmonic Laplacian spectral variance when
`0 < G.posEigenvalueCount`. -/
theorem laplacianSpectralVariance_eq_sum_sub_mean_sq (hpos : 0 < G.posEigenvalueCount) :
    G.laplacianSpectralVariance =
      (∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
        ((G.isHermitian_lapMatrix ℝ).eigenvalues i - G.laplacianSpectralMean) ^ 2) /
        (G.posEigenvalueCount : ℝ) := by
  let S := Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i
  set m : ℝ := (G.posEigenvalueCount : ℝ)
  set μ : ℝ := G.laplacianSpectralMean
  have hm_ne : m ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hScard : (S.card : ℝ) = m := rfl
  have hsum_eq : ∑ i ∈ S, (G.isHermitian_lapMatrix ℝ).eigenvalues i = m * μ := by
    have hμ : μ = (∑ i ∈ S, (G.isHermitian_lapMatrix ℝ).eigenvalues i) / m := by
      rw [show μ = G.laplacianSpectralMean from rfl, laplacianSpectralMean_def,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.ne' h))]
    rw [hμ, mul_div_cancel₀ _ hm_ne]
  have hexp :
      ∑ i ∈ S, ((G.isHermitian_lapMatrix ℝ).eigenvalues i - μ) ^ 2 =
        (∑ i ∈ S, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) - m * μ ^ 2 := by
    have hterm :
        ∑ i ∈ S, ((G.isHermitian_lapMatrix ℝ).eigenvalues i - μ) ^ 2 =
          ∑ i ∈ S, (((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 -
            2 * μ * (G.isHermitian_lapMatrix ℝ).eigenvalues i + μ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eq,
      Finset.sum_const, nsmul_eq_mul, hScard]
    ring
  rw [laplacianSpectralVariance_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.ne' h))]
  change (∑ i ∈ S, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) / m - μ ^ 2 =
    (∑ i ∈ S, ((G.isHermitian_lapMatrix ℝ).eigenvalues i - μ) ^ 2) / m
  rw [hexp, sub_div, mul_div_cancel_left₀ _ hm_ne]

/-- The non-harmonic Laplacian spectral variance is always nonnegative. -/
theorem laplacianSpectralVariance_nonneg : 0 ≤ G.laplacianSpectralVariance := by
  by_cases h0 : G.posEigenvalueCount = 0
  · rw [G.laplacianSpectralVariance_of_count_eq_zero h0]
  · rw [G.laplacianSpectralVariance_eq_sum_sub_mean_sq (Nat.pos_of_ne_zero h0)]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- The population standard deviation of the strictly positive eigenvalues of `G.lapMatrix ℝ`
(totalized to `0` when `G.posEigenvalueCount = 0`). -/
noncomputable def laplacianSpectralStdDev : ℝ :=
  Real.sqrt G.laplacianSpectralVariance

/-- Definitional unfolding of `SimpleGraph.laplacianSpectralStdDev`. -/
theorem laplacianSpectralStdDev_def :
    G.laplacianSpectralStdDev = Real.sqrt G.laplacianSpectralVariance :=
  rfl

/-- Totalized-value guard: `G.laplacianSpectralStdDev = 0` whenever `G.posEigenvalueCount = 0`. -/
theorem laplacianSpectralStdDev_of_count_eq_zero (h : G.posEigenvalueCount = 0) :
    G.laplacianSpectralStdDev = 0 := by
  rw [laplacianSpectralStdDev_def, G.laplacianSpectralVariance_of_count_eq_zero h, Real.sqrt_zero]

/-- The edgeless graph `⊥` has non-harmonic Laplacian spectral standard deviation `0`. -/
@[simp]
theorem laplacianSpectralStdDev_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).laplacianSpectralStdDev = 0 :=
  laplacianSpectralStdDev_of_count_eq_zero _ posEigenvalueCount_bot

/-- Exact degree-only formula for the non-harmonic Laplacian spectral standard deviation when
`0 < G.posEigenvalueCount`. -/
theorem laplacianSpectralStdDev_eq_degree_formula (hpos : 0 < G.posEigenvalueCount) :
    G.laplacianSpectralStdDev =
      Real.sqrt (((∑ v : V, (G.degree v : ℝ) ^ 2) + ∑ v : V, (G.degree v : ℝ)) /
        (G.posEigenvalueCount : ℝ) -
        ((∑ v : V, (G.degree v : ℝ)) / (G.posEigenvalueCount : ℝ)) ^ 2) := by
  rw [laplacianSpectralStdDev_def, G.laplacianSpectralVariance_eq_degree_formula hpos]

/-- The non-harmonic Laplacian spectral standard deviation is always nonnegative. -/
theorem laplacianSpectralStdDev_nonneg : 0 ≤ G.laplacianSpectralStdDev :=
  Real.sqrt_nonneg _

end SpectralMoments

/-! ### 3. Smallest Positive Laplacian Eigenvalue, Algebraic Connectivity, and Componentwise Min -/

section MinPosEigenvalue

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The smallest strictly positive eigenvalue of `G.lapMatrix ℝ`, totalized to `0` when
`G.posEigenvalueCount = 0`. -/
noncomputable def laplacianMinPosEigenvalue : ℝ :=
  if h : (Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).Nonempty
  then (Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).inf' h
    (G.isHermitian_lapMatrix ℝ).eigenvalues
  else 0

/-- Definitional unfolding of `SimpleGraph.laplacianMinPosEigenvalue`. -/
theorem laplacianMinPosEigenvalue_def :
    G.laplacianMinPosEigenvalue =
      if h : (Finset.univ.filter fun i : V ↦
          0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).Nonempty
      then (Finset.univ.filter fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).inf' h
        (G.isHermitian_lapMatrix ℝ).eigenvalues
      else 0 :=
  rfl

/-- Totalized-value guard: `G.laplacianMinPosEigenvalue = 0` whenever `G.posEigenvalueCount = 0`.
-/
theorem laplacianMinPosEigenvalue_of_count_eq_zero (h : G.posEigenvalueCount = 0) :
    G.laplacianMinPosEigenvalue = 0 := by
  rw [laplacianMinPosEigenvalue_def]
  have hnot : ¬ (Finset.univ.filter fun i : V ↦
      0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, not_not, ← Finset.card_eq_zero]
    exact h
  exact dite_eq_right_iff.mpr fun hne ↦ False.elim (hnot hne)

/-- The edgeless graph `⊥` has `laplacianMinPosEigenvalue = 0`. -/
@[simp]
theorem laplacianMinPosEigenvalue_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).laplacianMinPosEigenvalue = 0 :=
  laplacianMinPosEigenvalue_of_count_eq_zero _ posEigenvalueCount_bot

/-- `G.laplacianMinPosEigenvalue` is always nonnegative. -/
theorem laplacianMinPosEigenvalue_nonneg : 0 ≤ G.laplacianMinPosEigenvalue := by
  rw [laplacianMinPosEigenvalue_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2
  · exact le_rfl

/-- `G.laplacianMinPosEigenvalue` is strictly positive if and only if `0 < G.posEigenvalueCount`.
-/
theorem laplacianMinPosEigenvalue_pos_iff :
    0 < G.laplacianMinPosEigenvalue ↔ 0 < G.posEigenvalueCount := by
  rw [laplacianMinPosEigenvalue_def, posEigenvalueCount_def]
  split_ifs with h
  · exact ⟨fun _ ↦ Finset.card_pos.mpr h,
      fun _ ↦ (Finset.lt_inf'_iff h).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  · constructor
    · intro hlt; exact False.elim (lt_irrefl 0 hlt)
    · intro hcard; exact False.elim (h (Finset.card_pos.mp hcard))

/-- Every strictly positive eigenvalue of `G.lapMatrix ℝ` is at least
`G.laplacianMinPosEigenvalue`. -/
theorem laplacianMinPosEigenvalue_le_of_pos {i : V}
    (hi : 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i) :
    G.laplacianMinPosEigenvalue ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues i := by
  have hmem : i ∈ Finset.univ.filter fun j : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hne : (Finset.univ.filter fun j : V ↦
      0 < (G.isHermitian_lapMatrix ℝ).eigenvalues j).Nonempty := ⟨i, hmem⟩
  rw [laplacianMinPosEigenvalue_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ hmem

/-- When `0 < G.posEigenvalueCount`, `G.laplacianMinPosEigenvalue` is attained as an eigenvalue of
`G.lapMatrix ℝ`. -/
theorem exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue (hpos : 0 < G.posEigenvalueCount) :
    ∃ i : V, 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i ∧
      (G.isHermitian_lapMatrix ℝ).eigenvalues i = G.laplacianMinPosEigenvalue := by
  have hne : (Finset.univ.filter fun j : V ↦
      0 < (G.isHermitian_lapMatrix ℝ).eigenvalues j).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_mem_eq_inf' hne (G.isHermitian_lapMatrix ℝ).eigenvalues
  refine ⟨i, (Finset.mem_filter.mp hi_mem).2, ?_⟩
  rw [laplacianMinPosEigenvalue_def]
  simp only [hne, ↓reduceDIte]
  exact hi_min.symm

/-- Every strictly positive real eigenvalue with a nonzero eigenvector of `G.lapMatrix ℝ` is at
least `G.laplacianMinPosEigenvalue`. -/
theorem laplacianMinPosEigenvalue_le_of_mulVec_eq_smul {μ : ℝ} (hμ : 0 < μ) {u : V → ℝ}
    (hu : u ≠ 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    G.laplacianMinPosEigenvalue ≤ μ := by
  have hmem : μ ∈ spectrum ℝ (G.lapMatrix ℝ) := by
    rw [← Matrix.spectrum_mulVecLin]
    exact (Module.End.hasEigenvalue_of_hasEigenvector (x := u)
      ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.mulVecLin_apply] using heig), hu⟩
      ).mem_spectrum
  rw [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact G.laplacianMinPosEigenvalue_le_of_pos (hi.symm ▸ hμ)

/-- Whenever `0 < G.posEigenvalueCount`, the smallest positive Laplacian eigenvalue is at most the
non-harmonic spectral mean. -/
theorem laplacianMinPosEigenvalue_le_laplacianSpectralMean (hpos : 0 < G.posEigenvalueCount) :
    G.laplacianMinPosEigenvalue ≤ G.laplacianSpectralMean := by
  rw [laplacianSpectralMean_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.ne' h))]
  have hm_pos : (0 : ℝ) < (G.posEigenvalueCount : ℝ) := Nat.cast_pos.mpr hpos
  rw [le_div_iff₀ hm_pos]
  calc
    G.laplacianMinPosEigenvalue * (G.posEigenvalueCount : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun j : V ↦
            0 < (G.isHermitian_lapMatrix ℝ).eigenvalues j), G.laplacianMinPosEigenvalue := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, posEigenvalueCount_def]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun j : V ↦
            0 < (G.isHermitian_lapMatrix ℝ).eigenvalues j),
          (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
          Finset.sum_le_sum fun i hi ↦ G.laplacianMinPosEigenvalue_le_of_pos
            (Finset.mem_filter.mp hi).2

end MinPosEigenvalue

section MinPosConnected

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a connected finite simple graph on at least two vertices (`[Nontrivial V]`), the smallest
strictly positive Laplacian eigenvalue coincides with Fiedler's algebraic connectivity
`G.algebraicConnectivity`. -/
theorem Connected.laplacianMinPosEigenvalue_eq_algebraicConnectivity [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.laplacianMinPosEigenvalue = G.algebraicConnectivity := by
  have halg_pos : 0 < G.algebraicConnectivity :=
    (G.algebraicConnectivity_pos_iff_connected Fintype.one_lt_card).mpr hG
  have hle : G.laplacianMinPosEigenvalue ≤ G.algebraicConnectivity := by
    obtain ⟨u, hu1, _, heig⟩ := G.exists_unit_eigenvector_algebraicConnectivity
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    exact G.laplacianMinPosEigenvalue_le_of_mulVec_eq_smul halg_pos hu_ne heig
  have hge : G.algebraicConnectivity ≤ G.laplacianMinPosEigenvalue := by
    have hcount_pos : 0 < G.posEigenvalueCount := by
      rw [G.posEigenvalueCount_eq_card_sub_card_connectedComponent]
      have hcard_cc : Fintype.card G.ConnectedComponent = 1 := by
        simpa [Nat.card_eq_fintype_card] using
          G.card_connectedComponent_eq_one_iff.mpr hG
      have hcard_gt : 1 < Fintype.card V := Fintype.one_lt_card
      omega
    obtain ⟨i, hi_pos, hi_eq⟩ := G.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue hcount_pos
    let hH := G.isHermitian_lapMatrix ℝ
    let u : V → ℝ := ⇑(hH.eigenvectorBasis i)
    have hu_eig : G.lapMatrix ℝ *ᵥ u = (hH.eigenvalues i) • u := hH.mulVec_eigenvectorBasis i
    have hu_ne : u ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
    have hu_sum : ∑ x : V, u x = 0 := by
      have hdot : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0 := by
        rw [Matrix.dotProduct_mulVec,
          show (1 : V → ℝ) ᵥ* G.lapMatrix ℝ = G.lapMatrix ℝ *ᵥ (1 : V → ℝ) by
            rw [← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq],
          G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
      rw [hu_eig, dotProduct_smul, smul_eq_mul] at hdot
      have h1u : (1 : V → ℝ) ⬝ᵥ u = 0 := (mul_eq_zero.mp hdot).resolve_left hi_pos.ne'
      simpa [dotProduct] using h1u
    rw [← hi_eq]
    exact G.algebraicConnectivity_le_of_eigenvector hu_ne hu_sum hu_eig
  exact le_antisymm hle hge

end MinPosConnected

section MinPosComponents

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Restriction of a vector `u : V → ℝ` to a connected component `c` satisfies
`(c.toSimpleGraph.lapMatrix ℝ) *ᵥ (u ∘ Subtype.val) = (G.lapMatrix ℝ *ᵥ u) ∘ Subtype.val`. -/
private lemma lapMatrix_toSimpleGraph_mulVec (c : G.ConnectedComponent) [Fintype c]
    [DecidableEq c] [DecidableRel c.toSimpleGraph.Adj] (u : V → ℝ) (x : c) :
    (c.toSimpleGraph.lapMatrix ℝ *ᵥ (fun y : c ↦ u y.val)) x = (G.lapMatrix ℝ *ᵥ u) x.val := by
  classical
  rw [lapMatrix_mulVec_apply', lapMatrix_mulVec_apply']
  symm
  refine Finset.sum_nbij' (fun y ↦ if h : y ∈ c then ⟨y, h⟩ else x) (fun y ↦ y.val)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hadj : G.Adj x.val y := (G.mem_neighborFinset x.val y).mp hy
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp x.property hadj
    simp only [hyc, ↓reduceDIte]
    exact (c.toSimpleGraph.mem_neighborFinset x ⟨y, hyc⟩).mpr hadj
  · intro y hy
    exact (G.mem_neighborFinset x.val y.val).mpr ((c.toSimpleGraph.mem_neighborFinset x y).mp hy)
  · intro y hy
    have hadj : G.Adj x.val y := (G.mem_neighborFinset x.val y).mp hy
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp x.property hadj
    simp [hyc]
  · intro y _
    simp [y.property]
  · intro y hy
    have hadj : G.Adj x.val y := (G.mem_neighborFinset x.val y).mp hy
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp x.property hadj
    simp [hyc]

/-- Extending a vector `v : c → ℝ` on a connected component `c` by `0` outside `c` intertwines
`c.toSimpleGraph.lapMatrix ℝ` and `G.lapMatrix ℝ`. -/
private lemma lapMatrix_mulVec_extend_component (c : G.ConnectedComponent) [Fintype c]
    [DecidableEq c] [DecidableRel c.toSimpleGraph.Adj] [DecidablePred (· ∈ c)] (v : c → ℝ) (x : V) :
    (G.lapMatrix ℝ *ᵥ (fun y : V ↦ if h : y ∈ c then v ⟨y, h⟩ else 0)) x =
      if h : x ∈ c then (c.toSimpleGraph.lapMatrix ℝ *ᵥ v) ⟨x, h⟩ else 0 := by
  by_cases hx : x ∈ c
  · simp only [hx, ↓reduceDIte]
    rw [← lapMatrix_toSimpleGraph_mulVec G c
        (fun y : V ↦ if h : y ∈ c then v ⟨y, h⟩ else 0) ⟨x, hx⟩]
    congr 1
    funext y
    simp [y.property]
  · simp only [hx, ↓reduceDIte]
    rw [lapMatrix_mulVec_apply']
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hyc : y ∉ c := fun h ↦ hx (c.mem_supp_of_adj_mem_supp h hadj.symm)
    simp [hx, hyc]

/-- Componentwise characterization of `SimpleGraph.laplacianMinPosEigenvalue`: when `G` has at least
one nontrivial connected component (equivalently `0 < G.posEigenvalueCount`),
`G.laplacianMinPosEigenvalue` equals the minimum of `algebraicConnectivity` (equivalently
`laplacianMinPosEigenvalue`) over all connected components of cardinality at least `2`. -/
theorem laplacianMinPosEigenvalue_eq_inf'_connectedComponent
    (hnt : (Finset.univ.filter fun c : G.ConnectedComponent ↦ 2 ≤ Nat.card c).Nonempty) :
    G.laplacianMinPosEigenvalue =
      (Finset.univ.filter fun c : G.ConnectedComponent ↦ 2 ≤ Nat.card c).inf' hnt
        fun c ↦
          let _ := Fintype.ofFinite c
          let _ := Classical.decEq c
          let _ := Classical.decRel c.toSimpleGraph.Adj
          c.toSimpleGraph.algebraicConnectivity := by
  classical
  let S := Finset.univ.filter fun c : G.ConnectedComponent ↦ 2 ≤ Nat.card c
  let f : G.ConnectedComponent → ℝ := fun c ↦
    let _ := Fintype.ofFinite c
    let _ := Classical.decEq c
    let _ := Classical.decRel c.toSimpleGraph.Adj
    c.toSimpleGraph.algebraicConnectivity
  have hle : G.laplacianMinPosEigenvalue ≤ S.inf' hnt f := by
    refine Finset.le_inf' hnt f fun c hc ↦ ?_
    have hcard2 : 2 ≤ Nat.card c := (Finset.mem_filter.mp hc).2
    let _ : Fintype c := Fintype.ofFinite c
    let _ : DecidableEq c := Classical.decEq c
    let _ : DecidableRel c.toSimpleGraph.Adj := Classical.decRel c.toSimpleGraph.Adj
    have _ : Nontrivial c := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
    have halg_pos : 0 < c.toSimpleGraph.algebraicConnectivity :=
      (c.toSimpleGraph.algebraicConnectivity_pos_iff_connected
        ((Nat.card_eq_fintype_card (α := c)).symm ▸ hcard2)).mpr hconn
    obtain ⟨v, hv1, _, heig⟩ := c.toSimpleGraph.exists_unit_eigenvector_algebraicConnectivity
    let u : V → ℝ := fun y ↦ if h : y ∈ c then v ⟨y, h⟩ else 0
    have hu_ne : u ≠ 0 := by
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hv_ne
      exact Function.ne_iff.mpr ⟨y.val, by simpa [u, y.property] using hy⟩
    have hu_eig : G.lapMatrix ℝ *ᵥ u = c.toSimpleGraph.algebraicConnectivity • u := by
      ext x
      rw [lapMatrix_mulVec_extend_component G c v x, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ c
      · simp [u, hx, congrFun heig ⟨x, hx⟩]
      · simp [u, hx]
    exact G.laplacianMinPosEigenvalue_le_of_mulVec_eq_smul halg_pos hu_ne hu_eig
  have hge : S.inf' hnt f ≤ G.laplacianMinPosEigenvalue := by
    have hG_ne_bot : G ≠ ⊥ := by
      obtain ⟨c₀, hc₀⟩ := hnt
      have hcard2 : 2 ≤ Nat.card c₀ := (Finset.mem_filter.mp hc₀).2
      let _ : Fintype c₀ := Fintype.ofFinite c₀
      have _ : Nontrivial c₀ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, y, hxy⟩ := exists_pair_ne c₀
      have hxy_val : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      obtain ⟨w⟩ := c₀.reachable_of_mem_supp x.property y.property
      have hex_adj : ∀ {a b : V}, a ≠ b → G.Walk a b → ∃ u v : V, G.Adj u v := by
        intro a b hab p
        cases p with
        | nil => exact False.elim (hab rfl)
        | @cons _ z _ hadj _ => exact ⟨_, z, hadj⟩
      obtain ⟨a, b, hab⟩ := hex_adj hxy_val w
      intro hbot
      rw [hbot] at hab
      exact hab
    have hcount_pos : 0 < G.posEigenvalueCount :=
      Nat.pos_of_ne_zero (mt G.posEigenvalueCount_eq_zero_iff.mp hG_ne_bot)
    obtain ⟨i, hi_pos, hi_eq⟩ := G.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue hcount_pos
    let hH := G.isHermitian_lapMatrix ℝ
    let u : V → ℝ := ⇑(hH.eigenvectorBasis i)
    have hu_eig : G.lapMatrix ℝ *ᵥ u = (hH.eigenvalues i) • u := hH.mulVec_eigenvectorBasis i
    have hu_ne : u ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    let c : G.ConnectedComponent := G.connectedComponentMk x₀
    let _ : Fintype c := Fintype.ofFinite c
    let _ : DecidableEq c := Classical.decEq c
    let _ : DecidableRel c.toSimpleGraph.Adj := Classical.decRel c.toSimpleGraph.Adj
    let v : c → ℝ := fun y ↦ u y.val
    have hv_ne : v ≠ 0 :=
      Function.ne_iff.mpr ⟨⟨x₀, rfl⟩, hx₀⟩
    have hv_eig : c.toSimpleGraph.lapMatrix ℝ *ᵥ v = (hH.eigenvalues i) • v := by
      ext y
      rw [lapMatrix_toSimpleGraph_mulVec G c u y, hu_eig]
      rfl
    have hv_sum : ∑ y : c, v y = 0 := by
      have hdot : (1 : c → ℝ) ⬝ᵥ (c.toSimpleGraph.lapMatrix ℝ *ᵥ v) = 0 := by
        rw [Matrix.dotProduct_mulVec,
          show (1 : c → ℝ) ᵥ* c.toSimpleGraph.lapMatrix ℝ =
              c.toSimpleGraph.lapMatrix ℝ *ᵥ (1 : c → ℝ) by
            rw [← Matrix.mulVec_transpose, (c.toSimpleGraph.isSymm_lapMatrix ℝ).eq],
          c.toSimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
      rw [hv_eig, dotProduct_smul, smul_eq_mul] at hdot
      have h1v : (1 : c → ℝ) ⬝ᵥ v = 0 := (mul_eq_zero.mp hdot).resolve_left hi_pos.ne'
      simpa [dotProduct] using h1v
    have hc_nontriv : Nontrivial c := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have huniq : Finset.univ = ({⟨x₀, rfl⟩} : Finset c) := by
        ext y; simp [Subsingleton.elim y ⟨x₀, rfl⟩]
      rw [huniq, Finset.sum_singleton] at hv_sum
      exact hx₀ hv_sum
    have hc_mem : c ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      have h1lt : 1 < Nat.card c := Finite.one_lt_card_iff_nontrivial.mpr hc_nontriv
      omega
    have hinf_le : S.inf' hnt f ≤ f c := Finset.inf'_le f hc_mem
    have halg_le : f c ≤ hH.eigenvalues i :=
      c.toSimpleGraph.algebraicConnectivity_le_of_eigenvector hv_ne hv_sum hv_eig
    exact hinf_le.trans (halg_le.trans_eq hi_eq)
  exact le_antisymm hle hge

/-- Componentwise characterization of `SimpleGraph.laplacianMinPosEigenvalue` in terms of the
smallest positive Laplacian eigenvalue of each nontrivial connected component. -/
theorem laplacianMinPosEigenvalue_eq_inf'_connectedComponent_minPos
    (hnt : (Finset.univ.filter fun c : G.ConnectedComponent ↦ 2 ≤ Nat.card c).Nonempty) :
    G.laplacianMinPosEigenvalue =
      (Finset.univ.filter fun c : G.ConnectedComponent ↦ 2 ≤ Nat.card c).inf' hnt
        fun c ↦
          let _ := Fintype.ofFinite c
          let _ := Classical.decEq c
          let _ := Classical.decRel c.toSimpleGraph.Adj
          c.toSimpleGraph.laplacianMinPosEigenvalue := by
  rw [G.laplacianMinPosEigenvalue_eq_inf'_connectedComponent hnt]
  refine Finset.inf'_congr hnt rfl fun c hc ↦ ?_
  have hcard2 : 2 ≤ Nat.card c := (Finset.mem_filter.mp hc).2
  let _ : Fintype c := Fintype.ofFinite c
  let _ : DecidableEq c := Classical.decEq c
  let _ : DecidableRel c.toSimpleGraph.Adj := Classical.decRel c.toSimpleGraph.Adj
  have _ : Nontrivial c := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact (c.connected_toSimpleGraph.laplacianMinPosEigenvalue_eq_algebraicConnectivity).symm

end MinPosComponents

/-! ### 4. Graph Isomorphism Invariance of Laplacian Spectral Summaries -/

section IsoInvariance

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Isomorphic finite simple graphs have equal Laplacian characteristic polynomials over `ℝ`. -/
theorem Iso.charpoly_lapMatrix_eq (e : G ≃g H) :
    (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
  rw [← Iso.reindex_lapMatrix e, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal ordered Laplacian eigenvalue tuples. -/
private lemma Iso.lapMatrix_eigenvalues₀_eq (e : G ≃g H) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ =
      (H.isHermitian_lapMatrix ℝ).eigenvalues₀ ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist :
      List.ofFn (G.isHermitian_lapMatrix ℝ).eigenvalues₀ =
        List.ofFn (H.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
    rw [← (G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_lapMatrix_eq]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (H.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.ext rfl))

/-- Canonical bijection on index types intertwining the Hermitian Laplacian eigenvalues of
isomorphic graphs `G ≃g H`. -/
private noncomputable def Iso.lapEigenEquiv (e : G ≃g H) : V ≃ W :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm.trans
    ((finCongr (Fintype.card_congr e.toEquiv)).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))))

private lemma Iso.lapMatrix_eigenvalues_lapEigenEquiv (e : G ≃g H) (i : V) :
    (H.isHermitian_lapMatrix ℝ).eigenvalues (e.lapEigenEquiv i) =
      (G.isHermitian_lapMatrix ℝ).eigenvalues i := by
  simp only [Matrix.IsHermitian.eigenvalues, Iso.lapEigenEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  exact (congrFun (Iso.lapMatrix_eigenvalues₀_eq e) _).symm

/-- Graph isomorphisms preserve `SimpleGraph.posEigenvalueCount`. -/
theorem Iso.posEigenvalueCount_eq (e : G ≃g H) :
    G.posEigenvalueCount = H.posEigenvalueCount := by
  rw [G.posEigenvalueCount_eq_card_sub_card_connectedComponent,
    H.posEigenvalueCount_eq_card_sub_card_connectedComponent,
    Fintype.card_congr e.toEquiv,
    Fintype.card_congr e.connectedComponentEquiv]

/-- Graph isomorphisms preserve `SimpleGraph.laplacianSpectralMean`. -/
theorem Iso.laplacianSpectralMean_eq (e : G ≃g H) :
    G.laplacianSpectralMean = H.laplacianSpectralMean := by
  by_cases h0 : G.posEigenvalueCount = 0
  · rw [G.laplacianSpectralMean_of_count_eq_zero h0,
      H.laplacianSpectralMean_of_count_eq_zero (e.posEigenvalueCount_eq ▸ h0)]
  · have hposG : 0 < G.posEigenvalueCount := Nat.pos_of_ne_zero h0
    have hposH : 0 < H.posEigenvalueCount := e.posEigenvalueCount_eq ▸ hposG
    rw [G.laplacianSpectralMean_eq_sum_degree_div hposG,
      H.laplacianSpectralMean_eq_sum_degree_div hposH, e.posEigenvalueCount_eq]
    congr 1
    exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ congrArg Nat.cast (e.degree_eq v).symm

/-- Graph isomorphisms preserve `SimpleGraph.laplacianSpectralVariance`. -/
theorem Iso.laplacianSpectralVariance_eq (e : G ≃g H) :
    G.laplacianSpectralVariance = H.laplacianSpectralVariance := by
  by_cases h0 : G.posEigenvalueCount = 0
  · rw [G.laplacianSpectralVariance_of_count_eq_zero h0,
      H.laplacianSpectralVariance_of_count_eq_zero (e.posEigenvalueCount_eq ▸ h0)]
  · have hposG : 0 < G.posEigenvalueCount := Nat.pos_of_ne_zero h0
    have hposH : 0 < H.posEigenvalueCount := e.posEigenvalueCount_eq ▸ hposG
    rw [G.laplacianSpectralVariance_eq_degree_formula hposG,
      H.laplacianSpectralVariance_eq_degree_formula hposH, e.posEigenvalueCount_eq]
    have hsum1 : ∑ v : V, (G.degree v : ℝ) = ∑ w : W, (H.degree w : ℝ) :=
      Fintype.sum_equiv e.toEquiv _ _ fun v ↦ congrArg Nat.cast (e.degree_eq v).symm
    have hsum2 : ∑ v : V, (G.degree v : ℝ) ^ 2 = ∑ w : W, (H.degree w : ℝ) ^ 2 :=
      Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
        exact congrArg (fun d : ℕ ↦ (d : ℝ) ^ 2) (e.degree_eq v).symm
    rw [hsum1, hsum2]

/-- Graph isomorphisms preserve `SimpleGraph.laplacianSpectralStdDev`. -/
theorem Iso.laplacianSpectralStdDev_eq (e : G ≃g H) :
    G.laplacianSpectralStdDev = H.laplacianSpectralStdDev := by
  rw [laplacianSpectralStdDev_def, laplacianSpectralStdDev_def, e.laplacianSpectralVariance_eq]

/-- Graph isomorphisms preserve `SimpleGraph.laplacianMinPosEigenvalue`. -/
theorem Iso.laplacianMinPosEigenvalue_eq (e : G ≃g H) :
    G.laplacianMinPosEigenvalue = H.laplacianMinPosEigenvalue := by
  by_cases h0 : G.posEigenvalueCount = 0
  · rw [G.laplacianMinPosEigenvalue_of_count_eq_zero h0,
      H.laplacianMinPosEigenvalue_of_count_eq_zero (e.posEigenvalueCount_eq ▸ h0)]
  · have hposG : 0 < G.posEigenvalueCount := Nat.pos_of_ne_zero h0
    have hposH : 0 < H.posEigenvalueCount := e.posEigenvalueCount_eq ▸ hposG
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj_pos, hj_eq⟩ := H.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue hposH
      let i : V := e.lapEigenEquiv.symm j
      have hi_eq : (G.isHermitian_lapMatrix ℝ).eigenvalues i =
          (H.isHermitian_lapMatrix ℝ).eigenvalues j := by
        simpa [i] using (Iso.lapMatrix_eigenvalues_lapEigenEquiv e i).symm
      rw [← hj_eq, ← hi_eq]
      exact G.laplacianMinPosEigenvalue_le_of_pos (hi_eq.symm ▸ hj_pos)
    · obtain ⟨i, hi_pos, hi_eq⟩ := G.exists_pos_eigenvalue_eq_laplacianMinPosEigenvalue hposG
      let j : W := e.lapEigenEquiv i
      have hj_eq : (H.isHermitian_lapMatrix ℝ).eigenvalues j =
          (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
        Iso.lapMatrix_eigenvalues_lapEigenEquiv e i
      rw [← hi_eq, ← hj_eq]
      exact H.laplacianMinPosEigenvalue_le_of_pos (hj_eq.symm ▸ hi_pos)

end IsoInvariance

/-! ### 5. One-Dimensional Unit-Interval (Proximity) Graphs and Closed-Form Betti-0 -/

section IntervalGraph

/-- The one-dimensional unit-interval (proximity) graph on index type `ι` with real vertex
positions `pos : ι → ℝ` and threshold radius `r : ℝ`: distinct vertices `i ≠ j` are adjacent if
and only if `|pos i - pos j| ≤ r`. -/
def intervalGraph {ι : Type*} (pos : ι → ℝ) (r : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ |pos i - pos j| ≤ r
  symm.symm _ _ h := ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `SimpleGraph.intervalGraph`. -/
lemma intervalGraph_def {ι : Type*} (pos : ι → ℝ) (r : ℝ) :
    intervalGraph pos r =
      { Adj := fun i j ↦ i ≠ j ∧ |pos i - pos j| ≤ r
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

@[simp, grind =]
lemma intervalGraph_adj {ι : Type*} {pos : ι → ℝ} {r : ℝ} {i j : ι} :
    (intervalGraph pos r).Adj i j ↔ i ≠ j ∧ |pos i - pos j| ≤ r :=
  Iff.rfl

/-- Decidable adjacency relation for `SimpleGraph.intervalGraph` whenever equality on `ι` and `≤`
on `ℝ` are decidable (in particular via classical decidability). -/
instance instDecidableRelIntervalGraphAdj {ι : Type*} [DecidableEq ι] (pos : ι → ℝ) (r : ℝ)
    [DecidableRel (fun a b : ℝ ↦ a ≤ b)] :
    DecidableRel (intervalGraph pos r).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ |pos i - pos j| ≤ r))

/-- Filtration monotonicity: increasing the threshold radius can only add edges to
`SimpleGraph.intervalGraph`. -/
theorem intervalGraph_mono {ι : Type*} (pos : ι → ℝ) {r r' : ℝ} (hrr' : r ≤ r') :
    intervalGraph pos r ≤ intervalGraph pos r' :=
  fun _ _ h ↦ ⟨h.1, h.2.trans hrr'⟩

/-- For any strictly negative threshold radius `r < 0`, `intervalGraph pos r` is edgeless (`⊥`). -/
theorem intervalGraph_eq_bot_of_neg {ι : Type*} (pos : ι → ℝ) {r : ℝ} (hr : r < 0) :
    intervalGraph pos r = ⊥ := by
  ext i j
  simp only [intervalGraph_adj, bot_adj, iff_false, not_and, not_le]
  intro _
  exact lt_of_lt_of_le hr (abs_nonneg _)

/-- The Betti-0 curve `r ↦ Fintype.card (intervalGraph pos r).ConnectedComponent` is antitone
(nonincreasing) in the threshold radius `r`. -/
theorem card_connectedComponent_intervalGraph_anti {ι : Type*} [Finite ι] (pos : ι → ℝ)
    {r r' : ℝ} (hrr' : r ≤ r') [Fintype (intervalGraph pos r).ConnectedComponent]
    [Fintype (intervalGraph pos r').ConnectedComponent] :
    Fintype.card (intervalGraph pos r').ConnectedComponent ≤
      Fintype.card (intervalGraph pos r).ConnectedComponent := by
  simpa [Nat.card_eq_fintype_card] using
    ConnectedComponent.card_le_card_of_le (intervalGraph_mono pos hrr')

/-- On an empty index type, `intervalGraph pos r` has `0` connected components. -/
theorem card_connectedComponent_intervalGraph_isEmpty {ι : Type*} [IsEmpty ι] (pos : ι → ℝ)
    (r : ℝ) [Fintype (intervalGraph pos r).ConnectedComponent] :
    Fintype.card (intervalGraph pos r).ConnectedComponent = 0 := by
  have : IsEmpty (intervalGraph pos r).ConnectedComponent :=
    ⟨fun c ↦ isEmptyElim c.exists_rep.choose⟩
  exact Fintype.card_eq_zero

/-- For a strictly increasing 1D point cloud `pos : Fin n → ℝ`, every gap strictly larger than `r`
separates all vertices at most `k` from all vertices strictly above `k`. -/
private lemma not_reachable_across_gap {n : ℕ} {pos : Fin n → ℝ} (hpos : StrictMono pos)
    {r : ℝ} {k : Fin n} (hgap : ∀ a b : Fin n, a ≤ k → k < b → r < pos b - pos a)
    {u v : Fin n} (hu : u ≤ k) (hv : k < v) :
    ¬ (intervalGraph pos r).Reachable u v := by
  rintro ⟨w⟩
  suffices ∀ {x y : Fin n} (p : (intervalGraph pos r).Walk x y), x ≤ k → y ≤ k from
    not_lt_of_ge (this w hu) hv
  intro x y p
  induction p with
  | nil => exact id
  | @cons x z y hadj _ ih =>
    intro hxk
    refine ih ?_
    by_contra hzk
    push Not at hzk
    have hlt := hgap x z hxk hzk
    have habs : |pos x - pos z| = pos z - pos x := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hpos (lt_of_le_of_lt hxk hzk)))]
    linarith [hadj.2]

/-- In a strictly increasing 1D point cloud `pos : Fin (m + 1) → ℝ`, two vertices `i ≤ j` are
reachable in `intervalGraph pos r` if and only if no consecutive gap between them strictly exceeds
`r`. -/
private lemma reachable_intervalGraph_iff_no_gap_of_le {m : ℕ} {pos : Fin (m + 1) → ℝ}
    (hpos : StrictMono pos) {r : ℝ} {i j : Fin (m + 1)} (hij : i ≤ j) :
    (intervalGraph pos r).Reachable i j ↔
      ∀ k : Fin m, i.val ≤ k.val → k.val < j.val → pos k.succ - pos k.castSucc ≤ r := by
  constructor
  · intro hreach k hik hkj
    by_contra hgt
    push Not at hgt
    refine not_reachable_across_gap hpos (k := k.castSucc) ?_ ?_ ?_ hreach
    · intro a b ha hb
      have hak : a ≤ k.castSucc := ha
      have hkb : k.succ ≤ b := by
        change k.val + 1 ≤ b.val
        change k.val < b.val at hb
        omega
      have h1 : pos a ≤ pos k.castSucc := hpos.monotone hak
      have h2 : pos k.succ ≤ pos b := hpos.monotone hkb
      linarith
    · exact hik
    · exact hkj
  · intro hnogap
    have hstep : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), b.val - a.val = d → a ≤ b →
        (∀ k : Fin m, a.val ≤ k.val → k.val < b.val → pos k.succ - pos k.castSucc ≤ r) →
        (intervalGraph pos r).Reachable a b := by
      intro d
      induction d with
      | zero =>
        intro a b hdiff hab _
        have heq : a = b := Fin.ext (by change a.val ≤ b.val at hab; omega)
        exact heq ▸ Reachable.refl a
      | succ d ih =>
        intro a b hdiff hab hng
        have halt : a.val < m := by
          have hb := b.isLt
          change a.val ≤ b.val at hab
          omega
        let k : Fin m := ⟨a.val, halt⟩
        have hka : k.castSucc = a := Fin.ext rfl
        have hks_le : k.succ ≤ b := by
          change a.val + 1 ≤ b.val
          change a.val ≤ b.val at hab
          omega
        have hadj : (intervalGraph pos r).Adj a k.succ := by
          refine ⟨?_, ?_⟩
          · intro h
            have := congrArg Fin.val h
            change a.val = a.val + 1 at this
            omega
          · have hle : pos k.succ - pos a ≤ r := by
              rw [← hka]
              exact hng k le_rfl (by change a.val < b.val; change a.val ≤ b.val at hab; omega)
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hpos (by
              change a.val < a.val + 1; omega)))]
            exact hle
        have hrest : (intervalGraph pos r).Reachable k.succ b :=
          ih k.succ b (by change b.val - (a.val + 1) = d; omega) hks_le
            fun l hla hlb ↦ hng l (by change a.val + 1 ≤ l.val at hla; omega) hlb
        exact hadj.reachable.trans hrest
    exact hstep (j.val - i.val) i j rfl hij hnogap

/-- Closed-form Betti-0 formula for a strictly increasing point cloud `pos : Fin (m + 1) → ℝ`:
for every `r : ℝ` (and in particular every `0 ≤ r`), the number of connected components of
`intervalGraph pos r` equals `1 + #{i : Fin m | r < pos i.succ - pos i.castSucc}`. -/
theorem card_connectedComponent_intervalGraph_strictMono_succ {m : ℕ} {pos : Fin (m + 1) → ℝ}
    (hpos : StrictMono pos) (r : ℝ)
    [Fintype (intervalGraph pos r).ConnectedComponent]
    [DecidablePred fun i : Fin m ↦ r < pos i.succ - pos i.castSucc] :
    Fintype.card (intervalGraph pos r).ConnectedComponent =
      1 + (Finset.univ.filter fun i : Fin m ↦ r < pos i.succ - pos i.castSucc).card := by
  classical
  let G := intervalGraph pos r
  let gaps : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ r < pos i.succ - pos i.castSucc
  let heads : Finset (Fin (m + 1)) := insert 0 (gaps.image Fin.succ)
  have hcard_heads : heads.card = 1 + gaps.card := by
    have h0_nmem : (0 : Fin (m + 1)) ∉ gaps.image Fin.succ := by
      simp [Fin.succ_ne_zero]
    rw [Finset.card_insert_of_notMem h0_nmem,
      Finset.card_image_of_injective _ (Fin.succ_injective m)]
    omega
  have hbij : Fintype.card G.ConnectedComponent = heads.card := by
    rw [← Fintype.card_coe]
    symm
    refine Fintype.card_congr
      (Equiv.ofBijective (fun h : heads ↦ G.connectedComponentMk h.val) ⟨?_, ?_⟩)
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hreach : G.Reachable a b := ConnectedComponent.exact hab
      by_contra hne
      have hab_ne : a ≠ b := fun h ↦ hne (Subtype.ext h)
      wlog hlt : a < b generalizing a b
      · exact this b hb a ha hab.symm hreach.symm (fun h ↦ hne h.symm) hab_ne.symm
          (lt_of_le_of_ne (not_lt.mp hlt) hab_ne.symm)
      have hb_ne0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hlt)
      have hb_img : b ∈ gaps.image Fin.succ := by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hb_ne0 rfl)
        · exact hb'
      obtain ⟨k, hk_gap, rfl⟩ := Finset.mem_image.mp hb_img
      have hk_gt : r < pos k.succ - pos k.castSucc := (Finset.mem_filter.mp hk_gap).2
      have hnogap := (reachable_intervalGraph_iff_no_gap_of_le hpos hlt.le).mp hreach
      have hak : a.val ≤ k.val := by
        change a.val < k.val + 1 at hlt
        omega
      have hle := hnogap k hak (Nat.lt_succ_self k.val)
      linarith
    · intro c
      let s : Finset (Fin (m + 1)) := Finset.univ.filter fun x ↦ G.connectedComponentMk x = c
      have hs_ne : s.Nonempty := by
        obtain ⟨x, hx⟩ := c.exists_rep
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      let x₀ : Fin (m + 1) := s.min' hs_ne
      have hx₀_mem : x₀ ∈ s := Finset.min'_mem s hs_ne
      have hx₀_eq : G.connectedComponentMk x₀ = c := (Finset.mem_filter.mp hx₀_mem).2
      have hx₀_head : x₀ ∈ heads := by
        by_cases hx0 : x₀ = 0
        · rw [hx0]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
          let k : Fin m :=
            ⟨x₀.val - 1, by have := x₀.isLt; have : 0 < x₀.val := Fin.pos_of_ne_zero hx0; omega⟩
          have hk_succ : k.succ = x₀ := Fin.ext (by
            have : 0 < x₀.val := Fin.pos_of_ne_zero hx0
            change (x₀.val - 1) + 1 = x₀.val
            omega)
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, hk_succ⟩
          by_contra hle
          push Not at hle
          have hklt : k.castSucc < k.succ := Fin.castSucc_lt_succ
          have hadj : G.Adj k.castSucc x₀ := by
            refine ⟨?_, ?_⟩
            · rw [← hk_succ]
              exact hklt.ne
            · rw [← hk_succ, abs_sub_comm, abs_of_pos (sub_pos.mpr (hpos hklt))]
              exact hle
          have hmem_s : k.castSucc ∈ s := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [ConnectedComponent.eq.mpr hadj.reachable, hx₀_eq]
          have hmin_le : x₀ ≤ k.castSucc := Finset.min'_le s k.castSucc hmem_s
          have hlt : k.castSucc < x₀ := hk_succ ▸ hklt
          exact not_lt_of_ge hmin_le hlt
      exact ⟨⟨x₀, hx₀_head⟩, hx₀_eq⟩
  rw [hbij, hcard_heads]

/-- Closed-form Betti-0 formula for a strictly increasing point cloud `pos : Fin n → ℝ` with
`0 < n`: `β₀ = 1 + #{i : Fin (n - 1) | r < pos (i + 1) - pos i}`. -/
theorem card_connectedComponent_intervalGraph_strictMono {n : ℕ} (hn : 0 < n)
    {pos : Fin n → ℝ} (hpos : StrictMono pos) (r : ℝ)
    [Fintype (intervalGraph pos r).ConnectedComponent]
    [inst : DecidablePred fun i : Fin (n - 1) ↦
      r < pos ⟨i.val + 1, by omega⟩ - pos ⟨i.val, by omega⟩] :
    Fintype.card (intervalGraph pos r).ConnectedComponent =
      1 + (@Finset.filter (Fin (n - 1))
        (fun i ↦ r < pos ⟨i.val + 1, by omega⟩ - pos ⟨i.val, by omega⟩) inst Finset.univ).card := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    let _ : DecidablePred (fun i : Fin m ↦ r < pos i.succ - pos i.castSucc) :=
      Classical.decPred _
    rw [card_connectedComponent_intervalGraph_strictMono_succ hpos r]
    congr 1
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    have hs : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
    have hc : i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, hc]

/-- Small-radius regime: if `r` is strictly smaller than every consecutive gap of a strictly
increasing point cloud `pos : Fin (m + 1) → ℝ`, then `intervalGraph pos r` has `m + 1` connected
components (all vertices are isolated). -/
theorem card_connectedComponent_intervalGraph_of_lt_gaps {m : ℕ} {pos : Fin (m + 1) → ℝ}
    (hpos : StrictMono pos) {r : ℝ}
    (hlt : ∀ i : Fin m, r < pos i.succ - pos i.castSucc)
    [Fintype (intervalGraph pos r).ConnectedComponent] :
    Fintype.card (intervalGraph pos r).ConnectedComponent = m + 1 := by
  classical
  rw [card_connectedComponent_intervalGraph_strictMono_succ hpos r]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ r < pos i.succ - pos i.castSucc) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ hlt i
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  omega

/-- Large-radius regime: if every consecutive gap of a strictly increasing point cloud
`pos : Fin (m + 1) → ℝ` is at most `r`, then `intervalGraph pos r` is connected (has `1` connected
component). -/
theorem card_connectedComponent_intervalGraph_of_gaps_le {m : ℕ} {pos : Fin (m + 1) → ℝ}
    (hpos : StrictMono pos) {r : ℝ}
    (hle : ∀ i : Fin m, pos i.succ - pos i.castSucc ≤ r)
    [Fintype (intervalGraph pos r).ConnectedComponent] :
    Fintype.card (intervalGraph pos r).ConnectedComponent = 1 := by
  classical
  rw [card_connectedComponent_intervalGraph_strictMono_succ hpos r]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ r < pos i.succ - pos i.castSucc) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt.mpr (hle i)
  rw [hfilt, Finset.card_empty, add_zero]

/-- Spectral Betti-0 identity for one-dimensional unit-interval graphs: the dimension of the kernel
of `(intervalGraph pos r).lapMatrix ℝ` equals
`Fintype.card (intervalGraph pos r).ConnectedComponent`. -/
theorem finrank_ker_toLin'_lapMatrix_intervalGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pos : ι → ℝ) (r : ℝ) [DecidableRel (intervalGraph pos r).Adj] :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' ((intervalGraph pos r).lapMatrix ℝ))) =
      Fintype.card (intervalGraph pos r).ConnectedComponent :=
  ((intervalGraph pos r).card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix).symm

end IntervalGraph

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` Betti-0 witness on the 3-point 1D cloud `![1, 3, 8]` (consecutive gaps
`2` and `5`): Betti-0 equals `3` for `0 ≤ r < 2`, `2` for `2 ≤ r < 5`, and `1` for `5 ≤ r`. -/
theorem card_connectedComponent_intervalGraph_three_witness
    (r : ℝ) [Fintype (intervalGraph ![(1 : ℝ), 3, 8] r).ConnectedComponent] :
    (0 ≤ r → r < 2 → Fintype.card (intervalGraph ![(1 : ℝ), 3, 8] r).ConnectedComponent = 3) ∧
    (2 ≤ r → r < 5 → Fintype.card (intervalGraph ![(1 : ℝ), 3, 8] r).ConnectedComponent = 2) ∧
    (5 ≤ r → Fintype.card (intervalGraph ![(1 : ℝ), 3, 8] r).ConnectedComponent = 1) := by
  have hstrict : StrictMono (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    norm_num
  have hgap0 : (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (0 : Fin 2).succ -
      (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (0 : Fin 2).castSucc = 2 := by
    norm_num
  have hgap1 : (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (1 : Fin 2).succ -
      (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (1 : Fin 2).castSucc = 5 := by
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro _ hr2
    refine card_connectedComponent_intervalGraph_of_lt_gaps hstrict fun i ↦ ?_
    fin_cases i
    · change r < (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (0 : Fin 2).succ -
          (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (0 : Fin 2).castSucc
      linarith [hgap0]
    · change r < (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (1 : Fin 2).succ -
          (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (1 : Fin 2).castSucc
      linarith [hgap1]
  · intro hr2 hr5
    let _ : DecidablePred (fun i : Fin 2 ↦
        r < (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) i.succ -
          (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) i.castSucc) :=
      Classical.decPred _
    rw [card_connectedComponent_intervalGraph_strictMono_succ hstrict r]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        r < (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) i.succ -
          (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) i.castSucc) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · simp only [Fin.zero_eta, hgap0, not_lt.mpr hr2, false_iff]
        decide
      · simp only [Fin.mk_one, hgap1, hr5]
    rw [hfilt, Finset.card_singleton]
  · intro hr5
    refine card_connectedComponent_intervalGraph_of_gaps_le hstrict fun i ↦ ?_
    fin_cases i
    · change (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (0 : Fin 2).succ -
          (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (0 : Fin 2).castSucc ≤ r
      linarith [hgap0]
    · change (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (1 : Fin 2).succ -
          (![(1 : ℝ), 3, 8] : Fin 3 → ℝ) (1 : Fin 2).castSucc ≤ r
      linarith [hgap1]

/-- Concrete `[Nontrivial]` witness on the complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`):
`posEigenvalueCount = 1`, `laplacianSpectralMean = 2`, `laplacianSpectralStdDev = 0`, and
`laplacianMinPosEigenvalue = 2`. -/
theorem laplacianMoments_top_fin_two_witness :
    (⊤ : SimpleGraph (Fin 2)).posEigenvalueCount = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).laplacianSpectralMean = 2 ∧
    (⊤ : SimpleGraph (Fin 2)).laplacianSpectralStdDev = 0 ∧
    (⊤ : SimpleGraph (Fin 2)).laplacianMinPosEigenvalue = 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top
  have hcc : Fintype.card (⊤ : SimpleGraph (Fin 2)).ConnectedComponent = 1 := by
    simpa [Nat.card_eq_fintype_card] using
      (⊤ : SimpleGraph (Fin 2)).card_connectedComponent_eq_one_iff.mpr hconn
  have hcount : (⊤ : SimpleGraph (Fin 2)).posEigenvalueCount = 1 := by
    rw [posEigenvalueCount_eq_card_sub_card_connectedComponent, Fintype.card_fin, hcc]
  have hpos : 0 < (⊤ : SimpleGraph (Fin 2)).posEigenvalueCount := by omega
  have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
  have hsum1 : ∑ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) = 2 := by
    rw [Fin.sum_univ_two, hdeg0, hdeg1]; norm_num
  have hsum2 : ∑ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) ^ 2 = 2 := by
    rw [Fin.sum_univ_two, hdeg0, hdeg1]; norm_num
  have hmean : (⊤ : SimpleGraph (Fin 2)).laplacianSpectralMean = 2 := by
    rw [(⊤ : SimpleGraph (Fin 2)).laplacianSpectralMean_eq_sum_degree_div hpos, hcount, hsum1]
    norm_num
  have hvar : (⊤ : SimpleGraph (Fin 2)).laplacianSpectralVariance = 0 := by
    rw [(⊤ : SimpleGraph (Fin 2)).laplacianSpectralVariance_eq_degree_formula hpos, hcount,
      hsum1, hsum2]
    norm_num
  have hstd : (⊤ : SimpleGraph (Fin 2)).laplacianSpectralStdDev = 0 := by
    rw [laplacianSpectralStdDev_def, hvar, Real.sqrt_zero]
  have hmin : (⊤ : SimpleGraph (Fin 2)).laplacianMinPosEigenvalue = 2 := by
    rw [hconn.laplacianMinPosEigenvalue_eq_algebraicConnectivity,
      algebraicConnectivity_top_fin_two]
  exact ⟨hcount, hmean, hstd, hmin⟩

/-- Concrete `[Nontrivial]` degenerate witness on the edgeless graph `⊥ : SimpleGraph (Fin 2)`:
`posEigenvalueCount = 0` and all non-harmonic spectral summaries vanish. -/
theorem laplacianMoments_bot_fin_two_witness :
    (⊥ : SimpleGraph (Fin 2)).posEigenvalueCount = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).laplacianSpectralMean = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).laplacianSpectralVariance = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).laplacianSpectralStdDev = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).laplacianMinPosEigenvalue = 0 :=
  ⟨posEigenvalueCount_bot, laplacianSpectralMean_bot, laplacianSpectralVariance_bot,
    laplacianSpectralStdDev_bot, laplacianMinPosEigenvalue_bot⟩

/-- Concrete `[Nontrivial]` positive-variance witness on the path graph `P₃` (`pathGraph 3`):
`posEigenvalueCount = 2`, `laplacianSpectralMean = 2`, `laplacianSpectralVariance = 1`, and
`laplacianSpectralStdDev = 1 > 0`. -/
theorem laplacianMoments_pathGraph_three_witness :
    (pathGraph 3).posEigenvalueCount = 2 ∧
    (pathGraph 3).laplacianSpectralMean = 2 ∧
    (pathGraph 3).laplacianSpectralVariance = 1 ∧
    (pathGraph 3).laplacianSpectralStdDev = 1 ∧
    0 < (pathGraph 3).laplacianSpectralStdDev := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hcc : Fintype.card (pathGraph 3).ConnectedComponent = 1 := by
    simpa [Nat.card_eq_fintype_card] using
      (pathGraph 3).card_connectedComponent_eq_one_iff.mpr hconn
  have hcount : (pathGraph 3).posEigenvalueCount = 2 := by
    rw [posEigenvalueCount_eq_card_sub_card_connectedComponent, Fintype.card_fin, hcc]
  have hpos : 0 < (pathGraph 3).posEigenvalueCount := by omega
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 3).degree 2 = 1 := by decide
  have hsum1 : ∑ v : Fin 3, ((pathGraph 3).degree v : ℝ) = 4 := by
    rw [Fin.sum_univ_three, hdeg0, hdeg1, hdeg2]; norm_num
  have hsum2 : ∑ v : Fin 3, ((pathGraph 3).degree v : ℝ) ^ 2 = 6 := by
    rw [Fin.sum_univ_three, hdeg0, hdeg1, hdeg2]; norm_num
  have hmean : (pathGraph 3).laplacianSpectralMean = 2 := by
    rw [(pathGraph 3).laplacianSpectralMean_eq_sum_degree_div hpos, hcount, hsum1]
    norm_num
  have hvar : (pathGraph 3).laplacianSpectralVariance = 1 := by
    rw [(pathGraph 3).laplacianSpectralVariance_eq_degree_formula hpos, hcount, hsum1, hsum2]
    norm_num
  have hstd : (pathGraph 3).laplacianSpectralStdDev = 1 := by
    rw [laplacianSpectralStdDev_def, hvar, Real.sqrt_one]
  exact ⟨hcount, hmean, hvar, hstd, by linarith⟩

end Witnesses

end SimpleGraph
