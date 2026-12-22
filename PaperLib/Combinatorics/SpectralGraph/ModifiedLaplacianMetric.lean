/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ModifiedLaplacian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Metric, Centrality, and Heat-Equation Properties of Modified Graph Laplacians

Path-product inequalities, strict diagonal dominance, the induced modified-Laplacian vertex metric
$\rho(v_i, v_j) = b_{ii} + b_{jj} - 2 b_{ij}$, vertex remoteness centrality
$r(i) = \sum_j \rho(v_i, v_j)$, and matrix exponential factorizations for the discrete heat
propagator $\exp(t L_G) = \exp(-t I) \exp(t \tilde{L}_G) = e^{-t} \exp(t \tilde{L}_G)$, proved
under standard Lean axioms.

## Main declarations

- **Path-product inequality and diagonal dominance**:
  `SimpleGraph.shiftedDoublyStochMatrix_mul_le_diag_mul`,
  `SimpleGraph.doublyStochMatrix_mul_le_diag_mul`, `SimpleGraph.shiftedDoublyStochMatrix_le_diag`,
  `SimpleGraph.doublyStochMatrix_le_diag`, `SimpleGraph.shiftedDoublyStochMatrix_lt_diag`, and
  `SimpleGraph.doublyStochMatrix_lt_diag`.
- **Modified-Laplacian vertex metric and remoteness centrality**:
  `SimpleGraph.modLapDist`, `SimpleGraph.modLapMetricSpace`, `SimpleGraph.modLapRemoteness`,
  `SimpleGraph.modLapRemoteness_eq`, `SimpleGraph.modLapRemoteness_le_iff`, and
  `SimpleGraph.isMin_modLapRemoteness_iff`.
- **Discrete heat-equation matrix exponential identities**:
  `SimpleGraph.exp_smul_lapMatrix_eq_mul_exp_modLapMatrix` and
  `SimpleGraph.exp_smul_lapMatrix_eq_smul_exp_modLapMatrix`.

## References

* Enide Andrade, Geir Dahl, *Doubly Stochastic Matrices and Modified Laplacian Matrices of
  Graphs*, arXiv:2509.18773 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix

namespace SimpleGraph

/-! ### Path-product inequality and diagonal dominance -/

section PathProductAndDiagDom

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Discrete minimum principle for `G.shiftedLapMatrix h` (`0 < h`): if `(I + h L_G) y` is
nonnegative at every vertex where `y` is strictly negative, then `y` is everywhere nonnegative. -/
private lemma nonneg_of_shiftedLapMatrix_mulVec_nonneg_of_neg {h : ℝ} (hh : 0 < h) {y : V → ℝ}
    (hy : ∀ u : V, y u < 0 → 0 ≤ (G.shiftedLapMatrix h *ᵥ y) u) :
    ∀ v : V, 0 ≤ y v := by
  intro v
  obtain ⟨m, -, hm⟩ := exists_min_image univ y ⟨v, mem_univ v⟩
  by_contra hlt
  push Not at hlt
  have hmlt : y m < 0 := (hm v (mem_univ v)).trans_lt hlt
  have hmul :
      (G.shiftedLapMatrix h *ᵥ y) m = y m + h * ∑ u ∈ G.neighborFinset m, (y m - y u) := by
    rw [shiftedLapMatrix_def, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
      G.lapMatrix_mulVec_apply' m y, smul_eq_mul]
  have hsum_nonpos : ∑ u ∈ G.neighborFinset m, (y m - y u) ≤ 0 :=
    sum_nonpos fun u _ ↦ sub_nonpos.mpr (hm u (mem_univ u))
  have hprod_nonpos : h * ∑ u ∈ G.neighborFinset m, (y m - y u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh.le hsum_nonpos
  linarith [hy m hmlt]

/-- Three-vertex path-product inequality for `G.shiftedDoublyStochMatrix h` (`0 < h`):
`B^h i j * B^h j k ≤ B^h j j * B^h i k`. -/
theorem shiftedDoublyStochMatrix_mul_le_diag_mul {h : ℝ} (hh : 0 < h) (i j k : V) :
    G.shiftedDoublyStochMatrix h i j * G.shiftedDoublyStochMatrix h j k ≤
      G.shiftedDoublyStochMatrix h j j * G.shiftedDoublyStochMatrix h i k := by
  let B := G.shiftedDoublyStochMatrix h
  have hbjj : 0 < B j j := G.shiftedDoublyStochMatrix_diag_pos hh j
  let y : V → ℝ := fun u ↦ B u k - (B j k / B j j) * B u j
  have hyj : y j = 0 := by simp [y, div_mul_cancel₀ _ hbjj.ne']
  have hy_nonneg : 0 ≤ y i := by
    refine G.nonneg_of_shiftedLapMatrix_mulVec_nonneg_of_neg hh (fun u hu ↦ ?_) i
    have huj : u ≠ j := fun h ↦ hu.ne (h ▸ hyj)
    have hcol :
        ∀ w : V, (G.shiftedLapMatrix h *ᵥ fun v ↦ B v w) u = if u = w then 1 else 0 := by
      intro w
      have hmul :
          (G.shiftedLapMatrix h *ᵥ fun v ↦ B v w) u =
            (G.shiftedLapMatrix h * G.shiftedDoublyStochMatrix h) u w := rfl
      rw [hmul, G.shiftedLapMatrix_mul_shiftedDoublyStochMatrix hh, Matrix.one_apply]
    have hLy :
        (G.shiftedLapMatrix h *ᵥ y) u =
          (if u = k then 1 else 0) - (B j k / B j j) * (if u = j then 1 else 0) := by
      change (G.shiftedLapMatrix h *ᵥ ((fun v ↦ B v k) - (B j k / B j j) • fun v ↦ B v j)) u = _
      rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol k, hcol j]
    rw [hLy]
    simp only [huj, ↓reduceIte, mul_zero, sub_zero]
    split_ifs <;> positivity
  have hmul_nonneg : 0 ≤ B j j * y i := mul_nonneg hbjj.le hy_nonneg
  have hexpand : B j j * y i = B j j * B i k - B i j * B j k := by
    dsimp [y]
    calc
      B j j * (B i k - B j k / B j j * B i j)
          = B j j * B i k - (B j k / B j j * B j j) * B i j := by ring
      _ = B j j * B i k - B i j * B j k := by rw [div_mul_cancel₀ _ hbjj.ne', mul_comm (B j k)]
  dsimp [B] at hexpand hmul_nonneg
  linarith

/-- Three-vertex path-product inequality for `G.doublyStochMatrix`:
`b_{ij} b_{jk} ≤ b_{jj} b_{ik}`. -/
theorem doublyStochMatrix_mul_le_diag_mul (i j k : V) :
    G.doublyStochMatrix i j * G.doublyStochMatrix j k ≤
      G.doublyStochMatrix j j * G.doublyStochMatrix i k := by
  rw [← shiftedDoublyStochMatrix_one]
  exact G.shiftedDoublyStochMatrix_mul_le_diag_mul zero_lt_one i j k

/-- Every entry in column `j` of `G.shiftedDoublyStochMatrix h` (`0 < h`) is bounded above by the
diagonal entry `G.shiftedDoublyStochMatrix h j j`. -/
theorem shiftedDoublyStochMatrix_le_diag {h : ℝ} (hh : 0 < h) (i j : V) :
    G.shiftedDoublyStochMatrix h i j ≤ G.shiftedDoublyStochMatrix h j j := by
  calc
    G.shiftedDoublyStochMatrix h i j
        = G.shiftedDoublyStochMatrix h i j * ∑ k : V, G.shiftedDoublyStochMatrix h j k := by
          rw [G.sum_row_shiftedDoublyStochMatrix hh j, mul_one]
    _ = ∑ k : V, G.shiftedDoublyStochMatrix h i j * G.shiftedDoublyStochMatrix h j k := by
          rw [mul_sum]
    _ ≤ ∑ k : V, G.shiftedDoublyStochMatrix h j j * G.shiftedDoublyStochMatrix h i k :=
          sum_le_sum fun k _ ↦ G.shiftedDoublyStochMatrix_mul_le_diag_mul hh i j k
    _ = G.shiftedDoublyStochMatrix h j j * ∑ k : V, G.shiftedDoublyStochMatrix h i k := by
          rw [← mul_sum]
    _ = G.shiftedDoublyStochMatrix h j j := by
          rw [G.sum_row_shiftedDoublyStochMatrix hh i, mul_one]

/-- Every entry in column `j` of `G.doublyStochMatrix` is bounded above by the diagonal entry
`G.doublyStochMatrix j j`. -/
theorem doublyStochMatrix_le_diag (i j : V) :
    G.doublyStochMatrix i j ≤ G.doublyStochMatrix j j := by
  rw [← shiftedDoublyStochMatrix_one]
  exact G.shiftedDoublyStochMatrix_le_diag zero_lt_one i j

omit G in
/-- Quadratic-form identity `(e_i - e_j)^T M (e_i - e_j) = M i i + M j j - 2 M i j` for any
symmetric matrix `M`. -/
private lemma sub_single_dotProduct_mulVec {M : Matrix V V ℝ} (hM : M.IsSymm) (i j : V) :
    (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 - Pi.single j 1)) =
      M i i + M j j - 2 * M i j := by
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, mulVec_single_one,
    mulVec_single_one, single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
  simp only [one_mul, col_apply, hM.apply i j]
  ring

/-- Every off-diagonal entry of `G.shiftedDoublyStochMatrix h` (`0 < h`) is strictly smaller than
the corresponding diagonal entry. -/
theorem shiftedDoublyStochMatrix_lt_diag {h : ℝ} (hh : 0 < h) {i j : V} (hij : i ≠ j) :
    G.shiftedDoublyStochMatrix h i j < G.shiftedDoublyStochMatrix h j j := by
  refine lt_of_le_of_ne (G.shiftedDoublyStochMatrix_le_diag hh i j) fun heq ↦ ?_
  have hsum_zero :
      ∑ k : V,
        (G.shiftedDoublyStochMatrix h j j * G.shiftedDoublyStochMatrix h i k -
          G.shiftedDoublyStochMatrix h i j * G.shiftedDoublyStochMatrix h j k) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, G.sum_row_shiftedDoublyStochMatrix hh i,
      G.sum_row_shiftedDoublyStochMatrix hh j, mul_one, mul_one, heq, sub_self]
  have hterm_zero :
      G.shiftedDoublyStochMatrix h j j * G.shiftedDoublyStochMatrix h i i -
        G.shiftedDoublyStochMatrix h i j * G.shiftedDoublyStochMatrix h j i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (G.shiftedDoublyStochMatrix_mul_le_diag_mul hh i j k)).mp
      hsum_zero i (mem_univ i)
  have hbjj : 0 < G.shiftedDoublyStochMatrix h j j := G.shiftedDoublyStochMatrix_diag_pos hh j
  have hbji : G.shiftedDoublyStochMatrix h j i = G.shiftedDoublyStochMatrix h j j :=
    (G.shiftedDoublyStochMatrix_comm hh j i).trans heq
  have hbii : G.shiftedDoublyStochMatrix h i i = G.shiftedDoublyStochMatrix h j j := by
    apply mul_left_cancel₀ hbjj.ne'
    have hprod_eq :
        G.shiftedDoublyStochMatrix h i j * G.shiftedDoublyStochMatrix h j i =
          G.shiftedDoublyStochMatrix h j j * G.shiftedDoublyStochMatrix h j j := by
      rw [heq, hbji]
    linarith
  let v : V → ℝ := Pi.single i 1 - Pi.single j 1
  have hv : v ≠ 0 := fun hv0 ↦ by
    have hvi : v i = 0 := congrFun hv0 i
    simp [v, hij] at hvi
  have hpos : 0 < star v ⬝ᵥ (G.shiftedDoublyStochMatrix h *ᵥ v) :=
    (G.posDef_shiftedDoublyStochMatrix hh).dotProduct_mulVec_pos hv
  rw [star_trivial, sub_single_dotProduct_mulVec (G.isSymm_shiftedDoublyStochMatrix hh), hbii,
    heq] at hpos
  linarith

/-- Every off-diagonal entry of `G.doublyStochMatrix` is strictly smaller than the corresponding
diagonal entry. -/
theorem doublyStochMatrix_lt_diag {i j : V} (hij : i ≠ j) :
    G.doublyStochMatrix i j < G.doublyStochMatrix j j := by
  rw [← shiftedDoublyStochMatrix_one]
  exact G.shiftedDoublyStochMatrix_lt_diag zero_lt_one hij

end PathProductAndDiagDom

/-! ### Modified-Laplacian vertex metric and remoteness centrality -/

section MetricAndRemoteness

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The modified-Laplacian vertex distance $\rho(v_i, v_j) = b_{ii} + b_{jj} - 2 b_{ij}$ derived
from `G.doublyStochMatrix`. -/
noncomputable def modLapDist (i j : V) : ℝ :=
  G.doublyStochMatrix i i + G.doublyStochMatrix j j - 2 * G.doublyStochMatrix i j

/-- Definitional formula for `SimpleGraph.modLapDist`. -/
theorem modLapDist_def (i j : V) :
    G.modLapDist i j =
      G.doublyStochMatrix i i + G.doublyStochMatrix j j - 2 * G.doublyStochMatrix i j := by rfl

/-- Zero distance on the diagonal for `SimpleGraph.modLapDist`. -/
@[simp]
theorem modLapDist_self (i : V) : G.modLapDist i i = 0 := by
  rw [modLapDist_def]
  ring

/-- Symmetry of `SimpleGraph.modLapDist`. -/
theorem modLapDist_comm (i j : V) : G.modLapDist i j = G.modLapDist j i := by
  rw [modLapDist_def, modLapDist_def, G.doublyStochMatrix_comm i j]
  ring

/-- Nonnegativity of `SimpleGraph.modLapDist`. -/
theorem modLapDist_nonneg (i j : V) : 0 ≤ G.modLapDist i j := by
  have hij_ii : G.doublyStochMatrix i j ≤ G.doublyStochMatrix i i := by
    rw [G.doublyStochMatrix_comm i j]
    exact G.doublyStochMatrix_le_diag j i
  have hij_jj : G.doublyStochMatrix i j ≤ G.doublyStochMatrix j j :=
    G.doublyStochMatrix_le_diag i j
  rw [modLapDist_def]
  linarith

/-- Identity of indiscernibles for `SimpleGraph.modLapDist`: `G.modLapDist i j = 0 ↔ i = j`. -/
theorem modLapDist_eq_zero_iff (i j : V) : G.modLapDist i j = 0 ↔ i = j := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ G.modLapDist_self i⟩
  by_contra hij
  have hlt : G.doublyStochMatrix i j < G.doublyStochMatrix j j := G.doublyStochMatrix_lt_diag hij
  have hij_ii : G.doublyStochMatrix i j ≤ G.doublyStochMatrix i i := by
    rw [G.doublyStochMatrix_comm i j]
    exact G.doublyStochMatrix_le_diag j i
  rw [modLapDist_def] at h0
  linarith

/-- Triangle inequality for `SimpleGraph.modLapDist`. -/
theorem modLapDist_triangle (i j k : V) :
    G.modLapDist i k ≤ G.modLapDist i j + G.modLapDist j k := by
  have h1 : 0 ≤ G.doublyStochMatrix j j - G.doublyStochMatrix i j :=
    sub_nonneg.mpr (G.doublyStochMatrix_le_diag i j)
  have h2 : 0 ≤ G.doublyStochMatrix j j - G.doublyStochMatrix j k := by
    rw [G.doublyStochMatrix_comm j k]
    exact sub_nonneg.mpr (G.doublyStochMatrix_le_diag k j)
  have hprod :
      0 ≤ (G.doublyStochMatrix j j - G.doublyStochMatrix i j) *
        (G.doublyStochMatrix j j - G.doublyStochMatrix j k) := mul_nonneg h1 h2
  have hpath := G.doublyStochMatrix_mul_le_diag_mul i j k
  have hbjj : 0 < G.doublyStochMatrix j j := G.doublyStochMatrix_diag_pos j
  have hfactor :
      0 ≤ G.doublyStochMatrix j j *
        (G.doublyStochMatrix j j - G.doublyStochMatrix i j -
          G.doublyStochMatrix j k + G.doublyStochMatrix i k) := by nlinarith
  have hcore :
      0 ≤ G.doublyStochMatrix j j - G.doublyStochMatrix i j -
        G.doublyStochMatrix j k + G.doublyStochMatrix i k :=
    nonneg_of_mul_nonneg_right hfactor hbjj
  simp only [modLapDist_def]
  linarith

/-- The metric space structure on `V` induced by `SimpleGraph.modLapDist`. -/
@[instance_reducible]
noncomputable def modLapMetricSpace : MetricSpace V where
  dist := G.modLapDist
  dist_self := G.modLapDist_self
  dist_comm := G.modLapDist_comm
  dist_triangle := G.modLapDist_triangle
  eq_of_dist_eq_zero h := (G.modLapDist_eq_zero_iff _ _).mp h

/-- Distance evaluation under `SimpleGraph.modLapMetricSpace` coincides with
`SimpleGraph.modLapDist`. -/
@[simp]
theorem modLapMetricSpace_dist (i j : V) :
    @Dist.dist V G.modLapMetricSpace.toDist i j = G.modLapDist i j := by rfl

/-- The modified-Laplacian remoteness $r(i) = \sum_j \rho(v_i, v_j)$ of a vertex `i : V`. -/
noncomputable def modLapRemoteness (i : V) : ℝ := ∑ j : V, G.modLapDist i j

/-- Definitional formula for `SimpleGraph.modLapRemoteness`. -/
theorem modLapRemoteness_def (i : V) : G.modLapRemoteness i = ∑ j : V, G.modLapDist i j := by rfl

/-- Explicit formula expressing `G.modLapRemoteness i` in terms of `G.doublyStochMatrix i i` and
`Matrix.trace G.doublyStochMatrix`. -/
theorem modLapRemoteness_eq (i : V) :
    G.modLapRemoteness i =
      (Fintype.card V : ℝ) * G.doublyStochMatrix i i + Matrix.trace G.doublyStochMatrix - 2 := by
  simp only [modLapRemoteness_def, modLapDist_def, sum_sub_distrib, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum, G.sum_row_doublyStochMatrix i, mul_one, trace, diag_apply]

/-- Vertex `i` has remoteness at most that of vertex `k` if and only if `b_{ii} ≤ b_{kk}`. -/
theorem modLapRemoteness_le_iff (i k : V) :
    G.modLapRemoteness i ≤ G.modLapRemoteness k ↔
      G.doublyStochMatrix i i ≤ G.doublyStochMatrix k k := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [G.modLapRemoteness_eq i, G.modLapRemoteness_eq k]
  constructor <;> intro h
  · exact le_of_mul_le_mul_left (by linarith) hcard
  · have hmul :
        (Fintype.card V : ℝ) * G.doublyStochMatrix i i ≤
          (Fintype.card V : ℝ) * G.doublyStochMatrix k k :=
      mul_le_mul_of_nonneg_left h hcard.le
    linarith

/-- Vertex `i` minimizes modified-Laplacian remoteness over `V` if and only if it minimizes the
diagonal entry `G.doublyStochMatrix k k` over `V`. -/
theorem isMin_modLapRemoteness_iff (i : V) :
    (∀ k : V, G.modLapRemoteness i ≤ G.modLapRemoteness k) ↔
      ∀ k : V, G.doublyStochMatrix i i ≤ G.doublyStochMatrix k k :=
  forall_congr' fun k ↦ G.modLapRemoteness_le_iff i k

end MetricAndRemoteness

/-! ### Discrete heat equation and matrix exponential identities -/

section HeatEquation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Matrix exponential factorization for the discrete heat propagator:
$\exp(t L_G) = \exp(-t I) \exp(t \tilde{L}_G)$. -/
theorem exp_smul_lapMatrix_eq_mul_exp_modLapMatrix (t : ℝ) :
    NormedSpace.exp (t • G.lapMatrix ℝ) =
      NormedSpace.exp ((-t) • (1 : Matrix V V ℝ)) * NormedSpace.exp (t • G.modLapMatrix) := by
  have hsplit : t • G.lapMatrix ℝ = (-t) • (1 : Matrix V V ℝ) + t • G.modLapMatrix := by
    ext i j
    simp only [modLapMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-t) • (1 : Matrix V V ℝ)) (t • G.modLapMatrix) :=
    (Commute.one_left (t • G.modLapMatrix)).smul_left (-t)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]

/-- Scalar-exponential scaling identity for the discrete heat propagator:
$\exp(t L_G) = e^{-t} \exp(t \tilde{L}_G)$. -/
theorem exp_smul_lapMatrix_eq_smul_exp_modLapMatrix (t : ℝ) :
    NormedSpace.exp (t • G.lapMatrix ℝ) = Real.exp (-t) • NormedSpace.exp (t • G.modLapMatrix) := by
  have hexp_diag :
      NormedSpace.exp ((-t) • (1 : Matrix V V ℝ)) = Real.exp (-t) • (1 : Matrix V V ℝ) := by
    have hdiag : ∀ c : ℝ, c • (1 : Matrix V V ℝ) = diagonal fun _ : V ↦ c := by
      intro c
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [Matrix.one_apply_ne hij, diagonal_apply_ne _ hij]
    rw [hdiag (-t), hdiag (Real.exp (-t)), Matrix.exp_diagonal]
    congr 1
    ext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [G.exp_smul_lapMatrix_eq_mul_exp_modLapMatrix t, hexp_diag, smul_mul_assoc, one_mul]

end HeatEquation

end SimpleGraph
