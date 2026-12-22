module

public import PaperLib.Statistics.TwoSampleTest.GraphAsymptotic

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Double-Centered Graph Matrix Transfer and Triangular-Truncation Bounds

Finite-sample and asymptotic transfer bounds for double-centered hollow weight matrices
$\widehat{\mathbf{W}}$ and strictly upper-triangular projections $L = \mathrm{triu}(\mathbf{A})$
in two-sample permutation graph tests:
1. **Double-centering residual entry and Frobenius bounds**: uniform entrywise bound
   $|\widehat{W}_{ij} - W_{ij}| \le 5 \max_r |W_{r\cdot}| / (N - 2)$
   (`abs_graphDoubleCenteredMatrix_sub_le`), Frobenius residual bound
   $\|\widehat{\mathbf{W}} - \mathbf{W}\|_{\mathrm{F}}^2 \le 75 (\max_r |W_{r\cdot}|)^2$
   (`graphWeightSum2_doubleCenteredMatrix_sub_le`), and transfer of the edge fourth-moment and
   two-path hub conditions to $\widehat{\mathbf{W}}$
   (`tendsto_graphEdgeFourthMomentSum_doubleCentered`, `tendsto_twoPath_doubleCentered`).
2. **Trace-4, Frobenius submultiplicativity, and four-cycle transfer**: Frobenius
   submultiplicativity `graphWeightSum2_mul_le`, Minkowski triangle inequality
   `sqrt_graphWeightSum2_add_le`, the symmetric hollow trace-4 decomposition
   `graphWeightSum2_sq_le_graphFourCycleSum_add`, and asymptotic vanishing of
   $\|\widehat{\mathbf{W}}^2\|_{\mathrm{F}}^2$ (`tendsto_graphWeightSum2_doubleCentered_sq`).
3. **Elementary $S_4$ triangular-truncation bound**: strictly upper-triangular truncation
   `graphUpperTri`, entrywise inner-product formula `graphUpperTri_mul_transpose_apply`, the
   Schatten-4 / trace-4 bound
   $\|L L^{\mathsf{T}}\|_{\mathrm{F}}^2 \le 13 \|\mathbf{A}^2\|_{\mathrm{F}}^2$
   (`graphWeightSum2_upperTri_mul_transpose_le`), and asymptotic transfer to
   $\widehat{\mathbf{W}}$ (`tendsto_upperTri_mul_transpose_doubleCentered`).

## Main declarations

- `ProbabilityTheory.abs_graphDoubleCenteredMatrix_sub_le`,
  `ProbabilityTheory.graphWeightSum2_doubleCenteredMatrix_sub_le`,
  `ProbabilityTheory.tendsto_graphEdgeFourthMomentSum_doubleCentered`,
  `ProbabilityTheory.tendsto_twoPath_doubleCentered`.
- `ProbabilityTheory.graphWeightSum2_mul_le`,
  `ProbabilityTheory.sqrt_graphWeightSum2_add_le`,
  `ProbabilityTheory.graphWeightSum2_sq_le_graphFourCycleSum_add`,
  `ProbabilityTheory.tendsto_graphWeightSum2_doubleCentered_sq`.
- `ProbabilityTheory.graphUpperTri`,
  `ProbabilityTheory.graphUpperTri_def`,
  `ProbabilityTheory.graphUpperTri_apply`,
  `ProbabilityTheory.graphUpperTri_mul_transpose_apply`,
  `ProbabilityTheory.graphWeightSum2_upperTri_mul_transpose_le`,
  `ProbabilityTheory.tendsto_upperTri_mul_transpose_doubleCentered`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Double-Centering Residual Entry and Frobenius Bounds -/

section DoubleCenteringResidual

private lemma abs_graphCenteredRowVec_le_two_mul {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) :
    |graphCenteredRowVec W i| ≤ 2 * graphMaxAbsRowSum W := by
  rw [graphCenteredRowVec_apply]
  refine (abs_sub _ _).trans ?_
  have hrow : |graphRowSum W i| ≤ graphMaxAbsRowSum W :=
    abs_graphRowSum_le_graphMaxAbsRowSum W i
  have hsum : |graphWeightSum1 W / (N : ℝ)| ≤ graphMaxAbsRowSum W := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp [graphMaxAbsRowSum_nonneg]
    · have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      exact (div_le_div_of_nonneg_right (abs_graphWeightSum1_le_mul_graphMaxAbsRowSum W)
        hN.le).trans_eq (by rw [mul_div_cancel_left₀ _ hN.ne'])
  linarith

/-- Uniform entrywise bound on the double-centering residual
$|\widehat{W}_{ij} - W_{ij}| \le 5 \max_r |W_{r\cdot}| / (N - 2)$ for $N \ge 3$ and hollow `W`. -/
theorem abs_graphDoubleCenteredMatrix_sub_le {N : ℕ} (hN : 3 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) (i j : Fin N) :
    |graphDoubleCenteredMatrix W i j - W i j| ≤
      5 * graphMaxAbsRowSum W / ((N : ℝ) - 2) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hM_nn : 0 ≤ graphMaxAbsRowSum W := graphMaxAbsRowSum_nonneg W
  by_cases hij : i = j
  · subst hij
    rw [graphDoubleCenteredMatrix_apply_self, hW i, sub_self, abs_zero]
    positivity
  · rw [graphDoubleCenteredMatrix_apply_of_ne W hij]
    have heq : W i j - graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1)) -
        (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2) - W i j =
        -(graphWeightSum1 W / ((N : ℝ) * ((N : ℝ) - 1))) -
          (graphCenteredRowVec W i + graphCenteredRowVec W j) / ((N : ℝ) - 2) := by ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * ((N : ℝ) - 1)),
      abs_of_nonneg hN2_pos.le]
    have h1 : |graphWeightSum1 W| / ((N : ℝ) * ((N : ℝ) - 1)) ≤
        graphMaxAbsRowSum W / ((N : ℝ) - 2) := by
      have h1a : |graphWeightSum1 W| / ((N : ℝ) * ((N : ℝ) - 1)) ≤
          ((N : ℝ) * graphMaxAbsRowSum W) / ((N : ℝ) * ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (abs_graphWeightSum1_le_mul_graphMaxAbsRowSum W) (by positivity)
      have h1b : ((N : ℝ) * graphMaxAbsRowSum W) / ((N : ℝ) * ((N : ℝ) - 1)) =
          graphMaxAbsRowSum W / ((N : ℝ) - 1) := by field_simp [hN_pos.ne']
      have h1c : graphMaxAbsRowSum W / ((N : ℝ) - 1) ≤ graphMaxAbsRowSum W / ((N : ℝ) - 2) :=
        div_le_div_of_nonneg_left hM_nn hN2_pos (by linarith)
      exact h1a.trans (h1b.le.trans h1c)
    have h2 : |graphCenteredRowVec W i + graphCenteredRowVec W j| / ((N : ℝ) - 2) ≤
        4 * graphMaxAbsRowSum W / ((N : ℝ) - 2) := by
      refine div_le_div_of_nonneg_right ?_ hN2_pos.le
      refine (abs_add_le _ _).trans ?_
      linarith [abs_graphCenteredRowVec_le_two_mul W i, abs_graphCenteredRowVec_le_two_mul W j]
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- Frobenius bound on the double-centering residual matrix
$\|\widehat{\mathbf{W}} - \mathbf{W}\|_{\mathrm{F}}^2 \le 75 (\max_r |W_{r\cdot}|)^2$
for $N \ge 4$ and hollow `W`. -/
theorem graphWeightSum2_doubleCenteredMatrix_sub_le {N : ℕ} (hN : 4 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsHollowMatrix W) :
    graphWeightSum2 (graphDoubleCenteredMatrix W - W) (graphDoubleCenteredMatrix W - W) ≤
      75 * (graphMaxAbsRowSum W) ^ 2 := by
  have hN3 : 3 ≤ N := by omega
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hR_diag (i : Fin N) : (graphDoubleCenteredMatrix W - W) i i = 0 := by
    simp [Matrix.sub_apply, hW i]
  have hR_sq (i j : Fin N) : ((graphDoubleCenteredMatrix W - W) i j) ^ 2 ≤
      (5 * graphMaxAbsRowSum W / ((N : ℝ) - 2)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Matrix.sub_apply] using abs_graphDoubleCenteredMatrix_sub_le hN3 hW i j) 2
  rw [graphWeightSum2_def]
  have hrow_le (i : Fin N) :
      (∑ j : Fin N, (graphDoubleCenteredMatrix W - W) i j *
        (graphDoubleCenteredMatrix W - W) i j) ≤
        ((N : ℝ) - 1) * (5 * graphMaxAbsRowSum W / ((N : ℝ) - 2)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hR_diag i, mul_zero, zero_add]
    have hsum : (∑ j ∈ Finset.univ.erase i, (graphDoubleCenteredMatrix W - W) i j *
          (graphDoubleCenteredMatrix W - W) i j) ≤
        ∑ _j ∈ Finset.univ.erase i, (5 * graphMaxAbsRowSum W / ((N : ℝ) - 2)) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by rw [← sq]; exact hR_sq i j
    refine hsum.trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have htot : (∑ i : Fin N, ∑ j : Fin N, (graphDoubleCenteredMatrix W - W) i j *
        (graphDoubleCenteredMatrix W - W) i j) ≤
      (N : ℝ) * (((N : ℝ) - 1) * (5 * graphMaxAbsRowSum W / ((N : ℝ) - 2)) ^ 2) := by
    refine (Finset.sum_le_sum fun i _ ↦ hrow_le i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine htot.trans ?_
  have hratio : (N : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) - 2) ^ 2 ≤ 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hN2_pos)]
    nlinarith
  have hM2 : 0 ≤ (graphMaxAbsRowSum W) ^ 2 := sq_nonneg _
  calc
    (N : ℝ) * (((N : ℝ) - 1) * (5 * graphMaxAbsRowSum W / ((N : ℝ) - 2)) ^ 2)
        = 25 * ((N : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) - 2) ^ 2) * (graphMaxAbsRowSum W) ^ 2 := by
          field_simp [hN2_pos.ne']; ring
    _ ≤ 25 * 3 * (graphMaxAbsRowSum W) ^ 2 := by gcongr
    _ = 75 * (graphMaxAbsRowSum W) ^ 2 := by ring

private lemma graphEdgeFourthMomentSum_le_sq_graphWeightSum2 {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℝ) :
    graphEdgeFourthMomentSum R ≤ (graphWeightSum2 R R) ^ 2 := by
  rw [graphEdgeFourthMomentSum_def, graphWeightSum2_def]
  have hrow_nn (i : Fin N) : 0 ≤ ∑ j : Fin N, (R i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot_eq : (∑ i : Fin N, ∑ j : Fin N, R i j * R i j) =
      ∑ i : Fin N, ∑ j : Fin N, (R i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htot_eq, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_left ?_ (hrow_nn i)
  exact Finset.single_le_sum (fun j _ ↦ hrow_nn j) (Finset.mem_univ i)

/-- Transfer of the edge fourth-moment condition `graphEdgeFourthMomentSum (W k) → 0` to
the double-centered matrix `graphDoubleCenteredMatrix (W k)` when `graphMaxAbsRowSum (W k) → 0`. -/
theorem tendsto_graphEdgeFourthMomentSum_doubleCentered {N : ℕ → ℕ}
    (hN_top : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ} (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hCond1 : Tendsto (fun k ↦ graphEdgeFourthMomentSum (W k)) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxAbsRowSum (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphEdgeFourthMomentSum (graphDoubleCenteredMatrix (W k)))
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ k in atTop,
      graphEdgeFourthMomentSum (graphDoubleCenteredMatrix (W k)) ≤
        8 * graphEdgeFourthMomentSum (W k) + 8 * (75 * (graphMaxAbsRowSum (W k)) ^ 2) ^ 2 := by
    filter_upwards [hN_top.eventually_ge_atTop 4] with k hk
    let R := graphDoubleCenteredMatrix (W k) - W k
    have hsplit : graphEdgeFourthMomentSum (graphDoubleCenteredMatrix (W k)) ≤
        8 * graphEdgeFourthMomentSum (W k) + 8 * graphEdgeFourthMomentSum R := by
      simp only [graphEdgeFourthMomentSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrow_le : (∑ j : Fin (N k), (graphDoubleCenteredMatrix (W k) i j) ^ 2) ≤
          2 * (∑ j : Fin (N k), (W k i j) ^ 2) + 2 * (∑ j : Fin (N k), (R i j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hW_eq : graphDoubleCenteredMatrix (W k) i j = W k i j + R i j := by
          simp [R, Matrix.sub_apply]
        rw [hW_eq]
        nlinarith [sq_nonneg (W k i j - R i j)]
      have hrow_nn : 0 ≤ ∑ j : Fin (N k), (graphDoubleCenteredMatrix (W k) i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hp : (∑ j : Fin (N k), (graphDoubleCenteredMatrix (W k) i j) ^ 2) ^ 2 ≤
          (2 * (∑ j : Fin (N k), (W k i j) ^ 2) + 2 * (∑ j : Fin (N k), (R i j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hrow_nn hrow_le 2
      nlinarith [sq_nonneg ((∑ j : Fin (N k), (W k i j) ^ 2) - (∑ j : Fin (N k), (R i j) ^ 2))]
    have hR4 : graphEdgeFourthMomentSum R ≤ (75 * (graphMaxAbsRowSum (W k)) ^ 2) ^ 2 :=
      (graphEdgeFourthMomentSum_le_sq_graphWeightSum2 R).trans
        (pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          (graphWeightSum2_doubleCenteredMatrix_sub_le hk (hW_hollow k)) 2)
    linarith
  have hlim : Tendsto (fun k ↦
      8 * graphEdgeFourthMomentSum (W k) + 8 * (75 * (graphMaxAbsRowSum (W k)) ^ 2) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 8 * graphEdgeFourthMomentSum (W k)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hCond1
    have h2 : Tendsto (fun k ↦ 8 * (75 * (graphMaxAbsRowSum (W k)) ^ 2) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hCond3.pow 2)).pow 2)
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun k ↦ graphEdgeFourthMomentSum_nonneg _) hbound

private lemma sum_abs_twoPath_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) :
    (∑ l : Fin N, ∑ i : Fin N, ∑ j : Fin N, |A i l| * |B j l| * |g i| * |g j|) ≤
      (∑ i : Fin N, (g i) ^ 2) * √(graphWeightSum2 A A) * √(graphWeightSum2 B B) := by
  have hfac : (∑ l : Fin N, ∑ i : Fin N, ∑ j : Fin N, |A i l| * |B j l| * |g i| * |g j|) =
      ∑ l : Fin N, (∑ i : Fin N, |A i l| * |g i|) * (∑ j : Fin N, |B j l| * |g j|) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfac]
  have hsum_nn : 0 ≤ ∑ l : Fin N,
      (∑ i : Fin N, |A i l| * |g i|) * (∑ j : Fin N, |B j l| * |g j|) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs_col (M : Matrix (Fin N) (Fin N) ℝ) :
      (∑ l : Fin N, (∑ i : Fin N, |M i l| * |g i|) ^ 2) ≤
        graphWeightSum2 M M * (∑ i : Fin N, (g i) ^ 2) := by
    have hstep (l : Fin N) : (∑ i : Fin N, |M i l| * |g i|) ^ 2 ≤
        (∑ i : Fin N, (M i l) ^ 2) * (∑ i : Fin N, (g i) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |M i l|) (fun i ↦ |g i|)
      simpa only [sq_abs] using h
    calc
      (∑ l : Fin N, (∑ i : Fin N, |M i l| * |g i|) ^ 2)
          ≤ ∑ l : Fin N, (∑ i : Fin N, (M i l) ^ 2) * (∑ i : Fin N, (g i) ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ hstep l
      _ = (∑ l : Fin N, ∑ i : Fin N, (M i l) ^ 2) * (∑ i : Fin N, (g i) ^ 2) := by
            rw [Finset.sum_mul]
      _ = graphWeightSum2 M M * (∑ i : Fin N, (g i) ^ 2) := by
            rw [graphWeightSum2_def, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            ring
  have hW_nn (M : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ graphWeightSum2 M M := by
    rw [graphWeightSum2_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hg_nn : 0 ≤ ∑ i : Fin N, (g i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ l : Fin N, (∑ i : Fin N, |A i l| * |g i|) * (∑ j : Fin N, |B j l| * |g j|)) ^ 2 ≤
      ((∑ i : Fin N, (g i) ^ 2) * √(graphWeightSum2 A A) * √(graphWeightSum2 B B)) ^ 2 := by
    have houter := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun l ↦ ∑ i : Fin N, |A i l| * |g i|) (fun l ↦ ∑ j : Fin N, |B j l| * |g j|)
    have hprod := mul_le_mul (hcs_col A) (hcs_col B)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (hW_nn A) hg_nn)
    refine houter.trans (hprod.trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (hW_nn A), Real.sq_sqrt (hW_nn B)]
    ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Transfer of the weighted two-path hub sum condition to `graphDoubleCenteredMatrix (W k)`
under bounded Frobenius norm `graphWeightSum2 (W k) (W k)` and vanishing `graphMaxAbsRowSum`. -/
theorem tendsto_twoPath_doubleCentered {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ} (hW_hollow : ∀ k, IsHollowMatrix (W k))
    {g : (k : ℕ) → Fin (N k) → ℝ}
    (hg_bdd : ∃ Cg : ℝ, 0 < Cg ∧ ∀ k, (∑ i : Fin (N k), (g k i) ^ 2) ≤ Cg)
    (hW2_bdd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k, graphWeightSum2 (W k) (W k) ≤ C₀)
    (hCond3 : Tendsto (fun k ↦ graphMaxAbsRowSum (W k)) atTop (𝓝 0))
    (hCond4 : Tendsto (fun k ↦ ∑ l : Fin (N k), ∑ i : Fin (N k),
      ∑ j ∈ Finset.univ.erase i, |W k i l * W k j l| * |g k i| * |g k j|) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ l : Fin (N k), ∑ i : Fin (N k),
      ∑ j ∈ Finset.univ.erase i,
        |graphDoubleCenteredMatrix (W k) i l * graphDoubleCenteredMatrix (W k) j l| *
          |g k i| * |g k j|) atTop (𝓝 0) := by
  rcases hg_bdd with ⟨Cg, hCg_pos, hg_le⟩
  rcases hW2_bdd with ⟨C₀, hC₀_pos, hW2_le⟩
  have hW_nn (k : ℕ) : 0 ≤ graphWeightSum2 (W k) (W k) := by
    rw [graphWeightSum2_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hbound : ∀ᶠ k in atTop,
      (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |graphDoubleCenteredMatrix (W k) i l * graphDoubleCenteredMatrix (W k) j l| *
          |g k i| * |g k j|) ≤
      (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |W k i l * W k j l| * |g k i| * |g k j|) +
        2 * Cg * √C₀ * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) +
        Cg * (75 * (graphMaxAbsRowSum (W k)) ^ 2) := by
    filter_upwards [hN_top.eventually_ge_atTop 4] with k hk
    let R := graphDoubleCenteredMatrix (W k) - W k
    have hpoint (l i j : Fin (N k)) :
        |graphDoubleCenteredMatrix (W k) i l * graphDoubleCenteredMatrix (W k) j l| *
            |g k i| * |g k j| ≤
          |W k i l * W k j l| * |g k i| * |g k j| +
            |W k i l| * |R j l| * |g k i| * |g k j| +
            |R i l| * |W k j l| * |g k i| * |g k j| +
            |R i l| * |R j l| * |g k i| * |g k j| := by
      have h1 : |graphDoubleCenteredMatrix (W k) i l| ≤ |W k i l| + |R i l| := by
        simpa [R, Matrix.sub_apply] using abs_add_le (W k i l) (R i l)
      have h2 : |graphDoubleCenteredMatrix (W k) j l| ≤ |W k j l| + |R j l| := by
        simpa [R, Matrix.sub_apply] using abs_add_le (W k j l) (R j l)
      rw [abs_mul, abs_mul (W k i l) (W k j l)]
      have hmul : |graphDoubleCenteredMatrix (W k) i l| *
            |graphDoubleCenteredMatrix (W k) j l| ≤
          (|W k i l| + |R i l|) * (|W k j l| + |R j l|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hprod : |graphDoubleCenteredMatrix (W k) i l| *
            |graphDoubleCenteredMatrix (W k) j l| * |g k i| * |g k j| ≤
          (|W k i l| + |R i l|) * (|W k j l| + |R j l|) * |g k i| * |g k j| := by
        gcongr
      linarith
    have hsum_erase_le (A B : Matrix (Fin (N k)) (Fin (N k)) ℝ) :
        (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |A i l| * |B j l| * |g k i| * |g k j|) ≤
        ∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j : Fin (N k),
          |A i l| * |B j l| * |g k i| * |g k j| :=
      Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
    have hsplit_sum :
        (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |graphDoubleCenteredMatrix (W k) i l * graphDoubleCenteredMatrix (W k) j l| *
            |g k i| * |g k j|) ≤
        (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |W k i l * W k j l| * |g k i| * |g k j|) +
        (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |W k i l| * |R j l| * |g k i| * |g k j|) +
        (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |R i l| * |W k j l| * |g k i| * |g k j|) +
        (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |R i l| * |R j l| * |g k i| * |g k j|) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ hpoint l i j
    have hR_le : graphWeightSum2 R R ≤ 75 * (graphMaxAbsRowSum (W k)) ^ 2 :=
      graphWeightSum2_doubleCenteredMatrix_sub_le hk (hW_hollow k)
    have hR_nn : 0 ≤ graphWeightSum2 R R := by
      rw [graphWeightSum2_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hWR : (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |W k i l| * |R j l| * |g k i| * |g k j|) ≤
        Cg * √C₀ * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) := by
      refine (hsum_erase_le (W k) R).trans ((sum_abs_twoPath_le (W k) R (g k)).trans ?_)
      have h1 : (∑ i : Fin (N k), (g k i) ^ 2) * √(graphWeightSum2 (W k) (W k)) ≤ Cg * √C₀ :=
        mul_le_mul (hg_le k) (Real.sqrt_le_sqrt (hW2_le k)) (Real.sqrt_nonneg _) hCg_pos.le
      exact mul_le_mul h1 (Real.sqrt_le_sqrt hR_le) (Real.sqrt_nonneg _) (by positivity)
    have hRW : (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |R i l| * |W k j l| * |g k i| * |g k j|) ≤
        Cg * √C₀ * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) := by
      refine (hsum_erase_le R (W k)).trans ((sum_abs_twoPath_le R (W k) (g k)).trans ?_)
      have h1 : (∑ i : Fin (N k), (g k i) ^ 2) * √(graphWeightSum2 R R) ≤
          Cg * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) :=
        mul_le_mul (hg_le k) (Real.sqrt_le_sqrt hR_le) (Real.sqrt_nonneg _) hCg_pos.le
      have h2 : Cg * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) * √(graphWeightSum2 (W k) (W k)) ≤
          Cg * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) * √C₀ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hW2_le k)) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans (h2.trans_eq (by ring))
    have hRR : (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |R i l| * |R j l| * |g k i| * |g k j|) ≤
        Cg * (75 * (graphMaxAbsRowSum (W k)) ^ 2) := by
      refine (hsum_erase_le R R).trans ((sum_abs_twoPath_le R R (g k)).trans ?_)
      have hsq : √(graphWeightSum2 R R) * √(graphWeightSum2 R R) = graphWeightSum2 R R :=
        Real.mul_self_sqrt hR_nn
      calc
        (∑ i : Fin (N k), (g k i) ^ 2) * √(graphWeightSum2 R R) * √(graphWeightSum2 R R)
            = (∑ i : Fin (N k), (g k i) ^ 2) * (√(graphWeightSum2 R R) * √(graphWeightSum2 R R)) :=
              mul_assoc _ _ _
        _ = (∑ i : Fin (N k), (g k i) ^ 2) * graphWeightSum2 R R := by rw [hsq]
        _ ≤ Cg * (75 * (graphMaxAbsRowSum (W k)) ^ 2) :=
              mul_le_mul (hg_le k) hR_le hR_nn hCg_pos.le
    linarith
  have hlim : Tendsto (fun k ↦
      (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
        |W k i l * W k j l| * |g k i| * |g k j|) +
        2 * Cg * √C₀ * √(75 * (graphMaxAbsRowSum (W k)) ^ 2) +
        Cg * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) atTop (𝓝 0) := by
    have hM2 : Tendsto (fun k ↦ 75 * (graphMaxAbsRowSum (W k)) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hCond3.pow 2)
    have hsqrt : Tendsto (fun k ↦ √(75 * (graphMaxAbsRowSum (W k)) ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hM2
      rwa [Real.sqrt_zero] at h
    have hterm1 : Tendsto (fun k ↦ 2 * Cg * √C₀ * √(75 * (graphMaxAbsRowSum (W k)) ^ 2))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsqrt
    have hterm2 : Tendsto (fun k ↦ Cg * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hM2
    simpa using (hCond4.add hterm1).add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun k ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity) hbound

end DoubleCenteringResidual

/-! ### 2. Trace-4, Frobenius Submultiplicativity, and Four-Cycle Transfer -/

section TraceFourAndCycleTransfer

private lemma graphWeightSum2_self_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ graphWeightSum2 A A := by
  rw [graphWeightSum2_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma graphWeightSum2_transpose_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 A.transpose A.transpose = graphWeightSum2 A A := by
  simp only [graphWeightSum2_def, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma abs_graphWeightSum2_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    |graphWeightSum2 A B| ≤ √(graphWeightSum2 A A) * √(graphWeightSum2 B B) := by
  have hcs : (graphWeightSum2 A B) ^ 2 ≤ graphWeightSum2 A A * graphWeightSum2 B B := by
    simp only [graphWeightSum2_def, ← Fintype.sum_prod_type']
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin N × Fin N ↦ A p.1 p.2) (fun p : Fin N × Fin N ↦ B p.1 p.2)
  rw [← Real.sqrt_mul (graphWeightSum2_self_nonneg A)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hcs.trans_eq (Real.sq_sqrt
    (mul_nonneg (graphWeightSum2_self_nonneg A) (graphWeightSum2_self_nonneg B))).symm)
    (Real.sqrt_nonneg _))

/-- Submultiplicativity of the squared Frobenius norm:
$\|\mathbf{A}\mathbf{B}\|_{\mathrm{F}}^2 \le
\|\mathbf{A}\|_{\mathrm{F}}^2 \|\mathbf{B}\|_{\mathrm{F}}^2$. -/
theorem graphWeightSum2_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 (A * B) (A * B) ≤ graphWeightSum2 A A * graphWeightSum2 B B := by
  rw [graphWeightSum2_def]
  have hstep (i j : Fin N) : (A * B) i j * (A * B) i j ≤
      (∑ k : Fin N, A i k * A i k) * (∑ k : Fin N, B k j * B k j) := by
    rw [← sq, Matrix.mul_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    refine hcs.trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    (∑ i : Fin N, ∑ j : Fin N, (A * B) i j * (A * B) i j)
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            (∑ k : Fin N, A i k * A i k) * (∑ k : Fin N, B k j * B k j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hstep i j
    _ = (∑ i : Fin N, ∑ k : Fin N, A i k * A i k) *
          (∑ j : Fin N, ∑ k : Fin N, B k j * B k j) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = graphWeightSum2 A A * graphWeightSum2 B B := by
          rw [graphWeightSum2_def, graphWeightSum2_def]
          congr 1
          exact Finset.sum_comm

/-- Frobenius norm triangle inequality
$\|\mathbf{A} + \mathbf{B}\|_{\mathrm{F}} \le
\|\mathbf{A}\|_{\mathrm{F}} + \|\mathbf{B}\|_{\mathrm{F}}$. -/
theorem sqrt_graphWeightSum2_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    √(graphWeightSum2 (A + B) (A + B)) ≤ √(graphWeightSum2 A A) + √(graphWeightSum2 B B) := by
  have hexp : graphWeightSum2 (A + B) (A + B) =
      graphWeightSum2 A A + 2 * graphWeightSum2 A B + graphWeightSum2 B B := by
    simp only [graphWeightSum2_def, Matrix.add_apply]
    have hpt (i j : Fin N) : (A i j + B i j) * (A i j + B i j) =
        A i j * A i j + 2 * (A i j * B i j) + B i j * B i j := by ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : graphWeightSum2 (A + B) (A + B) ≤
      (√(graphWeightSum2 A A) + √(graphWeightSum2 B B)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (graphWeightSum2_self_nonneg A),
      Real.sq_sqrt (graphWeightSum2_self_nonneg B)]
    have hcs : graphWeightSum2 A B ≤ √(graphWeightSum2 A A) * √(graphWeightSum2 B B) :=
      (le_abs_self _).trans (abs_graphWeightSum2_le A B)
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

/-- For symmetric hollow `A`, $\|\mathbf{A}^2\|_{\mathrm{F}}^2$ is bounded by the four-cycle sum
plus twice the edge fourth-moment sum. -/
theorem graphWeightSum2_sq_le_graphFourCycleSum_add {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_symm : A.IsSymm) (hA_hollow : IsHollowMatrix A) :
    graphWeightSum2 (A * A) (A * A) ≤ graphFourCycleSum A + 2 * graphEdgeFourthMomentSum A := by
  have hlhs : graphWeightSum2 (A * A) (A * A) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, ∑ l : Fin N, A j i * A i r * A j l * A r l := by
    rw [graphWeightSum2_def]
    calc
      (∑ j : Fin N, ∑ r : Fin N, (A * A) j r * (A * A) j r)
          = ∑ j : Fin N, ∑ r : Fin N, (∑ i : Fin N, A j i * A i r) *
              (∑ l : Fin N, A j l * A l r) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Matrix.mul_apply]
      _ = ∑ j : Fin N, ∑ r : Fin N, ∑ i : Fin N, ∑ l : Fin N,
            A j i * A i r * A j l * A r l := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hA_symm.apply l r]
            ring
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, ∑ l : Fin N,
            A j i * A i r * A j l * A r l := by
            have hswap : (∑ j : Fin N, ∑ r : Fin N, ∑ i : Fin N, ∑ l : Fin N,
                  A j i * A i r * A j l * A r l) =
                ∑ j : Fin N, ∑ i : Fin N, ∑ r : Fin N, ∑ l : Fin N,
                  A j i * A i r * A j l * A r l :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
            rw [hswap, Finset.sum_comm]
  have h1 : (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 * ∑ l : Fin N, (A j l) ^ 2) =
      graphEdgeFourthMomentSum A := by
    rw [graphEdgeFourthMomentSum_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA_symm.apply i j]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 * ∑ r : Fin N, (A i r) ^ 2) =
      graphEdgeFourthMomentSum A := by
    rw [graphEdgeFourthMomentSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, sq]
  rw [hlhs, graphFourCycleSum_def, two_mul]
  nth_rw 1 [← h1]
  rw [← h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [hA_hollow i]
  · let S := (Finset.univ.erase i).erase j
    have hsplit (f : Fin N → ℝ) : (∑ x : Fin N, f x) = f i + f j + ∑ x ∈ S, f x := by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      ring
    have hr_i : (∑ l : Fin N, A j i * A i i * A j l * A i l) = 0 := by
      simp [hA_hollow i]
    have hl_j (r : Fin N) : A j i * A i r * A j j * A r j = 0 := by
      simp [hA_hollow j]
    have hsplit_r :
        (∑ r : Fin N, ∑ l : Fin N, A j i * A i r * A j l * A r l) =
          (∑ l : Fin N, A j i * A i j * A j l * A j l) +
            ∑ r ∈ S, ∑ l : Fin N, A j i * A i r * A j l * A r l := by
      rw [hsplit (fun r ↦ ∑ l : Fin N, A j i * A i r * A j l * A r l), hr_i, zero_add]
    have hfirst : (∑ l : Fin N, A j i * A i j * A j l * A j l) =
        (A i j) ^ 2 * ∑ l : Fin N, (A j l) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hA_symm.apply j i]
      ring
    have hsecond : (∑ r ∈ S, ∑ l : Fin N, A j i * A i r * A j l * A r l) ≤
        ((A i j) ^ 2 * ∑ r : Fin N, (A i r) ^ 2) +
          ∑ r ∈ S, ∑ l ∈ S, A j i * A i r * A j l * A r l := by
      have hterm (r : Fin N) :
          (∑ l : Fin N, A j i * A i r * A j l * A r l) =
            (A i j) ^ 2 * (A i r) ^ 2 + ∑ l ∈ S, A j i * A i r * A j l * A r l := by
        rw [hsplit (fun l ↦ A j i * A i r * A j l * A r l), hl_j r, add_zero]
        have heq : A j i * A i r * A j i * A r i = (A i j) ^ 2 * (A i r) ^ 2 := by
          rw [hA_symm.apply j i, hA_symm.apply r i]
          ring
        rw [heq]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib]
      refine add_le_add ?_ le_rfl
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans (Finset.erase_subset _ _)
        (Finset.erase_subset _ _)) fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [hsplit_r, hfirst, hsecond]

/-- Asymptotic transfer of the squared Frobenius norm $\|\widehat{\mathbf{W}}_k^2\|_{\mathrm{F}}^2
\to 0$ from `graphEdgeFourthMomentSum`, `graphMaxAbsRowSum`, and `graphFourCycleSum`. -/
theorem tendsto_graphWeightSum2_doubleCentered_sq {N : ℕ → ℕ}
    (hN_top : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hW2_bdd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k, graphWeightSum2 (W k) (W k) ≤ C₀)
    (hCond1 : Tendsto (fun k ↦ graphEdgeFourthMomentSum (W k)) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxAbsRowSum (W k)) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦ graphFourCycleSum (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphWeightSum2
      (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))
      (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))) atTop (𝓝 0) := by
  rcases hW2_bdd with ⟨C₀, hC₀_pos, hW2_le⟩
  have hsqrt_bound : ∀ᶠ k in atTop,
      √(graphWeightSum2
        (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))
        (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))) ≤
      √(graphFourCycleSum (W k) + 2 * graphEdgeFourthMomentSum (W k)) +
        2 * √(C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) +
        75 * (graphMaxAbsRowSum (W k)) ^ 2 := by
    filter_upwards [hN_top.eventually_ge_atTop 4] with k hk
    let R := graphDoubleCenteredMatrix (W k) - W k
    have hWh : graphDoubleCenteredMatrix (W k) = W k + R := by simp [R]
    have hsq_decomp : graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k) =
        (W k * W k + W k * R) + (R * W k + R * R) := by
      rw [hWh]
      noncomm_ring
    have htri : √(graphWeightSum2
          (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))
          (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))) ≤
        √(graphWeightSum2 (W k * W k) (W k * W k)) +
          √(graphWeightSum2 (W k * R) (W k * R)) +
          √(graphWeightSum2 (R * W k) (R * W k)) +
          √(graphWeightSum2 (R * R) (R * R)) := by
      rw [hsq_decomp]
      have h1 := sqrt_graphWeightSum2_add_le (W k * W k + W k * R) (R * W k + R * R)
      have h2 := sqrt_graphWeightSum2_add_le (W k * W k) (W k * R)
      have h3 := sqrt_graphWeightSum2_add_le (R * W k) (R * R)
      linarith
    have hR_le : graphWeightSum2 R R ≤ 75 * (graphMaxAbsRowSum (W k)) ^ 2 :=
      graphWeightSum2_doubleCenteredMatrix_sub_le hk (hW_hollow k)
    have hW_nn : 0 ≤ graphWeightSum2 (W k) (W k) := graphWeightSum2_self_nonneg (W k)
    have hR_nn : 0 ≤ graphWeightSum2 R R := graphWeightSum2_self_nonneg R
    have ht1 : √(graphWeightSum2 (W k * W k) (W k * W k)) ≤
        √(graphFourCycleSum (W k) + 2 * graphEdgeFourthMomentSum (W k)) :=
      Real.sqrt_le_sqrt
        (graphWeightSum2_sq_le_graphFourCycleSum_add (hW_symm k) (hW_hollow k))
    have ht2 : √(graphWeightSum2 (W k * R) (W k * R)) ≤
        √(C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) :=
      Real.sqrt_le_sqrt ((graphWeightSum2_mul_le (W k) R).trans
        (mul_le_mul (hW2_le k) hR_le hR_nn hC₀_pos.le))
    have ht3 : √(graphWeightSum2 (R * W k) (R * W k)) ≤
        √(C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) :=
      Real.sqrt_le_sqrt ((graphWeightSum2_mul_le R (W k)).trans
        ((mul_le_mul hR_le (hW2_le k) hW_nn (by positivity)).trans_eq (mul_comm _ _)))
    have ht4 : √(graphWeightSum2 (R * R) (R * R)) ≤ 75 * (graphMaxAbsRowSum (W k)) ^ 2 := by
      refine (Real.sqrt_le_sqrt (graphWeightSum2_mul_le R R)).trans ?_
      rw [← sq, Real.sqrt_sq hR_nn]
      exact hR_le
    linarith
  have hsqrt_lim : Tendsto (fun k ↦
      √(graphFourCycleSum (W k) + 2 * graphEdgeFourthMomentSum (W k)) +
        2 * √(C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) +
        75 * (graphMaxAbsRowSum (W k)) ^ 2) atTop (𝓝 0) := by
    have h51 : Tendsto (fun k ↦ graphFourCycleSum (W k) + 2 * graphEdgeFourthMomentSum (W k))
        atTop (𝓝 0) := by
      simpa using hCond5.add (tendsto_const_nhds.mul hCond1)
    have hs51 : Tendsto (fun k ↦ √(graphFourCycleSum (W k) + 2 * graphEdgeFourthMomentSum (W k)))
        atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h51
      rwa [Real.sqrt_zero] at h
    have hM2 : Tendsto (fun k ↦ 75 * (graphMaxAbsRowSum (W k)) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hCond3.pow 2)
    have hCM : Tendsto (fun k ↦ C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hM2
    have hsCM : Tendsto (fun k ↦ √(C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hCM
      rwa [Real.sqrt_zero] at h
    have h2CM : Tendsto (fun k ↦ 2 * √(C₀ * (75 * (graphMaxAbsRowSum (W k)) ^ 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsCM
    simpa using (hs51.add h2CM).add hM2
  have hsqrt_zero : Tendsto (fun k ↦ √(graphWeightSum2
        (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))
        (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hsqrt_bound
  have hsq_zero := hsqrt_zero.pow 2
  rw [zero_pow (by norm_num)] at hsq_zero
  refine hsq_zero.congr fun k ↦ ?_
  exact Real.sq_sqrt (graphWeightSum2_self_nonneg _)

end TraceFourAndCycleTransfer

/-! ### 3. Elementary $S_4$ Triangular-Truncation Bound -/

section UpperTriangularTruncation

/-- Strictly upper-triangular truncation of a matrix `A : Matrix (Fin N) (Fin N) ℝ`, keeping
entries with `i.val < j.val` and zeroing on and below the diagonal. -/
def graphUpperTri {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.val < j.val then A i j else 0

/-- Definitional unfolding of `graphUpperTri`. -/
theorem graphUpperTri_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    graphUpperTri A = Matrix.of fun i j ↦ if i.val < j.val then A i j else 0 := by rfl

/-- Entrywise evaluation of `graphUpperTri`. -/
@[simp, grind =]
theorem graphUpperTri_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    graphUpperTri A i j = if i.val < j.val then A i j else 0 := by rfl

/-- Entrywise formula for the Gram matrix `graphUpperTri A * (graphUpperTri A).transpose`. -/
theorem graphUpperTri_mul_transpose_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (u₁ u₂ : Fin N) :
    (graphUpperTri A * (graphUpperTri A).transpose) u₁ u₂ =
      ∑ j : Fin N, if u₁.val < j.val ∧ u₂.val < j.val then A u₁ j * A u₂ j else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply, graphUpperTri_apply]
  by_cases h1 : u₁.val < j.val <;> by_cases h2 : u₂.val < j.val <;> simp [h1, h2]

private lemma trace_mul_transpose_eq_graphWeightSum2 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.trace (X * Y.transpose) = graphWeightSum2 X Y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    graphWeightSum2_def]

private lemma trace_mul_eq_graphWeightSum2_transpose {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.trace (X * Y) = graphWeightSum2 X Y.transpose := by
  rw [← Matrix.transpose_transpose Y, trace_mul_transpose_eq_graphWeightSum2,
    Matrix.transpose_transpose]

private lemma upperTri_mul_zero_of_le {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℝ}
    (hX : ∀ i j : Fin N, ¬ i.val < j.val → X i j = 0)
    (hY : ∀ i j : Fin N, ¬ i.val < j.val → Y i j = 0) :
    ∀ i j : Fin N, ¬ i.val < j.val → (X * Y) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hir : i.val < r.val
  · have hrj : ¬ r.val < j.val := by omega
    rw [hY r j hrj, mul_zero]
  · rw [hX i r hir, zero_mul]

private lemma graphWeightSum2_four_add_le {N : ℕ} (C₁ C₂ C₃ C₄ : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 (C₁ + C₂ + C₃ + C₄) (C₁ + C₂ + C₃ + C₄) ≤
      4 * (graphWeightSum2 C₁ C₁ + graphWeightSum2 C₂ C₂ +
        graphWeightSum2 C₃ C₃ + graphWeightSum2 C₄ C₄) := by
  simp only [graphWeightSum2_def, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (C₁ i j - C₂ i j), sq_nonneg (C₁ i j - C₃ i j),
    sq_nonneg (C₁ i j - C₄ i j), sq_nonneg (C₂ i j - C₃ i j),
    sq_nonneg (C₂ i j - C₄ i j), sq_nonneg (C₃ i j - C₄ i j)]

private lemma graphWeightSum2_smul_self {N : ℕ} (c : ℝ) (X : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 (c • X) (c • X) = c ^ 2 * graphWeightSum2 X X := by
  simp only [graphWeightSum2_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma graphWeightSum2_neg_self {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum2 (-X) (-X) = graphWeightSum2 X X := by
  simp only [graphWeightSum2_def, Matrix.neg_apply, neg_mul_neg]

/-- Schatten-4 / trace-4 triangular-truncation inequality: for any symmetric hollow matrix `A`,
$\|L L^{\mathsf{T}}\|_{\mathrm{F}}^2 \le 13 \|\mathbf{A}^2\|_{\mathrm{F}}^2$ where
$L = \mathrm{graphUpperTri}(\mathbf{A})$. -/
theorem graphWeightSum2_upperTri_mul_transpose_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_symm : A.IsSymm) (hA_hollow : IsHollowMatrix A) :
    graphWeightSum2 (graphUpperTri A * (graphUpperTri A).transpose)
        (graphUpperTri A * (graphUpperTri A).transpose) ≤
      13 * graphWeightSum2 (A * A) (A * A) := by
  let L := graphUpperTri A
  let J := L - L.transpose
  have hA_eq : A = L + L.transpose := by
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, L, graphUpperTri_apply]
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hji : ¬ j.val < i.val := by omega
      simp [hij, hji]
    · have heq : i = j := Fin.ext hij
      subst heq
      simp [hA_hollow i]
    · have hji : j.val < i.val := hij
      have hij' : ¬ i.val < j.val := by omega
      simp [hij', hji, hA_symm.apply j i]
  have hJ_skew : J.transpose = -J := by
    simp [J, Matrix.transpose_sub, Matrix.transpose_transpose]
  have hL_zero : ∀ i j : Fin N, ¬ i.val < j.val → L i j = 0 := by
    intro i j hij
    simp [L, graphUpperTri_apply, hij]
  have hL2_zero := upperTri_mul_zero_of_le hL_zero hL_zero
  have hL4_zero := upperTri_mul_zero_of_le hL2_zero hL2_zero
  have htr_L4 : Matrix.trace (L * L * (L * L)) = 0 := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun i _ ↦ hL4_zero i i (lt_irrefl _)
  have htr_LT4 : Matrix.trace (L.transpose * L.transpose * (L.transpose * L.transpose)) = 0 := by
    have htr_eq : L.transpose * L.transpose * (L.transpose * L.transpose) =
        (L * L * (L * L)).transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr_eq, Matrix.trace_transpose, htr_L4]
  have hAJ_plus : A + J = (2 : ℝ) • L := by
    rw [hA_eq]
    ext i j
    simp [J]
    ring
  have hAJ_minus : A - J = (2 : ℝ) • L.transpose := by
    rw [hA_eq]
    ext i j
    simp [J]
    ring
  have htr_plus : Matrix.trace ((A + J) * (A + J) * ((A + J) * (A + J))) = 0 := by
    rw [hAJ_plus]
    have hmul : (2 : ℝ) • L * ((2 : ℝ) • L) * ((2 : ℝ) • L * ((2 : ℝ) • L)) =
        (16 : ℝ) • (L * L * (L * L)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hmul, Matrix.trace_smul, htr_L4, smul_zero]
  have htr_minus : Matrix.trace ((A - J) * (A - J) * ((A - J) * (A - J))) = 0 := by
    rw [hAJ_minus]
    have hmul : (2 : ℝ) • L.transpose * ((2 : ℝ) • L.transpose) *
          ((2 : ℝ) • L.transpose * ((2 : ℝ) • L.transpose)) =
        (16 : ℝ) • (L.transpose * L.transpose * (L.transpose * L.transpose)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hmul, Matrix.trace_smul, htr_LT4, smul_zero]
  have htr_sum_zero :
      Matrix.trace ((A + J) * (A + J) * ((A + J) * (A + J))) +
        Matrix.trace ((A - J) * (A - J) * ((A - J) * (A - J))) = 0 := by
    rw [htr_plus, htr_minus, add_zero]
  have hexpand_plus :
      (A + J) * (A + J) * ((A + J) * (A + J)) =
        A * A * (A * A) + A * A * (A * J) + A * A * (J * A) + A * A * (J * J) +
        (A * J * (A * A) + A * J * (A * J) + A * J * (J * A) + A * J * (J * J)) +
        (J * A * (A * A) + J * A * (A * J) + J * A * (J * A) + J * A * (J * J)) +
        (J * J * (A * A) + J * J * (A * J) + J * J * (J * A) + J * J * (J * J)) := by
    noncomm_ring
  have hexpand_minus :
      (A - J) * (A - J) * ((A - J) * (A - J)) =
        A * A * (A * A) - A * A * (A * J) - A * A * (J * A) + A * A * (J * J) -
        A * J * (A * A) + A * J * (A * J) + A * J * (J * A) - A * J * (J * J) -
        J * A * (A * A) + J * A * (A * J) + J * A * (J * A) - J * A * (J * J) +
        J * J * (A * A) - J * J * (A * J) - J * J * (J * A) + J * J * (J * J) := by
    noncomm_ring
  have hcyc1 : Matrix.trace (A * J * (J * A)) = Matrix.trace (A * A * (J * J)) := by
    calc
      Matrix.trace (A * J * (J * A)) = Matrix.trace ((J * A) * (A * J)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((J * (A * A)) * J) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (J * (J * (A * A))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((J * J) * (A * A)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A * A * (J * J)) := Matrix.trace_mul_comm _ _
  have hcyc2 : Matrix.trace (J * A * (A * J)) = Matrix.trace (A * A * (J * J)) := by
    calc
      Matrix.trace (J * A * (A * J)) = Matrix.trace ((J * (A * A)) * J) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace (J * (J * (A * A))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((J * J) * (A * A)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A * A * (J * J)) := Matrix.trace_mul_comm _ _
  have hcyc3 : Matrix.trace (J * J * (A * A)) = Matrix.trace (A * A * (J * J)) :=
    Matrix.trace_mul_comm _ _
  have hcyc4 : Matrix.trace (J * A * (J * A)) = Matrix.trace (A * J * (A * J)) := by
    calc
      Matrix.trace (J * A * (J * A)) = Matrix.trace (J * (A * J * A)) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A * J * A) * J) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (A * J * (A * J)) := by simp only [Matrix.mul_assoc]
  have htr_id :
      2 * Matrix.trace (A * A * (A * A)) + 2 * Matrix.trace (J * J * (J * J)) +
        8 * Matrix.trace (A * A * (J * J)) + 4 * Matrix.trace (A * J * (A * J)) = 0 := by
    have hadd_mat :
        (A + J) * (A + J) * ((A + J) * (A + J)) + (A - J) * (A - J) * ((A - J) * (A - J)) =
          (2 : ℝ) • (A * A * (A * A)) + (2 : ℝ) • (J * J * (J * J)) +
            (2 : ℝ) • (A * A * (J * J)) + (2 : ℝ) • (A * J * (J * A)) +
            (2 : ℝ) • (J * A * (A * J)) + (2 : ℝ) • (J * J * (A * A)) +
            (2 : ℝ) • (A * J * (A * J)) + (2 : ℝ) • (J * A * (J * A)) := by
      rw [hexpand_plus, hexpand_minus]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have htr_add :
        Matrix.trace ((A + J) * (A + J) * ((A + J) * (A + J)) +
          (A - J) * (A - J) * ((A - J) * (A - J))) = 0 := by
      rw [Matrix.trace_add, htr_sum_zero]
    rw [hadd_mat] at htr_add
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hcyc1, hcyc2, hcyc3, hcyc4] at htr_add
    linarith
  have hA2_symm : (A * A).transpose = A * A := by
    rw [Matrix.transpose_mul, hA_symm.eq]
  have hJ2_symm : (J * J).transpose = J * J := by
    rw [Matrix.transpose_mul, hJ_skew, neg_mul_neg]
  have hAJ_tr : (A * J).transpose = -(J * A) := by
    rw [Matrix.transpose_mul, hJ_skew, hA_symm.eq, neg_mul]
  have hJA_eq : J * A = -((A * J).transpose) := by
    rw [hAJ_tr, neg_neg]
  let x := graphWeightSum2 (A * A) (A * A)
  let y := graphWeightSum2 (J * J) (J * J)
  let z := graphWeightSum2 (A * J) (A * J)
  have hx_eq : Matrix.trace (A * A * (A * A)) = x := by
    rw [trace_mul_eq_graphWeightSum2_transpose, hA2_symm]
  have hy_eq : Matrix.trace (J * J * (J * J)) = y := by
    rw [trace_mul_eq_graphWeightSum2_transpose, hJ2_symm]
  have hz_eq : Matrix.trace (A * A * (J * J)) = -z := by
    have hswap : Matrix.trace (A * A * (J * J)) = Matrix.trace ((A * J) * (J * A)) := by
      calc
        Matrix.trace (A * A * (J * J)) = Matrix.trace (A * (A * J * J)) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((A * J * J) * A) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((A * J) * (J * A)) := by simp only [Matrix.mul_assoc]
    rw [hswap, hJA_eq, Matrix.mul_neg, Matrix.trace_neg, trace_mul_transpose_eq_graphWeightSum2]
  have hAJ2_bound : |Matrix.trace (A * J * (A * J))| ≤ z := by
    rw [trace_mul_eq_graphWeightSum2_transpose]
    refine (abs_graphWeightSum2_le (A * J) (A * J).transpose).trans ?_
    rw [graphWeightSum2_transpose_self, Real.mul_self_sqrt (graphWeightSum2_self_nonneg (A * J))]
  have hz_le_sqrt : z ≤ √x * √y := by
    have hz_abs : z = |graphWeightSum2 (A * A) (J * J)| := by
      have h1 : Matrix.trace (A * A * (J * J)) = graphWeightSum2 (A * A) (J * J) := by
        rw [trace_mul_eq_graphWeightSum2_transpose, hJ2_symm]
      have hz_nn : 0 ≤ z := graphWeightSum2_self_nonneg (A * J)
      rw [← h1, hz_eq, abs_neg, abs_of_nonneg hz_nn]
    rw [hz_abs]
    exact abs_graphWeightSum2_le (A * A) (J * J)
  have hxy_le : x + y ≤ 6 * √x * √y := by
    have htr_neg : -z ≤ Matrix.trace (A * J * (A * J)) := (abs_le.mp hAJ2_bound).1
    rw [hx_eq, hy_eq, hz_eq] at htr_id
    have hxyz : x + y ≤ 6 * z := by linarith
    linarith [hz_le_sqrt]
  have hy_le : y ≤ 36 * x := by
    have hx_nn : 0 ≤ x := graphWeightSum2_self_nonneg (A * A)
    have hy_nn : 0 ≤ y := graphWeightSum2_self_nonneg (J * J)
    have hsq_b : (√y) ^ 2 ≤ 6 * √x * √y := by
      rw [Real.sq_sqrt hy_nn]
      linarith
    have hb_le : √y ≤ 6 * √x := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg y) with hy0 | hy_pos
      · rw [← hy0]
        exact mul_nonneg (by norm_num) (Real.sqrt_nonneg x)
      · exact le_of_mul_le_mul_right (by linarith [sq (√y)]) hy_pos
    have hsq_le : (√y) ^ 2 ≤ (6 * √x) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg y) hb_le 2
    rw [Real.sq_sqrt hy_nn, mul_pow, Real.sq_sqrt hx_nn] at hsq_le
    linarith
  have hz_le : z ≤ 6 * x := by
    have hx_nn : 0 ≤ x := graphWeightSum2_self_nonneg (A * A)
    have hy_nn : 0 ≤ y := graphWeightSum2_self_nonneg (J * J)
    have hb_le : √y ≤ 6 * √x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * √x), mul_pow, Real.sq_sqrt hx_nn]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      z ≤ √x * √y := hz_le_sqrt
      _ ≤ √x * (6 * √x) := mul_le_mul_of_nonneg_left hb_le (Real.sqrt_nonneg x)
      _ = 6 * (√x * √x) := by ring
      _ = 6 * x := by rw [Real.mul_self_sqrt hx_nn]
  have hLLT_smul : (4 : ℝ) • (L * L.transpose) = A * A + (- (J * J)) + J * A + (- (A * J)) := by
    have h4 : (4 : ℝ) • (L * L.transpose) = (2 : ℝ) • L * ((2 : ℝ) • L.transpose) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [h4, ← hAJ_plus, ← hAJ_minus]
    noncomm_ring
  have hJA_norm : graphWeightSum2 (J * A) (J * A) = z := by
    rw [hJA_eq, graphWeightSum2_neg_self, graphWeightSum2_transpose_self]
  have h16_le : 16 * graphWeightSum2 (L * L.transpose) (L * L.transpose) ≤
      4 * (x + y + z + z) := by
    have hsmul : graphWeightSum2 ((4 : ℝ) • (L * L.transpose)) ((4 : ℝ) • (L * L.transpose)) =
        16 * graphWeightSum2 (L * L.transpose) (L * L.transpose) := by
      rw [graphWeightSum2_smul_self]
      norm_num
    rw [← hsmul, hLLT_smul]
    refine (graphWeightSum2_four_add_le (A * A) (-(J * J)) (J * A) (-(A * J))).trans_eq ?_
    rw [graphWeightSum2_neg_self, graphWeightSum2_neg_self, hJA_norm]
  have hx_nn : 0 ≤ x := graphWeightSum2_self_nonneg (A * A)
  linarith

/-- Asymptotic transfer of the triangular-truncation bound:
$\|\mathrm{graphUpperTri}(\widehat{\mathbf{W}}_k)
\mathrm{graphUpperTri}(\widehat{\mathbf{W}}_k)^{\mathsf{T}}\|_{\mathrm{F}}^2 \to 0$. -/
theorem tendsto_upperTri_mul_transpose_doubleCentered {N : ℕ → ℕ}
    (hN_top : Tendsto N atTop atTop)
    {W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hW2_bdd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k, graphWeightSum2 (W k) (W k) ≤ C₀)
    (hCond1 : Tendsto (fun k ↦ graphEdgeFourthMomentSum (W k)) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxAbsRowSum (W k)) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦ graphFourCycleSum (W k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ graphWeightSum2
      (graphUpperTri (graphDoubleCenteredMatrix (W k)) *
        (graphUpperTri (graphDoubleCenteredMatrix (W k))).transpose)
      (graphUpperTri (graphDoubleCenteredMatrix (W k)) *
        (graphUpperTri (graphDoubleCenteredMatrix (W k))).transpose)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ 13 * graphWeightSum2
      (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))
      (graphDoubleCenteredMatrix (W k) * graphDoubleCenteredMatrix (W k))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_graphWeightSum2_doubleCentered_sq hN_top hW_symm hW_hollow hW2_bdd
        hCond1 hCond3 hCond5)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
    (fun k ↦ graphWeightSum2_self_nonneg _)
    (fun k ↦ graphWeightSum2_upperTri_mul_transpose_le
      (isSymm_graphDoubleCenteredMatrix (hW_symm k))
      (isHollowMatrix_graphDoubleCenteredMatrix (W k)))

end UpperTriangularTruncation

end ProbabilityTheory

end
