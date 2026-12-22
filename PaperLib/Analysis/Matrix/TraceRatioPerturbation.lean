module

public import PaperLib.Analysis.Matrix.TraceRatio
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance
import TauCeti.Analysis.InnerProductSpace.Projection.SinTheta
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Perturbation Theory for the Matrix Trace Ratio Problem

Quantitative and asymptotic perturbation bounds for the optimal value and optimal subspace of
the real matrix trace ratio problem
$$\max_{V \in \mathcal{S}_{n, k}} \frac{\mathrm{tr}(V^\top B V)}{\mathrm{tr}(V^\top W V)}$$
under symmetric perturbations $(B, W) \mapsto (B + \Delta B, W + \Delta W)$, developed inside
`namespace Matrix`.

## Main declarations

* **Horizontal block concatenation & compressed trace bounds**:
  `Matrix.spectralNorm_le_spectralNorm_fromCols_left`,
  `Matrix.spectralNorm_le_spectralNorm_fromCols_right`,
  `Matrix.spectralNorm_fromCols_le_sqrt_sq_add_sq`,
  `Matrix.spectralNorm_fromCols_sq_le`,
  `Matrix.spectralNorm_fromCols_le_add`,
  `Matrix.spectralNorm_fromCols_zero_right`,
  `Matrix.spectralNorm_fromCols_zero_left`, and
  `Matrix.abs_trace_transpose_mul_le_card_mul_spectralNorm`.
* **Positive-definiteness preservation & quantitative perturbation bounds**:
  `Matrix.posDef_add_of_spectralNorm_lt_eigenvalues₀_last`,
  `Matrix.abs_traceRatioOpt_add_sub_le`,
  `Matrix.spectralNorm_sub_smul_sub_le`,
  `Matrix.spectralNorm_shifted_sub_le`,
  `Matrix.spectralNorm_orthonormalProjMat_sub_le_of_isRayleighStiefelMax_of_gap`, and
  `Matrix.spectralNorm_orthonormalProjMat_sub_le_of_gap`.
* **Asymptotic perturbation bounds (Zhang–Yang)**:
  `Matrix.traceRatio_nonneg_of_posSemidef`,
  `Matrix.traceRatio_perturbation_sharp_isLittleO`,
  `Matrix.traceRatio_perturbation_isLittleO`, and
  `Matrix.traceRatio_perturbation_isLittleO_of_posSemidef`.
* **Concrete `Fin 2` witnesses**:
  `Matrix.exists_fromCols_spectralNorm_sharp_fin_two`,
  `Matrix.exists_posDef_add_indefinite_fin_two`, and
  `Matrix.exists_traceRatioPerturbation_fin_two`.

## References

* L.-H. Zhang and W.-H. Yang, *Perturbation analysis for the trace ratio problem*,
  Linear Multilinear Algebra 61(12) (2013), 1629–1640, Theorem 4.1.
* C. Davis and W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. 7 (1970), 1–46.
* T. T. Ngo, M. Bellalij, and Y. Saad, *The trace ratio optimization problem*,
  SIAM Rev. 54(3) (2012), 545–569.
* Giulia Ferrandi, Igor V. Kravchenko, Michiel E. Hochstenbach, M. Rosário Oliveira, *On the
  trace ratio method and Fisher's discriminant analysis for robust multigroup classification*,
  arXiv:2211.08120 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Topology

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma trace_add_eq {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n n ℝ) (V : Matrix n m ℝ) :
    (Vᵀ * (A + B) * V).trace = (Vᵀ * A * V).trace + (Vᵀ * B * V).trace := by
  rw [Matrix.mul_add, Matrix.add_mul, trace_add]

private lemma trace_sub_smul_eq_aux {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n n ℝ) (ρ : ℝ) (V : Matrix n m ℝ) :
    (Vᵀ * (A - ρ • B) * V).trace = (Vᵀ * A * V).trace - ρ * (Vᵀ * B * V).trace := by
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul]

private lemma norm_sq_sum_elim {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (x : EuclideanSpace ℝ n₁) (y : EuclideanSpace ℝ n₂) :
    ‖(WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) : EuclideanSpace ℝ (n₁ ⊕ n₂))‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private lemma fromCols_toEuclideanLin_sum_elim {m n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ)
    (x : EuclideanSpace ℝ n₁) (y : EuclideanSpace ℝ n₂) :
    (fromCols A B).toEuclideanLin (WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)) =
      A.toEuclideanLin x + B.toEuclideanLin y := by
  ext i
  change (fromCols A B *ᵥ Sum.elim x.ofLp y.ofLp) i = (A *ᵥ x.ofLp) i + (B *ᵥ y.ofLp) i
  rw [fromCols_mulVec, Pi.add_apply]
  rfl

private lemma isLittleO_const_mul_sq_id (C : ℝ) :
    (fun η : ℝ ↦ C * η ^ 2) =o[𝓝 (0 : ℝ)] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (|C| + 1), div_pos hc (by positivity), fun η hη ↦ ?_⟩
  simp only [Real.dist_eq, sub_zero] at hη
  simp only [Real.norm_eq_abs, id_eq, abs_mul, sq]
  have hden : 0 < |C| + 1 := by positivity
  have h1 : |C| * |η| ≤ c := by
    calc |C| * |η|
        ≤ (|C| + 1) * |η| := by nlinarith [abs_nonneg η]
      _ ≤ (|C| + 1) * (c / (|C| + 1)) := mul_le_mul_of_nonneg_left hη.le hden.le
      _ = c := mul_div_cancel₀ c hden.ne'
  calc |C| * (|η| * |η|) = (|C| * |η|) * |η| := by ring
    _ ≤ c * |η| := mul_le_mul_of_nonneg_right h1 (abs_nonneg η)

end PrivateHelpers

/-! ### 1. Horizontal Block Concatenation and Compressed Trace Bounds -/

section FromColsAndTrace

variable {m n₁ n₂ n p : Type*}

/-- The spectral norm of the left block does not exceed that of `Matrix.fromCols A B`. -/
theorem spectralNorm_le_spectralNorm_fromCols_left [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    spectralNorm A ≤ spectralNorm (fromCols A B) := by
  rw [spectralNorm_le_iff (spectralNorm_nonneg (fromCols A B))]
  intro x
  let z : EuclideanSpace ℝ (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  have hnz : ‖z‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp ?_
    simpa [z] using norm_sq_sum_elim x (0 : EuclideanSpace ℝ n₂)
  have hact : (fromCols A B).toEuclideanLin z = A.toEuclideanLin x := by
    simpa [z] using fromCols_toEuclideanLin_sum_elim A B x 0
  rw [← hact, ← hnz]
  exact norm_toEuclideanLin_le_spectralNorm (fromCols A B) z

/-- The spectral norm of the right block does not exceed that of `Matrix.fromCols A B`. -/
theorem spectralNorm_le_spectralNorm_fromCols_right [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    spectralNorm B ≤ spectralNorm (fromCols A B) := by
  rw [spectralNorm_le_iff (spectralNorm_nonneg (fromCols A B))]
  intro y
  let z : EuclideanSpace ℝ (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
  have hnz : ‖z‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg y)).mp ?_
    simpa [z] using norm_sq_sum_elim (0 : EuclideanSpace ℝ n₁) y
  have hact : (fromCols A B).toEuclideanLin z = B.toEuclideanLin y := by
    simpa [z] using fromCols_toEuclideanLin_sum_elim A B 0 y
  rw [← hact, ← hnz]
  exact norm_toEuclideanLin_le_spectralNorm (fromCols A B) z

/-- Sharp Euclidean upper bound for horizontal block concatenation:
$\|[A, B]\|_{2 \to 2} \le \sqrt{\|A\|_{2 \to 2}^2 + \|B\|_{2 \to 2}^2}$. -/
theorem spectralNorm_fromCols_le_sqrt_sq_add_sq [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    spectralNorm (fromCols A B) ≤ Real.sqrt (spectralNorm A ^ 2 + spectralNorm B ^ 2) := by
  rw [spectralNorm_le_iff (Real.sqrt_nonneg _)]
  intro z
  let x : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℝ n₂ := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
  have hz_eq : z = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by
    ext (i | j) <;> rfl
  have hnz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    conv_lhs => rw [hz_eq]
    exact norm_sq_sum_elim x y
  have hact : (fromCols A B).toEuclideanLin z = A.toEuclideanLin x + B.toEuclideanLin y := by
    conv_lhs => rw [hz_eq]
    exact fromCols_toEuclideanLin_sum_elim A B x y
  have hlin : ‖(fromCols A B).toEuclideanLin z‖ ≤
      spectralNorm A * ‖x‖ + spectralNorm B * ‖y‖ := by
    rw [hact]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_toEuclideanLin_le_spectralNorm A x)
        (norm_toEuclideanLin_le_spectralNorm B y))
  have hcs : (spectralNorm A * ‖x‖ + spectralNorm B * ‖y‖) ^ 2 ≤
      (spectralNorm A ^ 2 + spectralNorm B ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (spectralNorm A * ‖y‖ - spectralNorm B * ‖x‖)]
  have hsq : ‖(fromCols A B).toEuclideanLin z‖ ^ 2 ≤
      (Real.sqrt (spectralNorm A ^ 2 + spectralNorm B ^ 2) * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnz_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans hcs
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Squared spectral-norm bound for horizontal block concatenation:
$\|[A, B]\|_{2 \to 2}^2 \le \|A\|_{2 \to 2}^2 + \|B\|_{2 \to 2}^2$. -/
theorem spectralNorm_fromCols_sq_le [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    spectralNorm (fromCols A B) ^ 2 ≤ spectralNorm A ^ 2 + spectralNorm B ^ 2 := by
  exact (pow_le_pow_left₀ (spectralNorm_nonneg _)
    (spectralNorm_fromCols_le_sqrt_sq_add_sq A B) 2).trans_eq (Real.sq_sqrt (by positivity))

/-- Triangle-type spectral-norm bound for horizontal block concatenation:
$\|[A, B]\|_{2 \to 2} \le \|A\|_{2 \to 2} + \|B\|_{2 \to 2}$. -/
theorem spectralNorm_fromCols_le_add [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    spectralNorm (fromCols A B) ≤ spectralNorm A + spectralNorm B := by
  refine (spectralNorm_fromCols_le_sqrt_sq_add_sq A B).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg B), ?_⟩
  nlinarith [spectralNorm_nonneg A, spectralNorm_nonneg B]

/-- Appending a zero column block leaves `Matrix.spectralNorm` unchanged. -/
@[simp, grind =]
theorem spectralNorm_fromCols_zero_right [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) :
    spectralNorm (fromCols A (0 : Matrix m n₂ ℝ)) = spectralNorm A :=
  le_antisymm
    ((spectralNorm_fromCols_le_add A (0 : Matrix m n₂ ℝ)).trans_eq
      (by rw [spectralNorm_zero, add_zero]))
    (spectralNorm_le_spectralNorm_fromCols_left A 0)

/-- Prepending a zero column block leaves `Matrix.spectralNorm` unchanged. -/
@[simp, grind =]
theorem spectralNorm_fromCols_zero_left [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (B : Matrix m n₂ ℝ) :
    spectralNorm (fromCols (0 : Matrix m n₁ ℝ) B) = spectralNorm B :=
  le_antisymm
    ((spectralNorm_fromCols_le_add (0 : Matrix m n₁ ℝ) B).trans_eq
      (by rw [spectralNorm_zero, zero_add]))
    (spectralNorm_le_spectralNorm_fromCols_right 0 B)

open scoped Matrix.Norms.Frobenius in
/-- For any $V \in \mathcal{S}_{n, p}$ and any square matrix $M \in \mathbb{R}^{n \times n}$,
$|\mathrm{tr}(V^\top M V)| \le |p| \|M\|_{2 \to 2}$. -/
theorem abs_trace_transpose_mul_le_card_mul_spectralNorm [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (M : Matrix n n ℝ) {V : Matrix n p ℝ}
    (hV : V ∈ stiefelMatrixSet n p) :
    |(Vᵀ * M * V).trace| ≤ (Fintype.card p : ℝ) * spectralNorm M := by
  have hinner : ⟪V, M * V⟫_ℝ = (Vᵀ * M * V).trace := by
    rw [Matrix.mul_assoc]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      frobenius_inner_eq_trace_conjTranspose_mul V (M * V)
  have hnorm_sq : ‖V‖ ^ 2 = (Fintype.card p : ℝ) :=
    frobenius_norm_sq_of_mem_unitColNormSet (stiefelMatrixSet_subset_unitColNormSet n p hV)
  rw [← hinner]
  calc |⟪V, M * V⟫_ℝ|
      ≤ ‖V‖ * ‖M * V‖ := abs_real_inner_le_norm V (M * V)
    _ ≤ ‖V‖ * (spectralNorm M * ‖V‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_spectralNorm_mul M V) (norm_nonneg V)
    _ = ‖V‖ ^ 2 * spectralNorm M := by ring
    _ = (Fintype.card p : ℝ) * spectralNorm M := by rw [hnorm_sq]

end FromColsAndTrace

/-! ### 2. Positive-Definiteness Preservation and Quantitative Perturbation Bounds -/

section QuantitativePerturbation

variable {n : Type*} [Fintype n]

/-- **Positive-definiteness preservation under symmetric perturbations**: if $W \succ 0$ on a
nonempty index type $n$, $\Delta W$ is real symmetric, and
$\|\Delta W\|_{2 \to 2} < \lambda_{|n| - 1}(W)$, then $W + \Delta W \succ 0$. -/
theorem posDef_add_of_spectralNorm_lt_eigenvalues₀_last [DecidableEq n]
    {W ΔW : Matrix n n ℝ} (hW : W.PosDef) (hΔW : ΔW.IsHermitian)
    (hn : 0 < Fintype.card n)
    (hnorm : spectralNorm ΔW < hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩) :
    (W + ΔW).PosDef := by
  have hSum : (W + ΔW).IsHermitian := hW.isHermitian.add hΔW
  rw [hSum.posDef_iff_eigenvalues₀_pos]
  intro j
  have hweyl : |hSum.eigenvalues₀ j - hW.isHermitian.eigenvalues₀ j| ≤ spectralNorm ΔW := by
    open scoped Matrix.Norms.L2Operator in
    have h := hSum.abs_eigenvalues₀_sub_le_norm hW.isHermitian j
    simpa only [add_sub_cancel_left, ← spectralNorm_eq_l2OpNorm] using h
  have hmono : hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩ ≤
      hW.isHermitian.eigenvalues₀ j :=
    hW.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  linarith [(abs_le.mp hweyl).1]

/-- **Quantitative optimal trace-ratio perturbation bound**: for real symmetric $W$ and
$k \le |n|$, letting $\tau = \sum_{i = 0}^{k - 1} \lambda_{|n| - k + i}(W)$ and
$\sigma = \|\Delta B\|_{2 \to 2} + |\rho^*(B, W, k)| \|\Delta W\|_{2 \to 2}$, whenever
$k \|\Delta W\|_{2 \to 2} < \tau$ we have
$$|\rho^*(B + \Delta B, W + \Delta W, k) - \rho^*(B, W, k)| \le
\frac{k \sigma}{\tau - k \|\Delta W\|_{2 \to 2}}.$$ -/
theorem abs_traceRatioOpt_add_sub_le [DecidableEq n] (B : Matrix n n ℝ) {W : Matrix n n ℝ}
    (hW : W.IsHermitian) (ΔB ΔW : Matrix n n ℝ) {k : ℕ} (hk : k ≤ Fintype.card n)
    (hτ : (k : ℝ) * spectralNorm ΔW <
      ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩) :
    |traceRatioOpt (B + ΔB) (W + ΔW) k - traceRatioOpt B W k| ≤
      (k : ℝ) * (spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) /
        (∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ -
          (k : ℝ) * spectralNorm ΔW) := by
  set ρ : ℝ := traceRatioOpt B W k
  set ρ' : ℝ := traceRatioOpt (B + ΔB) (W + ΔW) k
  set τ : ℝ := ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩
  set σ : ℝ := spectralNorm ΔB + |ρ| * spectralNorm ΔW
  have hden_pos : 0 < τ - (k : ℝ) * spectralNorm ΔW := sub_pos.mpr hτ
  have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (spectralNorm_nonneg ΔW)) hτ
  have hW_pos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace := fun U hU ↦
    lt_of_lt_of_le hτ_pos (sum_eigenvalues₀_bottom_le_trace_transpose_mul hW hk hU)
  have hW'_lower : ∀ U ∈ stiefelMatrixSet n (Fin k),
      τ - (k : ℝ) * spectralNorm ΔW ≤ (Uᵀ * (W + ΔW) * U).trace := fun U hU ↦ by
    have h1 := sum_eigenvalues₀_bottom_le_trace_transpose_mul hW hk hU
    have h2 : |(Uᵀ * ΔW * U).trace| ≤ (k : ℝ) * spectralNorm ΔW := by
      simpa only [Fintype.card_fin] using
        abs_trace_transpose_mul_le_card_mul_spectralNorm ΔW hU
    rw [trace_add_eq]
    linarith [(abs_le.mp h2).1]
  have hW'_pos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * (W + ΔW) * U).trace := fun U hU ↦
    lt_of_lt_of_le hden_pos (hW'_lower U hU)
  have hpert_tr : ∀ U ∈ stiefelMatrixSet n (Fin k),
      |(Uᵀ * (ΔB - ρ • ΔW) * U).trace| ≤ (k : ℝ) * σ := fun U hU ↦ by
    have h1 : |(Uᵀ * ΔB * U).trace| ≤ (k : ℝ) * spectralNorm ΔB := by
      simpa only [Fintype.card_fin] using
        abs_trace_transpose_mul_le_card_mul_spectralNorm ΔB hU
    have h2 : |(Uᵀ * ΔW * U).trace| ≤ (k : ℝ) * spectralNorm ΔW := by
      simpa only [Fintype.card_fin] using
        abs_trace_transpose_mul_le_card_mul_spectralNorm ΔW hU
    rw [trace_sub_smul_eq_aux]
    calc |(Uᵀ * ΔB * U).trace - ρ * (Uᵀ * ΔW * U).trace|
        ≤ |(Uᵀ * ΔB * U).trace| + |ρ * (Uᵀ * ΔW * U).trace| := abs_sub _ _
      _ = |(Uᵀ * ΔB * U).trace| + |ρ| * |(Uᵀ * ΔW * U).trace| := by rw [abs_mul]
      _ ≤ (k : ℝ) * spectralNorm ΔB + |ρ| * ((k : ℝ) * spectralNorm ΔW) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ))
      _ = (k : ℝ) * σ := by ring
  obtain ⟨V, hV⟩ := exists_isTraceRatioMax_of_forall_pos hk hW_pos
  obtain ⟨V', hV'⟩ := exists_isTraceRatioMax_of_forall_pos hk hW'_pos
  have hρV : traceRatio B W V = ρ := hV.traceRatio_eq_traceRatioOpt
  have hρ'V' : traceRatio (B + ΔB) (W + ΔW) V' = ρ' := hV'.traceRatio_eq_traceRatioOpt
  have hbound_nonneg : 0 ≤ (k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (add_nonneg (spectralNorm_nonneg ΔB) (mul_nonneg (abs_nonneg ρ) (spectralNorm_nonneg ΔW))))
      hden_pos.le
  have hupper : ρ' - ρ ≤ (k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW) := by
    by_cases hle : ρ' - ρ ≤ 0
    · exact hle.trans hbound_nonneg
    · push Not at hle
      have h1 : (V'ᵀ * B * V').trace ≤ ρ * (V'ᵀ * W * V').trace := by
        have htr := hV.traceRatio_le hV'.mem_stiefelMatrixSet
        rw [hρV, traceRatio_def, div_le_iff₀ (hW_pos V' hV'.mem_stiefelMatrixSet)] at htr
        exact htr
      have h2 : (V'ᵀ * (B + ΔB) * V').trace = ρ' * (V'ᵀ * (W + ΔW) * V').trace := by
        rw [traceRatio_def] at hρ'V'
        exact (div_eq_iff (hW'_pos V' hV'.mem_stiefelMatrixSet).ne').mp hρ'V'
      have hmul : (ρ' - ρ) * (V'ᵀ * (W + ΔW) * V').trace ≤ (k : ℝ) * σ := by
        have hstep : (ρ' - ρ) * (V'ᵀ * (W + ΔW) * V').trace =
            ((V'ᵀ * B * V').trace - ρ * (V'ᵀ * W * V').trace) +
              (V'ᵀ * (ΔB - ρ • ΔW) * V').trace := by
          rw [trace_sub_smul_eq_aux]
          have haddB := trace_add_eq B ΔB V'
          have haddW := trace_add_eq W ΔW V'
          linear_combination -h2 + haddB - ρ * haddW
        linarith [(abs_le.mp (hpert_tr V' hV'.mem_stiefelMatrixSet)).2]
      rw [le_div_iff₀ hden_pos]
      exact (mul_le_mul_of_nonneg_left (hW'_lower V' hV'.mem_stiefelMatrixSet) hle.le).trans hmul
  have hlower : ρ - ρ' ≤ (k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW) := by
    by_cases hle : ρ - ρ' ≤ 0
    · exact hle.trans hbound_nonneg
    · push Not at hle
      have h1 : (Vᵀ * (B + ΔB) * V).trace ≤ ρ' * (Vᵀ * (W + ΔW) * V).trace := by
        have htr := hV'.traceRatio_le hV.mem_stiefelMatrixSet
        rw [hρ'V', traceRatio_def, div_le_iff₀ (hW'_pos V hV.mem_stiefelMatrixSet)] at htr
        exact htr
      have h2 : (Vᵀ * B * V).trace = ρ * (Vᵀ * W * V).trace := by
        rw [traceRatio_def] at hρV
        exact (div_eq_iff (hW_pos V hV.mem_stiefelMatrixSet).ne').mp hρV
      have hmul : (ρ - ρ') * (Vᵀ * (W + ΔW) * V).trace ≤ (k : ℝ) * σ := by
        have hstep : (ρ - ρ') * (Vᵀ * (W + ΔW) * V).trace =
            ((Vᵀ * (B + ΔB) * V).trace - ρ' * (Vᵀ * (W + ΔW) * V).trace) -
              (Vᵀ * (ΔB - ρ • ΔW) * V).trace := by
          rw [trace_sub_smul_eq_aux]
          have haddB := trace_add_eq B ΔB V
          have haddW := trace_add_eq W ΔW V
          linear_combination -h2 - haddB + ρ * haddW
        linarith [(abs_le.mp (hpert_tr V hV.mem_stiefelMatrixSet)).1]
      rw [le_div_iff₀ hden_pos]
      exact (mul_le_mul_of_nonneg_left (hW'_lower V hV.mem_stiefelMatrixSet) hle.le).trans hmul
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Spectral-norm perturbation bound for a shifted pencil $H(\rho) = B - \rho W$:
$$\|((B + \Delta B) - \rho' (W + \Delta W)) - (B - \rho W)\|_{2 \to 2} \le
(\|\Delta B\|_{2 \to 2} + |\rho| \|\Delta W\|_{2 \to 2}) +
|\rho' - \rho| \|W + \Delta W\|_{2 \to 2}.$$ -/
theorem spectralNorm_sub_smul_sub_le [DecidableEq n] (B W ΔB ΔW : Matrix n n ℝ) (ρ ρ' : ℝ) :
    spectralNorm (((B + ΔB) - ρ' • (W + ΔW)) - (B - ρ • W)) ≤
      (spectralNorm ΔB + |ρ| * spectralNorm ΔW) + |ρ' - ρ| * spectralNorm (W + ΔW) := by
  have halg : ((B + ΔB) - ρ' • (W + ΔW)) - (B - ρ • W) =
      (ΔB - ρ • ΔW) - (ρ' - ρ) • (W + ΔW) := by
    module
  rw [halg]
  calc spectralNorm ((ΔB - ρ • ΔW) - (ρ' - ρ) • (W + ΔW))
      ≤ spectralNorm (ΔB - ρ • ΔW) + spectralNorm ((ρ' - ρ) • (W + ΔW)) :=
          spectralNorm_sub_le _ _
    _ ≤ (spectralNorm ΔB + spectralNorm (ρ • ΔW)) + spectralNorm ((ρ' - ρ) • (W + ΔW)) :=
          add_le_add_left (spectralNorm_sub_le _ _) _
    _ = (spectralNorm ΔB + |ρ| * spectralNorm ΔW) + |ρ' - ρ| * spectralNorm (W + ΔW) := by
          rw [spectralNorm_smul, spectralNorm_smul]

/-- **Shifted matrix perturbation bound at optimal trace ratios**: letting
$H = B - \rho^* W$ and $\tilde{H} = (B + \Delta B) - \tilde{\rho}^* (W + \Delta W)$,
under $k \|\Delta W\|_{2 \to 2} < \tau$ we have
$\|\tilde{H} - H\|_{2 \to 2} \le \sigma + \frac{k \sigma}{\tau - k \|\Delta W\|_{2 \to 2}}
\|W + \Delta W\|_{2 \to 2}$. -/
theorem spectralNorm_shifted_sub_le [DecidableEq n] (B : Matrix n n ℝ) {W : Matrix n n ℝ}
    (hW : W.IsHermitian) (ΔB ΔW : Matrix n n ℝ) {k : ℕ} (hk : k ≤ Fintype.card n)
    (hτ : (k : ℝ) * spectralNorm ΔW <
      ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩) :
    spectralNorm (((B + ΔB) - traceRatioOpt (B + ΔB) (W + ΔW) k • (W + ΔW)) -
        (B - traceRatioOpt B W k • W)) ≤
      (spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) +
        ((k : ℝ) * (spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) /
          (∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ -
            (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW) := by
  refine (spectralNorm_sub_smul_sub_le B W ΔB ΔW (traceRatioOpt B W k)
    (traceRatioOpt (B + ΔB) (W + ΔW) k)).trans ?_
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (abs_traceRatioOpt_add_sub_le B hW ΔB ΔW hk hτ)
      (spectralNorm_nonneg (W + ΔW)))

private lemma topEigenspace_eq_pointSpectralSubspace [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hgap : hH.eigenvalues₀ ⟨k, hk⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    {V : Matrix n (Fin k) ℝ} (hV : IsRayleighStiefelMax H V) :
    LinearMap.range V.toEuclideanLin =
      Module.End.pointSpectralSubspace H.toEuclideanLin
        (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)) := by
  rw [isRayleighStiefelMax_eq_topEigenspace_of_gap hH hk1 hk hgap hV,
    Module.End.pointSpectralSubspace_eq_iSup]
  rfl

private lemma pointSpectrumIn_orthogonal_topEigenspace [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n) :
    Module.End.PointSpectrumIn H.toEuclideanLin
      (Module.End.pointSpectralSubspace H.toEuclideanLin
        (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)))ᗮ
      (Set.Iic (hH.eigenvalues₀ ⟨k, hk⟩)) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  rw [hT.orthogonal_pointSpectralSubspace, Module.End.pointSpectrumIn_iff]
  intro x hx hx0 μ hAx
  have hμ_lt : μ < hH.eigenvalues₀ ⟨k - 1, by omega⟩ := by
    have hmem := (Module.End.pointSpectrumIn_iff.mp
      (Module.End.pointSpectrumIn_pointSpectralSubspace H.toEuclideanLin
        (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩))ᶜ)) x hx hx0 μ hAx
    simpa only [Set.mem_compl_iff, Set.mem_Ici, not_le] using hmem
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hex : ∃ j : Fin (Fintype.card n), ⟪b j, x⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx0
    rw [← b.sum_repr' x]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
  obtain ⟨j, hj⟩ := hex
  have hμ_eq : μ = hH.eigenvalues₀ j := by
    have heq : μ * ⟪b j, x⟫_ℝ = hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ := by
      calc μ * ⟪b j, x⟫_ℝ
          = ⟪b j, μ • x⟫_ℝ := (inner_smul_right (b j) x μ).symm
        _ = ⟪b j, H.toEuclideanLin x⟫_ℝ := by rw [hAx]; rfl
        _ = ⟪H.toEuclideanLin (b j), x⟫_ℝ := (hT (b j) x).symm
        _ = ⟪hH.eigenvalues₀ j • b j, x⟫_ℝ := by
            rw [hT.apply_eigenvectorBasis finrank_euclideanSpace j]; rfl
        _ = hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ := inner_smul_left (b j) x _
    exact mul_right_cancel₀ hj heq
  have hjk : k ≤ (j : ℕ) := by
    by_contra hlt
    have hle : hH.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ hH.eigenvalues₀ j :=
      hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  change μ ≤ hH.eigenvalues₀ ⟨k, hk⟩
  rw [hμ_eq]
  exact hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hjk)

/-- **Sharp Davis–Kahan subspace bound for top-$k$ Rayleigh–Stiefel maximizers**: for real
symmetric $H, H'$ with spectral gap $\gamma = \lambda_{k - 1}(H) - \lambda_k(H)$ satisfying
$2 \|H' - H\|_{2 \to 2} < \gamma$, any Rayleigh–Stiefel maximizers $V, V' \in \mathcal{S}_{n, k}$
of $H$ and $H'$ satisfy
$$\|V V^\top - V' (V')^\top\|_{2 \to 2} \le
\frac{\|H' - H\|_{2 \to 2}}{\gamma - \|H' - H\|_{2 \to 2}}.$$ -/
theorem spectralNorm_orthonormalProjMat_sub_le_of_isRayleighStiefelMax_of_gap [DecidableEq n]
    {H H' : Matrix n n ℝ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hpert : 2 * spectralNorm (H' - H) <
      hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hk⟩)
    {V V' : Matrix n (Fin k) ℝ}
    (hV : IsRayleighStiefelMax H V) (hV' : IsRayleighStiefelMax H' V') :
    spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ≤
      spectralNorm (H' - H) /
        (hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hk⟩ - spectralNorm (H' - H)) := by
  set e : ℝ := spectralNorm (H' - H)
  set γ : ℝ := hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hk⟩
  have he_nonneg : 0 ≤ e := spectralNorm_nonneg _
  have hgap : hH.eigenvalues₀ ⟨k, hk⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩ := by linarith
  have hweyl_top :
      |hH'.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k - 1, by omega⟩| ≤ e := by
    open scoped Matrix.Norms.L2Operator in
    simpa only [← spectralNorm_eq_l2OpNorm] using
      hH'.abs_eigenvalues₀_sub_le_norm hH ⟨k - 1, by omega⟩
  have hweyl_bot : |hH'.eigenvalues₀ ⟨k, hk⟩ - hH.eigenvalues₀ ⟨k, hk⟩| ≤ e := by
    open scoped Matrix.Norms.L2Operator in
    simpa only [← spectralNorm_eq_l2OpNorm] using
      hH'.abs_eigenvalues₀_sub_le_norm hH ⟨k, hk⟩
  have hgap' : hH'.eigenvalues₀ ⟨k, hk⟩ < hH'.eigenvalues₀ ⟨k - 1, by omega⟩ := by
    linarith [(abs_le.mp hweyl_top).1, (abs_le.mp hweyl_bot).2]
  set U : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range V.toEuclideanLin
  set U' : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range V'.toEuclideanLin
  have hU_eq : U = Module.End.pointSpectralSubspace H.toEuclideanLin
      (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)) :=
    topEigenspace_eq_pointSpectralSubspace hH hk1 hk hgap hV
  have hU'_eq : U' = Module.End.pointSpectralSubspace H'.toEuclideanLin
      (Set.Ici (hH'.eigenvalues₀ ⟨k - 1, by omega⟩)) :=
    topEigenspace_eq_pointSpectralSubspace hH' hk1 hk hgap' hV'
  let A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    LinearMap.toContinuousLinearMap H.toEuclideanLin
  let B : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    LinearMap.toContinuousLinearMap H'.toEuclideanLin
  have hA_symm : (A : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hH
  have hB_symm : (B : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hH'
  have hU_inv : ∀ x ∈ U, A x ∈ U := fun x hx ↦ by
    rw [hU_eq] at hx ⊢
    exact Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)
  have hU'_inv : ∀ x ∈ U', B x ∈ U' := fun x hx ↦ by
    rw [hU'_eq] at hx ⊢
    exact Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)
  have hU'orth_inv : ∀ x ∈ U'ᗮ, B x ∈ U'ᗮ := fun x hx ↦
    LinearMap.IsSymmetric.orthogonalComplement_mem_invtSubmodule hB_symm
      (fun y hy ↦ hU'_inv y hy) hx
  set c : ℝ := hH.eigenvalues₀ ⟨k, hk⟩ + e
  set g : ℝ := γ - e
  have hg_pos : 0 < g := by linarith
  have hAU : ∀ x ∈ U, (c + g) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℝ := fun x hx ↦ by
    have hcg : c + g = hH.eigenvalues₀ ⟨k - 1, by omega⟩ := by ring
    rw [hcg]
    have hspec : Module.End.PointSpectrumIn (A : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) U
        (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)) := by
      rw [hU_eq]
      exact Module.End.pointSpectrumIn_pointSpectralSubspace H.toEuclideanLin _
    exact hA_symm.le_re_inner_apply_self_of_pointSpectrumIn hU_inv hspec hx
  have hBU' : ∀ x ∈ U'ᗮ, RCLike.re ⟪B x, x⟫_ℝ ≤ c * ‖x‖ ^ 2 := fun x hx ↦ by
    have hspec : Module.End.PointSpectrumIn (B : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) U'ᗮ
        (Set.Iic (hH'.eigenvalues₀ ⟨k, hk⟩)) := by
      rw [hU'_eq]
      exact pointSpectrumIn_orthogonal_topEigenspace hH' hk1 hk
    have hle := hB_symm.re_inner_apply_self_le_of_pointSpectrumIn hU'orth_inv hspec hx
    have hlam : hH'.eigenvalues₀ ⟨k, hk⟩ ≤ c := by linarith [(abs_le.mp hweyl_bot).2]
    exact hle.trans (mul_le_mul_of_nonneg_right hlam (sq_nonneg _))
  have hdk : U.directedProjectionGap U' ≤ ‖B - A‖ / g :=
    U.directedProjectionGap_le_norm_sub_div U' hB_symm hU_inv hU'_inv hg_pos hAU hBU'
  have hrank : Module.finrank ℝ U = Module.finrank ℝ U' := by
    have h1 : Module.finrank ℝ U = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
      LinearMap.finrank_range_of_inj hV.1.toLinearIsometry.injective
    have h2 : Module.finrank ℝ U' = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
      LinearMap.finrank_range_of_inj hV'.1.toLinearIsometry.injective
    exact h1.trans h2.symm
  have hgap_eq : spectralNorm (orthonormalProjMat V - orthonormalProjMat V') =
      U.directedProjectionGap U' := by
    rw [← Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U U' hrank,
      Submodule.projectionGap_def, spectralNorm_def, orthonormalProjMat_def, orthonormalProjMat_def,
      map_sub, map_sub, hV.1.toEuclideanLin_mul_transpose_eq_starProjection,
      hV'.1.toEuclideanLin_mul_transpose_eq_starProjection]
  have hBA : ‖B - A‖ = e := by
    change ‖B - A‖ = spectralNorm (H' - H)
    rw [spectralNorm_def, map_sub, map_sub]
  rw [hgap_eq, ← hBA]
  exact hdk

/-- **Sharp quantitative trace-ratio subspace perturbation bound**: for real symmetric matrices
$B, W, \Delta B, \Delta W$ with $1 \le k < |n|$, setting
$\rho = \rho^*(B, W, k)$, $H = B - \rho W$, $\gamma = \lambda_{k - 1}(H) - \lambda_k(H)$,
$\tau = \sum_{i = 0}^{k - 1} \lambda_{|n| - k + i}(W)$,
$\sigma = \|\Delta B\|_{2 \to 2} + |\rho| \|\Delta W\|_{2 \to 2}$, and
$E = \sigma + \frac{k \sigma}{\tau - k \|\Delta W\|_{2 \to 2}} \|W + \Delta W\|_{2 \to 2}$,
whenever $k \|\Delta W\|_{2 \to 2} < \tau$ and $2 E < \gamma$, every pair of trace-ratio
maximizers $V$ of $(B, W)$ and $V'$ of $(B + \Delta B, W + \Delta W)$ satisfies
$$\|V V^\top - V' (V')^\top\|_{2 \to 2} \le \frac{E}{\gamma - E}.$$ -/
theorem spectralNorm_orthonormalProjMat_sub_le_of_gap [DecidableEq n]
    {B W ΔB ΔW : Matrix n n ℝ} (hB : B.IsHermitian) (hW : W.IsHermitian)
    (hΔB : ΔB.IsHermitian) (hΔW : ΔW.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    (hτ : (k : ℝ) * spectralNorm ΔW <
      ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩)
    (hE : 2 * ((spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) +
        ((k : ℝ) * (spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) /
          (∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ -
            (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW)) <
      (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k - 1, by omega⟩ -
      (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩)
    {V V' : Matrix n (Fin k) ℝ}
    (hV : IsTraceRatioMax B W V) (hV' : IsTraceRatioMax (B + ΔB) (W + ΔW) V') :
    spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ≤
      ((spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) +
        ((k : ℝ) * (spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) /
          (∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ -
            (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW)) /
        ((hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
          ⟨k - 1, by omega⟩ -
        (hB.sub (hW.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩ -
        ((spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) +
          ((k : ℝ) * (spectralNorm ΔB + |traceRatioOpt B W k| * spectralNorm ΔW) /
            (∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ -
              (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW))) := by
  set ρ : ℝ := traceRatioOpt B W k
  set ρ' : ℝ := traceRatioOpt (B + ΔB) (W + ΔW) k
  set τ : ℝ := ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩
  set σ : ℝ := spectralNorm ΔB + |ρ| * spectralNorm ΔW
  set E : ℝ := σ + ((k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW)
  set H : Matrix n n ℝ := B - ρ • W
  set H' : Matrix n n ℝ := (B + ΔB) - ρ' • (W + ΔW)
  have hH : H.IsHermitian := hB.sub (hW.smul (IsSelfAdjoint.all ρ))
  have hH' : H'.IsHermitian := (hB.add hΔB).sub ((hW.add hΔW).smul (IsSelfAdjoint.all ρ'))
  set γ : ℝ := hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hk⟩
  have hden_pos : 0 < τ - (k : ℝ) * spectralNorm ΔW := sub_pos.mpr hτ
  have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (spectralNorm_nonneg ΔW)) hτ
  have hW_pos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * W * U).trace := fun U hU ↦
    lt_of_lt_of_le hτ_pos (sum_eigenvalues₀_bottom_le_trace_transpose_mul hW hk.le hU)
  have hW'_pos : ∀ U ∈ stiefelMatrixSet n (Fin k), 0 < (Uᵀ * (W + ΔW) * U).trace := fun U hU ↦ by
    have h1 := sum_eigenvalues₀_bottom_le_trace_transpose_mul hW hk.le hU
    have h2 : |(Uᵀ * ΔW * U).trace| ≤ (k : ℝ) * spectralNorm ΔW := by
      simpa only [Fintype.card_fin] using
        abs_trace_transpose_mul_le_card_mul_spectralNorm ΔW hU
    rw [trace_add_eq]
    linarith [(abs_le.mp h2).1]
  have hRV : IsRayleighStiefelMax H V := by
    change IsRayleighStiefelMax (B - traceRatioOpt B W k • W) V
    rw [← hV.traceRatio_eq_traceRatioOpt]
    exact (isTraceRatioMax_iff_isRayleighStiefelMax hW_pos).mp hV
  have hRV' : IsRayleighStiefelMax H' V' := by
    change IsRayleighStiefelMax ((B + ΔB) - traceRatioOpt (B + ΔB) (W + ΔW) k • (W + ΔW)) V'
    rw [← hV'.traceRatio_eq_traceRatioOpt]
    exact (isTraceRatioMax_iff_isRayleighStiefelMax hW'_pos).mp hV'
  have hH_le : spectralNorm (H' - H) ≤ E := spectralNorm_shifted_sub_le B hW ΔB ΔW hk.le hτ
  have hE_nonneg : 0 ≤ E := (spectralNorm_nonneg _).trans hH_le
  have hpert : 2 * spectralNorm (H' - H) < γ := lt_of_le_of_lt (by linarith) hE
  have hdk := spectralNorm_orthonormalProjMat_sub_le_of_isRayleighStiefelMax_of_gap
    hH hH' hk1 hk hpert hRV hRV'
  refine hdk.trans ?_
  have hγE : 0 < γ - E := by linarith
  have hγe : 0 < γ - spectralNorm (H' - H) := by linarith
  rw [div_le_div_iff₀ hγe hγE]
  nlinarith

end QuantitativePerturbation

/-! ### 3. Asymptotic Perturbation Theorem (Zhang–Yang) -/

section AsymptoticPerturbation

variable {n : Type*} [Fintype n]

/-- When $B \succeq 0$, $W \succ 0$, and $1 \le k$, the trace ratio is nonnegative on
$\mathcal{S}_{n, k}$. -/
theorem traceRatio_nonneg_of_posSemidef {B W : Matrix n n ℝ} (hB : B.PosSemidef)
    (hW : W.PosDef) {k : ℕ} (hk1 : 1 ≤ k) {V : Matrix n (Fin k) ℝ}
    (hV : V ∈ stiefelMatrixSet n (Fin k)) :
    0 ≤ traceRatio B W V := by
  rw [traceRatio_def]
  refine div_nonneg ?_ (trace_transpose_mul_pos_of_posDef hW hk1 hV).le
  have hpsd : (Vᵀ * B * V).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same V
  exact hpsd.trace_nonneg

/-- **Sharp asymptotic trace-ratio perturbation theorem (`1 / γ` constant)**: for real symmetric
$B$, positive-definite $W$, $1 \le k < |n|$, and a trace-ratio maximizer $V$ of $(B, W)$ with
strict spectral gap $\gamma = \lambda_{k - 1}(B - \rho^* W) - \lambda_k(B - \rho^* W) > 0$,
there exists $r = o(\eta)$ as $\eta \to 0$ such that for all sufficiently small $\eta > 0$ and all
symmetric perturbations $(\Delta B, \Delta W)$ with $\|[ \Delta B, \Delta W ]\|_{2 \to 2} \le \eta$,
$W + \Delta W \succ 0$, a maximizer $V'$ of $(B + \Delta B, W + \Delta W)$ exists, and every such
maximizer satisfies
$$\|V V^\top - V' (V')^\top\|_{2 \to 2} \le
\frac{\sigma}{\gamma} \left(1 + \frac{k}{\tau} \|W + \Delta W\|_{2 \to 2}\right) + r(\eta).$$ -/
theorem traceRatio_perturbation_sharp_isLittleO [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.IsHermitian) (hW : W.PosDef) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    {V : Matrix n (Fin k) ℝ} (hV : IsTraceRatioMax B W V)
    (hγ : 0 < (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k - 1, by omega⟩ -
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k, hk⟩) :
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ (ΔB ΔW : Matrix n n ℝ), ΔB.IsHermitian → ΔW.IsHermitian →
          spectralNorm (fromCols ΔB ΔW) ≤ η →
            spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW ≤
              (1 + |traceRatio B W V|) * η ∧
            (W + ΔW).PosDef ∧
            (∃ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V') ∧
            ∀ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V' →
              spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ≤
                ((spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW) /
                  ((hB.sub (hW.isHermitian.smul
                    (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k - 1, by omega⟩ -
                  (hB.sub (hW.isHermitian.smul
                    (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩)) *
                  (1 + (k : ℝ) /
                    (∑ i : Fin k, hW.isHermitian.eigenvalues₀
                      ⟨Fintype.card n - k + i.val, by omega⟩) *
                    spectralNorm (W + ΔW)) + r η := by
  set ρ : ℝ := traceRatioOpt B W k
  set γ : ℝ := (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all ρ))).eigenvalues₀
      ⟨k - 1, by omega⟩ -
    (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all ρ))).eigenvalues₀ ⟨k, hk⟩
  set τ : ℝ := ∑ i : Fin k, hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩
  have hρV : traceRatio B W V = ρ := hV.traceRatio_eq_traceRatioOpt
  have hn : 0 < Fintype.card n := by omega
  have hlam_pos : 0 < hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩ :=
    hW.isHermitian.posDef_iff_eigenvalues₀_pos.mp hW _
  have hτ_pos : 0 < τ := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have h0 : 0 < hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i₀.val, by omega⟩ :=
      hW.isHermitian.posDef_iff_eigenvalues₀_pos.mp hW _
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum
        (f := fun i : Fin k ↦ hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩)
        (fun i _ ↦ hW.posSemidef.eigenvalues₀_nonneg _) (Finset.mem_univ i₀))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set M₁ : ℝ := 1 + |ρ|
  have hM₁_pos : 0 < M₁ := by positivity
  set MW : ℝ := spectralNorm W + 1
  have hMW_pos : 0 < MW := by linarith [spectralNorm_nonneg W]
  set ME : ℝ := M₁ * (1 + (2 * (k : ℝ) / τ) * MW)
  have hME_pos : 0 < ME := by positivity
  set C : ℝ := 2 * ME ^ 2 / γ ^ 2 + 2 * (k : ℝ) ^ 2 * M₁ * MW / (γ * τ ^ 2)
  refine ⟨fun η ↦ C * η ^ 2, isLittleO_const_mul_sq_id C, ?_⟩
  set η₀ : ℝ :=
    min (min (hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩ / 2)
      (τ / (2 * (k : ℝ)))) (min 1 (γ / (4 * ME)))
  have hη₀_pos : 0 < η₀ := by
    refine lt_min (lt_min (half_pos hlam_pos) (div_pos hτ_pos (by positivity)))
      (lt_min zero_lt_one (div_pos hγ (by positivity)))
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hη₀_pos) fun η hη ↦ ?_
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < η₀ := hη.2
  have hη_lam : η < hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩ :=
    lt_of_lt_of_le (lt_of_lt_of_le hη_lt ((min_le_left _ _).trans (min_le_left _ _)))
      (by linarith)
  have hη_τ : (k : ℝ) * η ≤ τ / 2 := by
    have hle : η ≤ τ / (2 * (k : ℝ)) :=
      hη_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_left hle hk_pos.le
    calc (k : ℝ) * η ≤ (k : ℝ) * (τ / (2 * (k : ℝ))) := hmul
      _ = τ / 2 := by field_simp [hk_pos.ne']
  have hη_one : η ≤ 1 := hη_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_ME : ME * η ≤ γ / 4 := by
    have hle : η ≤ γ / (4 * ME) :=
      hη_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_left hle hME_pos.le
    calc ME * η ≤ ME * (γ / (4 * ME)) := hmul
      _ = γ / 4 := by field_simp [hME_pos.ne']
  intro ΔB ΔW hΔB hΔW hnorm
  have hΔB_le : spectralNorm ΔB ≤ η :=
    (spectralNorm_le_spectralNorm_fromCols_left ΔB ΔW).trans hnorm
  have hΔW_le : spectralNorm ΔW ≤ η :=
    (spectralNorm_le_spectralNorm_fromCols_right ΔB ΔW).trans hnorm
  set σ : ℝ := spectralNorm ΔB + |ρ| * spectralNorm ΔW
  have hσ_nonneg : 0 ≤ σ :=
    add_nonneg (spectralNorm_nonneg _) (mul_nonneg (abs_nonneg _) (spectralNorm_nonneg _))
  have hσ_le : σ ≤ M₁ * η := by
    calc σ = spectralNorm ΔB + |ρ| * spectralNorm ΔW := rfl
      _ ≤ η + |ρ| * η := add_le_add hΔB_le (mul_le_mul_of_nonneg_left hΔW_le (abs_nonneg ρ))
      _ = M₁ * η := by ring
  have hW'_pd : (W + ΔW).PosDef :=
    posDef_add_of_spectralNorm_lt_eigenvalues₀_last hW hΔW hn (hΔW_le.trans_lt hη_lam)
  have hex : ∃ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V' :=
    exists_isTraceRatioMax_of_posDef (B + ΔB) hW'_pd hk1 hk.le
  rw [hρV]
  refine ⟨hσ_le, hW'_pd, hex, fun V' hV' ↦ ?_⟩
  have hkΔW_le : (k : ℝ) * spectralNorm ΔW ≤ τ / 2 :=
    (mul_le_mul_of_nonneg_left hΔW_le hk_pos.le).trans hη_τ
  have hτ_gap : τ / 2 ≤ τ - (k : ℝ) * spectralNorm ΔW := by linarith
  have hτ_lt : (k : ℝ) * spectralNorm ΔW < τ := by linarith
  have hW'_norm : spectralNorm (W + ΔW) ≤ MW :=
    (spectralNorm_add_le W ΔW).trans (by linarith)
  set E : ℝ := σ + ((k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW)
  have hE_nonneg : 0 ≤ E :=
    add_nonneg hσ_nonneg (mul_nonneg (div_nonneg (mul_nonneg hk_pos.le hσ_nonneg) (by linarith))
      (spectralNorm_nonneg _))
  have hE_le : E ≤ ME * η := by
    have hfrac : (k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW) ≤
        (2 * (k : ℝ) / τ) * (M₁ * η) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (k : ℝ) * σ ≤ (k : ℝ) * (M₁ * η) := mul_le_mul_of_nonneg_left hσ_le hk_pos.le
      have h2 : (2 * (k : ℝ) / τ) * (M₁ * η) * (τ / 2) = (k : ℝ) * (M₁ * η) := by
        field_simp [hτ_pos.ne']
      calc (k : ℝ) * σ ≤ (k : ℝ) * (M₁ * η) := h1
        _ = (2 * (k : ℝ) / τ) * (M₁ * η) * (τ / 2) := h2.symm
        _ ≤ (2 * (k : ℝ) / τ) * (M₁ * η) * (τ - (k : ℝ) * spectralNorm ΔW) :=
            mul_le_mul_of_nonneg_left hτ_gap (by positivity)
    calc E = σ + ((k : ℝ) * σ / (τ - (k : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW) := rfl
      _ ≤ M₁ * η + ((2 * (k : ℝ) / τ) * (M₁ * η)) * MW :=
          add_le_add hσ_le (mul_le_mul hfrac hW'_norm (spectralNorm_nonneg _) (by positivity))
      _ = ME * η := by ring
  have hE_half : 2 * E < γ := by linarith
  have hγE_ge : γ / 2 ≤ γ - E := by linarith
  have hquant := spectralNorm_orthonormalProjMat_sub_le_of_gap
    hB hW.isHermitian hΔB hΔW hk1 hk hτ_lt hE_half hV hV'
  have hrem1 : E / (γ - E) - E / γ ≤ (2 * ME ^ 2 / γ ^ 2) * η ^ 2 := by
    have hid : E / (γ - E) - E / γ = E ^ 2 / ((γ - E) * γ) := by
      have h1 : γ - E ≠ 0 := by linarith
      have h2 : γ ≠ 0 := hγ.ne'
      field_simp [h1, h2]
      ring
    rw [hid, div_le_iff₀ (mul_pos (by linarith) hγ)]
    have hE2 : E ^ 2 ≤ ME ^ 2 * η ^ 2 := by
      calc E ^ 2 ≤ (ME * η) ^ 2 := pow_le_pow_left₀ hE_nonneg hE_le 2
        _ = ME ^ 2 * η ^ 2 := by ring
    have hrhs : (2 * ME ^ 2 / γ ^ 2) * η ^ 2 * (γ / 2 * γ) = ME ^ 2 * η ^ 2 := by
      field_simp [hγ.ne']
    calc E ^ 2 ≤ ME ^ 2 * η ^ 2 := hE2
      _ = (2 * ME ^ 2 / γ ^ 2) * η ^ 2 * (γ / 2 * γ) := hrhs.symm
      _ ≤ (2 * ME ^ 2 / γ ^ 2) * η ^ 2 * ((γ - E) * γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγE_ge hγ.le) (by positivity)
  have hrem2 : E / γ - (σ / γ) * (1 + (k : ℝ) / τ * spectralNorm (W + ΔW)) ≤
      (2 * (k : ℝ) ^ 2 * M₁ * MW / (γ * τ ^ 2)) * η ^ 2 := by
    have hid : E / γ - (σ / γ) * (1 + (k : ℝ) / τ * spectralNorm (W + ΔW)) =
        ((k : ℝ) ^ 2 * σ * spectralNorm ΔW * spectralNorm (W + ΔW)) /
          (γ * ((τ - (k : ℝ) * spectralNorm ΔW) * τ)) := by
      have h1 : τ - (k : ℝ) * spectralNorm ΔW ≠ 0 := by linarith
      have h2 : γ ≠ 0 := hγ.ne'
      have h3 : τ ≠ 0 := hτ_pos.ne'
      dsimp only [E]
      field_simp [h1, h2, h3]
      ring
    rw [hid, div_le_iff₀ (mul_pos hγ (mul_pos (by linarith) hτ_pos))]
    have hnum : (k : ℝ) ^ 2 * σ * spectralNorm ΔW * spectralNorm (W + ΔW) ≤
        (k : ℝ) ^ 2 * M₁ * MW * η ^ 2 := by
      have h1 : σ * spectralNorm ΔW ≤ (M₁ * η) * η :=
        mul_le_mul hσ_le hΔW_le (spectralNorm_nonneg ΔW) (by positivity)
      have h2 : (k : ℝ) ^ 2 * (σ * spectralNorm ΔW) * spectralNorm (W + ΔW) ≤
          (k : ℝ) ^ 2 * ((M₁ * η) * η) * MW :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hW'_norm
          (spectralNorm_nonneg _) (by positivity)
      linarith
    have hrhs : (2 * (k : ℝ) ^ 2 * M₁ * MW / (γ * τ ^ 2)) * η ^ 2 * (γ * (τ / 2 * τ)) =
        (k : ℝ) ^ 2 * M₁ * MW * η ^ 2 := by
      field_simp [hγ.ne', hτ_pos.ne']
    calc (k : ℝ) ^ 2 * σ * spectralNorm ΔW * spectralNorm (W + ΔW)
        ≤ (k : ℝ) ^ 2 * M₁ * MW * η ^ 2 := hnum
      _ = (2 * (k : ℝ) ^ 2 * M₁ * MW / (γ * τ ^ 2)) * η ^ 2 * (γ * (τ / 2 * τ)) := hrhs.symm
      _ ≤ (2 * (k : ℝ) ^ 2 * M₁ * MW / (γ * τ ^ 2)) * η ^ 2 *
            (γ * ((τ - (k : ℝ) * spectralNorm ΔW) * τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_gap hτ_pos.le) hγ.le
  calc spectralNorm (orthonormalProjMat V - orthonormalProjMat V')
      ≤ E / (γ - E) := hquant
    _ = (σ / γ) * (1 + (k : ℝ) / τ * spectralNorm (W + ΔW)) +
          (E / (γ - E) - E / γ) +
          (E / γ - (σ / γ) * (1 + (k : ℝ) / τ * spectralNorm (W + ΔW))) := by ring
    _ ≤ (σ / γ) * (1 + (k : ℝ) / τ * spectralNorm (W + ΔW)) +
          (2 * ME ^ 2 / γ ^ 2) * η ^ 2 +
          (2 * (k : ℝ) ^ 2 * M₁ * MW / (γ * τ ^ 2)) * η ^ 2 := by linarith
    _ = (σ / γ) * (1 + (k : ℝ) / τ * spectralNorm (W + ΔW)) + C * η ^ 2 := by
          simp only [C]; ring

/-- **Zhang–Yang asymptotic trace-ratio perturbation theorem** (`4 / γ` constant): under the
hypotheses of `Matrix.traceRatio_perturbation_sharp_isLittleO`, there exists $r = o(\eta)$ such
that for all sufficiently small $\eta > 0$ and all symmetric $(\Delta B, \Delta W)$ with
$\|[\Delta B, \Delta W]\|_{2 \to 2} \le \eta$, $W + \Delta W \succ 0$, a maximizer $V'$ exists,
and every maximizer $V'$ satisfies
$$\|V V^\top - V' (V')^\top\|_{2 \to 2} \le
\frac{4 \sigma}{\gamma} \left(1 + \frac{k}{\tau} \|W + \Delta W\|_{2 \to 2}\right) + r(\eta).$$ -/
theorem traceRatio_perturbation_isLittleO [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.IsHermitian) (hW : W.PosDef) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    {V : Matrix n (Fin k) ℝ} (hV : IsTraceRatioMax B W V)
    (hγ : 0 < (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k - 1, by omega⟩ -
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k, hk⟩) :
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ (ΔB ΔW : Matrix n n ℝ), ΔB.IsHermitian → ΔW.IsHermitian →
          spectralNorm (fromCols ΔB ΔW) ≤ η →
            spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW ≤
              (1 + |traceRatio B W V|) * η ∧
            (W + ΔW).PosDef ∧
            (∃ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V') ∧
            ∀ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V' →
              spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ≤
                (4 * (spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW) /
                  ((hB.sub (hW.isHermitian.smul
                    (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k - 1, by omega⟩ -
                  (hB.sub (hW.isHermitian.smul
                    (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩)) *
                  (1 + (k : ℝ) /
                    (∑ i : Fin k, hW.isHermitian.eigenvalues₀
                      ⟨Fintype.card n - k + i.val, by omega⟩) *
                    spectralNorm (W + ΔW)) + r η := by
  obtain ⟨r, hr, hev⟩ := traceRatio_perturbation_sharp_isLittleO hB hW hk1 hk hV hγ
  refine ⟨r, hr, hev.mono fun η hη ΔB ΔW hΔB hΔW hnorm ↦ ?_⟩
  obtain ⟨hσ, hpd, hex, hall⟩ := hη ΔB ΔW hΔB hΔW hnorm
  refine ⟨hσ, hpd, hex, fun V' hV' ↦ (hall V' hV').trans ?_⟩
  have hτ_nonneg : 0 ≤ ∑ i : Fin k,
      hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩ :=
    Finset.sum_nonneg fun i _ ↦ hW.posSemidef.eigenvalues₀_nonneg _
  have hfac_nonneg : 0 ≤ 1 + (k : ℝ) /
      (∑ i : Fin k, hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - k + i.val, by omega⟩) *
      spectralNorm (W + ΔW) := by
    exact add_nonneg zero_le_one
      (mul_nonneg (div_nonneg (Nat.cast_nonneg k) hτ_nonneg) (spectralNorm_nonneg _))
  have hσ_nonneg : 0 ≤ spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW :=
    add_nonneg (spectralNorm_nonneg _) (mul_nonneg (abs_nonneg _) (spectralNorm_nonneg _))
  have hdiv_le :
      (spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW) /
        ((hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
          ⟨k - 1, by omega⟩ -
        (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
          ⟨k, hk⟩) ≤
      4 * (spectralNorm ΔB + |traceRatio B W V| * spectralNorm ΔW) /
        ((hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
          ⟨k - 1, by omega⟩ -
        (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
          ⟨k, hk⟩) :=
    div_le_div_of_nonneg_right (by linarith) hγ.le
  linarith [mul_le_mul_of_nonneg_right hdiv_le hfac_nonneg]

/-- **Zhang–Yang asymptotic perturbation theorem for positive-semidefinite numerator
$B \succeq 0$**: since $\rho(V) \ge 0$, the absolute value on $\rho(V)$ disappears from
$\sigma = \|\Delta B\|_{2 \to 2} + \rho(V) \|\Delta W\|_{2 \to 2}$. -/
theorem traceRatio_perturbation_isLittleO_of_posSemidef [DecidableEq n] {B W : Matrix n n ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card n)
    {V : Matrix n (Fin k) ℝ} (hV : IsTraceRatioMax B W V)
    (hγ : 0 < (hB.isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k - 1, by omega⟩ -
      (hB.isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀
        ⟨k, hk⟩) :
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ (ΔB ΔW : Matrix n n ℝ), ΔB.IsHermitian → ΔW.IsHermitian →
          spectralNorm (fromCols ΔB ΔW) ≤ η →
            spectralNorm ΔB + traceRatio B W V * spectralNorm ΔW ≤
              (1 + traceRatio B W V) * η ∧
            (W + ΔW).PosDef ∧
            (∃ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V') ∧
            ∀ V' : Matrix n (Fin k) ℝ, IsTraceRatioMax (B + ΔB) (W + ΔW) V' →
              spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ≤
                (4 * (spectralNorm ΔB + traceRatio B W V * spectralNorm ΔW) /
                  ((hB.isHermitian.sub (hW.isHermitian.smul
                    (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k - 1, by omega⟩ -
                  (hB.isHermitian.sub (hW.isHermitian.smul
                    (IsSelfAdjoint.all (traceRatioOpt B W k)))).eigenvalues₀ ⟨k, hk⟩)) *
                  (1 + (k : ℝ) /
                    (∑ i : Fin k, hW.isHermitian.eigenvalues₀
                      ⟨Fintype.card n - k + i.val, by omega⟩) *
                    spectralNorm (W + ΔW)) + r η := by
  have habs : |traceRatio B W V| = traceRatio B W V :=
    abs_of_nonneg (traceRatio_nonneg_of_posSemidef hB hW hk1 hV.mem_stiefelMatrixSet)
  simpa only [habs] using traceRatio_perturbation_isLittleO hB.isHermitian hW hk1 hk hV hγ

end AsymptoticPerturbation

/-! ### 4. Non-Degenerate Concrete Witnesses on `Fin 2` -/

section Witnesses

private def trpBasisZero : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def trpOffDiag (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else ε

private lemma trpOffDiag_isHermitian (ε : ℝ) : (trpOffDiag ε).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trpOffDiag]

private lemma spectralNorm_one_fin_two : spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp [Pi.norm_def, Finset.sup_const]
  simpa only [← spectralNorm_eq_l2OpNorm] using h

private lemma spectralNorm_trpOffDiag (ε : ℝ) : spectralNorm (trpOffDiag ε) = |ε| := by
  have hmul : (trpOffDiag ε)ᵀ * trpOffDiag ε = (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trpOffDiag, Matrix.mul_apply, sq]
  have hsq : spectralNorm (trpOffDiag ε) ^ 2 = |ε| ^ 2 := by
    rw [← spectralNorm_transpose_mul_self, hmul, spectralNorm_smul, spectralNorm_one_fin_two,
      mul_one, abs_of_nonneg (sq_nonneg ε), sq_abs]
  exact (sq_eq_sq₀ (spectralNorm_nonneg _) (abs_nonneg ε)).mp hsq

private lemma spectralNorm_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spectralNorm (Matrix.diagonal ![a, b]) = max a b := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0
    · simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1

/-- Sharp `Fin 2` witness for horizontal block concatenation: for $A = \mathrm{diag}(3, 0)$ and
$B = \mathrm{diag}(4, 0)$, $\|A\|_{2 \to 2} = 3$, $\|B\|_{2 \to 2} = 4$, and
$\|[A, B]\|_{2 \to 2} = 5 = \sqrt{3^2 + 4^2} < 3 + 4$, showing both strict block dominance and
exact sharpness of `Matrix.spectralNorm_fromCols_le_sqrt_sq_add_sq`. -/
theorem exists_fromCols_spectralNorm_sharp_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      spectralNorm A = 3 ∧ spectralNorm B = 4 ∧ spectralNorm (fromCols A B) = 5 ∧
      spectralNorm A < spectralNorm (fromCols A B) ∧
      spectralNorm B < spectralNorm (fromCols A B) ∧
      spectralNorm (fromCols A B) = Real.sqrt (spectralNorm A ^ 2 + spectralNorm B ^ 2) ∧
      spectralNorm (fromCols A B) < spectralNorm A + spectralNorm B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 0]
  have hA : spectralNorm A = 3 := by
    simpa [A] using spectralNorm_diagonal_fin_two (a := (3 : ℝ)) (b := 0) (by norm_num) le_rfl
  have hB : spectralNorm B = 4 := by
    simpa [B] using spectralNorm_diagonal_fin_two (a := (4 : ℝ)) (b := 0) (by norm_num) le_rfl
  have hgram : fromCols A B * (fromCols A B)ᵀ = Matrix.diagonal ![25, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; norm_num
  have hAB_sq : spectralNorm (fromCols A B) ^ 2 = 25 := by
    rw [← spectralNorm_mul_transpose_self, hgram]
    simpa using spectralNorm_diagonal_fin_two (a := (25 : ℝ)) (b := 0) (by norm_num) le_rfl
  have hAB : spectralNorm (fromCols A B) = 5 := by
    refine (sq_eq_sq₀ (spectralNorm_nonneg _) (by norm_num)).mp ?_
    linarith
  refine ⟨A, B, hA, hB, hAB, by linarith, by linarith, ?_, by linarith⟩
  rw [hA, hB, hAB]
  have h25 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num
  rw [h25, Real.sqrt_sq (by norm_num)]

/-- Non-degenerate `Fin 2` witness for `Matrix.posDef_add_of_spectralNorm_lt_eigenvalues₀_last`:
for $W = \mathrm{diag}(2, 1) \succ 0$ and the indefinite off-diagonal symmetric perturbation
$\Delta W = \bigl(\begin{smallmatrix} 0 & 1/2 \\ 1/2 & 0 \end{smallmatrix}\bigr)$,
$\|\Delta W\|_{2 \to 2} = 1/2 < 1 = \lambda_1(W)$ guarantees $W + \Delta W \succ 0$. -/
theorem exists_posDef_add_indefinite_fin_two :
    ∃ W ΔW : Matrix (Fin 2) (Fin 2) ℝ,
      W.PosDef ∧ ΔW.IsHermitian ∧ ¬ ΔW.PosSemidef ∧
      spectralNorm ΔW = 1 / 2 ∧ (W + ΔW).PosDef := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let ΔW : Matrix (Fin 2) (Fin 2) ℝ := trpOffDiag (1 / 2)
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hΔW : ΔW.IsHermitian := trpOffDiag_isHermitian (1 / 2)
  have hnot : ¬ ΔW.PosSemidef := fun hpsd ↦ by
    have hq := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ΔW, trpOffDiag, Matrix.of_apply] at hq
    norm_num at hq
  have hnorm : spectralNorm ΔW = 1 / 2 := by
    simpa [ΔW] using spectralNorm_trpOffDiag (1 / 2)
  have heig : hW.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 :=
    (congrFun (hW.isHermitian.eigenvalues₀_diagonal_two (a := (2 : ℝ)) (b := 1) (by norm_num))
      ⟨1, by decide⟩).trans rfl
  have hlt : spectralNorm ΔW < hW.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
    rw [hnorm, heig]; norm_num
  have hpd : (W + ΔW).PosDef :=
    posDef_add_of_spectralNorm_lt_eigenvalues₀_last hW hΔW (by decide) hlt
  exact ⟨W, ΔW, hW, hΔW, hnot, hnorm, hpd⟩

/-- Non-degenerate `Fin 2 × Fin 1` perturbation witness for `Matrix.abs_traceRatioOpt_add_sub_le`
and `Matrix.spectralNorm_orthonormalProjMat_sub_le_of_gap`: for $B = \mathrm{diag}(2, 0)$,
$W = I_2$, $\Delta B = \bigl(\begin{smallmatrix} 0 & 1/4 \\ 1/4 & 0 \end{smallmatrix}\bigr)$, and
$\Delta W = 0$, the unperturbed maximizer is $V = e_0$ with $\rho^* = 2$ and $\gamma = 2$, while
any perturbed maximizer $V'$ satisfies $0 < \rho^*(B + \Delta B, I_2, 1) - 2 \le 1/4$ and
$0 < \|V V^\top - V' (V')^\top\|_{2 \to 2} \le 1/3$. -/
theorem exists_traceRatioPerturbation_fin_two :
    ∃ (B W ΔB ΔW : Matrix (Fin 2) (Fin 2) ℝ) (V V' : Matrix (Fin 2) (Fin 1) ℝ),
      B.IsHermitian ∧ W.PosDef ∧ ΔB.IsHermitian ∧ ΔW.IsHermitian ∧
      IsTraceRatioMax B W V ∧ IsTraceRatioMax (B + ΔB) (W + ΔW) V' ∧
      0 < traceRatioOpt (B + ΔB) (W + ΔW) 1 - traceRatioOpt B W 1 ∧
      |traceRatioOpt (B + ΔB) (W + ΔW) 1 - traceRatioOpt B W 1| ≤ 1 / 4 ∧
      0 < spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ∧
      spectralNorm (orthonormalProjMat V - orthonormalProjMat V') ≤ 1 / 3 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ΔB : Matrix (Fin 2) (Fin 2) ℝ := trpOffDiag (1 / 4)
  let ΔW : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact diagonal_transpose _
  have hW_diag : W = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hW : W.PosDef := by
    rw [hW_diag]; exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hΔB : ΔB.IsHermitian := trpOffDiag_isHermitian (1 / 4)
  have hΔW : ΔW.IsHermitian := isHermitian_zero
  have hV_stiefel : trpBasisZero ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [trpBasisZero, Matrix.mul_apply]
  have htrW : ∀ U ∈ stiefelMatrixSet (Fin 2) (Fin 1), (Uᵀ * W * U).trace = 1 := fun U hU ↦ by
    rw [Matrix.mul_one, isOrthonormalCols_iff.mp hU, trace_one, Fintype.card_fin, Nat.cast_one]
  have htrB : ∀ U : Matrix (Fin 2) (Fin 1) ℝ,
      (Uᵀ * B * U).trace = 2 * U 0 0 ^ 2 := fun U ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, B, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hunit : ∀ U ∈ stiefelMatrixSet (Fin 2) (Fin 1), U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := fun U hU ↦ by
    have h00 := congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
  have hρV : traceRatio B W trpBasisZero = 2 := by
    rw [traceRatio_def, htrB, htrW trpBasisZero hV_stiefel, div_one]
    simp [trpBasisZero]
  have hV : IsTraceRatioMax B W trpBasisZero := by
    rw [isTraceRatioMax_iff]
    refine ⟨hV_stiefel, fun U hU ↦ ?_⟩
    change traceRatio B W U ≤ traceRatio B W trpBasisZero
    rw [hρV, traceRatio_def, htrB, htrW U hU, div_one]
    nlinarith [hunit U hU, sq_nonneg (U 1 0)]
  have hρ : traceRatioOpt B W 1 = 2 := by rw [← hV.traceRatio_eq_traceRatioOpt, hρV]
  have hW'_pd : (W + ΔW).PosDef := by simpa [ΔW] using hW
  obtain ⟨V', hV'⟩ := exists_isTraceRatioMax_of_posDef (B + ΔB) hW'_pd le_rfl (by decide)
  have hΔB_norm : spectralNorm ΔB = 1 / 4 := by
    simpa [ΔB] using spectralNorm_trpOffDiag (1 / 4)
  have hΔW_norm : spectralNorm ΔW = 0 := spectralNorm_zero
  have hτ_eq : ∑ i : Fin 1, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1 + i.val, by simp⟩ = 1 := by
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
    have hD : (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian :=
      hW_diag ▸ hW.isHermitian
    exact (congrFun
      ((IsHermitian.eigenvalues₀_congr hW_diag hW.isHermitian hD).trans
        (hD.eigenvalues₀_diagonal_two (a := (1 : ℝ)) (b := 1) le_rfl))
      ⟨Fintype.card (Fin 2) - 1, by simp⟩).trans rfl
  have hτ : ((1 : ℕ) : ℝ) * spectralNorm ΔW <
      ∑ i : Fin 1, hW.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1 + i.val, by simp⟩ := by
    rw [hτ_eq, hΔW_norm]; norm_num
  have hval_bound : |traceRatioOpt (B + ΔB) (W + ΔW) 1 - traceRatioOpt B W 1| ≤ 1 / 4 := by
    have h := abs_traceRatioOpt_add_sub_le B hW.isHermitian ΔB ΔW (k := 1) (by decide) hτ
    rw [hΔB_norm, hΔW_norm, hτ_eq] at h
    simpa only [Nat.cast_one, one_mul, mul_zero, add_zero, sub_zero, div_one] using h
  have hH_diag : B - traceRatioOpt B W 1 • W = Matrix.diagonal ![0, -2] := by
    rw [hρ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, W]
  have hγ_eq :
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W 1)))).eigenvalues₀
        ⟨0, by decide⟩ -
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W 1)))).eigenvalues₀
        ⟨1, by decide⟩ = 2 := by
    have hH := hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W 1)))
    have hD : (Matrix.diagonal ![0, -2] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := hH_diag ▸ hH
    have heig : hH.eigenvalues₀ = ![0, -2] :=
      (IsHermitian.eigenvalues₀_congr hH_diag hH hD).trans
        (hD.eigenvalues₀_diagonal_two (a := (0 : ℝ)) (b := -2) (by norm_num))
    have h0 : hH.eigenvalues₀ ⟨0, by decide⟩ = 0 := (congrFun heig ⟨0, by decide⟩).trans rfl
    have h1 : hH.eigenvalues₀ ⟨1, by decide⟩ = -2 := (congrFun heig ⟨1, by decide⟩).trans rfl
    linarith
  have hW'_norm : spectralNorm (W + ΔW) = 1 := by
    simpa [ΔW, W] using spectralNorm_one_fin_two
  have hE_lt : 2 * ((spectralNorm ΔB + |traceRatioOpt B W 1| * spectralNorm ΔW) +
      (((1 : ℕ) : ℝ) * (spectralNorm ΔB + |traceRatioOpt B W 1| * spectralNorm ΔW) /
        (∑ i : Fin 1, hW.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1 + i.val, by simp⟩ -
          ((1 : ℕ) : ℝ) * spectralNorm ΔW)) * spectralNorm (W + ΔW)) <
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W 1)))).eigenvalues₀
        ⟨0, by decide⟩ -
      (hB.sub (hW.isHermitian.smul (IsSelfAdjoint.all (traceRatioOpt B W 1)))).eigenvalues₀
        ⟨1, by decide⟩ := by
    rw [hΔB_norm, hΔW_norm, hτ_eq, hW'_norm, hγ_eq]
    norm_num
  have hproj_bound : spectralNorm (orthonormalProjMat trpBasisZero - orthonormalProjMat V') ≤
      1 / 3 := by
    have h := spectralNorm_orthonormalProjMat_sub_le_of_gap
      hB hW.isHermitian hΔB hΔW (k := 1) le_rfl (by decide) hτ hE_lt hV hV'
    rw [hΔB_norm, hΔW_norm, hτ_eq, hW'_norm, hγ_eq] at h
    norm_num at h
    exact h
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 40 / 41 else 9 / 41
  have hU_stiefel : U ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hU_val : traceRatio (B + ΔB) (W + ΔW) U = 3380 / 1681 := by
    have htrU : (Uᵀ * (W + ΔW) * U).trace = 1 := by
      simpa [ΔW] using htrW U hU_stiefel
    rw [traceRatio_def, htrU, div_one]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.add_apply, Fin.sum_univ_two, Fin.isValue, U, B, ΔB,
      trpOffDiag, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hval_gt : traceRatioOpt B W 1 < traceRatioOpt (B + ΔB) (W + ΔW) 1 := by
    have hle := hV'.traceRatio_le hU_stiefel
    rw [hV'.traceRatio_eq_traceRatioOpt, hU_val] at hle
    rw [hρ]
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3380 / 1681) hle
  have hproj_pos : 0 < spectralNorm (orthonormalProjMat trpBasisZero - orthonormalProjMat V') := by
    refine lt_of_le_of_ne (spectralNorm_nonneg _) (Ne.symm fun hzero ↦ ?_)
    have heq : orthonormalProjMat trpBasisZero = orthonormalProjMat V' :=
      sub_eq_zero.mp ((spectralNorm_eq_zero_iff _).mp hzero)
    obtain ⟨Q, hQ, hVQ⟩ :=
      (orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul
        hV'.mem_stiefelMatrixSet).mp heq
    have htr_eq : traceRatio (B + ΔB) (W + ΔW) V' = traceRatio (B + ΔB) (W + ΔW) trpBasisZero := by
      rw [hVQ, traceRatio_mul_orth (B + ΔB) (W + ΔW) trpBasisZero hQ]
    have htr0 : traceRatio (B + ΔB) (W + ΔW) trpBasisZero = 2 := by
      have htrW0 : (trpBasisZeroᵀ * (W + ΔW) * trpBasisZero).trace = 1 := by
        simpa [ΔW] using htrW trpBasisZero hV_stiefel
      rw [traceRatio_def, htrW0, div_one]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.add_apply, Fin.sum_univ_two, Fin.isValue, trpBasisZero,
        B, ΔB, trpOffDiag, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    rw [hV'.traceRatio_eq_traceRatioOpt] at htr_eq
    linarith
  exact ⟨B, W, ΔB, ΔW, trpBasisZero, V', hB, hW, hΔB, hΔW, hV, hV', sub_pos.mpr hval_gt,
    hval_bound, hproj_pos, hproj_bound⟩

end Witnesses

end Matrix
