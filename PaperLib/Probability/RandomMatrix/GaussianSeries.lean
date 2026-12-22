module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Symmetric Gaussian Matrix Series and the Oliveira–Tropp Operator-Norm Bound

Even trace moment bounds and operator-norm expectation inequalities for finite real symmetric
Gaussian matrix series `S(g) = ∑ i, g i • A i`, where `g` has i.i.d. standard normal entries.
The proof combines a deterministic spectral-Chebyshev inequality for symmetric matrix trace
derivatives with multivariate Gaussian integration by parts and Jensen's inequality.

## Main declarations

* `ProbabilityTheory.sum_trace_mul_pow_mul_mul_pow_le`: deterministic spectral-Chebyshev upper
  bound for symmetric matrix trace derivatives.
* `ProbabilityTheory.opNorm_toEuclideanLin_pow_two_mul_le_trace_pow`: deterministic bound
  `‖M‖^(2p) ≤ tr(M^(2p))` for real symmetric matrices (`1 ≤ p`).
* `ProbabilityTheory.integral_eval_mul_eq_integral_deriv_pi_gaussianReal_of_integrable`:
  coordinate Gaussian integration by parts on `ι → ℝ` under integrability hypotheses.
* `ProbabilityTheory.integrable_opNorm_gaussianMatrixSeries`: integrability of the Euclidean
  operator norm of a Gaussian matrix series.
* `ProbabilityTheory.integral_trace_pow_two_mul_gaussianMatrixSeries_le`: Oliveira–Tropp even
  trace moment bound `𝔼[tr(S(g)^(2p))] ≤ (2p)^p · k · σ²^p`.
* `ProbabilityTheory.integral_opNorm_gaussianMatrixSeries_le` and
  `ProbabilityTheory.integral_opNorm_gaussianMatrixSeries_le_max_two`: expected operator-norm
  bounds `𝔼[‖S(g)‖] ≤ 5 √σ² √(log k)` (`k ≥ 2`) and `5 √σ² √(log (max 2 k))` (all `k`).
* `ProbabilityTheory.counterexample_gaussianMatrixSeries_missing_sqrt`,
  `ProbabilityTheory.counterexample_gaussianMatrixSeries_dim_one`, and
  `ProbabilityTheory.gaussianMatrixSeries_witness_fin_two`: sharpness counterexamples for the
  square root on the variance proxy and the `k = 1` boundary, plus a non-vacuity witness on
  `Fin 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Deterministic symmetric matrix spectral and trace inequalities -/

section DeterministicMatrix

private lemma isHermitian_of_isSymm {κ : Type*} {M : Matrix κ κ ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j

private lemma toEuclideanLin_pow_eigenvectorBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsHermitian) (r : ℕ) (a : κ) :
    (M ^ r).toEuclideanLin (hM.eigenvectorBasis a) =
      (hM.eigenvalues a ^ r) • hM.eigenvectorBasis a := by
  induction r with
  | zero => simp [Matrix.toEuclideanLin]
  | succ r ih =>
    rw [pow_succ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have h1 : M.toEuclideanLin (hM.eigenvectorBasis a) =
        hM.eigenvalues a • hM.eigenvectorBasis a := by
      ext i
      have hmv := congrFun (hM.mulVec_eigenvectorBasis a) i
      simpa [Matrix.toLpLin_apply] using hmv
    change (M ^ r).toEuclideanLin (M.toEuclideanLin (hM.eigenvectorBasis a)) = _
    rw [h1, map_smul, ih, smul_smul, pow_succ']

private lemma trace_eq_sum_inner_orthonormalBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ κ ℝ) (e : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) :
    X.trace = ∑ a : κ, ⟪e a, X.toEuclideanLin (e a)⟫ := by
  obtain ⟨U, hU, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner X e
  have htr : ∑ a : κ, ⟪e a, X.toEuclideanLin (e a)⟫ = (U * X * star U).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun a _ ↦ (hdiag a).symm
  rw [htr, Matrix.trace_mul_comm (U * X) (star U), ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hU, one_mul]

private lemma trace_pow_eq_sum_eigenvalues_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsHermitian) (r : ℕ) :
    (M ^ r).trace = ∑ a : κ, hM.eigenvalues a ^ r := by
  rw [trace_eq_sum_inner_orthonormalBasis (M ^ r) hM.eigenvectorBasis]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toEuclideanLin_pow_eigenvectorBasis hM r a, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 a]
  ring

private lemma pow_add_pow_comm_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r s : ℕ) :
    x ^ r * y ^ s + x ^ s * y ^ r ≤ x ^ (r + s) + y ^ (r + s) := by
  have hprod : 0 ≤ (x ^ r - y ^ r) * (x ^ s - y ^ s) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy r))
        (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy s))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx r))
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx s))
  have hexp : (x ^ r - y ^ r) * (x ^ s - y ^ s) =
      x ^ (r + s) + y ^ (r + s) - (x ^ r * y ^ s + x ^ s * y ^ r) := by
    rw [pow_add, pow_add]; ring
  linarith

private lemma trace_mul_pow_mul_mul_pow_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M B : Matrix κ κ ℝ} (hM : M.IsHermitian) (hB : B.IsSymm) (r s : ℕ) :
    (B * M ^ r * B * M ^ s).trace =
      ∑ a : κ, ∑ b : κ,
        ⟪hM.eigenvectorBasis a, B.toEuclideanLin (hM.eigenvectorBasis b)⟫ ^ 2 *
          hM.eigenvalues a ^ s * hM.eigenvalues b ^ r := by
  set e := hM.eigenvectorBasis
  set μ := hM.eigenvalues
  have hB_symm : B.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm hB)
  rw [trace_eq_sum_inner_orthonormalBasis (B * M ^ r * B * M ^ s) e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hact : (B * M ^ r * B * M ^ s).toEuclideanLin (e a) =
      (μ a ^ s) • B.toEuclideanLin ((M ^ r).toEuclideanLin (B.toEuclideanLin (e a))) := by
    have hmul : (B * M ^ r * B * M ^ s).toEuclideanLin (e a) =
        B.toEuclideanLin ((M ^ r).toEuclideanLin
          (B.toEuclideanLin ((M ^ s).toEuclideanLin (e a)))) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, toEuclideanLin_pow_eigenvectorBasis hM s a, map_smul, map_smul, map_smul]
  rw [hact, real_inner_smul_right, ← hB_symm (e a) _]
  set v : EuclideanSpace ℝ κ := B.toEuclideanLin (e a)
  have hv : v = ∑ b : κ, ⟪e b, v⟫ • e b := (e.sum_repr' v).symm
  have hMv : (M ^ r).toEuclideanLin v = ∑ b : κ, (⟪e b, v⟫ * μ b ^ r) • e b := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, toEuclideanLin_pow_eigenvectorBasis hM r b, smul_smul]
  have hinner : ⟪v, (M ^ r).toEuclideanLin v⟫ = ∑ b : κ, ⟪e b, v⟫ ^ 2 * μ b ^ r := by
    rw [hMv]
    nth_rw 1 [hv]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single b]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 b]
      ring
    · intro d _ hdb
      rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.2 hdb.symm]
      ring
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsym : ⟪e b, B.toEuclideanLin (e a)⟫ = ⟪e a, B.toEuclideanLin (e b)⟫ := by
    rw [← hB_symm (e b) (e a), real_inner_comm]
  rw [show ⟪e b, v⟫ = ⟪e a, B.toEuclideanLin (e b)⟫ from hsym]
  ring

private lemma sum_trace_mul_pow_mul_mul_pow_le_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : M.IsSymm) {B : ι → Matrix κ κ ℝ}
    (hB : ∀ i, (B i).IsSymm) (q : ℕ) :
    ∑ i : ι, ∑ j : Fin (2 * q + 1),
        (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace ≤
      (2 * q + 1 : ℝ) * ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ *
        (M ^ (2 * q)).trace := by
  have hM_herm : M.IsHermitian := isHermitian_of_isSymm hM
  set e := hM_herm.eigenvectorBasis
  set μ := hM_herm.eigenvalues
  have hsingle (i : ι) (j : Fin (2 * q + 1)) :
      (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace ≤
        ∑ a : κ, μ a ^ (2 * q) * ⟪e a, (B i * B i).toEuclideanLin (e a)⟫ := by
    have hBi_symm : (B i).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm (hB i))
    let c : κ → κ → ℝ := fun a b ↦ ⟪e a, (B i).toEuclideanLin (e b)⟫
    have hc_symm (a b : κ) : c a b = c b a := by
      dsimp only [c]; rw [← hBi_symm (e a) (e b), real_inner_comm]
    have htr := trace_mul_pow_mul_mul_pow_eq hM_herm (hB i) (j : ℕ) (2 * q - (j : ℕ))
    have h2 : 2 * (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace ≤
        2 * ∑ a : κ, μ a ^ (2 * q) * ∑ b : κ, c a b ^ 2 := by
      have hcomm :
          ∑ a : κ, ∑ b : κ, c a b ^ 2 * μ a ^ (2 * q - (j : ℕ)) * μ b ^ (j : ℕ) =
            ∑ a : κ, ∑ b : κ, c a b ^ 2 * μ b ^ (2 * q - (j : ℕ)) * μ a ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hc_symm b a]
      have hsum_eq :
          2 * (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace =
            ∑ a : κ, ∑ b : κ, c a b ^ 2 *
              (μ a ^ (2 * q - (j : ℕ)) * μ b ^ (j : ℕ) +
                μ a ^ (j : ℕ) * μ b ^ (2 * q - (j : ℕ))) := by
        rw [htr, two_mul]
        conv_lhs => rhs; rw [hcomm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      have hrhs_eq :
          2 * ∑ a : κ, μ a ^ (2 * q) * ∑ b : κ, c a b ^ 2 =
            ∑ a : κ, ∑ b : κ, c a b ^ 2 * (μ a ^ (2 * q) + μ b ^ (2 * q)) := by
        have hswap : ∑ a : κ, ∑ b : κ, c a b ^ 2 * μ b ^ (2 * q) =
            ∑ a : κ, ∑ b : κ, c a b ^ 2 * μ a ^ (2 * q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hc_symm b a]
        calc 2 * ∑ a : κ, μ a ^ (2 * q) * ∑ b : κ, c a b ^ 2
            = 2 * ∑ a : κ, ∑ b : κ, c a b ^ 2 * μ a ^ (2 * q) := by
              congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ = (∑ a : κ, ∑ b : κ, c a b ^ 2 * μ a ^ (2 * q)) +
                (∑ a : κ, ∑ b : κ, c a b ^ 2 * μ b ^ (2 * q)) := by
              rw [two_mul, hswap]
          _ = ∑ a : κ, ∑ b : κ, c a b ^ 2 * (μ a ^ (2 * q) + μ b ^ (2 * q)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsum_eq, hrhs_eq]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hj : (j : ℕ) ≤ 2 * q := Nat.lt_succ_iff.mp j.isLt
      have hadd : (2 * q - (j : ℕ)) + (j : ℕ) = 2 * q := Nat.sub_add_cancel hj
      have h1 : μ a ^ (2 * q - (j : ℕ)) * μ b ^ (j : ℕ) ≤
          |μ a| ^ (2 * q - (j : ℕ)) * |μ b| ^ (j : ℕ) := by
        calc μ a ^ (2 * q - (j : ℕ)) * μ b ^ (j : ℕ)
            ≤ |μ a ^ (2 * q - (j : ℕ)) * μ b ^ (j : ℕ)| := le_abs_self _
          _ = |μ a| ^ (2 * q - (j : ℕ)) * |μ b| ^ (j : ℕ) := by rw [abs_mul, abs_pow, abs_pow]
      have h2' : μ a ^ (j : ℕ) * μ b ^ (2 * q - (j : ℕ)) ≤
          |μ a| ^ (j : ℕ) * |μ b| ^ (2 * q - (j : ℕ)) := by
        calc μ a ^ (j : ℕ) * μ b ^ (2 * q - (j : ℕ))
            ≤ |μ a ^ (j : ℕ) * μ b ^ (2 * q - (j : ℕ))| := le_abs_self _
          _ = |μ a| ^ (j : ℕ) * |μ b| ^ (2 * q - (j : ℕ)) := by rw [abs_mul, abs_pow, abs_pow]
      have hcheb := pow_add_pow_comm_le (abs_nonneg (μ a)) (abs_nonneg (μ b))
        (2 * q - (j : ℕ)) (j : ℕ)
      rw [hadd] at hcheb
      have heven (x : ℝ) : |x| ^ (2 * q) = x ^ (2 * q) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [heven, heven] at hcheb
      linarith
    have hparseval (a : κ) : ∑ b : κ, c a b ^ 2 = ⟪e a, (B i * B i).toEuclideanLin (e a)⟫ := by
      have hsq : ∑ b : κ, c a b ^ 2 = ‖(B i).toEuclideanLin (e a)‖ ^ 2 := by
        have hp := e.sum_sq_norm_inner_right ((B i).toEuclideanLin (e a))
        rw [← hp]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, hc_symm a b]
      rw [hsq, ← real_inner_self_eq_norm_sq, hBi_symm (e a) _]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hle : (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace ≤
        ∑ a : κ, μ a ^ (2 * q) * ∑ b : κ, c a b ^ 2 := by linarith
    simpa only [hparseval] using hle
  have hfixed_j (j : Fin (2 * q + 1)) :
      ∑ i : ι, (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace ≤
        ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ * (M ^ (2 * q)).trace := by
    calc ∑ i : ι, (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace
        ≤ ∑ i : ι, ∑ a : κ, μ a ^ (2 * q) * ⟪e a, (B i * B i).toEuclideanLin (e a)⟫ :=
          Finset.sum_le_sum fun i _ ↦ hsingle i j
      _ = ∑ a : κ, μ a ^ (2 * q) *
            ⟪e a, (∑ i : ι, B i * B i).toEuclideanLin (e a)⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, map_sum, LinearMap.sum_apply, inner_sum]
      _ ≤ ∑ a : κ, μ a ^ (2 * q) *
            ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hμ_nn : 0 ≤ μ a ^ (2 * q) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
          refine mul_le_mul_of_nonneg_left ?_ hμ_nn
          have hcs := real_inner_le_norm (e a)
            ((∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap (e a))
          have hop := (∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap.le_opNorm (e a)
          have hea : ‖e a‖ = 1 := e.orthonormal.1 a
          change ⟪e a, (∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap (e a)⟫ ≤ _
          calc ⟪e a, (∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap (e a)⟫
              ≤ ‖e a‖ * ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap (e a)‖ := hcs
            _ ≤ ‖e a‖ * (‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ * ‖e a‖) :=
                mul_le_mul_of_nonneg_left hop (norm_nonneg _)
            _ = ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ := by
                rw [hea]; ring
      _ = ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ * (M ^ (2 * q)).trace := by
          rw [← Finset.sum_mul, trace_pow_eq_sum_eigenvalues_pow hM_herm (2 * q), mul_comm]
  rw [Finset.sum_comm]
  calc ∑ j : Fin (2 * q + 1), ∑ i : ι, (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace
      ≤ ∑ _ : Fin (2 * q + 1),
          ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ * (M ^ (2 * q)).trace :=
        Finset.sum_le_sum fun j _ ↦ hfixed_j j
    _ = (2 * q + 1 : ℝ) * ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ *
          (M ^ (2 * q)).trace := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Deterministic spectral-Chebyshev trace bound.** For a real symmetric matrix `M`, a finite
family `B` of real symmetric matrices, and `p ≥ 1`,
`∑ i, ∑ j : Fin (2p - 1), tr(B i * M^j * B i * M^(2p - 2 - j))` is bounded by
`(2p - 1) ‖∑ i, B i^2‖ tr(M^(2p - 2))`. -/
theorem sum_trace_mul_pow_mul_mul_pow_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) {B : ι → Matrix κ κ ℝ} (hB : ∀ i, (B i).IsSymm)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ i : ι, ∑ j : Fin (2 * p - 1),
        (B i * M ^ (j : ℕ) * B i * M ^ (2 * p - 2 - (j : ℕ))).trace ≤
      (2 * p - 1 : ℝ) * ‖(∑ i : ι, B i * B i).toEuclideanLin.toContinuousLinearMap‖ *
        (M ^ (2 * p - 2)).trace := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h1 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  have h2 : 2 * (q + 1) - 2 = 2 * q := by omega
  have hcast : (2 * ((q + 1 : ℕ) : ℝ) - 1) = (2 * q + 1 : ℝ) := by push_cast; ring
  have hsum : ∑ i : ι, ∑ j : Fin (2 * (q + 1) - 1),
        (B i * M ^ (j : ℕ) * B i * M ^ (2 * (q + 1) - 2 - (j : ℕ))).trace =
      ∑ i : ι, ∑ j : Fin (2 * q + 1),
        (B i * M ^ (j : ℕ) * B i * M ^ (2 * q - (j : ℕ))).trace := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h2]
    exact Fintype.sum_equiv (finCongr h1) _ _ fun j ↦ rfl
  rw [hsum, h2, hcast]
  exact sum_trace_mul_pow_mul_mul_pow_le_aux hM hB q

private lemma exists_pi_norm_eq_abs {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ∃ a₀ : ι, ‖v‖ = |v a₀| := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : ι ↦ ‖v a‖₊)
  refine ⟨a₀, ?_⟩
  have hsup : Finset.univ.sup (fun a : ι ↦ ‖v a‖₊) = Finset.univ.sup' Finset.univ_nonempty
      (fun a : ι ↦ ‖v a‖₊) :=
    le_antisymm (Finset.sup_le fun a ha ↦ Finset.le_sup' (fun b : ι ↦ ‖v b‖₊) ha)
      (Finset.sup'_le _ _ fun a ha ↦ Finset.le_sup (f := fun b : ι ↦ ‖v b‖₊) ha)
  rw [Pi.norm_def, hsup, ha₀]
  simp [Real.norm_eq_abs]

/-- **Spectral norm vs. even trace moment.** For every real symmetric matrix `M` and `p ≥ 1`,
`‖M‖^(2p) ≤ tr(M^(2p))`. -/
theorem opNorm_toEuclideanLin_pow_two_mul_le_trace_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) {p : ℕ} (hp : 1 ≤ p) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * p) ≤ (M ^ (2 * p)).trace := by
  have hM_herm : M.IsHermitian := isHermitian_of_isSymm hM
  set e := hM_herm.eigenvectorBasis
  set μ := hM_herm.eigenvalues
  have htr : (M ^ (2 * p)).trace = ∑ a : κ, μ a ^ (2 * p) :=
    trace_pow_eq_sum_eigenvalues_pow hM_herm (2 * p)
  rw [htr]
  by_cases hne : Nonempty κ
  · have hμ_bound (v : EuclideanSpace ℝ κ) :
        ‖M.toEuclideanLin.toContinuousLinearMap v‖ ≤ ‖μ‖ * ‖v‖ := by
      have hv : v = ∑ a : κ, ⟪e a, v⟫ • e a := (e.sum_repr' v).symm
      have hMv : M.toEuclideanLin v = ∑ a : κ, (μ a * ⟪e a, v⟫) • e a := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, show M.toEuclideanLin (e a) = μ a • e a by
          simpa using toEuclideanLin_pow_eigenvectorBasis hM_herm 1 a, smul_smul, mul_comm]
      have hnorm_sq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (‖μ‖ * ‖v‖) ^ 2 := by
        have hLHS : ‖M.toEuclideanLin v‖ ^ 2 = ∑ a : κ, (μ a * ⟪e a, v⟫) ^ 2 := by
          rw [hMv, ← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single a]
          · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
              e.orthonormal.1 a]
            ring
          · intro b _ hba
            rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.2 hba.symm]
            ring
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hv_sq : ‖v‖ ^ 2 = ∑ a : κ, ⟪e a, v⟫ ^ 2 := by
          rw [← e.sum_sq_norm_inner_right v]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        rw [hLHS, mul_pow, hv_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have ha : |μ a| ≤ ‖μ‖ := norm_le_pi_norm μ a
        rw [← sq_abs (μ a)]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      change ‖M.toEuclideanLin v‖ ≤ ‖μ‖ * ‖v‖
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hnorm_sq
    have hop : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖μ‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) hμ_bound
    have : Nonempty κ := hne
    obtain ⟨a₀, ha₀⟩ := exists_pi_norm_eq_abs μ
    calc ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * p)
        ≤ ‖μ‖ ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) hop (2 * p)
      _ = |μ a₀| ^ (2 * p) := by rw [ha₀]
      _ = μ a₀ ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
      _ ≤ ∑ a : κ, μ a ^ (2 * p) :=
          Finset.single_le_sum (f := fun a : κ ↦ μ a ^ (2 * p))
            (fun a _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p) (Finset.mem_univ a₀)
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    have hzero : M.toEuclideanLin.toContinuousLinearMap = 0 := by
      ext v i; exact IsEmpty.elim ‹IsEmpty κ› i
    rw [hzero, norm_zero, zero_pow (by omega : 2 * p ≠ 0)]
    simp

end DeterministicMatrix

/-! ### 2. Coordinate Gaussian integration by parts and polynomial integrability -/

section GaussianIBP

/-- **Coordinate Gaussian integration by parts on `ℝ^ι` (integrable form).** If `x ↦ x a * f x`
and `g` are integrable under `Measure.pi fun _ : ι ↦ gaussianReal 0 1` and `∂_{x_a} f = g`
everywhere, then `𝔼[x a * f x] = 𝔼[g x]`. -/
theorem integral_eval_mul_eq_integral_deriv_pi_gaussianReal_of_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) {f g : (ι → ℝ) → ℝ}
    (hf_int : Integrable (fun x ↦ x a * f x) (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hg_int : Integrable g (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f (Function.update x a s))
      (g (Function.update x a t)) t) :
    ∫ x, x a * f x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, g x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) a
  have hLHS_int : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * f (Function.update q.1 a q.2))
      (μ.prod γ) :=
    (hmp.integrable_comp_of_integrable hf_int).congr (ae_of_all _ fun q ↦ by simp)
  have hRHS_int :
      Integrable (fun q : (ι → ℝ) × ℝ ↦ g (Function.update q.1 a q.2)) (μ.prod γ) :=
    hmp.integrable_comp_of_integrable hg_int
  have hLHS_eq : ∫ x, x a * f x ∂μ =
      ∫ q : (ι → ℝ) × ℝ, q.2 * f (Function.update q.1 a q.2) ∂(μ.prod γ) := by
    have h := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hf_int.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    simpa only [Function.update_self] using h
  have hRHS_eq : ∫ x, g x ∂μ =
      ∫ q : (ι → ℝ) × ℝ, g (Function.update q.1 a q.2) ∂(μ.prod γ) := by
    have h := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hg_int.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h
  rw [hLHS_eq, hRHS_eq, integral_prod _ hLHS_int, integral_prod _ hRHS_int]
  refine integral_congr_ae ?_
  filter_upwards [hLHS_int.prod_right_ae, hRHS_int.prod_right_ae] with x hslice_xf hslice_g
  have hder_eq : deriv (fun s : ℝ ↦ f (Function.update x a s)) =
      fun t ↦ g (Function.update x a t) := funext fun t ↦ (hderiv x t).deriv
  have hslice_der : Integrable (deriv (fun s : ℝ ↦ f (Function.update x a s))) γ := by
    rwa [hder_eq]
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ f (Function.update x a s)) (fun t ↦ (hderiv x t).differentiableAt)
    hslice_xf hslice_der, hder_eq]

private lemma integrable_abs_pow_gaussianReal (m : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ m) (gaussianReal 0 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmem : MemLp (id : ℝ → ℝ) (m : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal m
    have hm_ne : ((m : ℝ≥0) : ENNReal) ≠ 0 := by exact_mod_cast hm
    have hfin := hmem.integrable_norm_rpow hm_ne ENNReal.coe_ne_top
    refine hfin.congr (ae_of_all _ fun t ↦ ?_)
    simp [Real.norm_eq_abs]

private lemma integrable_norm_pow_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ℕ) :
    Integrable (fun g : ι → ℝ ↦ ‖g‖ ^ m) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (i : ι) : Integrable (fun g : ι → ℝ ↦ |g i| ^ m) μ :=
    ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp
      (integrable_abs_pow_gaussianReal m).aestronglyMeasurable).mpr
      (integrable_abs_pow_gaussianReal m)
  refine ((integrable_const (1 : ℝ)).add
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i)).mono'
    (continuous_norm.pow m).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg g) m)]
  by_cases hm : m = 0
  · subst hm
    dsimp only [Pi.add_apply]
    simp
  · by_cases hne : Nonempty ι
    · have : Nonempty ι := hne
      obtain ⟨i₀, hi₀⟩ := exists_pi_norm_eq_abs g
      rw [hi₀]
      have hle : |g i₀| ^ m ≤ ∑ i : ι, |g i| ^ m :=
        Finset.single_le_sum (f := fun i : ι ↦ |g i| ^ m)
          (fun i _ ↦ pow_nonneg (abs_nonneg _) m) (Finset.mem_univ i₀)
      dsimp only [Pi.add_apply]
      linarith
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      have hg0 : g = 0 := Subsingleton.elim g 0
      rw [hg0, norm_zero, zero_pow hm]
      simp

private lemma opNorm_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (g : ι → ℝ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℝ)
    ‖∑ i : ι, g i • A i‖ ≤ (∑ i : ι, ‖A i‖) * ‖g‖ := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℝ)
  let _ := Matrix.instL2OpNormedSpace (m := κ) (n := κ) (𝕜 := ℝ)
  calc ‖∑ i : ι, g i • A i‖
      ≤ ∑ i : ι, ‖g i • A i‖ := norm_sum_le _ _
    _ = ∑ i : ι, |g i| * ‖A i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, ‖g‖ * ‖A i‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm g i) (norm_nonneg _)
    _ = (∑ i : ι, ‖A i‖) * ‖g‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma l2_opNorm_pow_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ κ ℝ) (r : ℕ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℝ)
    ‖X ^ r‖ ≤ ‖X‖ ^ r := by
  open scoped Matrix.Norms.L2Operator in
  induction r with
  | zero => simpa using Matrix.l2_opNorm_one_le (n := κ) (𝕜 := ℝ)
  | succ r ih =>
    dsimp only at ih ⊢
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul (X ^ r) X).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg X))

private lemma l2_opNorm_series_pow_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (g : ι → ℝ) (r : ℕ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℝ)
    ‖(∑ i : ι, g i • A i) ^ r‖ ≤ (∑ i : ι, ‖A i‖) ^ r * ‖g‖ ^ r := by
  open scoped Matrix.Norms.L2Operator in
  exact (l2_opNorm_pow_le _ r).trans (by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_sum_smul_le A g) r)

private lemma continuous_series {ι κ : Type*} [Fintype ι] (A : ι → Matrix κ κ ℝ) :
    Continuous (fun g : ι → ℝ ↦ ∑ i : ι, g i • A i) := by
  fun_prop

private lemma integrable_of_continuous_norm_le_const_mul_norm_pow {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (C : ℝ) (m : ℕ)
    (hb : ∀ g, ‖f g‖ ≤ C * ‖g‖ ^ m) :
    Integrable f (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((integrable_norm_pow_pi_gaussianReal (ι := ι) m).const_mul C).mono'
    hf.aestronglyMeasurable (ae_of_all _ hb)

/-- **Integrability of the operator norm of a Gaussian matrix series.** For any finite family
`A : ι → Matrix κ κ ℝ`, the Euclidean operator norm of `∑ i, g i • A i` is integrable under
the product standard Gaussian law. -/
theorem integrable_opNorm_gaussianMatrixSeries {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : ι → Matrix κ κ ℝ) :
    Integrable (fun g : ι → ℝ ↦
        ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  refine integrable_of_continuous_norm_le_const_mul_norm_pow
    ((Matrix.continuous_toEuclideanCLM.comp (continuous_series A)).norm)
    (∑ i : ι, ‖A i‖) 1 fun g ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_one]
  exact opNorm_sum_smul_le A g

private lemma integrable_opNorm_pow_gaussianMatrixSeries {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : ι → Matrix κ κ ℝ) (m : ℕ) :
    Integrable (fun g : ι → ℝ ↦
        ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖ ^ m)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  refine integrable_of_continuous_norm_le_const_mul_norm_pow
    (((Matrix.continuous_toEuclideanCLM.comp (continuous_series A)).norm).pow m)
    ((∑ i : ι, ‖A i‖) ^ m) m fun g ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) m), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_sum_smul_le A g) m

private lemma integrable_trace_pow_gaussianMatrixSeries {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : ι → Matrix κ κ ℝ) (r : ℕ) :
    Integrable (fun g : ι → ℝ ↦ ((∑ i : ι, g i • A i) ^ r).trace)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous (fun g : ι → ℝ ↦ ((∑ i : ι, g i • A i) ^ r).trace) := by
    have : Continuous (fun g : ι → ℝ ↦ (∑ i : ι, g i • A i) ^ r) := (continuous_series A).pow r
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  refine integrable_of_continuous_norm_le_const_mul_norm_pow hcont
    ((Fintype.card κ : ℝ) * (∑ i : ι, ‖A i‖) ^ r) r fun g ↦ ?_
  calc ‖((∑ i : ι, g i • A i) ^ r).trace‖
      ≤ (Fintype.card κ : ℝ) * ‖(∑ i : ι, g i • A i) ^ r‖ :=
        Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card κ : ℝ) * ((∑ i : ι, ‖A i‖) ^ r * ‖g‖ ^ r) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_series_pow_le A g r) (Nat.cast_nonneg _)
    _ = (Fintype.card κ : ℝ) * (∑ i : ι, ‖A i‖) ^ r * ‖g‖ ^ r := by ring

private lemma integrable_eval_mul_trace_mul_pow_gaussianMatrixSeries {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A : ι → Matrix κ κ ℝ) (a : ι) (r : ℕ) :
    Integrable (fun g : ι → ℝ ↦ g a * (A a * (∑ i : ι, g i • A i) ^ r).trace)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous (fun g : ι → ℝ ↦ g a * (A a * (∑ i : ι, g i • A i) ^ r).trace) := by
    have : Continuous (fun g : ι → ℝ ↦ A a * (∑ i : ι, g i • A i) ^ r) :=
      continuous_const.mul ((continuous_series A).pow r)
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  refine integrable_of_continuous_norm_le_const_mul_norm_pow hcont
    ((Fintype.card κ : ℝ) * ‖A a‖ * (∑ i : ι, ‖A i‖) ^ r) (r + 1) fun g ↦ ?_
  have htr : ‖(A a * (∑ i : ι, g i • A i) ^ r).trace‖ ≤
      (Fintype.card κ : ℝ) * (‖A a‖ * ((∑ i : ι, ‖A i‖) ^ r * ‖g‖ ^ r)) :=
    (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (l2_opNorm_series_pow_le A g r) (norm_nonneg _)))
        (Nat.cast_nonneg _))
  rw [norm_mul]
  calc ‖g a‖ * ‖(A a * (∑ i : ι, g i • A i) ^ r).trace‖
      ≤ ‖g‖ * ((Fintype.card κ : ℝ) * (‖A a‖ * ((∑ i : ι, ‖A i‖) ^ r * ‖g‖ ^ r))) :=
        mul_le_mul (norm_le_pi_norm g a) htr (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card κ : ℝ) * ‖A a‖ * (∑ i : ι, ‖A i‖) ^ r * ‖g‖ ^ (r + 1) := by
        rw [pow_succ]; ring

private lemma integrable_trace_quad_gaussianMatrixSeries {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : ι → Matrix κ κ ℝ) (a : ι) (r s : ℕ) :
    Integrable (fun g : ι → ℝ ↦
        (A a * (∑ i : ι, g i • A i) ^ r * A a * (∑ i : ι, g i • A i) ^ s).trace)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  set L : ℝ := ∑ i : ι, ‖A i‖
  have hcont : Continuous (fun g : ι → ℝ ↦
      (A a * (∑ i : ι, g i • A i) ^ r * A a * (∑ i : ι, g i • A i) ^ s).trace) := by
    have : Continuous (fun g : ι → ℝ ↦
        A a * (∑ i : ι, g i • A i) ^ r * A a * (∑ i : ι, g i • A i) ^ s) :=
      ((continuous_const.mul ((continuous_series A).pow r)).mul continuous_const).mul
        ((continuous_series A).pow s)
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  refine integrable_of_continuous_norm_le_const_mul_norm_pow hcont
    ((Fintype.card κ : ℝ) * ‖A a‖ ^ 2 * L ^ (r + s)) (r + s) fun g ↦ ?_
  set S := ∑ i : ι, g i • A i
  have h2 : ‖A a * S ^ r * A a * S ^ s‖ ≤ ‖A a‖ * ‖S ^ r‖ * ‖A a‖ * ‖S ^ s‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
      (norm_nonneg _))
  have hmul : ‖S ^ r‖ * ‖S ^ s‖ ≤ (L ^ r * ‖g‖ ^ r) * (L ^ s * ‖g‖ ^ s) :=
    mul_le_mul (l2_opNorm_series_pow_le A g r) (l2_opNorm_series_pow_le A g s)
      (norm_nonneg _) (by positivity)
  have hprod : ‖A a‖ * ‖S ^ r‖ * ‖A a‖ * ‖S ^ s‖ ≤
      ‖A a‖ ^ 2 * L ^ (r + s) * ‖g‖ ^ (r + s) := by
    calc ‖A a‖ * ‖S ^ r‖ * ‖A a‖ * ‖S ^ s‖
        = ‖A a‖ ^ 2 * (‖S ^ r‖ * ‖S ^ s‖) := by ring
      _ ≤ ‖A a‖ ^ 2 * ((L ^ r * ‖g‖ ^ r) * (L ^ s * ‖g‖ ^ s)) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      _ = ‖A a‖ ^ 2 * L ^ (r + s) * ‖g‖ ^ (r + s) := by rw [pow_add, pow_add]; ring
  calc ‖(A a * S ^ r * A a * S ^ s).trace‖
      ≤ (Fintype.card κ : ℝ) * ‖A a * S ^ r * A a * S ^ s‖ :=
        Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card κ : ℝ) * (‖A a‖ ^ 2 * L ^ (r + s) * ‖g‖ ^ (r + s)) :=
        mul_le_mul_of_nonneg_left (h2.trans hprod) (Nat.cast_nonneg _)
    _ = (Fintype.card κ : ℝ) * ‖A a‖ ^ 2 * L ^ (r + s) * ‖g‖ ^ (r + s) := by ring

private lemma hasDerivAt_matrix_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : ℝ → Matrix κ κ ℝ} {M' : Matrix κ κ ℝ} {t : ℝ}
    (hM : let _ := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℝ)
          let _ := Matrix.instL2OpNormedSpace (m := κ) (n := κ) (𝕜 := ℝ)
          HasDerivAt M M' t) (r : ℕ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℝ)
    let _ := Matrix.instL2OpNormedSpace (m := κ) (n := κ) (𝕜 := ℝ)
    HasDerivAt (fun s ↦ M s ^ r)
      (∑ j : Fin r, M t ^ (j : ℕ) * M' * M t ^ (r - 1 - (j : ℕ))) t := by
  let _ := Matrix.instL2OpNormedRing (n := κ) (𝕜 := ℝ)
  let _ := Matrix.l2OpNormedAlgebraReal (n := κ) (𝕜 := ℝ)
  induction r with
  | zero => simpa using hasDerivAt_const t (1 : Matrix κ κ ℝ)
  | succ r ih =>
    have hmul := ih.mul hM
    convert hmul using 1
    · funext s; exact pow_succ (M s) r
    · rw [Fin.sum_univ_castSucc, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < r := j.isLt
        rw [Fin.val_castSucc, mul_assoc, mul_assoc, ← pow_succ,
          show r - 1 - (j : ℕ) + 1 = r + 1 - 1 - (j : ℕ) by omega, ← mul_assoc]
      · simp

private lemma hasDerivAt_trace_mul_series_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : ι → Matrix κ κ ℝ) (a : ι) (r : ℕ) (g : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (A a * (∑ i : ι, Function.update g a s i • A i) ^ r).trace)
      (∑ j : Fin r,
        (A a * (∑ i : ι, Function.update g a t i • A i) ^ (j : ℕ) * A a *
          (∑ i : ι, Function.update g a t i • A i) ^ (r - 1 - (j : ℕ))).trace) t := by
  let _ := Matrix.instL2OpNormedRing (n := κ) (𝕜 := ℝ)
  let _ := Matrix.l2OpNormedAlgebraReal (n := κ) (𝕜 := ℝ)
  let S : ℝ → Matrix κ κ ℝ := fun s ↦ ∑ i : ι, Function.update g a s i • A i
  have hS_decomp (s : ℝ) : S s = s • A a + ∑ i ∈ Finset.univ.erase a, g i • A i := by
    dsimp only [S]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hS_deriv : HasDerivAt S (A a) t := by
    have h := ((hasDerivAt_id t).smul_const (A a)).add_const
      (∑ i ∈ Finset.univ.erase a, g i • A i)
    simp only [one_smul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hS_decomp)
  have hpow_deriv := hasDerivAt_matrix_pow hS_deriv r
  let L : Matrix κ κ ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (A a * X).trace
      map_add' := fun X Y ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  let Lc : Matrix κ κ ℝ →L[ℝ] ℝ := L.toContinuousLinearMap
  have hcomp : HasDerivAt (fun s ↦ Lc (S s ^ r))
      (Lc (∑ j : Fin r, S t ^ (j : ℕ) * A a * S t ^ (r - 1 - (j : ℕ)))) t :=
    Lc.hasFDerivAt.comp_hasDerivAt t hpow_deriv
  have hval : Lc (∑ j : Fin r, S t ^ (j : ℕ) * A a * S t ^ (r - 1 - (j : ℕ))) =
      ∑ j : Fin r, (A a * S t ^ (j : ℕ) * A a * S t ^ (r - 1 - (j : ℕ))).trace := by
    change (A a * ∑ j : Fin r, S t ^ (j : ℕ) * A a * S t ^ (r - 1 - (j : ℕ))).trace = _
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_assoc]
  rw [hval] at hcomp
  exact hcomp

end GaussianIBP

/-! ### 3. Oliveira–Tropp trace moment and operator-norm expectation bounds -/

section OliveiraTropp

private lemma isSymm_sum_smul {ι κ : Type*} [Fintype ι] {A : ι → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).IsSymm) (g : ι → ℝ) :
    (∑ i : ι, g i • A i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, (hA i).eq]

private lemma integral_trace_pow_two_mul_succ_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (q : ℕ) :
    ∫ g : ι → ℝ, ((∑ i : ι, g i • A i) ^ (2 * (q + 1))).trace
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (2 * q + 1 : ℝ) * ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖ *
        ∫ g : ι → ℝ, ((∑ i : ι, g i • A i) ^ (2 * q)).trace
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set S : (ι → ℝ) → Matrix κ κ ℝ := fun g ↦ ∑ i : ι, g i • A i
  have hexpand (g : ι → ℝ) :
      (S g ^ (2 * (q + 1))).trace = ∑ i : ι, g i * (A i * S g ^ (2 * q + 1)).trace := by
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, pow_succ']
    dsimp only [S]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change ∫ g, (S g ^ (2 * (q + 1))).trace ∂μ ≤ _
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_eval_mul_trace_mul_pow_gaussianMatrixSeries A i (2 * q + 1)]
  have hibp (i : ι) :
      ∫ g, g i * (A i * S g ^ (2 * q + 1)).trace ∂μ =
        ∫ g, (∑ j : Fin (2 * q + 1),
          (A i * S g ^ (j : ℕ) * A i * S g ^ (2 * q - (j : ℕ))).trace) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal_of_integrable i
      (integrable_eval_mul_trace_mul_pow_gaussianMatrixSeries A i (2 * q + 1))
      (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_trace_quad_gaussianMatrixSeries A i (j : ℕ) (2 * q - (j : ℕ)))
      (fun g t ↦ ?_)
    simpa only [Nat.add_sub_cancel] using
      hasDerivAt_trace_mul_series_pow A i (2 * q + 1) g t
  have hsum_ibp :
      ∑ i : ι, ∫ g, g i * (A i * S g ^ (2 * q + 1)).trace ∂μ =
        ∑ i : ι, ∫ g, (∑ j : Fin (2 * q + 1),
          (A i * S g ^ (j : ℕ) * A i * S g ^ (2 * q - (j : ℕ))).trace) ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ hibp i
  have hint_i (i : ι) : Integrable (fun g : ι → ℝ ↦
      ∑ j : Fin (2 * q + 1),
        (A i * S g ^ (j : ℕ) * A i * S g ^ (2 * q - (j : ℕ))).trace) μ :=
    integrable_finsetSum Finset.univ fun (j : Fin (2 * q + 1)) _ ↦
      integrable_trace_quad_gaussianMatrixSeries A i (j : ℕ) (2 * q - (j : ℕ))
  rw [hsum_ibp, ← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hmono :
      ∫ g, (∑ i : ι, ∑ j : Fin (2 * q + 1),
          (A i * S g ^ (j : ℕ) * A i * S g ^ (2 * q - (j : ℕ))).trace) ∂μ ≤
        ∫ g, ((2 * q + 1 : ℝ) * ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖ *
          (S g ^ (2 * q)).trace) ∂μ := by
    refine integral_mono
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_trace_quad_gaussianMatrixSeries A i (j : ℕ) (2 * q - (j : ℕ)))
      ((integrable_trace_pow_gaussianMatrixSeries A (2 * q)).const_mul _)
      (fun g ↦ sum_trace_mul_pow_mul_mul_pow_le_aux (isSymm_sum_smul hA g) hA q)
  exact hmono.trans_eq (integral_const_mul _ _)

/-- **Oliveira–Tropp even trace moment inequality.** For a finite family `A` of real symmetric
`κ × κ` matrices, `S(g) = ∑ i, g i • A i` with i.i.d. standard normal coefficients, and every
`p : ℕ`,
`𝔼[tr(S(g)^(2p))] ≤ (2p)^p · |κ| · ‖∑ i, A i^2‖^p`. -/
theorem integral_trace_pow_two_mul_gaussianMatrixSeries_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (p : ℕ) :
    ∫ g : ι → ℝ, ((∑ i : ι, g i • A i) ^ (2 * p)).trace
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (2 * p : ℝ) ^ p * (Fintype.card κ : ℝ) *
        ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set σ2 : ℝ := ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖
  have hprod :
      ∫ g : ι → ℝ, ((∑ i : ι, g i • A i) ^ (2 * p)).trace ∂μ ≤
        ((∏ j ∈ Finset.range p, (2 * j + 1) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * σ2 ^ p := by
    induction p with
    | zero =>
      simp [μ, Matrix.trace]
    | succ q ih =>
      have hstep := integral_trace_pow_two_mul_succ_le hA q
      have hnn : 0 ≤ (2 * (q : ℝ) + 1) * σ2 := by positivity
      calc ∫ g : ι → ℝ, ((∑ i : ι, g i • A i) ^ (2 * (q + 1))).trace ∂μ
          ≤ (2 * q + 1 : ℝ) * σ2 *
              ∫ g : ι → ℝ, ((∑ i : ι, g i • A i) ^ (2 * q)).trace ∂μ := hstep
        _ ≤ (2 * q + 1 : ℝ) * σ2 *
              (((∏ j ∈ Finset.range q, (2 * j + 1) : ℕ) : ℝ) * (Fintype.card κ : ℝ) *
                σ2 ^ q) :=
            mul_le_mul_of_nonneg_left ih hnn
        _ = ((∏ j ∈ Finset.range (q + 1), (2 * j + 1) : ℕ) : ℝ) * (Fintype.card κ : ℝ) *
              σ2 ^ (q + 1) := by
            rw [Finset.prod_range_succ, pow_succ]
            push_cast
            ring
  have hfac_nat : ∏ j ∈ Finset.range p, (2 * j + 1) ≤ (2 * p) ^ p := by
    calc ∏ j ∈ Finset.range p, (2 * j + 1)
        ≤ ∏ _ ∈ Finset.range p, (2 * p) :=
          Finset.prod_le_prod fun j hj ↦ by have := Finset.mem_range.mp hj; omega
      _ = (2 * p) ^ p := by simp
  have hfac : ((∏ j ∈ Finset.range p, (2 * j + 1) : ℕ) : ℝ) ≤ (2 * p : ℝ) ^ p := by
    exact_mod_cast hfac_nat
  exact hprod.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) p))

private lemma integral_opNorm_pow_two_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) {p : ℕ} (hp : 1 ≤ p) :
    (∫ g : ι → ℝ, ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (2 * p) ≤
      (2 * p : ℝ) ^ p * (Fintype.card κ : ℝ) *
        ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set f : (ι → ℝ) → ℝ := fun g ↦ ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖
  have hjensen : (∫ g, f g ∂μ) ^ (2 * p) ≤ ∫ g, f g ^ (2 * p) ∂μ :=
    (convexOn_pow (2 * p)).map_integral_le
      (continuous_pow (2 * p)).continuousOn isClosed_Ici
      (ae_of_all _ fun g ↦ norm_nonneg _)
      (integrable_opNorm_gaussianMatrixSeries A)
      (integrable_opNorm_pow_gaussianMatrixSeries A (2 * p))
  have hdet : ∫ g, f g ^ (2 * p) ∂μ ≤ ∫ g, ((∑ i : ι, g i • A i) ^ (2 * p)).trace ∂μ :=
    integral_mono (integrable_opNorm_pow_gaussianMatrixSeries A (2 * p))
      (integrable_trace_pow_gaussianMatrixSeries A (2 * p))
      (fun g ↦ opNorm_toEuclideanLin_pow_two_mul_le_trace_pow (isSymm_sum_smul hA g) hp)
  exact hjensen.trans (hdet.trans (integral_trace_pow_two_mul_gaussianMatrixSeries_le hA p))

/-- **Oliveira–Tropp operator-norm expectation bound (`|κ| ≥ 2`).** For a finite family `A` of real
symmetric `κ × κ` matrices with `2 ≤ Fintype.card κ`, the expected Euclidean operator norm of
`∑ i, g i • A i` under i.i.d. standard Gaussians satisfies
`𝔼[‖∑ i, g i • A i‖] ≤ 5 √‖∑ i, A i^2‖ √(log |κ|)`. -/
theorem integral_opNorm_gaussianMatrixSeries_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (hk : 2 ≤ Fintype.card κ) :
    ∫ g : ι → ℝ, ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      5 * Real.sqrt ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt (Real.log (Fintype.card κ : ℝ)) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set E : ℝ := ∫ g : ι → ℝ, ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖ ∂μ
  set σ2 : ℝ := ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖
  set k : ℕ := Fintype.card κ
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogk_gt : (1 / 2 : ℝ) < Real.log k :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hk_real)
  have hlogk_pos : 0 < Real.log k := by linarith
  set p : ℕ := Nat.ceil (Real.log k)
  have hp_ge_log : Real.log k ≤ p := Nat.le_ceil (Real.log k)
  have hp_pos : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (p : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  have hp_pos_real : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hp_lt : (p : ℝ) < Real.log k + 1 := Nat.ceil_lt_add_one hlogk_pos.le
  have hp_le_3log : (p : ℝ) ≤ 3 * Real.log k := by linarith
  have hpow_bound : E ^ (2 * p) ≤ (2 * p : ℝ) ^ p * (k : ℝ) * σ2 ^ p :=
    integral_opNorm_pow_two_mul_le hA hp_pos
  set R : ℝ := Real.sqrt (2 * p : ℝ) * Real.exp (Real.log k / (2 * p : ℝ)) * Real.sqrt σ2
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_pow : R ^ (2 * p) = (2 * p : ℝ) ^ p * (k : ℝ) * σ2 ^ p := by
    dsimp only [R]
    have h1 : Real.sqrt (2 * p : ℝ) ^ (2 * p) = (2 * p : ℝ) ^ p := by
      rw [pow_mul, Real.sq_sqrt (by positivity : 0 ≤ (2 * p : ℝ))]
    have h2 : Real.exp (Real.log k / (2 * p : ℝ)) ^ (2 * p) = (k : ℝ) := by
      rw [← exp_natCast_mul]
      have hexp_arg : ((2 * p : ℕ) : ℝ) * (Real.log k / (2 * p : ℝ)) = Real.log k := by
        push_cast
        have h2p : (2 * (p : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [hexp_arg, Real.exp_log hk_pos]
    have h3 : Real.sqrt σ2 ^ (2 * p) = σ2 ^ p := by
      rw [pow_mul, Real.sq_sqrt (norm_nonneg _)]
    rw [mul_pow, mul_pow, h1, h2, h3]
  have hE_le_R : E ≤ R :=
    le_of_pow_le_pow_left₀ (by omega : 2 * p ≠ 0) hR_nonneg (hpow_bound.trans_eq hR_pow.symm)
  have hconst : Real.sqrt (2 * p : ℝ) * Real.exp (Real.log k / (2 * p : ℝ)) ≤
      5 * Real.sqrt (Real.log k) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 * p : ℝ)),
      Real.sq_sqrt hlogk_pos.le, ← exp_natCast_mul]
    have harg : (2 : ℕ) * (Real.log k / (2 * p : ℝ)) = Real.log k / (p : ℝ) := by
      push_cast; field_simp
    rw [harg]
    have hexp_le : Real.exp (Real.log k / (p : ℝ)) ≤ 3 := by
      have hdiv : Real.log k / (p : ℝ) ≤ 1 := (div_le_one hp_pos_real).mpr hp_ge_log
      exact (Real.exp_le_exp.mpr hdiv).trans (by linarith [Real.exp_one_lt_d9])
    calc (2 * (p : ℝ)) * Real.exp (Real.log k / (p : ℝ))
        ≤ (6 * Real.log k) * 3 :=
          mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ 5 ^ 2 * Real.log k := by linarith
  calc E ≤ R := hE_le_R
    _ = (Real.sqrt (2 * p : ℝ) * Real.exp (Real.log k / (2 * p : ℝ))) * Real.sqrt σ2 := rfl
    _ ≤ (5 * Real.sqrt (Real.log k)) * Real.sqrt σ2 :=
        mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
    _ = 5 * Real.sqrt σ2 * Real.sqrt (Real.log k) := by ring

/-- **Oliveira–Tropp operator-norm expectation bound (all dimensions).** For any finite index
types `ι, κ` and any family `A : ι → Matrix κ κ ℝ` of real symmetric matrices,
`𝔼[‖∑ i, g i • A i‖] ≤ 5 √‖∑ i, A i^2‖ √(log (max 2 |κ|))`. -/
theorem integral_opNorm_gaussianMatrixSeries_le_max_two
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) :
    ∫ g : ι → ℝ, ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      5 * Real.sqrt ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt (Real.log (max 2 (Fintype.card κ) : ℕ)) := by
  by_cases hk : 2 ≤ Fintype.card κ
  · rw [Nat.max_eq_right hk]
    exact integral_opNorm_gaussianMatrixSeries_le hA hk
  · have hlt : Fintype.card κ ≤ 1 := by omega
    rw [Nat.max_eq_left (by omega : Fintype.card κ ≤ 2)]
    set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    set σ2 : ℝ := ‖(∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap‖
    have hpow := integral_opNorm_pow_two_mul_le hA (p := 1) le_rfl
    have hcard : (Fintype.card κ : ℝ) ≤ 1 := by exact_mod_cast hlt
    have hE2 : (∫ g : ι → ℝ,
        ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖ ∂μ) ^ 2 ≤ 2 * σ2 := by
      have hσ2 : 0 ≤ σ2 := norm_nonneg _
      have hpow' : (∫ g : ι → ℝ,
          ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖ ∂μ) ^ 2 ≤
          2 * (Fintype.card κ : ℝ) * σ2 := by
        simpa only [Nat.cast_one, mul_one, pow_one] using hpow
      nlinarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_nn : 0 ≤ Real.log ((2 : ℕ) : ℝ) := by push_cast; linarith
    have hrhs_sq : 2 * σ2 ≤ (5 * Real.sqrt σ2 * Real.sqrt (Real.log (2 : ℕ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt hlog2_nn]
      have h25 : (2 : ℝ) ≤ 25 * Real.log ((2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [norm_nonneg (∑ i : ι, A i * A i).toEuclideanLin.toContinuousLinearMap]
    have hLHS_nn : 0 ≤ ∫ g : ι → ℝ,
        ‖(∑ i : ι, g i • A i).toEuclideanLin.toContinuousLinearMap‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    exact (sq_le_sq₀ hLHS_nn (by positivity)).mp (hE2.trans hrhs_sq)

end OliveiraTropp

/-! ### 4. Sharpness counterexamples and non-vacuity witness -/

section CounterexamplesAndWitnesses

private lemma opNorm_smul_one {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    ‖(c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin.toContinuousLinearMap‖ = |c| := by
  open scoped Matrix.Norms.L2Operator in
  have hdiag : c • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ : Fin k ↦ c) := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  calc ‖(c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin.toContinuousLinearMap‖
      = ‖Matrix.diagonal (fun _ : Fin k ↦ c)‖ := by rw [← hdiag]; rfl
    _ = ‖fun _ : Fin k ↦ c‖ := Matrix.l2_opNorm_diagonal _
    _ = |c| := by
        rw [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
        simp [Real.norm_eq_abs]

private lemma integral_abs_eval_zero_fin_one :
    ∫ g : Fin 1 → ℝ, |g 0| ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      Real.sqrt (2 / Real.pi) := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
  have hmap := integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ continuous_abs.aestronglyMeasurable (μ := gaussianReal 0 1))
  rw [hmp.map_eq] at hmap
  rw [← hmap]
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- **Counterexample to omitting the square root on the variance proxy.** For every `C > 0`,
scaling `A 0 = α • 1` on `Fin 2` with sufficiently small `α > 0` violates
`𝔼[‖∑ i, g i • A i‖] ≤ C ‖∑ i, A i^2‖ √(log 2)`. -/
theorem counterexample_gaussianMatrixSeries_missing_sqrt (C : ℝ) (hC : 0 < C) :
    ∃ α : ℝ, 0 < α ∧
      let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ α • 1
      C * ‖(∑ i : Fin 1, A i * A i).toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt (Real.log 2) <
        ∫ g : Fin 1 → ℝ, ‖(∑ i : Fin 1, g i • A i).toEuclideanLin.toContinuousLinearMap‖
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) := by
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_log2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hsqrt_pi : 0 < Real.sqrt (2 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  refine ⟨Real.sqrt (2 / Real.pi) / (2 * C * Real.sqrt (Real.log 2)), by positivity, ?_⟩
  set α : ℝ := Real.sqrt (2 / Real.pi) / (2 * C * Real.sqrt (Real.log 2))
  have hα : 0 < α := by positivity
  dsimp only
  have hvar :
      ‖(∑ _ : Fin 1, (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (α • 1)).toEuclideanLin.toContinuousLinearMap‖ =
        α ^ 2 := by
    have hsum : (∑ _ : Fin 1, (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (α • 1)) =
        (α ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [smul_smul, sq]
    rw [hsum, opNorm_smul_one (by decide) (α ^ 2), abs_of_nonneg (sq_nonneg α)]
  have hexp :
      ∫ g : Fin 1 → ℝ,
          ‖(Matrix.toEuclideanLin
            (∑ i : Fin 1, g i • (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)))).toContinuousLinearMap‖
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
        α * Real.sqrt (2 / Real.pi) := by
    have hpt (g : Fin 1 → ℝ) :
        ‖(Matrix.toEuclideanLin
            (∑ i : Fin 1, g i • (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)))).toContinuousLinearMap‖ =
          α * |g 0| := by
      have hsum : (∑ i : Fin 1, g i • (α • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
          (g 0 * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [smul_smul]
      rw [hsum, opNorm_smul_one (by decide), abs_mul, abs_of_pos hα, mul_comm]
    simp_rw [hpt, integral_const_mul, integral_abs_eval_zero_fin_one]
  rw [hvar, hexp]
  have hcancel : C * α ^ 2 * Real.sqrt (Real.log 2) = (1 / 2) * (α * Real.sqrt (2 / Real.pi)) := by
    have hden : 2 * C * Real.sqrt (Real.log 2) ≠ 0 := by positivity
    dsimp only [α]
    field_simp
  rw [hcancel]
  nlinarith

/-- **Counterexample at the `k = 1` boundary.** Since `log 1 = 0`, for every `C : ℝ` the
uncorrected `√(log k)` bound vanishes at `k = 1` while `𝔼[|g 0|] = √(2 / π) > 0`. -/
theorem counterexample_gaussianMatrixSeries_dim_one (C : ℝ) :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    C * Real.sqrt ‖(∑ i : Fin 1, A i * A i).toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt (Real.log 1) <
      ∫ g : Fin 1 → ℝ, ‖(∑ i : Fin 1, g i • A i).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) := by
  dsimp only
  rw [Real.log_one, Real.sqrt_zero, mul_zero]
  have hpt (g : Fin 1 → ℝ) :
      ‖(∑ i : Fin 1, g i • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin.toContinuousLinearMap‖ =
        |g 0| := by
    simpa using opNorm_smul_one (k := 1) le_rfl (g 0)
  simp_rw [hpt, integral_abs_eval_zero_fin_one]
  exact Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)

/-- **Non-vacuity witness on `Fin 2`.** For `n = 1`, `k = 2`, and `A 0 = 1`, the matrix family is
symmetric with unit variance proxy and strictly positive expected operator norm `√(2 / π)`. -/
theorem gaussianMatrixSeries_witness_fin_two :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    (∀ i, (A i).IsSymm) ∧
      ‖(∑ i : Fin 1, A i * A i).toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      ∫ g : Fin 1 → ℝ, ‖(∑ i : Fin 1, g i • A i).toEuclideanLin.toContinuousLinearMap‖
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
        Real.sqrt (2 / Real.pi) := by
  dsimp only
  refine ⟨fun _ ↦ Matrix.isSymm_one, ?_, ?_⟩
  · simpa using opNorm_smul_one (k := 2) (by decide) 1
  · have hpt (g : Fin 1 → ℝ) :
        ‖(∑ i : Fin 1, g i • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin.toContinuousLinearMap‖ =
          |g 0| := by
      simpa using opNorm_smul_one (k := 2) (by decide) (g 0)
    simp_rw [hpt, integral_abs_eval_zero_fin_one]

end CounterexamplesAndWitnesses

end ProbabilityTheory
