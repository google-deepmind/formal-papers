module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Moré–Sorensen Trust-Region Subproblem and Diagonal Ridge Model Fitting

Layer 3 formalization of the finite-dimensional Euclidean trust-region quadratic subproblem
with symmetric positive definite (SPD) curvature matrix `B : Matrix m m ℝ`, its Moré–Sorensen
Karush–Kuhn–Tucker (KKT) characterization via the spectral secular equation, exact predicted
decrease identities, and diagonal ridge-regression linear model fitting.

## Main declarations

- **Quadratic trust-region model & predicted decrease**: `Optimization.trQuadModel`,
  `Optimization.trQuadModel_def`, `Optimization.trQuadModel_zero`,
  `Optimization.trQuadModel_zero_matrix`, `Optimization.trQuadModel_zero_grad`,
  `Optimization.trQuadModel_smul`, `Optimization.trQuadModel_smul_single`,
  `Optimization.trQuadModel_sub_eq_of_isHermitian`, `Optimization.trPredDec`,
  `Optimization.trPredDec_def`, `Optimization.trPredDec_zero`,
  `Optimization.trPredDec_eq_neg_dotProduct_sub`,
  `Optimization.trQuadModel_le_iff_trPredDec_le`, `Optimization.trPredDec_nonneg_iff`.
- **Moré–Sorensen KKT conditions & optimality**: `Optimization.IsTrBallKKT`,
  `Optimization.isTrBallKKT_def`, `Optimization.isTrBallKKT_iff`,
  `Optimization.IsTrBallKKT.lam_nonneg`, `Optimization.IsTrBallKKT.stationarity`,
  `Optimization.IsTrBallKKT.norm_le`, `Optimization.IsTrBallKKT.compl`,
  `Optimization.IsTrBallKKT.norm_eq_of_pos`, `Optimization.IsTrBallKKT.lam_mul_norm_sq_eq`,
  `Optimization.trQuadModel_sub_eq_of_isTrBallKKT`, `Optimization.trQuadModel_le_of_isTrBallKKT`,
  `Optimization.trQuadModel_lt_of_isTrBallKKT`, `Optimization.trPredDec_eq_of_isTrBallKKT`,
  `Optimization.trPredDec_nonneg_of_isTrBallKKT`, `Optimization.IsTrBallKKT.eq_zero_iff`,
  `Optimization.trPredDec_pos_iff_of_isTrBallKKT`.
- **Secular equation**: `Optimization.secularFun`, `Optimization.secularFun_def`,
  `Optimization.secularFun_zero_coeff`, `Optimization.secularFun_at_zero`,
  `Optimization.continuousOn_secularFun`, `Optimization.antitoneOn_secularFun`,
  `Optimization.strictAntiOn_secularFun`, `Optimization.tendsto_secularFun_atTop`,
  `Optimization.existsUnique_pos_secularFun_eq_zero`.
- **Spectral solution & KKT equivalence**: `Optimization.spectralTrStep`,
  `Optimization.spectralTrStep_def`, `Optimization.spectralTrStep_zero_coeff`,
  `Optimization.shifted_mulVec_spectralTrStep`, `Optimization.norm_spectralTrStep_sq`,
  `Optimization.exists_isTrBallKKT`, `Optimization.IsTrBallKKT.unique_step`,
  `Optimization.IsTrBallKKT.unique_lam`,
  `Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT`,
  `Optimization.existsUnique_isMinOn_trQuadModel`.
- **Diagonal ridge-regression linear model fitting**: `Optimization.ridgeFitObj`,
  `Optimization.ridgeFitObj_def`, `Optimization.ridgeFitObj_zero_step`,
  `Optimization.ridgeFitObj_zero_reg`, `Optimization.ridgeFitObj_nonneg`,
  `Optimization.ridgeFitSol`, `Optimization.ridgeFitSol_def`, `Optimization.ridgeFitSol_apply`,
  `Optimization.ridgeFitSol_zero_data`, `Optimization.ridgeFitObj_eq_add_sq`,
  `Optimization.ridgeFitObj_le`, `Optimization.ridgeFitObj_lt_of_ne`,
  `Optimization.isMinOn_ridgeFitObj_iff`, `Optimization.existsUnique_isMinOn_ridgeFitObj`,
  `Optimization.trQuadModel_ridgeFitSol_zero_probe`.
- **Concrete `Fin 2` witnesses**: `Optimization.isTrBallKKT_interior_witness`,
  `Optimization.isTrBallKKT_boundary_witness`, `Optimization.not_isTrBallKKT_compl_witness`,
  `Optimization.not_exists_isTrBallKKT_witness`.

## References

* Morteza Kimiaei, Roya Khalili-Amirabadi, Mohsen Jalaeian-Farimani, *A particle swarm
  optimization with a reduced-subspace trust-region safeguard for contact-rich controller
  tuning*, arXiv:2610.20032 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology

namespace Optimization

/-! ### Private Euclidean and Matrix Helpers -/

section PrivateHelpers

private lemma norm_toLp_two_sq {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, pow_two]

private lemma dotProduct_mulVec_comm_of_isHermitian {m : Type*} [Fintype m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) (u v : m → ℝ) :
    dotProduct u (B.mulVec v) = dotProduct v (B.mulVec u) := by
  have hBt : Bᵀ = B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  calc
    dotProduct u (B.mulVec v) = dotProduct (B.mulVec v) u := dotProduct_comm u _
    _ = dotProduct (v ᵥ* Bᵀ) u := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct (v ᵥ* B) u := by rw [hBt]
    _ = dotProduct v (B.mulVec u) := (dotProduct_mulVec v B u).symm

private lemma dotProduct_mulVec_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) (v : m → ℝ) :
    dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
  calc
    dotProduct (U.mulVec v) (U.mulVec v)
        = dotProduct (v ᵥ* Uᵀ) (U.mulVec v) := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct v (Uᵀ.mulVec (U.mulVec v)) := (dotProduct_mulVec v Uᵀ _).symm
    _ = dotProduct v ((Uᵀ * U).mulVec v) := by rw [mulVec_mulVec]
    _ = dotProduct v v := by rw [hU, one_mulVec]

private lemma isHermitian_posDef_spectral_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) :
    let U : Matrix m m ℝ := hB.eigenvectorUnitary
    Uᵀ * U = 1 ∧ B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
  intro U
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · have hmem := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using hmem
  · have hspec := hB.spectral_theorem
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec

private lemma half_lam_mul_sq_sub_norm_sq_nonneg {m : Type*} [Fintype m] {lam Δ : ℝ} {w : m → ℝ}
    (hlam : 0 ≤ lam) (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) :
    0 ≤ (lam / 2) * (Δ ^ 2 - ‖WithLp.toLp 2 w‖ ^ 2) := by
  have hball : 0 ≤ Δ ^ 2 - ‖WithLp.toLp 2 w‖ ^ 2 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 w)]
  exact mul_nonneg (div_nonneg hlam (by norm_num)) hball

end PrivateHelpers

/-! ### Quadratic Trust-Region Model and Predicted Decrease -/

section QuadModel

variable {m : Type*} [Fintype m]

/-- The local quadratic trust-region model `z ↦ c ⬝ᵥ z + (1 / 2) * (z ⬝ᵥ B *ᵥ z)`
for curvature matrix `B : Matrix m m ℝ` and linear model gradient `c : m → ℝ`. -/
noncomputable def trQuadModel (B : Matrix m m ℝ) (c z : m → ℝ) : ℝ :=
  dotProduct c z + (1 / 2) * dotProduct z (B.mulVec z)

lemma trQuadModel_def (B : Matrix m m ℝ) (c z : m → ℝ) :
    trQuadModel B c z = dotProduct c z + (1 / 2) * dotProduct z (B.mulVec z) := rfl

@[simp, grind =]
lemma trQuadModel_zero (B : Matrix m m ℝ) (c : m → ℝ) :
    trQuadModel B c 0 = 0 := by
  simp [trQuadModel]

@[simp, grind =]
lemma trQuadModel_zero_matrix (c z : m → ℝ) :
    trQuadModel 0 c z = dotProduct c z := by
  simp [trQuadModel]

@[simp, grind =]
lemma trQuadModel_zero_grad (B : Matrix m m ℝ) (z : m → ℝ) :
    trQuadModel B 0 z = (1 / 2) * dotProduct z (B.mulVec z) := by
  simp [trQuadModel]

lemma trQuadModel_smul (B : Matrix m m ℝ) (c z : m → ℝ) (t : ℝ) :
    trQuadModel B c (t • z) =
      t * dotProduct c z + (1 / 2) * t ^ 2 * dotProduct z (B.mulVec z) := by
  simp only [trQuadModel, dotProduct_smul, smul_dotProduct, mulVec_smul, smul_eq_mul]
  ring

/-- Evaluation of `trQuadModel` along a scaled canonical coordinate vector `h • Pi.single j 1`. -/
theorem trQuadModel_smul_single [DecidableEq m] (B : Matrix m m ℝ) (c : m → ℝ) (h : ℝ) (j : m) :
    trQuadModel B c (h • Pi.single j 1) = h * c j + (1 / 2) * h ^ 2 * B j j := by
  rw [trQuadModel_smul]
  simp [dotProduct_single, single_dotProduct]

/-- Exact second-order difference expansion of `trQuadModel B c` for a symmetric matrix `B`. -/
theorem trQuadModel_sub_eq_of_isHermitian {B : Matrix m m ℝ} (hB : B.IsHermitian)
    (c z w : m → ℝ) :
    trQuadModel B c w - trQuadModel B c z =
      dotProduct (B.mulVec z + c) (w - z) +
        (1 / 2) * dotProduct (w - z) (B.mulVec (w - z)) := by
  have hsym := dotProduct_mulVec_comm_of_isHermitian hB z w
  have hcomm_wz : dotProduct (B.mulVec z) w = dotProduct z (B.mulVec w) := by
    rw [dotProduct_comm, hsym]
  have hcomm_zz : dotProduct (B.mulVec z) z = dotProduct z (B.mulVec z) :=
    dotProduct_comm _ _
  simp only [trQuadModel, add_dotProduct, dotProduct_sub, sub_dotProduct, mulVec_sub]
  linarith

/-- The predicted decrease `-trQuadModel B c z` achieved by a step `z` relative to `0`. -/
noncomputable def trPredDec (B : Matrix m m ℝ) (c z : m → ℝ) : ℝ :=
  -trQuadModel B c z

lemma trPredDec_def (B : Matrix m m ℝ) (c z : m → ℝ) :
    trPredDec B c z = -trQuadModel B c z := rfl

@[simp, grind =]
lemma trPredDec_zero (B : Matrix m m ℝ) (c : m → ℝ) :
    trPredDec B c 0 = 0 := by
  simp [trPredDec]

lemma trPredDec_eq_neg_dotProduct_sub (B : Matrix m m ℝ) (c z : m → ℝ) :
    trPredDec B c z = -(dotProduct c z) - (1 / 2) * dotProduct z (B.mulVec z) := by
  rw [trPredDec, trQuadModel]
  ring

lemma trQuadModel_le_iff_trPredDec_le (B : Matrix m m ℝ) (c z w : m → ℝ) :
    trQuadModel B c z ≤ trQuadModel B c w ↔ trPredDec B c w ≤ trPredDec B c z := by
  simp [trPredDec]

lemma trPredDec_nonneg_iff (B : Matrix m m ℝ) (c z : m → ℝ) :
    0 ≤ trPredDec B c z ↔ trQuadModel B c z ≤ 0 := by
  simp [trPredDec]

end QuadModel

/-! ### Moré–Sorensen KKT Conditions and Optimality -/

section MoreSorensenKKT

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Moré–Sorensen KKT optimality conditions for minimizing `trQuadModel B c` over the Euclidean
ball `{z | ‖WithLp.toLp 2 z‖ ≤ Δ}` with nonnegative Lagrange multiplier `lam`. -/
def IsTrBallKKT (B : Matrix m m ℝ) (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (B + lam • 1).mulVec z = -c ∧ ‖WithLp.toLp 2 z‖ ≤ Δ ∧
    lam * (‖WithLp.toLp 2 z‖ - Δ) = 0

lemma isTrBallKKT_def (B : Matrix m m ℝ) (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) :
    IsTrBallKKT B c Δ z lam =
      (0 ≤ lam ∧ (B + lam • 1).mulVec z = -c ∧ ‖WithLp.toLp 2 z‖ ≤ Δ ∧
        lam * (‖WithLp.toLp 2 z‖ - Δ) = 0) := rfl

@[simp, grind =]
lemma isTrBallKKT_iff (B : Matrix m m ℝ) (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) :
    IsTrBallKKT B c Δ z lam ↔
      0 ≤ lam ∧ (B + lam • 1).mulVec z = -c ∧ ‖WithLp.toLp 2 z‖ ≤ Δ ∧
        lam * (‖WithLp.toLp 2 z‖ - Δ) = 0 := Iff.rfl

lemma IsTrBallKKT.lam_nonneg {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (h : IsTrBallKKT B c Δ z lam) : 0 ≤ lam := h.1

lemma IsTrBallKKT.stationarity {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (h : IsTrBallKKT B c Δ z lam) : (B + lam • 1).mulVec z = -c := h.2.1

lemma IsTrBallKKT.norm_le {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (h : IsTrBallKKT B c Δ z lam) : ‖WithLp.toLp 2 z‖ ≤ Δ := h.2.2.1

lemma IsTrBallKKT.compl {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (h : IsTrBallKKT B c Δ z lam) : lam * (‖WithLp.toLp 2 z‖ - Δ) = 0 := h.2.2.2

/-- Complementarity forces a KKT step with strictly positive multiplier onto the sphere of
radius `Δ`. -/
lemma IsTrBallKKT.norm_eq_of_pos {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (h : IsTrBallKKT B c Δ z lam) (hlam : 0 < lam) : ‖WithLp.toLp 2 z‖ = Δ := by
  have hsub : ‖WithLp.toLp 2 z‖ - Δ = 0 :=
    (mul_eq_zero.mp h.compl).resolve_left (ne_of_gt hlam)
  linarith

/-- Squared complementarity identity `lam * ‖z‖² = lam * Δ²` for any KKT pair. -/
lemma IsTrBallKKT.lam_mul_norm_sq_eq {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (h : IsTrBallKKT B c Δ z lam) :
    lam * ‖WithLp.toLp 2 z‖ ^ 2 = lam * Δ ^ 2 := by
  have h0 : lam * (‖WithLp.toLp 2 z‖ - Δ) * (‖WithLp.toLp 2 z‖ + Δ) = 0 := by
    rw [h.compl, zero_mul]
  linarith

private lemma dotProduct_shifted_mulVec (B : Matrix m m ℝ) (lam : ℝ) (v : m → ℝ) :
    dotProduct v ((B + lam • 1).mulVec v) =
      dotProduct v (B.mulVec v) + lam * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← norm_toLp_two_sq]

/-- Exact KKT excess identity: for symmetric `B` and a KKT pair `(z, lam)`, the excess model value
at any `w` decomposes into the shifted quadratic form plus `(lam / 2) * (Δ² - ‖w‖²)`. -/
theorem trQuadModel_sub_eq_of_isTrBallKKT {B : Matrix m m ℝ} (hB : B.IsHermitian)
    {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ} (hKKT : IsTrBallKKT B c Δ z lam) (w : m → ℝ) :
    trQuadModel B c w - trQuadModel B c z =
      (1 / 2) * dotProduct (w - z) ((B + lam • 1).mulVec (w - z)) +
        (lam / 2) * (Δ ^ 2 - ‖WithLp.toLp 2 w‖ ^ 2) := by
  rw [trQuadModel_sub_eq_of_isHermitian hB c z w, dotProduct_shifted_mulVec]
  have hgrad : B.mulVec z + c = -(lam • z) := by
    have hstat := hKKT.stationarity
    rw [add_mulVec, smul_mulVec, one_mulVec] at hstat
    ext i
    have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  have hsq : ‖WithLp.toLp 2 (w - z)‖ ^ 2 =
      ‖WithLp.toLp 2 w‖ ^ 2 - 2 * dotProduct z w + ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [norm_toLp_two_sq, norm_toLp_two_sq, norm_toLp_two_sq, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_comm w z]
    ring
  have hdot : dotProduct (B.mulVec z + c) (w - z) =
      -lam * dotProduct z w + lam * ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [hgrad, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, norm_toLp_two_sq z]
    ring
  have hcompl := hKKT.lam_mul_norm_sq_eq
  rw [hsq, hdot]
  linarith

/-- KKT sufficiency for positive semidefinite `B`: every KKT pair `(z, lam)` minimizes
`trQuadModel B c` over `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}`. -/
theorem trQuadModel_le_of_isTrBallKKT {B : Matrix m m ℝ} (hB : B.PosSemidef)
    {c : m → ℝ} {Δ : ℝ} {z w : m → ℝ} {lam : ℝ} (hKKT : IsTrBallKKT B c Δ z lam)
    (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) :
    trQuadModel B c z ≤ trQuadModel B c w := by
  have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB.isHermitian hKKT w
  rw [dotProduct_shifted_mulVec] at hdiff
  have hquad_B : 0 ≤ dotProduct (w - z) (B.mulVec (w - z)) := by
    simpa using hB.dotProduct_mulVec_nonneg (w - z)
  have hlam_sq : 0 ≤ lam * ‖WithLp.toLp 2 (w - z)‖ ^ 2 := mul_nonneg hKKT.lam_nonneg (sq_nonneg _)
  have hterm := half_lam_mul_sq_sub_norm_sq_nonneg hKKT.lam_nonneg hw
  linarith

/-- Strict KKT sufficiency and global uniqueness for positive definite `B`: if `IsTrBallKKT B c Δ z
lam` and `w ≠ z` lies in the trust-region ball, then `trQuadModel B c z < trQuadModel B c w`. -/
theorem trQuadModel_lt_of_isTrBallKKT {B : Matrix m m ℝ} (hB : B.PosDef)
    {c : m → ℝ} {Δ : ℝ} {z w : m → ℝ} {lam : ℝ} (hKKT : IsTrBallKKT B c Δ z lam)
    (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) (hne : w ≠ z) :
    trQuadModel B c z < trQuadModel B c w := by
  have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB.isHermitian hKKT w
  rw [dotProduct_shifted_mulVec] at hdiff
  have hquad_B : 0 < dotProduct (w - z) (B.mulVec (w - z)) := by
    simpa using hB.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hlam_sq : 0 ≤ lam * ‖WithLp.toLp 2 (w - z)‖ ^ 2 := mul_nonneg hKKT.lam_nonneg (sq_nonneg _)
  have hterm := half_lam_mul_sq_sub_norm_sq_nonneg hKKT.lam_nonneg hw
  linarith

/-- Exact predicted-decrease formula at any Moré–Sorensen KKT point `(z, lam)`. -/
theorem trPredDec_eq_of_isTrBallKKT {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ}
    (hKKT : IsTrBallKKT B c Δ z lam) :
    trPredDec B c z = (1 / 2) * dotProduct z (B.mulVec z) + lam * ‖WithLp.toLp 2 z‖ ^ 2 := by
  have hc : c = -((B + lam • 1).mulVec z) := by rw [hKKT.stationarity, neg_neg]
  rw [trPredDec_eq_neg_dotProduct_sub, hc, neg_dotProduct, neg_neg, dotProduct_comm,
    dotProduct_shifted_mulVec]
  ring

/-- Nonnegativity of predicted decrease at a KKT point for positive semidefinite `B`. -/
theorem trPredDec_nonneg_of_isTrBallKKT {B : Matrix m m ℝ} (hB : B.PosSemidef)
    {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ} (hKKT : IsTrBallKKT B c Δ z lam) :
    0 ≤ trPredDec B c z := by
  rw [trPredDec_eq_of_isTrBallKKT hKKT]
  have hquad : 0 ≤ dotProduct z (B.mulVec z) := by simpa using hB.dotProduct_mulVec_nonneg z
  exact add_nonneg (mul_nonneg (by norm_num) hquad) (mul_nonneg hKKT.lam_nonneg (sq_nonneg _))

/-- For positive definite `B`, a KKT step vanishes iff the linear gradient `c` vanishes. -/
theorem IsTrBallKKT.eq_zero_iff {B : Matrix m m ℝ} (hB : B.PosDef)
    {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ} (hKKT : IsTrBallKKT B c Δ z lam) :
    z = 0 ↔ c = 0 := by
  constructor
  · intro hz
    have hstat := hKKT.stationarity
    rw [hz, mulVec_zero] at hstat
    exact neg_eq_zero.mp hstat.symm
  · intro hc
    by_contra hz
    have hdot : dotProduct z ((B + lam • 1).mulVec z) = 0 := by
      rw [hKKT.stationarity, hc, neg_zero, dotProduct_zero]
    rw [dotProduct_shifted_mulVec] at hdot
    have hpos : 0 < dotProduct z (B.mulVec z) := by simpa using hB.dotProduct_mulVec_pos hz
    have hnn : 0 ≤ lam * ‖WithLp.toLp 2 z‖ ^ 2 := mul_nonneg hKKT.lam_nonneg (sq_nonneg _)
    linarith

/-- For positive definite `B`, a KKT point achieves strictly positive predicted decrease if and
only if the linear model gradient `c` is nonzero. -/
theorem trPredDec_pos_iff_of_isTrBallKKT {B : Matrix m m ℝ} (hB : B.PosDef)
    {c : m → ℝ} {Δ : ℝ} {z : m → ℝ} {lam : ℝ} (hKKT : IsTrBallKKT B c Δ z lam) :
    0 < trPredDec B c z ↔ c ≠ 0 := by
  constructor
  · intro hpos hc
    rw [(hKKT.eq_zero_iff hB).mpr hc, trPredDec_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hc
    have hz : z ≠ 0 := mt (hKKT.eq_zero_iff hB).mp hc
    rw [trPredDec_eq_of_isTrBallKKT hKKT]
    have hpos : 0 < dotProduct z (B.mulVec z) := by simpa using hB.dotProduct_mulVec_pos hz
    have hnn : 0 ≤ lam * ‖WithLp.toLp 2 z‖ ^ 2 := mul_nonneg hKKT.lam_nonneg (sq_nonneg _)
    linarith

end MoreSorensenKKT

/-! ### Spectral Secular Equation -/

section SecularEquation

variable {m : Type*} [Fintype m]

/-- The trust-region secular function `lam ↦ ∑ i, (a i)² / (β i + lam)² - Δ²` associated with
eigenvalues `β`, rotated gradient coordinates `a`, and trust-region radius `Δ`. -/
noncomputable def secularFun (β a : m → ℝ) (Δ lam : ℝ) : ℝ :=
  (∑ i, (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2

lemma secularFun_def (β a : m → ℝ) (Δ lam : ℝ) :
    secularFun β a Δ lam = (∑ i, (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2 := rfl

@[simp, grind =]
lemma secularFun_zero_coeff (β : m → ℝ) (Δ lam : ℝ) :
    secularFun β 0 Δ lam = -Δ ^ 2 := by
  simp [secularFun]

lemma secularFun_at_zero (β a : m → ℝ) (Δ : ℝ) :
    secularFun β a Δ 0 = (∑ i, (a i) ^ 2 / (β i) ^ 2) - Δ ^ 2 := by
  simp [secularFun]

/-- When all eigenvalues `β i` are positive, `secularFun β a Δ` is continuous on `[0, ∞)`. -/
theorem continuousOn_secularFun {β : m → ℝ} (hβ : ∀ i, 0 < β i) (a : m → ℝ) (Δ : ℝ) :
    ContinuousOn (secularFun β a Δ) (Ici 0) := by
  unfold secularFun
  refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).sub continuousOn_const
  refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_
  intro x hx
  exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg (hβ i) hx))

/-- When all eigenvalues `β i` are positive, `secularFun β a Δ` is antitone on `[0, ∞)`. -/
theorem antitoneOn_secularFun {β : m → ℝ} (hβ : ∀ i, 0 < β i) (a : m → ℝ) (Δ : ℝ) :
    AntitoneOn (secularFun β a Δ) (Ici 0) := by
  intro x hx y hy hxy
  unfold secularFun
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) (Δ ^ 2)
  have hx_pos : 0 < β i + x := add_pos_of_pos_of_nonneg (hβ i) hx
  exact div_le_div_of_nonneg_left (sq_nonneg (a i)) (sq_pos_of_pos hx_pos) (by nlinarith)

/-- When all eigenvalues `β i` are positive and `a ≠ 0`, `secularFun β a Δ` is strictly antitone
on `[0, ∞)`. -/
theorem strictAntiOn_secularFun {β : m → ℝ} (hβ : ∀ i, 0 < β i) {a : m → ℝ} (ha : a ≠ 0)
    (Δ : ℝ) :
    StrictAntiOn (secularFun β a Δ) (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  unfold secularFun
  refine sub_lt_sub_right (Finset.sum_lt_sum ?_ ?_) (Δ ^ 2)
  · intro i _
    have hx_pos : 0 < β i + x := add_pos_of_pos_of_nonneg (hβ i) hx
    exact div_le_div_of_nonneg_left (sq_nonneg (a i)) (sq_pos_of_pos hx_pos) (by nlinarith)
  · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hx_pos : 0 < β i₀ + x := add_pos_of_pos_of_nonneg (hβ i₀) hx
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hi₀) (sq_pos_of_pos hx_pos) (by nlinarith)

/-- As `lam → +∞`, `secularFun β a Δ lam` converges to `-Δ²`. -/
theorem tendsto_secularFun_atTop (β a : m → ℝ) (Δ : ℝ) :
    Tendsto (secularFun β a Δ) atTop (𝓝 (-Δ ^ 2)) := by
  have hsum : Tendsto (fun lam ↦ ∑ i, (a i) ^ 2 / (β i + lam) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ show
      Tendsto (fun lam ↦ (a i) ^ 2 / (β i + lam) ^ 2) atTop (𝓝 0) from by
        have hlin : Tendsto (fun lam ↦ β i + lam) atTop atTop :=
          tendsto_atTop_add_const_left atTop (β i) tendsto_id
        have hsq : Tendsto (fun lam ↦ (β i + lam) ^ 2) atTop atTop := by
          simpa [pow_two] using hlin.atTop_mul_atTop₀ hlin
        exact tendsto_const_nhds.div_atTop hsq
  have hsub : Tendsto (fun lam ↦ (∑ i, (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2)
      atTop (𝓝 (0 - Δ ^ 2)) := hsum.sub tendsto_const_nhds
  change Tendsto (fun lam ↦ (∑ i, (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2) atTop (𝓝 (-Δ ^ 2))
  simpa only [zero_sub] using hsub

/-- Existence and uniqueness of a strictly positive root of the secular equation when the
unconstrained step exceeds the trust-region radius (`0 < secularFun β a Δ 0`). -/
theorem existsUnique_pos_secularFun_eq_zero {β a : m → ℝ} {Δ : ℝ} (hβ : ∀ i, 0 < β i)
    (hΔ : 0 < Δ) (h0 : 0 < secularFun β a Δ 0) :
    ∃! lam, 0 < lam ∧ secularFun β a Δ lam = 0 := by
  have ha : a ≠ 0 := by
    intro hzero
    rw [hzero, secularFun_zero_coeff] at h0
    nlinarith
  have hneg_ev : ∀ᶠ lam in atTop, secularFun β a Δ lam < 0 :=
    (tendsto_secularFun_atTop β a Δ).eventually (gt_mem_nhds (by nlinarith))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hneg_ev
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hM_neg : secularFun β a Δ M < 0 := hM₀ M (le_max_left M₀ 1)
  have hcont : ContinuousOn (secularFun β a Δ) (Icc 0 M) :=
    (continuousOn_secularFun hβ a Δ).mono fun x hx ↦ hx.1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hM_pos) hcont ⟨le_of_lt hM_neg, le_of_lt h0⟩
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, ?_⟩
  intro lam' ⟨hlam'_pos, hlam'_eq⟩
  have hanti := strictAntiOn_secularFun hβ ha Δ
  rcases lt_trichotomy lam' lam with hlt | heq | hgt
  · have := hanti (le_of_lt hlam'_pos) (le_of_lt hlam_pos) hlt; linarith
  · exact heq
  · have := hanti (le_of_lt hlam_pos) (le_of_lt hlam'_pos) hgt; linarith

end SecularEquation

/-! ### Spectral Trust-Region Solution and Full KKT Equivalence -/

section SpectralStep

variable {m : Type*} [Fintype m]

/-- The spectral Moré–Sorensen step `-U *ᵥ (fun i ↦ a i / (β i + lam))` in an eigenbasis `U`
with eigenvalues `β` and rotated gradient coordinates `a`. -/
noncomputable def spectralTrStep (U : Matrix m m ℝ) (β a : m → ℝ) (lam : ℝ) : m → ℝ :=
  -(U.mulVec (fun i ↦ a i / (β i + lam)))

lemma spectralTrStep_def (U : Matrix m m ℝ) (β a : m → ℝ) (lam : ℝ) :
    spectralTrStep U β a lam = -(U.mulVec (fun i ↦ a i / (β i + lam))) := rfl

@[simp, grind =]
lemma spectralTrStep_zero_coeff (U : Matrix m m ℝ) (β : m → ℝ) (lam : ℝ) :
    spectralTrStep U β 0 lam = 0 := by
  unfold spectralTrStep
  have h0 : (fun i : m ↦ (0 : m → ℝ) i / (β i + lam)) = 0 := by ext i; simp
  rw [h0, mulVec_zero, neg_zero]

end SpectralStep

section SpectralSolution

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For an orthogonal eigenbasis `U` diagonalizing `B = U * diagonal β * Uᵀ` with positive
eigenvalues `β` and any `lam ≥ 0`, `spectralTrStep U β (Uᵀ *ᵥ c) lam` solves
`(B + lam • 1) *ᵥ z = -c`. -/
theorem shifted_mulVec_spectralTrStep {B U : Matrix m m ℝ} {β c : m → ℝ} {lam : ℝ}
    (hU : Uᵀ * U = 1) (hB : B = U * Matrix.diagonal β * Uᵀ)
    (hβ : ∀ i, 0 < β i) (hlam : 0 ≤ lam) :
    (B + lam • 1).mulVec (spectralTrStep U β (Uᵀ.mulVec c) lam) = -c := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let a : m → ℝ := Uᵀ.mulVec c
  let v : m → ℝ := fun i ↦ a i / (β i + lam)
  change (B + lam • 1).mulVec (-(U.mulVec v)) = -c
  rw [mulVec_neg, neg_inj, hB, add_mulVec, smul_mulVec, one_mulVec]
  have hdiag : Matrix.diagonal β *ᵥ v = fun i ↦ β i * v i := by
    ext i
    exact mulVec_diagonal β v i
  have h1 : (U * Matrix.diagonal β * Uᵀ).mulVec (U.mulVec v) =
      U.mulVec (fun i ↦ β i * v i) := by
    rw [mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal β), hU, Matrix.mul_one,
      ← mulVec_mulVec, hdiag]
  have h2 : lam • U.mulVec v = U.mulVec (fun i ↦ lam * v i) := by
    rw [← mulVec_smul]; rfl
  rw [h1, h2, ← mulVec_add]
  have hsum : (fun i ↦ β i * v i) + (fun i ↦ lam * v i) = a := by
    ext i
    have hpos : β i + lam ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (hβ i) hlam)
    simp only [Pi.add_apply, v]
    field_simp [hpos]
  rw [hsum, show U.mulVec a = (U * Uᵀ).mulVec c from mulVec_mulVec c U Uᵀ, hU', one_mulVec]

/-- Exact Euclidean norm squared of `spectralTrStep U β a lam` for an orthogonal matrix `U`. -/
theorem norm_spectralTrStep_sq {U : Matrix m m ℝ} (hU : Uᵀ * U = 1)
    (β a : m → ℝ) (lam : ℝ) :
    ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ ^ 2 = ∑ i, (a i) ^ 2 / (β i + lam) ^ 2 := by
  have hneg : ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ =
      ‖WithLp.toLp 2 (U.mulVec (fun i ↦ a i / (β i + lam)))‖ := by
    rw [spectralTrStep, WithLp.toLp_neg, norm_neg]
  rw [hneg, norm_toLp_two_sq, dotProduct_mulVec_orthogonal hU]
  simp only [dotProduct, ← pow_two, div_pow]

/-- Existence of a Moré–Sorensen KKT pair `(z, lam)` for every SPD matrix `B`, linear gradient `c`,
and positive trust-region radius `Δ`. -/
theorem exists_isTrBallKKT {B : Matrix m m ℝ} (hB : B.PosDef) (c : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ z lam, IsTrBallKKT B c Δ z lam := by
  obtain ⟨hU, hspec⟩ := isHermitian_posDef_spectral_real hB.isHermitian
  set U : Matrix m m ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  set β : m → ℝ := hB.isHermitian.eigenvalues
  set a : m → ℝ := Uᵀ.mulVec c
  have hβ : ∀ i, 0 < β i := hB.eigenvalues_pos
  by_cases h0 : secularFun β a Δ 0 ≤ 0
  · refine ⟨spectralTrStep U β a 0, 0, le_rfl,
      shifted_mulVec_spectralTrStep hU hspec hβ le_rfl, ?_, by simp⟩
    have hnorm_sq : ‖WithLp.toLp 2 (spectralTrStep U β a 0)‖ ^ 2 ≤ Δ ^ 2 := by
      rw [norm_spectralTrStep_sq hU]
      have hsec : (∑ i, (a i) ^ 2 / (β i + 0) ^ 2) - Δ ^ 2 ≤ 0 := by simpa [secularFun] using h0
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (spectralTrStep U β a 0))]
  · push Not at h0
    obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, -⟩ := existsUnique_pos_secularFun_eq_zero hβ hΔ h0
    have hnorm_sq : ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ ^ 2 = Δ ^ 2 := by
      rw [norm_spectralTrStep_sq hU]
      have hsec : (∑ i, (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2 = 0 := hlam_eq
      linarith
    have hnorm_eq : ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ = Δ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (spectralTrStep U β a lam))]
    refine ⟨spectralTrStep U β a lam, lam, le_of_lt hlam_pos,
      shifted_mulVec_spectralTrStep hU hspec hβ (le_of_lt hlam_pos), le_of_eq hnorm_eq, ?_⟩
    rw [hnorm_eq, sub_self, mul_zero]

/-- Uniqueness of the KKT step `z` for positive definite `B`. -/
theorem IsTrBallKKT.unique_step {B : Matrix m m ℝ} (hB : B.PosDef)
    {c : m → ℝ} {Δ : ℝ} {z₁ z₂ : m → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : IsTrBallKKT B c Δ z₁ lam₁) (h₂ : IsTrBallKKT B c Δ z₂ lam₂) :
    z₁ = z₂ := by
  by_contra hne
  have hlt₁ := trQuadModel_lt_of_isTrBallKKT hB h₁ h₂.norm_le (Ne.symm hne)
  have hlt₂ := trQuadModel_lt_of_isTrBallKKT hB h₂ h₁.norm_le hne
  linarith

/-- Uniqueness of the KKT Lagrange multiplier `lam` when `B.PosDef` and `0 < Δ`. -/
theorem IsTrBallKKT.unique_lam {B : Matrix m m ℝ} (hB : B.PosDef)
    {c : m → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) {z₁ z₂ : m → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : IsTrBallKKT B c Δ z₁ lam₁) (h₂ : IsTrBallKKT B c Δ z₂ lam₂) :
    lam₁ = lam₂ := by
  have hz : z₁ = z₂ := h₁.unique_step hB h₂
  subst hz
  by_cases hzero : z₁ = 0
  · have hnorm : ‖WithLp.toLp 2 z₁‖ = 0 := by simp [hzero]
    have hsub_ne : ‖WithLp.toLp 2 z₁‖ - Δ ≠ 0 := by linarith
    have hl₁ : lam₁ = 0 := (mul_eq_zero.mp h₁.compl).resolve_right hsub_ne
    have hl₂ : lam₂ = 0 := (mul_eq_zero.mp h₂.compl).resolve_right hsub_ne
    rw [hl₁, hl₂]
  · obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ 0 := by
      by_contra h
      push Not at h
      exact hzero (funext h)
    have hstat : (B + lam₁ • 1).mulVec z₁ = (B + lam₂ • 1).mulVec z₁ := by
      rw [h₁.stationarity, h₂.stationarity]
    have hi_eq := congrFun hstat i
    simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hi_eq
    have hmul : (lam₁ - lam₂) * z₁ i = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hi)

/-- Full Moré–Sorensen necessity and sufficiency theorem for an SPD trust-region subproblem:
a feasible vector `z` minimizes `trQuadModel B c` on `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}` if and only
if there exists a KKT multiplier `lam` satisfying `IsTrBallKKT B c Δ z lam`. -/
theorem isMinOn_trQuadModel_iff_exists_isTrBallKKT {B : Matrix m m ℝ} (hB : B.PosDef)
    (c : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {z : m → ℝ} (hz : ‖WithLp.toLp 2 z‖ ≤ Δ) :
    IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} z ↔
      ∃ lam, IsTrBallKKT B c Δ z lam := by
  constructor
  · intro hmin
    obtain ⟨z₀, lam, hKKT⟩ := exists_isTrBallKKT hB c hΔ
    have hle : trQuadModel B c z ≤ trQuadModel B c z₀ := hmin hKKT.norm_le
    have heq : z = z₀ := by
      by_contra hne
      have hlt := trQuadModel_lt_of_isTrBallKKT hB hKKT hz hne
      linarith
    exact ⟨lam, heq ▸ hKKT⟩
  · rintro ⟨lam, hKKT⟩ w hw
    exact trQuadModel_le_of_isTrBallKKT hB.posSemidef hKKT hw

end SpectralSolution

/-- Existence and uniqueness of the global minimizer of `trQuadModel B c` over the Euclidean ball
`{w | ‖WithLp.toLp 2 w‖ ≤ Δ}` when `B.PosDef` and `0 < Δ`. -/
theorem existsUnique_isMinOn_trQuadModel {m : Type*} [Fintype m] {B : Matrix m m ℝ} (hB : B.PosDef)
    (c : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃! z, ‖WithLp.toLp 2 z‖ ≤ Δ ∧ IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} z := by
  classical
  obtain ⟨z, lam, hKKT⟩ := exists_isTrBallKKT hB c hΔ
  refine ⟨z, ⟨hKKT.norm_le, fun w hw ↦ trQuadModel_le_of_isTrBallKKT hB.posSemidef hKKT hw⟩, ?_⟩
  rintro w ⟨hw_norm, hw_min⟩
  have hle : trQuadModel B c w ≤ trQuadModel B c z := hw_min hKKT.norm_le
  by_contra hne
  have hlt := trQuadModel_lt_of_isTrBallKKT hB hKKT hw_norm hne
  linarith

/-! ### Diagonal Ridge-Regression Linear Model Fitting -/

section RidgeFitSol

variable {m : Type*}

/-- Closed-form minimizer `j ↦ y j / (h * (1 + lam))` of `ridgeFitObj h lam y`. -/
noncomputable def ridgeFitSol (h lam : ℝ) (y : m → ℝ) : m → ℝ :=
  fun j ↦ y j / (h * (1 + lam))

lemma ridgeFitSol_def (h lam : ℝ) (y : m → ℝ) :
    ridgeFitSol h lam y = fun j ↦ y j / (h * (1 + lam)) := rfl

@[simp, grind =]
lemma ridgeFitSol_apply (h lam : ℝ) (y : m → ℝ) (j : m) :
    ridgeFitSol h lam y j = y j / (h * (1 + lam)) := rfl

@[simp, grind =]
lemma ridgeFitSol_zero_data (h lam : ℝ) :
    ridgeFitSol h lam (0 : m → ℝ) = 0 := by
  ext j
  simp [ridgeFitSol]

end RidgeFitSol

section RidgeFit

variable {m : Type*} [Fintype m]

/-- Diagonal ridge-regression objective `c ↦ ∑ j, (h * c j - y j)² + lam * h² * ∑ j, (c j)²`
for fitting the linear model gradient `c` from forward-probe differences `y` at step length `h`
and ridge weight `lam`. -/
def ridgeFitObj (h lam : ℝ) (y c : m → ℝ) : ℝ :=
  (∑ j, (h * c j - y j) ^ 2) + lam * h ^ 2 * ∑ j, (c j) ^ 2

lemma ridgeFitObj_def (h lam : ℝ) (y c : m → ℝ) :
    ridgeFitObj h lam y c = (∑ j, (h * c j - y j) ^ 2) + lam * h ^ 2 * ∑ j, (c j) ^ 2 := rfl

@[simp, grind =]
lemma ridgeFitObj_zero_step (lam : ℝ) (y c : m → ℝ) :
    ridgeFitObj 0 lam y c = ∑ j, (y j) ^ 2 := by
  simp [ridgeFitObj]

@[simp, grind =]
lemma ridgeFitObj_zero_reg (h : ℝ) (y c : m → ℝ) :
    ridgeFitObj h 0 y c = ∑ j, (h * c j - y j) ^ 2 := by
  simp [ridgeFitObj]

lemma ridgeFitObj_nonneg {h lam : ℝ} (hlam : 0 ≤ lam) (y c : m → ℝ) :
    0 ≤ ridgeFitObj h lam y c := by
  unfold ridgeFitObj
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_
  exact mul_nonneg (mul_nonneg hlam (sq_nonneg h)) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Exact completion-of-the-square identity for the diagonal ridge-regression fitting objective. -/
theorem ridgeFitObj_eq_add_sq {h lam : ℝ} (hh : h ≠ 0) (hlam : 0 ≤ lam) (y c : m → ℝ) :
    ridgeFitObj h lam y c =
      ridgeFitObj h lam y (ridgeFitSol h lam y) +
        h ^ 2 * (1 + lam) * ∑ j, (c j - ridgeFitSol h lam y j) ^ 2 := by
  have hden : 1 + lam ≠ 0 := by linarith
  unfold ridgeFitObj
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ridgeFitSol_apply]
  field_simp [hh, hden]
  ring

/-- Global optimality of `ridgeFitSol h lam y` for `ridgeFitObj h lam y`. -/
theorem ridgeFitObj_le {h lam : ℝ} (hh : h ≠ 0) (hlam : 0 ≤ lam) (y c : m → ℝ) :
    ridgeFitObj h lam y (ridgeFitSol h lam y) ≤ ridgeFitObj h lam y c := by
  rw [ridgeFitObj_eq_add_sq hh hlam y c]
  have hnn : 0 ≤ h ^ 2 * (1 + lam) * ∑ j, (c j - ridgeFitSol h lam y j) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg h) (by linarith)) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

/-- Strict global optimality of `ridgeFitSol h lam y` for `ridgeFitObj h lam y`. -/
theorem ridgeFitObj_lt_of_ne {h lam : ℝ} (hh : h ≠ 0) (hlam : 0 ≤ lam) (y : m → ℝ)
    {c : m → ℝ} (hc : c ≠ ridgeFitSol h lam y) :
    ridgeFitObj h lam y (ridgeFitSol h lam y) < ridgeFitObj h lam y c := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, c j ≠ ridgeFitSol h lam y j := by
    by_contra hnot
    push Not at hnot
    exact hc (funext hnot)
  rw [ridgeFitObj_eq_add_sq hh hlam y c]
  have hsum_pos : 0 < ∑ j, (c j - ridgeFitSol h lam y j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀,
      sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)⟩
  have hprod : 0 < h ^ 2 * (1 + lam) * ∑ j, (c j - ridgeFitSol h lam y j) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hh) (by linarith)) hsum_pos
  linarith

/-- Complete characterization of global minimizers of `ridgeFitObj h lam y`. -/
theorem isMinOn_ridgeFitObj_iff {h lam : ℝ} (hh : h ≠ 0) (hlam : 0 ≤ lam) (y c : m → ℝ) :
    IsMinOn (ridgeFitObj h lam y) univ c ↔ c = ridgeFitSol h lam y := by
  constructor
  · intro hmin
    by_contra hne
    have hlt := ridgeFitObj_lt_of_ne hh hlam y hne
    have hle : ridgeFitObj h lam y c ≤ ridgeFitObj h lam y (ridgeFitSol h lam y) :=
      hmin (mem_univ (ridgeFitSol h lam y))
    linarith
  · rintro rfl w _
    exact ridgeFitObj_le hh hlam y w

/-- Existence and uniqueness of the global minimizer of `ridgeFitObj h lam y`. -/
theorem existsUnique_isMinOn_ridgeFitObj {h lam : ℝ} (hh : h ≠ 0) (hlam : 0 ≤ lam) (y : m → ℝ) :
    ∃! c, IsMinOn (ridgeFitObj h lam y) univ c :=
  ⟨ridgeFitSol h lam y, (isMinOn_ridgeFitObj_iff hh hlam y _).mpr rfl,
    fun c hc ↦ (isMinOn_ridgeFitObj_iff hh hlam y c).mp hc⟩

/-- Unregularized forward-probe interpolation: when `lam = 0` and `y j` is the curvature-corrected
forward-probe difference at `x + h • S *ᵥ Pi.single j 1`, the fitted quadratic model
`f x + trQuadModel B (ridgeFitSol h 0 y) (h • Pi.single j 1)` reproduces
`f (x + h • S *ᵥ Pi.single j 1)` exactly. -/
theorem trQuadModel_ridgeFitSol_zero_probe {n : Type*} [DecidableEq m]
    (B : Matrix m m ℝ) (S : Matrix n m ℝ) (f : (n → ℝ) → ℝ) (x : n → ℝ)
    {h : ℝ} (hh : h ≠ 0) {y : m → ℝ} {j : m}
    (hy : y j = f (x + h • S.mulVec (Pi.single j 1)) - f x - (1 / 2) * h ^ 2 * B j j) :
    f x + trQuadModel B (ridgeFitSol h 0 y) (h • Pi.single j 1) =
      f (x + h • S.mulVec (Pi.single j 1)) := by
  rw [trQuadModel_smul_single, ridgeFitSol_apply, add_zero, mul_one, mul_div_cancel₀ _ hh, hy]
  ring

end RidgeFit

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma posDef_diag_two_four :
    (Matrix.diagonal (![(2 : ℝ), 4])).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩

private lemma shifted_diag_two_four_e0 :
    (Matrix.diagonal (![(2 : ℝ), 4]) + (2 : ℝ) • 1).mulVec ![1, 0] = -![-4, 0] := by
  ext i
  fin_cases i
  · simp [add_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_diagonal]; norm_num
  · simp [add_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_diagonal]

private lemma norm_toLp_e0 : ‖WithLp.toLp 2 (![(1 : ℝ), 0])‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (![(1 : ℝ), 0])‖ ^ 2 = 1 := by
    rw [norm_toLp_two_sq]
    simp [dotProduct, Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 (![(1 : ℝ), 0]))]

/-- Positive interior-regime witness on `Fin 2` (`B = diag(2, 4)`, `c = (-2, -4)`, `Δ = 2`):
the unconstrained step `z = (1, 1)` satisfies `IsTrBallKKT` with `lam = 0`, strictly interior
norm `‖z‖ < Δ`, and strictly positive predicted decrease `3`. -/
theorem isTrBallKKT_interior_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let c : Fin 2 → ℝ := ![-2, -4]
    let z : Fin 2 → ℝ := ![1, 1]
    B.PosDef ∧ IsTrBallKKT B c 2 z 0 ∧ ‖WithLp.toLp 2 z‖ < 2 ∧ trPredDec B c z = 3 := by
  intro B c z
  have hstat : (B + (0 : ℝ) • 1).mulVec z = -c := by
    ext i
    fin_cases i <;> simp [B, c, z, Matrix.mulVec_diagonal]
  have hnorm_sq : ‖WithLp.toLp 2 z‖ ^ 2 = 2 := by
    rw [norm_toLp_two_sq]
    simp [z, dotProduct, Fin.sum_univ_two]
    norm_num
  have hnorm_lt : ‖WithLp.toLp 2 z‖ < 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 z)]
  have hKKT : IsTrBallKKT B c 2 z 0 := ⟨le_rfl, hstat, le_of_lt hnorm_lt, by simp⟩
  refine ⟨posDef_diag_two_four, hKKT, hnorm_lt, ?_⟩
  rw [trPredDec_eq_of_isTrBallKKT hKKT]
  simp [B, z, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  norm_num

/-- Positive boundary-regime witness on `Fin 2` (`B = diag(2, 4)`, `c = (-4, 0)`, `Δ = 1`):
the boundary step `z = (1, 0)` satisfies `IsTrBallKKT` with strictly positive multiplier `lam = 2`,
active constraint `‖z‖ = 1`, secular root `secularFun ![2, 4] ![-4, 0] 1 2 = 0`, and predicted
decrease `3`. -/
theorem isTrBallKKT_boundary_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let c : Fin 2 → ℝ := ![-4, 0]
    let z : Fin 2 → ℝ := ![1, 0]
    B.PosDef ∧ IsTrBallKKT B c 1 z 2 ∧ ‖WithLp.toLp 2 z‖ = 1 ∧
      secularFun ![2, 4] c 1 2 = 0 ∧ trPredDec B c z = 3 := by
  intro B c z
  have hKKT : IsTrBallKKT B c 1 z 2 :=
    ⟨by norm_num, shifted_diag_two_four_e0, le_of_eq norm_toLp_e0,
      by rw [norm_toLp_e0]; norm_num⟩
  refine ⟨posDef_diag_two_four, hKKT, norm_toLp_e0, ?_, ?_⟩
  · simp [secularFun, c, Fin.sum_univ_two]; norm_num
  · rw [trPredDec_eq_of_isTrBallKKT hKKT, norm_toLp_e0]
    simp [B, z, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    norm_num

/-- Negative complementarity witness on `Fin 2`: for `B = diag(2, 4)`, `c = (-4, 0)`, and `Δ = 2`,
the pair `(z, lam) = ((1, 0), 2)` satisfies multiplier nonnegativity, stationarity
`(B + lam • 1) *ᵥ z = -c`, and primal feasibility `‖z‖ ≤ Δ`, yet fails `IsTrBallKKT` because
complementarity `lam * (‖z‖ - Δ) = 0` is violated. -/
theorem not_isTrBallKKT_compl_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let c : Fin 2 → ℝ := ![-4, 0]
    let z : Fin 2 → ℝ := ![1, 0]
    (0 : ℝ) ≤ 2 ∧ (B + (2 : ℝ) • 1).mulVec z = -c ∧ ‖WithLp.toLp 2 z‖ ≤ 2 ∧
      ¬ IsTrBallKKT B c 2 z 2 := by
  intro B c z
  refine ⟨by norm_num, shifted_diag_two_four_e0, by rw [norm_toLp_e0]; norm_num, ?_⟩
  intro hKKT
  have hcompl := hKKT.compl
  rw [norm_toLp_e0] at hcompl
  norm_num at hcompl

/-- Non-optimality witness on `Fin 2`: for `B = diag(2, 4)`, `c = (-4, 0)`, and `Δ = 2`, the
strictly interior point `z = (1, 0)` admits no KKT multiplier `lam` and does not minimize
`trQuadModel B c` over the ball of radius `2`. -/
theorem not_exists_isTrBallKKT_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let c : Fin 2 → ℝ := ![-4, 0]
    let z : Fin 2 → ℝ := ![1, 0]
    (∀ lam, ¬ IsTrBallKKT B c 2 z lam) ∧
      ¬ IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ 2} z := by
  intro B c z
  have hno_kkt : ∀ lam, ¬ IsTrBallKKT B c 2 z lam := by
    intro lam hKKT
    have hcompl := hKKT.compl
    rw [norm_toLp_e0] at hcompl
    have hlam : lam = 0 := by linarith
    have hstat := congrFun hKKT.stationarity 0
    simp [B, c, z, hlam, Matrix.mulVec_diagonal] at hstat
  refine ⟨hno_kkt, ?_⟩
  intro hmin
  obtain ⟨lam, hKKT⟩ :=
    (isMinOn_trQuadModel_iff_exists_isTrBallKKT posDef_diag_two_four c (by norm_num)
      (by rw [norm_toLp_e0]; norm_num)).mp hmin
  exact hno_kkt lam hKKT

end Witnesses

end Optimization
