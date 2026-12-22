module

public import PaperLib.Geometry.Riemannian.AmbientBilinearMetric
public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Geometry.Lie.Exponential.OneParameter
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Closed-Form $\beta$-Geodesics and Minimizing Representations on Stiefel Manifolds

Derives the closed-form matrix-exponential geodesics and Riemannian exponential map of
$\mathrm{St}(\iota, p)$ under the $\beta$-metric family ($\beta > 0$, Zimmermann and Hüper 2022),
establishes orthogonal tangent factorizations $(I - U U^\top)\Delta = Q B$ in both full
($\kappa = \mathrm{Fin}(|\iota| - p)$) and reduced ($\kappa = \mathrm{Fin}\, p$, $2p \le |\iota|$)
forms, and proves Hopf–Rinow existence of minimizing closed-form $\beta$-geodesics when
$p < |\iota|$.

## Main declarations

* `Stiefel.betaGeodesicGenerator`, `Stiefel.betaGeodesicMatrix`,
  `Stiefel.isGeodesicCurve_betaGeodesic`, `Stiefel.isGeodesicCurveOnFrom_betaGeodesic`,
  `Stiefel.toMatrix_riemannianExp_withBetaMetric`.
* `Stiefel.exists_orthogonal_completion`, `Stiefel.exists_orth_decomp_compl`,
  `Stiefel.exists_orth_decomp_fin`, `Stiefel.exists_minimizing_betaGeodesic_of_card_gt`,
  `Stiefel.exists_minimizing_betaGeodesic_fin_of_two_mul_le`.

## References

* Simon Mataigne, P.-A. Absil, Nina Miolane, *Bounds on geodesic distances on the Stiefel
  manifold for a family of Riemannian metrics*, arXiv:2408.07072 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Function Manifold Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

/-! ### Matrix exponential orthogonality helpers -/

private lemma exp_transpose_mul_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    (NormedSpace.exp (s • K))ᵀ * NormedSpace.exp (s • K) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_neg_mul_exp (s • K)

private lemma exp_mul_transpose_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    NormedSpace.exp (s • K) * (NormedSpace.exp (s • K))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_mul_exp_neg (s • K)

namespace Stiefel

/-! ### 1. Matrix exponential derivative helpers -/

section MatrixExpDerivHelpers
open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_exp_smul_right {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • K)) (NormedSpace.exp (t • K) * K) t :=
  hasDerivAt_exp_smul_const K t

private lemma hasDerivAt_matrix_exp_mul_smul_left {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * s) • K))
      ((c • K) * NormedSpace.exp ((c * t) • K)) t := by
  have h1 : (fun s : ℝ ↦ NormedSpace.exp ((c * s) • K)) =
      fun s : ℝ ↦ NormedSpace.exp (s • (c • K)) := by ext s; rw [mul_comm c s, mul_smul]
  rw [h1]; simpa only [mul_comm c t, mul_smul] using hasDerivAt_exp_smul_const' (c • K) t

private lemma contDiff_entry_matrix_exp_mul_smul {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) (c : ℝ) (i j : m) :
    ContDiff ℝ ω (fun t : ℝ ↦ NormedSpace.exp ((c * t) • K) i j) := by
  have h1 : (fun t : ℝ ↦ NormedSpace.exp ((c * t) • K)) =
      fun t : ℝ ↦ NormedSpace.exp (t • (c • K)) := by ext t; rw [mul_comm c t, mul_smul]
  let e : Matrix m m ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  change ContDiff ℝ ω (e ∘ fun t : ℝ ↦ NormedSpace.exp ((c * t) • K))
  rw [h1]; exact e.contDiff.comp (TauCeti.contDiff_exp_smul (c • K))

end MatrixExpDerivHelpers

/-! ### 2. Closed-form $\beta$-geodesics and Riemannian exponential on Stiefel -/

section BetaGeodesic
open scoped Matrix.Norms.Frobenius

/-- Skew-symmetric $(p + \kappa) \times (p + \kappa)$ block generator
$\begin{pmatrix} 2\beta A & -B^\top \\ B & 0 \end{pmatrix}$ of a Stiefel $\beta$-geodesic
(Zimmermann and Hüper 2022, Eq. 10). -/
def betaGeodesicGenerator {κ : Type*} {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix κ (Fin p) ℝ) (β : ℝ) : Matrix (Fin p ⊕ κ) (Fin p ⊕ κ) ℝ :=
  Matrix.fromBlocks ((2 * β) • A) (-Bᵀ) B 0

theorem betaGeodesicGenerator_def {κ : Type*} {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix κ (Fin p) ℝ) (β : ℝ) :
    betaGeodesicGenerator A B β = Matrix.fromBlocks ((2 * β) • A) (-Bᵀ) B 0 := by rfl

/-- Skew-symmetry of `Stiefel.betaGeodesicGenerator` when $A^\top = -A$. -/
theorem transpose_betaGeodesicGenerator {κ : Type*} {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : Aᵀ = -A) (B : Matrix κ (Fin p) ℝ) (β : ℝ) :
    (betaGeodesicGenerator A B β)ᵀ = -betaGeodesicGenerator A B β := by
  rw [betaGeodesicGenerator_def, Matrix.fromBlocks_transpose]; ext (i | i) (j | j) <;> simp [hA]

/-- Closed-form matrix curve of a Stiefel $\beta$-geodesic (Zimmermann and Hüper 2022, Eq. 10):
$\gamma_\beta(t) = [U, Q]\,\exp(t K_\beta(A, B)) [I_p; 0] \exp((1 - 2\beta) t A)$. -/
def betaGeodesicMatrix {ι κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ}
    (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix κ (Fin p) ℝ) (β : ℝ) (t : ℝ) : Matrix ι (Fin p) ℝ :=
  Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
    Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix κ (Fin p) ℝ) *
    NormedSpace.exp (((1 - 2 * β) * t) • A)

theorem betaGeodesicMatrix_def {ι κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ}
    (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix κ (Fin p) ℝ) (β : ℝ) (t : ℝ) :
    betaGeodesicMatrix U Q A B β t =
      Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix κ (Fin p) ℝ) *
        NormedSpace.exp (((1 - 2 * β) * t) • A) := by rfl

/-- At $t = 0$, `Stiefel.betaGeodesicMatrix U Q A B β 0 = U`. -/
@[simp]
theorem betaGeodesicMatrix_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ}
    (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix κ (Fin p) ℝ) (β : ℝ) : betaGeodesicMatrix U Q A B β 0 = U := by
  simp [betaGeodesicMatrix_def, Matrix.fromCols_mul_fromRows]

private lemma transpose_fromCols_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq κ] {p : ℕ}
    {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) :
    (Matrix.fromCols U Q)ᵀ * Matrix.fromCols U Q = 1 := by
  have hUQ : Uᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose (Uᵀ * Q), Matrix.transpose_mul, Matrix.transpose_transpose,
      hQU, Matrix.transpose_zero]
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hU, hUQ, hQU, hQ,
    Matrix.fromBlocks_one]

section MatrixCurveCalculus
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {p : ℕ}

private lemma transpose_frame_exp_mul_self {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ) (β : ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β))ᵀ *
      (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β)) = 1 := by
  have hM := exp_transpose_mul_self_of_skew (transpose_betaGeodesicGenerator hA B β) t
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.fromCols U Q)ᵀ,
    transpose_fromCols_mul_self hU hQ hQU, Matrix.one_mul]; exact hM

/-- When $U^\top U = I_p$, $Q^\top Q = I_\kappa$, $Q^\top U = 0$, and $A^\top = -A$, the curve
`betaGeodesicMatrix U Q A B β t` stays on $\mathrm{St}(\iota, p)$ for all $t \in \mathbb{R}$. -/
theorem transpose_betaGeodesicMatrix_mul_self {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ) (β : ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    (betaGeodesicMatrix U Q A B β t)ᵀ * betaGeodesicMatrix U Q A B β t = 1 := by
  set W := Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β)
  set I₀ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows 1 0
  set E := NormedSpace.exp (((1 - 2 * β) * t) • A)
  have hW := transpose_frame_exp_mul_self B β hU hQ hQU hA t
  have hI₀ : I₀ᵀ * I₀ = 1 := by simp [I₀, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  change (W * I₀ * E)ᵀ * (W * I₀ * E) = 1; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᵀ W, hW, Matrix.one_mul, ← Matrix.mul_assoc I₀ᵀ I₀, hI₀, Matrix.one_mul]
  exact exp_transpose_mul_self_of_skew hA ((1 - 2 * β) * t)

/-- `Stiefel.betaGeodesicMatrix U Q A B β` is real-analytic (`ContDiff ℝ r`). -/
theorem contDiff_betaGeodesicMatrix (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (betaGeodesicMatrix U Q A B β) := by
  let e : (ι → Fin p → ℝ) ≃L[ℝ] Matrix ι (Fin p) ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := Matrix.of, invFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hentry : ContDiff ℝ ω (fun t : ℝ ↦ fun i : ι ↦ fun j : Fin p ↦
      betaGeodesicMatrix U Q A B β t i j) := by
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    simp only [betaGeodesicMatrix_def, Matrix.mul_apply]
    refine ContDiff.sum fun k _ ↦
      ContDiff.mul ?_ (contDiff_entry_matrix_exp_mul_smul A (1 - 2 * β) k j)
    refine ContDiff.sum fun l _ ↦ ContDiff.mul ?_ contDiff_const
    refine ContDiff.sum fun m _ ↦ contDiff_const.mul ?_
    simpa only [one_mul] using
      contDiff_entry_matrix_exp_mul_smul (betaGeodesicGenerator A B β) 1 m l
  exact (e.contDiff.comp hentry).of_le le_top

private lemma hasDerivAt_exp_frame_mul_const_mul_exp (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ)
    (C : Matrix (Fin p ⊕ κ) (Fin p) ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Matrix.fromCols U Q * NormedSpace.exp (s • betaGeodesicGenerator A B β) *
        C * NormedSpace.exp (((1 - 2 * β) * s) • A))
      (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
        (betaGeodesicGenerator A B β * C + C * ((1 - 2 * β) • A)) *
        NormedSpace.exp (((1 - 2 * β) * t) • A)) t := by
  let bil : Matrix (Fin p ⊕ κ) (Fin p ⊕ κ) ℝ →L[ℝ]
      Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap
          { toFun := fun E ↦ Matrix.fromCols U Q * M * C * E
            map_add' := fun _ _ ↦ by simp [Matrix.mul_add]
            map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
          simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
          simp [Matrix.mul_smul, Matrix.smul_mul] }
  exact ((bil.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_matrix_exp_smul_right (betaGeodesicGenerator A B β) t)).clm_apply
    (hasDerivAt_matrix_exp_mul_smul_left A (1 - 2 * β) t)).congr_deriv
    (by simp [bil, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm])

/-- First derivative of `Stiefel.betaGeodesicMatrix` at time $t \in \mathbb{R}$. -/
theorem hasDerivAt_betaGeodesicMatrix (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ) (t : ℝ) :
    HasDerivAt (betaGeodesicMatrix U Q A B β)
      (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
        Matrix.fromRows A B * NormedSpace.exp (((1 - 2 * β) * t) • A)) t := by
  let I₀ : Matrix (Fin p ⊕ κ) (Fin p) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix κ (Fin p) ℝ)
  have h := hasDerivAt_exp_frame_mul_const_mul_exp U Q A B β I₀ t
  have hblk : betaGeodesicGenerator A B β * I₀ + I₀ * ((1 - 2 * β) • A) = Matrix.fromRows A B := by
    simp only [I₀, betaGeodesicGenerator_def, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
      Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul]; ext (i | i) j <;> simp; ring
  rwa [hblk] at h

/-- `deriv` form of `Stiefel.hasDerivAt_betaGeodesicMatrix`. -/
theorem deriv_betaGeodesicMatrix (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ) (t : ℝ) :
    deriv (betaGeodesicMatrix U Q A B β) t =
      Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
        Matrix.fromRows A B * NormedSpace.exp (((1 - 2 * β) * t) • A) :=
  (hasDerivAt_betaGeodesicMatrix U Q A B β t).deriv

/-- Initial velocity of `Stiefel.betaGeodesicMatrix` at $t = 0$ is $U A + Q B$. -/
@[simp]
theorem deriv_betaGeodesicMatrix_zero (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ) :
    deriv (betaGeodesicMatrix U Q A B β) 0 = U * A + Q * B := by
  rw [deriv_betaGeodesicMatrix]; simp [Matrix.fromCols_mul_fromRows]

/-- Second derivative of `Stiefel.betaGeodesicMatrix` at time $t \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_betaGeodesicMatrix (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ) (t : ℝ) :
    HasDerivAt (deriv (betaGeodesicMatrix U Q A B β))
      (Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
        Matrix.fromRows (A * A - Bᵀ * B) ((2 * (1 - β)) • (B * A)) *
        NormedSpace.exp (((1 - 2 * β) * t) • A)) t := by
  rw [funext (deriv_betaGeodesicMatrix U Q A B β)]
  have h := hasDerivAt_exp_frame_mul_const_mul_exp U Q A B β (Matrix.fromRows A B) t
  have hblk : betaGeodesicGenerator A B β * Matrix.fromRows A B +
      Matrix.fromRows A B * ((1 - 2 * β) • A) =
      Matrix.fromRows (A * A - Bᵀ * B) ((2 * (1 - β)) • (B * A)) := by
    rw [betaGeodesicGenerator_def, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.zero_mul]
    ext (i | i) j <;> simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply,
      smul_eq_mul] <;> ring
  rwa [hblk] at h

/-- Second `deriv` form of `Stiefel.hasDerivAt_deriv_betaGeodesicMatrix`. -/
theorem deriv_deriv_betaGeodesicMatrix (U : Matrix ι (Fin p) ℝ) (Q : Matrix ι κ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ) (β : ℝ) (t : ℝ) :
    deriv (deriv (betaGeodesicMatrix U Q A B β)) t =
      Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β) *
        Matrix.fromRows (A * A - Bᵀ * B) ((2 * (1 - β)) • (B * A)) *
        NormedSpace.exp (((1 - 2 * β) * t) • A) :=
  (hasDerivAt_deriv_betaGeodesicMatrix U Q A B β t).deriv

end MatrixCurveCalculus

section GeodesicCurveAPI
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {p : ℕ}

private lemma betaGeodesic_ambient_accel_pairing_eq_zero {U : Matrix ι (Fin p) ℝ}
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ) (β : ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A)
    (t : ℝ) {Δ : Matrix ι (Fin p) ℝ}
    (hΔ : (betaGeodesicMatrix U Q A B β t)ᵀ * Δ + Δᵀ * betaGeodesicMatrix U Q A B β t = 0) :
    2 * betaAmbientBilin ι p β (betaGeodesicMatrix U Q A B β t)
          (deriv (deriv (betaGeodesicMatrix U Q A B β)) t) Δ +
      2 * betaAmbientBilinDeriv ι p β (betaGeodesicMatrix U Q A B β t)
            (deriv (betaGeodesicMatrix U Q A B β) t)
            (deriv (betaGeodesicMatrix U Q A B β) t) Δ -
      betaAmbientBilinDeriv ι p β (betaGeodesicMatrix U Q A B β t) Δ
        (deriv (betaGeodesicMatrix U Q A B β) t)
        (deriv (betaGeodesicMatrix U Q A B β) t) = 0 := by
  classical
  set W := Matrix.fromCols U Q * NormedSpace.exp (t • betaGeodesicGenerator A B β)
  set I₀ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows 1 0
  set C₁ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows A B
  set C₂ : Matrix (Fin p ⊕ κ) (Fin p) ℝ :=
    Matrix.fromRows (A * A - Bᵀ * B) ((2 * (1 - β)) • (B * A))
  set E := NormedSpace.exp (((1 - 2 * β) * t) • A)
  set Y := betaGeodesicMatrix U Q A B β t; set Y' := deriv (betaGeodesicMatrix U Q A B β) t
  set Y'' := deriv (deriv (betaGeodesicMatrix U Q A B β)) t
  have hY_eq : Y = W * I₀ * E := rfl
  have hY'_eq : Y' = W * C₁ * E := deriv_betaGeodesicMatrix U Q A B β t
  have hY''_eq : Y'' = W * C₂ * E := deriv_deriv_betaGeodesicMatrix U Q A B β t
  have hW_orth : Wᵀ * W = 1 := transpose_frame_exp_mul_self B β hU hQ hQU hA t
  have hEEt : E * Eᵀ = 1 := exp_mul_transpose_self_of_skew hA ((1 - 2 * β) * t)
  have hΔ_skew : (Yᵀ * Δ)ᵀ = -(Yᵀ * Δ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact eq_neg_of_add_eq_zero_right hΔ
  set K₀ := Eᵀ * A * E
  have hK₀_eq : Yᵀ * Y' = K₀ := by
    have hI₀C₁ : I₀ᵀ * C₁ = A := by
      simp [I₀, C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    calc Yᵀ * Y' = Eᵀ * (I₀ᵀ * (Wᵀ * W) * C₁) * E := by
            simp only [hY_eq, hY'_eq, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K₀ := by rw [hW_orth, Matrix.mul_one, hI₀C₁]
  have hK₀_skew : K₀ᵀ = -K₀ := by
    simp only [K₀, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hY'tY : Y'ᵀ * Y = -K₀ := by
    rw [← Matrix.transpose_transpose (Y'ᵀ * Y), Matrix.transpose_mul, Matrix.transpose_transpose,
      hK₀_eq, hK₀_skew]
  have htr_Y'tY'_YΔ : (Y'ᵀ * Y' * (Yᵀ * Δ)).trace = 0 :=
    Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) hΔ_skew
  set S := Eᵀ * (A * A - Bᵀ * B) * E
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm]; simp only [S, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_transpose, hA, neg_mul_neg, Matrix.mul_assoc]
  have hK₀sq_symm : (K₀ * K₀).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hK₀_skew, neg_mul_neg]
  have hdecomp : (1 - (1 - β) • (Y * Yᵀ)) * Y'' =
      β • (Y * S) + (2 * (1 - β)) • ((Y' - Y * K₀) * K₀) := by
    have hYYtW : Y * Yᵀ * W = W * (I₀ * I₀ᵀ) := by
      simp only [hY_eq, Matrix.transpose_mul, Matrix.mul_assoc]
      calc W * (I₀ * (E * (Eᵀ * (I₀ᵀ * (Wᵀ * W))))) = W * (I₀ * (E * (Eᵀ * I₀ᵀ))) := by
              rw [hW_orth, Matrix.mul_one]
        _ = W * (I₀ * I₀ᵀ) := by rw [← Matrix.mul_assoc E Eᵀ I₀ᵀ, hEEt, Matrix.one_mul]
    have hLHS : (1 - (1 - β) • (Y * Yᵀ)) * Y'' = W * (C₂ - (1 - β) • (I₀ * I₀ᵀ * C₂)) * E := by
      calc (1 - (1 - β) • (Y * Yᵀ)) * Y''
          = W * C₂ * E - (1 - β) • ((Y * Yᵀ * W) * C₂ * E) := by
              rw [hY''_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
              simp only [Matrix.mul_assoc]
        _ = W * (C₂ - (1 - β) • (I₀ * I₀ᵀ * C₂)) * E := by
              rw [hYYtW]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
                Matrix.mul_smul, Matrix.mul_assoc]
    have hYS : Y * S = W * (I₀ * (A * A - Bᵀ * B)) * E := by
      simp only [hY_eq, S, Matrix.mul_assoc]; rw [← Matrix.mul_assoc E Eᵀ _, hEEt, Matrix.one_mul]
    have hYK₀ : (Y' - Y * K₀) * K₀ = W * ((C₁ - I₀ * A) * A) * E := by
      have h1 : Y * K₀ = W * (I₀ * A) * E := by
        simp only [hY_eq, K₀, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc E Eᵀ _, hEEt, Matrix.one_mul]
      rw [h1, hY'_eq, Matrix.sub_mul, Matrix.sub_mul]
      simp only [K₀, Matrix.mul_assoc, ← Matrix.mul_assoc E Eᵀ _, hEEt, Matrix.one_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hLHS, hYS, hYK₀, show β • (W * (I₀ * (A * A - Bᵀ * B)) * E) +
        (2 * (1 - β)) • (W * ((C₁ - I₀ * A) * A) * E) =
        W * (β • (I₀ * (A * A - Bᵀ * B)) + (2 * (1 - β)) • ((C₁ - I₀ * A) * A)) * E by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]]
    congr 2
    have htop : I₀ᵀ * C₂ = A * A - Bᵀ * B := by
      simp [I₀, C₂, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    rw [Matrix.mul_assoc I₀ I₀ᵀ C₂, htop]
    ext (i | i) j <;> simp [I₀, C₁, C₂, Matrix.fromRows_mul, Matrix.sub_mul]; ring
  have hTerm1 : betaAmbientBilin ι p β Y Y'' Δ = -2 * (1 - β) * (K₀ * (Y'ᵀ * Δ)).trace := by
    rw [show betaAmbientBilin ι p β Y Y'' Δ = (((1 - (1 - β) • (Y * Yᵀ)) * Y'')ᵀ * Δ).trace by
      rw [betaAmbientBilin_apply]; congr 2
      simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul], hdecomp]
    have htrS : ((Y * S)ᵀ * Δ).trace = 0 := by
      rw [Matrix.transpose_mul, hS_symm.eq, Matrix.mul_assoc]
      exact Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hS_symm hΔ_skew
    have htrKsq : ((Y * K₀ * K₀)ᵀ * Δ).trace = 0 := by
      rw [Matrix.mul_assoc Y K₀ K₀, Matrix.transpose_mul, hK₀sq_symm.eq, Matrix.mul_assoc]
      exact Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hK₀sq_symm hΔ_skew
    have htrY'K₀ : ((Y' * K₀)ᵀ * Δ).trace = -(K₀ * (Y'ᵀ * Δ)).trace := by
      rw [Matrix.transpose_mul, hK₀_skew, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
        Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
      htrS, htrKsq, htrY'K₀, smul_eq_mul]; ring
  have hTerm2 : betaAmbientBilinDeriv ι p β Y Y' Y' Δ = (1 - β) * (K₀ * (Y'ᵀ * Δ)).trace := by
    rw [betaAmbientBilinDeriv_apply, show Y'ᵀ * (Y' * Yᵀ + Y * Y'ᵀ) * Δ =
        Y'ᵀ * Y' * (Yᵀ * Δ) - K₀ * (Y'ᵀ * Δ) by
      calc Y'ᵀ * (Y' * Yᵀ + Y * Y'ᵀ) * Δ
          = Y'ᵀ * Y' * (Yᵀ * Δ) + (Y'ᵀ * Y) * (Y'ᵀ * Δ) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Y'ᵀ * Y' * (Yᵀ * Δ) - K₀ * (Y'ᵀ * Δ) := by rw [hY'tY, Matrix.neg_mul, sub_eq_add_neg],
      Matrix.trace_sub, htr_Y'tY'_YΔ]; ring
  have hTerm3 : betaAmbientBilinDeriv ι p β Y Δ Y' Y' = -2 * (1 - β) * (K₀ * (Y'ᵀ * Δ)).trace := by
    rw [betaAmbientBilinDeriv_apply]
    have h1 : (Y'ᵀ * (Δ * Yᵀ) * Y').trace = (K₀ * (Y'ᵀ * Δ)).trace := by
      rw [show Y'ᵀ * (Δ * Yᵀ) * Y' = (Y'ᵀ * Δ) * (Yᵀ * Y') by simp [Matrix.mul_assoc],
        hK₀_eq, Matrix.trace_mul_comm]
    have h2 : (Y'ᵀ * (Y * Δᵀ) * Y').trace = (K₀ * (Y'ᵀ * Δ)).trace := by
      rw [← Matrix.trace_transpose,
        show (Y'ᵀ * (Y * Δᵀ) * Y')ᵀ = Y'ᵀ * (Δ * Yᵀ) * Y' by
          simp [Matrix.transpose_mul, Matrix.mul_assoc], h1]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, h1, h2]; ring
  rw [hTerm1, hTerm2, hTerm3]; ring

/-- Lifted Stiefel geodesic curve `t ↦ toWithBeta hβ (ofMatrix (betaGeodesicMatrix ...) _)`. -/
def betaGeodesic {β : ℝ} (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    WithBetaMetric ι p β hβ :=
  toWithBeta hβ <|
    ofMatrix (betaGeodesicMatrix U Q A B β t)
      (transpose_betaGeodesicMatrix_mul_self B β hU hQ hQU hA t)

@[simp]
theorem toMatrix_ofWithMetric_betaGeodesic {β : ℝ} (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ}
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    toMatrix (betaGeodesic hβ B hU hQ hQU hA t).ofWithMetric = betaGeodesicMatrix U Q A B β t := by
  rw [betaGeodesic, ofWithMetric_toWithBeta, toMatrix_ofMatrix]

/-- `Stiefel.betaGeodesic` is `C^r` for every smoothness order `r : ℕ∞ω` (including `ω`). -/
theorem contMDiff_betaGeodesic {β : ℝ} (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) r
      (betaGeodesic hβ B hU hQ hQU hA) := by
  rw [show betaGeodesic hβ B hU hQ hQU hA = TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ) ∘
      fun t ↦ ofMatrix (betaGeodesicMatrix U Q A B β t)
        (transpose_betaGeodesicMatrix_mul_self B β hU hQ hQU hA t) from
    funext fun _ ↦ toWithBeta_def hβ _]
  exact (TauCeti.WithMetric.contMDiff_toWithMetric (g := betaMetric ι p β hβ)).comp <|
    codRestrict_stiefel_of_matrix (contDiff_betaGeodesicMatrix U Q A B β).contMDiff
      (transpose_betaGeodesicMatrix_mul_self B β hU hQ hQU hA)

/-- Ambient velocity of `Stiefel.betaGeodesic` equals `deriv (betaGeodesicMatrix U Q A B β) t`. -/
theorem withBetaTangentToMatrix_curveVelocity_betaGeodesic {β : ℝ} (hβ : 0 < β)
    {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ}
    (B : Matrix κ (Fin p) ℝ) (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1)
    (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    withBetaTangentToMatrix (betaGeodesic hβ B hU hQ hQU hA t)
      (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p)
        (betaGeodesic hβ B hU hQ hQU hA) t) = deriv (betaGeodesicMatrix U Q A B β) t := by
  set γ := betaGeodesic hβ B hU hQ hQU hA
  let f : WithBetaMetric ι p β hβ → Matrix ι (Fin p) ℝ := toMatrix ∘ TauCeti.WithMetric.ofWithMetric
  have hf : ContMDiff (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) 1 f :=
    (contMDiff_toMatrix (ι := ι) (p := p) (r := 1)).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric
  have hc := TauCeti.Manifold.hasDerivAt_comp_curve (hf.mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity
      ((contMDiff_betaGeodesic hβ B hU hQ hQU hA (r := 1)).mdifferentiable one_ne_zero t))
  rw [show f ∘ γ = betaGeodesicMatrix U Q A B β from
    funext fun s ↦ toMatrix_ofWithMetric_betaGeodesic hβ B hU hQ hQU hA s] at hc
  rw [withBetaTangentToMatrix_eq_mvfderiv, deriv_betaGeodesicMatrix]
  exact hc.unique (hasDerivAt_betaGeodesicMatrix U Q A B β t)

/-- **Closed-form Stiefel $\beta$-geodesics (Zimmermann and Hüper 2022).** Every curve
`Stiefel.betaGeodesic hβ B hU hQ hQU hA` is an all-time geodesic on `WithBetaMetric ι p β hβ`. -/
theorem isGeodesicCurve_betaGeodesic {β : ℝ} (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ}
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) :
    TauCeti.Manifold.IsGeodesicCurve (modelCorners (EuclideanSpace ℝ ι) p)
      (betaGeodesic hβ B hU hQ hQU hA) := by
  set γ := betaGeodesic hβ B hU hQ hQU hA
  let f : WithBetaMetric ι p β hβ → Matrix ι (Fin p) ℝ := toMatrix ∘ TauCeti.WithMetric.ofWithMetric
  have hf : ContMDiff (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) 2 f :=
    (contMDiff_toMatrix (ι := ι) (p := p) (r := 2)).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 2 γ :=
    contMDiff_betaGeodesic hβ B hU hQ hQU hA
  rw [TauCeti.Manifold.isGeodesicCurve_iff]; refine ⟨hγ2, fun t ↦ ?_⟩
  apply ext_inner_right ℝ; intro w; rw [inner_zero_left]
  have hvel_eq : (fun r ↦ mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) f (γ r)
      (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γ r)) =
      deriv (betaGeodesicMatrix U Q A B β) := funext fun r ↦ by
    rw [← withBetaTangentToMatrix_eq_mvfderiv, withBetaTangentToMatrix_curveVelocity_betaGeodesic]
  have ha' : HasDerivAt (fun r ↦ mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) f (γ r)
      (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γ r))
      (deriv (deriv (betaGeodesicMatrix U Q A B β)) t) t := by
    rw [hvel_eq, deriv_deriv_betaGeodesicMatrix]
    exact hasDerivAt_deriv_betaGeodesicMatrix U Q A B β t
  have hinner : ∀ (x : WithBetaMetric ι p β hβ)
      (v₁ v₂ : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x),
      inner ℝ v₁ v₂ = betaAmbientBilin ι p β (f x)
        (mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) f x v₁)
        (mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) f x v₂) := fun x v₁ v₂ ↦ by
    rw [inner_withBetaMetric, withBetaTangentToMatrix_eq_mvfderiv,
      withBetaTangentToMatrix_eq_mvfderiv]; rfl
  have hacc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
    (I := modelCorners (EuclideanSpace ℝ ι) p) (M := WithBetaMetric ι p β hβ))
    |>.two_inner_acceleration_eq_ambientBilin (hf (γ t))
      (hasFDerivAt_betaAmbientBilin β (f (γ t))) (betaAmbientBilin_symm β) hinner hγ2
      (congrFun hvel_eq t) ha' w
  have hfγt : f (γ t) = betaGeodesicMatrix U Q A B β t :=
    toMatrix_ofWithMetric_betaGeodesic hβ B hU hQ hQU hA t
  have hw_tan : (betaGeodesicMatrix U Q A B β t)ᵀ *
      mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) f (γ t) w +
      (mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) f (γ t) w)ᵀ *
      betaGeodesicMatrix U Q A B β t = 0 := by
    have hmem := (mem_range_withBetaTangentToMatrix_iff (x := γ t)
      (Δ := withBetaTangentToMatrix (γ t) w)).mp ⟨w, rfl⟩
    rwa [withBetaTangentToMatrix_eq_mvfderiv (γ t) w,
      show toMatrix (γ t).ofWithMetric = betaGeodesicMatrix U Q A B β t from hfγt] at hmem
  rw [hfγt] at hacc
  linarith [betaGeodesic_ambient_accel_pairing_eq_zero B β hU hQ hQU hA t hw_tan]

/-- Initial-value characterization of `Stiefel.betaGeodesic`: when $U = \mathrm{toMatrix}(x)$,
$A = U^\top \Delta$, and $Q B = (I - U U^\top)\Delta$ for $\Delta = d\Phi_x(v)$, `betaGeodesic`
solves `IsGeodesicCurveOnFrom ... univ x v`. -/
theorem isGeodesicCurveOnFrom_betaGeodesic [DecidableEq ι] {β : ℝ} (hβ : 0 < β)
    (x : WithBetaMetric ι p β hβ) (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x)
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix κ (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * toMatrix x.ofWithMetric = 0)
    (hA_def : A = (toMatrix x.ofWithMetric)ᵀ * withBetaTangentToMatrix x v)
    (hQB : Q * B = (1 - toMatrix x.ofWithMetric * (toMatrix x.ofWithMetric)ᵀ) *
      withBetaTangentToMatrix x v) :
    TauCeti.Manifold.IsGeodesicCurveOnFrom (modelCorners (EuclideanSpace ℝ ι) p)
      (betaGeodesic (A := A) hβ B (transpose_toMatrix_mul_self x.ofWithMetric) hQ hQU (by
        rw [hA_def, Matrix.transpose_mul, Matrix.transpose_transpose]
        exact eq_neg_of_add_eq_zero_right ((mem_range_withBetaTangentToMatrix_iff (x := x)
          (Δ := withBetaTangentToMatrix x v)).mp ⟨v, rfl⟩)))
      univ x v := by
  have hA : Aᵀ = -A := by
    rw [hA_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_right ((mem_range_withBetaTangentToMatrix_iff (x := x)
      (Δ := withBetaTangentToMatrix x v)).mp ⟨v, rfl⟩)
  set γ := betaGeodesic (A := A) hβ B (transpose_toMatrix_mul_self x.ofWithMetric) hQ hQU hA
  refine ⟨TauCeti.Manifold.isGeodesicCurveOn_univ.mpr
    (isGeodesicCurve_betaGeodesic hβ B (transpose_toMatrix_mul_self x.ofWithMetric) hQ hQU hA),
    mem_univ 0, ?_⟩
  have h0 : γ 0 = x := by
    apply TauCeti.WithMetric.ofWithMetric_injective; apply toMatrix_injective
    rw [toMatrix_ofWithMetric_betaGeodesic, betaGeodesicMatrix_zero]
  have htransport {y z : WithBetaMetric ι p β hβ} (hyz : y = z)
      (u : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) y) :
      withBetaTangentToMatrix z
        (cast (congrArg (TangentSpace (modelCorners (EuclideanSpace ℝ ι) p)) hyz) u) =
        withBetaTangentToMatrix y u := by subst hyz; rfl
  have hvel : cast (congrArg (TangentSpace (modelCorners (EuclideanSpace ℝ ι) p)) h0)
      (TauCeti.Manifold.curveVelocityWithin (modelCorners (EuclideanSpace ℝ ι) p) γ univ 0) =
      v := by
    apply withBetaTangentToMatrix_injective x
    rw [htransport h0, TauCeti.Manifold.curveVelocityWithin_univ,
      withBetaTangentToMatrix_curveVelocity_betaGeodesic, deriv_betaGeodesicMatrix_zero,
      hA_def, hQB]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
  exact TotalSpace.ext h0 ((cast_heq _ _).symm.trans (heq_of_eq hvel))

/-- **Closed-form Riemannian exponential along a ray on `Stiefel.WithBetaMetric`.** -/
theorem toMatrix_riemannianExp_smul_withBetaMetric [DecidableEq ι] {β : ℝ} (hβ : 0 < β)
    (x : WithBetaMetric ι p β hβ) (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x)
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix κ (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * toMatrix x.ofWithMetric = 0)
    (hA_def : A = (toMatrix x.ofWithMetric)ᵀ * withBetaTangentToMatrix x v)
    (hQB : Q * B = (1 - toMatrix x.ofWithMetric * (toMatrix x.ofWithMetric)ᵀ) *
      withBetaTangentToMatrix x v) (t : ℝ) :
    toMatrix (TauCeti.Manifold.riemannianExp (modelCorners (EuclideanSpace ℝ ι) p)
      (WithBetaMetric ι p β hβ) x (t • v)).ofWithMetric =
      betaGeodesicMatrix (toMatrix x.ofWithMetric) Q A B β t := by
  have hgeo := isGeodesicCurveOnFrom_betaGeodesic hβ x v hQ hQU hA_def hQB
  rw [TauCeti.Manifold.riemannianExp_smul, hgeo.eq_maximalGeodesic_of_univ t,
    toMatrix_ofWithMetric_betaGeodesic]

/-- **Closed-form Riemannian exponential map on `Stiefel.WithBetaMetric` at $t = 1$.** -/
theorem toMatrix_riemannianExp_withBetaMetric [DecidableEq ι] {β : ℝ} (hβ : 0 < β)
    (x : WithBetaMetric ι p β hβ) (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x)
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix κ (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * toMatrix x.ofWithMetric = 0)
    (hA_def : A = (toMatrix x.ofWithMetric)ᵀ * withBetaTangentToMatrix x v)
    (hQB : Q * B = (1 - toMatrix x.ofWithMetric * (toMatrix x.ofWithMetric)ᵀ) *
      withBetaTangentToMatrix x v) :
    toMatrix (TauCeti.Manifold.riemannianExp (modelCorners (EuclideanSpace ℝ ι) p)
      (WithBetaMetric ι p β hβ) x v).ofWithMetric =
      betaGeodesicMatrix (toMatrix x.ofWithMetric) Q A B β 1 := by
  simpa only [one_smul] using
    toMatrix_riemannianExp_smul_withBetaMetric hβ x v hQ hQU hA_def hQB 1

end GeodesicCurveAPI
end BetaGeodesic

/-! ### 3. Existence of orthogonal tangent factorizations and minimizing $\beta$-geodesics -/

section OrthogonalDecompAlgebra

private lemma transpose_of_orthonormal_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {v : κ → EuclideanSpace ℝ ι} (hv : Orthonormal ℝ v) :
    (Matrix.of fun i k ↦ (v k).ofLp i)ᵀ * (Matrix.of fun i k ↦ (v k).ofLp i) = 1 := by
  have hite := orthonormal_iff_ite.mp hv; ext k₁ k₂; have hk := hite k₁ k₂
  rw [PiLp.inner_apply] at hk; simp only [RCLike.inner_apply, conj_trivial] at hk
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    mul_comm ((v k₁).ofLp _)] using hk

/-- Every Stiefel matrix $U \in \mathbb{R}^{\iota \times p}$ ($U^\top U = I_p$) forces
$p \le |\iota|$ and admits $Q \in \mathrm{St}(\iota, |\iota| - p)$ satisfying $Q^\top Q = I$,
$Q^\top U = 0$, and $U U^\top + Q Q^\top = I_\iota$. -/
theorem exists_orthogonal_completion {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    p ≤ Fintype.card ι ∧
      ∃ Q : Matrix ι (Fin (Fintype.card ι - p)) ℝ,
        Qᵀ * Q = 1 ∧ Qᵀ * U = 0 ∧ U * Uᵀ + Q * Qᵀ = 1 := by
  let uFrame := ofMatrix U hU; have hu_orth := TauCeti.mem_stiefel_iff.mp uFrame.property
  have hcard : p ≤ Fintype.card ι := by
    simpa [Fintype.card_fin, finrank_euclideanSpace] using
      hu_orth.linearIndependent.fintype_card_le_finrank
  refine ⟨hcard, ?_⟩
  let S : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range uFrame.val)
  have hfinS : Module.finrank ℝ S = p := by
    rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin]
  have hfinW : Module.finrank ℝ Sᗮ = Fintype.card ι - p := by
    have hsum := S.finrank_add_finrank_orthogonal; rw [hfinS, finrank_euclideanSpace] at hsum; omega
  let bW : OrthonormalBasis (Fin (Fintype.card ι - p)) ℝ Sᗮ :=
    (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hfinW)
  let Q : Matrix ι (Fin (Fintype.card ι - p)) ℝ :=
    Matrix.of fun i k ↦ ((bW k : Sᗮ) : EuclideanSpace ℝ ι).ofLp i
  have hQtQ : Qᵀ * Q = 1 :=
    transpose_of_orthonormal_mul_self (Sᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr bW.orthonormal)
  have hQtU : Qᵀ * U = 0 := by
    ext k j; have horth : ⟪((bW k : Sᗮ) : EuclideanSpace ℝ ι), uFrame.val j⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (S.mem_orthogonal _).mp (bW k).property _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [PiLp.inner_apply] at horth; simp only [RCLike.inner_apply, conj_trivial] at horth
    simpa only [Q, uFrame, coe_ofMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.zero_apply, mul_comm (U _ j)] using horth
  have hsum_proj : U * Uᵀ + Q * Qᵀ = 1 := by
    have hMtM : (Matrix.fromCols U Q)ᵀ * Matrix.fromCols U Q = 1 :=
      transpose_fromCols_mul_self hU hQtQ hQtU
    have hcard_eq : Fintype.card (Fin p ⊕ Fin (Fintype.card ι - p)) = Fintype.card ι := by
      simp [Fintype.card_sum]; omega
    have hMMt := (Matrix.mul_eq_one_comm_of_card_eq
      (Fin p ⊕ Fin (Fintype.card ι - p)) ι ℝ hcard_eq).mp hMtM
    rwa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] at hMMt
  exact ⟨Q, hQtQ, hQtU, hsum_proj⟩

/-- Orthogonal decomposition $(I - U U^\top)\Delta = Q B$ along
$\kappa = \mathrm{Fin}(|\iota|-p)$. -/
theorem exists_orth_decomp_compl {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    ∃ (Q : Matrix ι (Fin (Fintype.card ι - p)) ℝ)
      (B : Matrix (Fin (Fintype.card ι - p)) (Fin p) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * U = 0 ∧ Q * B = (1 - U * Uᵀ) * Δ := by
  obtain ⟨_, Q, hQtQ, hQtU, hproj⟩ := exists_orthogonal_completion hU
  exact ⟨Q, Qᵀ * Δ, hQtQ, hQtU, by rw [← Matrix.mul_assoc, eq_sub_of_add_eq' hproj]⟩

/-- Reduced $2p \times 2p$ orthogonal decomposition (Edelman, Arias, and Smith 1998; Zimmermann
and Hüper 2022): when $2p \le |\iota|$ and $U^\top U = I_p$, every
$\Delta \in \mathbb{R}^{\iota \times p}$ admits $Q \in \mathrm{St}(\iota, p)$ and
$B \in \mathbb{R}^{p \times p}$ with $Q^\top Q = I_p$, $Q^\top U = 0$, and
$Q B = (I - U U^\top)\Delta$. -/
theorem exists_orth_decomp_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (h2p : 2 * p ≤ Fintype.card ι) {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1)
    (Δ : Matrix ι (Fin p) ℝ) :
    ∃ (Q : Matrix ι (Fin p) ℝ) (B : Matrix (Fin p) (Fin p) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * U = 0 ∧ Q * B = (1 - U * Uᵀ) * Δ := by
  obtain ⟨Q₀, B₀, hQ₀, hQ₀U, hQ₀B₀⟩ := exists_orth_decomp_compl hU Δ
  have hcard : Fintype.card (Fin p) ≤ Fintype.card (Fin (Fintype.card ι - p)) := by simp; omega
  obtain ⟨U₁, V₁, hU₁, _, _, hB₀, _⟩ := Matrix.exists_thinSVD_of_card_le hcard B₀
  let e : Fin p ≃ Fin (Fintype.card (Fin p)) := (finCongr (Fintype.card_fin p)).symm
  let W : Matrix (Fin (Fintype.card ι - p)) (Fin p) ℝ := U₁.submatrix id e
  let D : Matrix (Fin (Fintype.card (Fin p))) (Fin p) ℝ :=
    Matrix.diagonal (fun k : Fin (Fintype.card (Fin p)) ↦ B₀.toEuclideanLin.singularValues k.val) *
      V₁ᵀ
  have hW : Wᵀ * W = 1 := by
    ext i j
    have hij := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU₁) (e i)) (e j)
    simpa [W, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hij
  refine ⟨Q₀ * W, D.submatrix e id, ?_, ?_, ?_⟩
  · calc (Q₀ * W)ᵀ * (Q₀ * W) = Wᵀ * (Q₀ᵀ * Q₀) * W := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ₀, Matrix.mul_one, hW]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, hQ₀U, Matrix.mul_zero]
  · have hWD : W * D.submatrix e id = B₀ := by
      have hsub : W * D.submatrix e id = U₁ * D := by
        ext i j; simp only [W, D, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        exact e.sum_comp (fun k ↦ U₁ i k *
          (Matrix.diagonal (fun m : Fin (Fintype.card (Fin p)) ↦
            B₀.toEuclideanLin.singularValues m.val) * V₁ᵀ) k j)
      rw [hsub]; dsimp only [D]; rw [← Matrix.mul_assoc, ← hB₀]
    rw [Matrix.mul_assoc, hWD, hQ₀B₀]

end OrthogonalDecompAlgebra

section MinimizingBetaGeodesic
open scoped Matrix.Norms.Frobenius

private lemma exists_minimizing_betaGeodesic_of_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p : ℕ} (hp : p < Fintype.card ι) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (hdecomp : ∀ Δ : Matrix ι (Fin p) ℝ,
      ∃ (Q : Matrix ι κ ℝ) (B : Matrix κ (Fin p) ℝ),
        Qᵀ * Q = 1 ∧ Qᵀ * toMatrix U = 0 ∧
          Q * B = (1 - toMatrix U * (toMatrix U)ᵀ) * Δ) :
    ∃ (Q : Matrix ι κ ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix κ (Fin p) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * toMatrix U = 0 ∧ Aᵀ = -A ∧
        betaGeodesicMatrix (toMatrix U) Q A B β 1 = toMatrix Ũ ∧
        β * ‖A‖ ^ 2 + ‖B‖ ^ 2 = (betaDist ι p β hβ U Ũ) ^ 2 := by
  let _ := preconnectedSpace_withBetaMetric hp β hβ
  obtain ⟨v, hv_exp, hv_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace
      (I := modelCorners (EuclideanSpace ℝ ι) p) (toWithBeta hβ U) (toWithBeta hβ Ũ)
  set Δ := withBetaTangentToMatrix (toWithBeta hβ U) v
  obtain ⟨Q, B, hQtQ, hQtU, hQB⟩ := hdecomp Δ; set A := (toMatrix U)ᵀ * Δ
  have hU_eq : toMatrix (toWithBeta hβ U).ofWithMetric = toMatrix U := by
    rw [ofWithMetric_toWithBeta]
  have hA_def : A = (toMatrix (toWithBeta hβ U).ofWithMetric)ᵀ * Δ := by rw [hU_eq]
  have hQtU' : Qᵀ * toMatrix (toWithBeta hβ U).ofWithMetric = 0 := by rwa [hU_eq]
  have hQB' : Q * B = (1 - toMatrix (toWithBeta hβ U).ofWithMetric *
      (toMatrix (toWithBeta hβ U).ofWithMetric)ᵀ) * Δ := by rwa [hU_eq]
  have hA_skew : Aᵀ = -A := by
    rw [hA_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_right
      ((mem_range_withBetaTangentToMatrix_iff (x := toWithBeta hβ U) (Δ := Δ)).mp ⟨v, rfl⟩)
  have hexp := toMatrix_riemannianExp_withBetaMetric hβ (toWithBeta hβ U) v hQtQ hQtU' hA_def hQB'
  rw [hv_exp, ofWithMetric_toWithBeta, ofWithMetric_toWithBeta] at hexp
  have hv_dist : ‖v‖ = betaDist ι p β hβ U Ũ := by
    have h1 := congrArg ENNReal.toReal hv_norm
    rwa [toReal_eNorm, ← betaEDist_def, ← betaDist_def] at h1
  have hsq : β * ‖A‖ ^ 2 + ‖B‖ ^ 2 = (betaDist ι p β hβ U Ũ) ^ 2 := by
    rw [← hv_dist, ← real_inner_self_eq_norm_sq v, inner_withBetaMetric, ofWithMetric_toWithBeta,
      betaAmbientBilin_self_eq_of_orth_decomp β (transpose_toMatrix_mul_self U) hQtQ hQB.symm]
  exact ⟨Q, A, B, hQtQ, hQtU, hA_skew, hexp.symm, hsq⟩

/-- **Hopf–Rinow minimizing $\beta$-geodesic representation on $\mathrm{St}(\iota, p)$** when
$p < |\iota|$. -/
theorem exists_minimizing_betaGeodesic_of_card_gt {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    ∃ (Q : Matrix ι (Fin (Fintype.card ι - p)) ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
      (B : Matrix (Fin (Fintype.card ι - p)) (Fin p) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * toMatrix U = 0 ∧ Aᵀ = -A ∧
        betaGeodesicMatrix (toMatrix U) Q A B β 1 = toMatrix Ũ ∧
        β * ‖A‖ ^ 2 + ‖B‖ ^ 2 = (betaDist ι p β hβ U Ũ) ^ 2 := by
  classical
  exact exists_minimizing_betaGeodesic_of_decomp hp hβ U Ũ
    (exists_orth_decomp_compl (transpose_toMatrix_mul_self U))

/-- Reduced $2p \times 2p$ minimizing $\beta$-geodesic representation when $p < |\iota|$ and
$2p \le |\iota|$. -/
theorem exists_minimizing_betaGeodesic_fin_of_two_mul_le {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) (h2p : 2 * p ≤ Fintype.card ι) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    ∃ (Q : Matrix ι (Fin p) ℝ) (A B : Matrix (Fin p) (Fin p) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * toMatrix U = 0 ∧ Aᵀ = -A ∧
        betaGeodesicMatrix (toMatrix U) Q A B β 1 = toMatrix Ũ ∧
        β * ‖A‖ ^ 2 + ‖B‖ ^ 2 = (betaDist ι p β hβ U Ũ) ^ 2 := by
  classical
  exact exists_minimizing_betaGeodesic_of_decomp hp hβ U Ũ
    (exists_orth_decomp_fin h2p (transpose_toMatrix_mul_self U))

end MinimizingBetaGeodesic

end Stiefel

end
