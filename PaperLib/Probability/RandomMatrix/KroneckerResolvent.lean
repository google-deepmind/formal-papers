module

public import PaperLib.Analysis.Matrix.Wirtinger
public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Kronecker Resolvent Calculus, Wirtinger Derivatives, and Diagonalization

Deterministic resolvent identities and `ℓ²` operator-norm bounds, smoothness (`ContDiff ℝ 1`,
`Differentiable ℝ`) and exact Wirtinger derivatives, time-derivative / FTC formulas, and exact
spectral diagonalization invariance for real-parameter resolvents of Kronecker-structured complex
Gaussian channels. All results are proved under standard Lean axioms.

## Main definitions and results

* `kroneckerLeftRes`, `kroneckerRightRes`, `kroneckerDiagChannel`, `kroneckerDiagLogDetMI`.
* Algebraic resolvent identities and `ℓ²` operator-norm bounds (`‖Q‖ ≤ 1`,
  `‖Q̃‖ ≤ 1`, `‖√t • (Q * H)‖ ≤ 1 / 2`, `‖t • (Hᴴ * Q * H)‖ ≤ 1`).
* Exact Wirtinger derivatives (`wirtingerDeriv`, `conjWirtingerDeriv`) for resolvent entries,
  weighted and bilinear resolvent traces, `kroneckerDiagLogDetMI`, and its characteristic function.
* Time derivative `hasDerivAt_log_det_one_add_smul_re`, FTC `log_det_one_add_smul_re_eq_integral`,
  diagonalization invariance, and integrability of `kroneckerDiagLogDetMI`.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Section 1: Definitions and algebraic resolvent identities -/
/-- Left resolvent `(1 + t • (H * Hᴴ))⁻¹` associated with `H` and real parameter `t`. -/
noncomputable def kroneckerLeftRes {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) (t : ℝ) : Matrix (Fin Nr) (Fin Nr) ℂ :=
  (1 + (t : ℂ) • (H * Hᴴ))⁻¹
/-- Right resolvent `(1 + t • (Hᴴ * H))⁻¹` associated with `H` and real parameter `t`. -/
noncomputable def kroneckerRightRes {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) (t : ℝ) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (1 + (t : ℂ) • (Hᴴ * H))⁻¹
/-- Diagonal Kronecker channel matrix with `(i, j)` entry `√(α * lamR i * lamT j) * z (i, j)`. -/
noncomputable def kroneckerDiagChannel {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    Matrix (Fin Nr) (Fin Nt) ℂ :=
  Matrix.of fun i j ↦ ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * z (i, j)
/-- Log-determinant mutual-information functional for the diagonal Kronecker channel. -/
noncomputable def kroneckerDiagLogDetMI {Nr Nt : ℕ} (t α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) : ℝ :=
  Real.log (1 + (t : ℂ) • (kroneckerDiagChannel α lamR lamT z *
    (kroneckerDiagChannel α lamR lamT z)ᴴ)).det.re

section BasicIdentities
variable {Nr Nt : ℕ}
/-- Definitional expansion of `kroneckerLeftRes`. -/
theorem kroneckerLeftRes_def (H : Matrix (Fin Nr) (Fin Nt) ℂ) (t : ℝ) :
    kroneckerLeftRes H t = (1 + (t : ℂ) • (H * Hᴴ))⁻¹ := by unfold kroneckerLeftRes; rfl
/-- Definitional expansion of `kroneckerRightRes`. -/
theorem kroneckerRightRes_def (H : Matrix (Fin Nr) (Fin Nt) ℂ) (t : ℝ) :
    kroneckerRightRes H t = (1 + (t : ℂ) • (Hᴴ * H))⁻¹ := by unfold kroneckerRightRes; rfl
/-- Expresses `kroneckerLeftRes H t` as `kroneckerResolventR (H * Hᴴ) t`. -/
theorem kroneckerLeftRes_eq_kroneckerResolventR (H : Matrix (Fin Nr) (Fin Nt) ℂ) (t : ℝ) :
    kroneckerLeftRes H t = kroneckerResolventR (H * Hᴴ) t := by
  rw [kroneckerLeftRes_def, kroneckerResolventR_def]
/-- Expresses `kroneckerRightRes H t` as `kroneckerResolventR (Hᴴ * H) t`. -/
theorem kroneckerRightRes_eq_kroneckerResolventR (H : Matrix (Fin Nr) (Fin Nt) ℂ) (t : ℝ) :
    kroneckerRightRes H t = kroneckerResolventR (Hᴴ * H) t := by
  rw [kroneckerRightRes_def, kroneckerResolventR_def]
/-- At `t = 0`, the left resolvent `kroneckerLeftRes H 0` equals `1`. -/
@[simp] theorem kroneckerLeftRes_zero (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    kroneckerLeftRes H 0 = 1 := by simp [kroneckerLeftRes_def]
/-- At `t = 0`, the right resolvent `kroneckerRightRes H 0` equals `1`. -/
@[simp] theorem kroneckerRightRes_zero (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    kroneckerRightRes H 0 = 1 := by simp [kroneckerRightRes_def]
/-- Definitional expansion of `kroneckerDiagChannel`. -/
theorem kroneckerDiagChannel_def (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagChannel α lamR lamT z =
      Matrix.of fun i j ↦ ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * z (i, j) := by
  unfold kroneckerDiagChannel; rfl
/-- Entrywise formula for `kroneckerDiagChannel`. -/
@[simp] theorem kroneckerDiagChannel_apply (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    kroneckerDiagChannel α lamR lamT z i j =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * z (i, j) := by
  unfold kroneckerDiagChannel; rfl
/-- Factors `kroneckerDiagChannel` as `√α • (diag √λR * Z * diag √λT)`. -/
theorem kroneckerDiagChannel_eq_smul_diagonal_mul_diagonal {α : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (hα : 0 ≤ α) (hR : ∀ i, 0 ≤ lamR i)
    (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagChannel α lamR lamT z =
      (Real.sqrt α : ℂ) •
        (Matrix.diagonal (fun i ↦ (Real.sqrt (lamR i) : ℂ)) *
          Matrix.of (fun i j ↦ z (i, j)) *
          Matrix.diagonal (fun j ↦ (Real.sqrt (lamT j) : ℂ))) := by
  ext i j
  simp only [kroneckerDiagChannel_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
  rw [Real.sqrt_mul (mul_nonneg hα (hR i)), Real.sqrt_mul hα]; push_cast; ring
/-- Definitional expansion of `kroneckerDiagLogDetMI`. -/
theorem kroneckerDiagLogDetMI_def (t α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagLogDetMI t α lamR lamT z =
      Real.log (1 + (t : ℂ) • (kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ)).det.re := by
  unfold kroneckerDiagLogDetMI; rfl
/-- At `t = 0`, `kroneckerDiagLogDetMI` vanishes identically. -/
@[simp] theorem kroneckerDiagLogDetMI_zero (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (z : Fin Nr × Fin Nt → ℂ) : kroneckerDiagLogDetMI 0 α lamR lamT z = 0 := by
  simp [kroneckerDiagLogDetMI_def]
/-- Positive definiteness of `1 + t • (H * Hᴴ)` for `0 ≤ t`. -/
theorem posDef_one_add_smul_mul_conjTranspose (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ}
    (ht : 0 ≤ t) : (1 + (t : ℂ) • (H * Hᴴ)).PosDef :=
  posDef_one_add_smul_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose H) ht
/-- Positive definiteness of `1 + t • (Hᴴ * H)` for `0 ≤ t`. -/
theorem posDef_one_add_smul_conjTranspose_mul (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ}
    (ht : 0 ≤ t) : (1 + (t : ℂ) • (Hᴴ * H)).PosDef :=
  posDef_one_add_smul_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H) ht
/-- Invertibility of `1 + t • (H * Hᴴ)` for `0 ≤ t`. -/
theorem isUnit_one_add_smul_mul_conjTranspose (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ}
    (ht : 0 ≤ t) : IsUnit (1 + (t : ℂ) • (H * Hᴴ)) :=
  (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_det_one_add_smul_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose H) ht)
/-- Invertibility of `1 + t • (Hᴴ * H)` for `0 ≤ t`. -/
theorem isUnit_one_add_smul_conjTranspose_mul (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ}
    (ht : 0 ≤ t) : IsUnit (1 + (t : ℂ) • (Hᴴ * H)) :=
  (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_det_one_add_smul_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H) ht)
/-- Positive definiteness of `kroneckerLeftRes H t` for `0 ≤ t`. -/
theorem posDef_kroneckerLeftRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (kroneckerLeftRes H t).PosDef := by
  rw [kroneckerLeftRes_eq_kroneckerResolventR]
  exact posDef_kroneckerResolventR (Matrix.posSemidef_self_mul_conjTranspose H) ht
/-- Positive definiteness of `kroneckerRightRes H t` for `0 ≤ t`. -/
theorem posDef_kroneckerRightRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (kroneckerRightRes H t).PosDef := by
  rw [kroneckerRightRes_eq_kroneckerResolventR]
  exact posDef_kroneckerResolventR (Matrix.posSemidef_conjTranspose_mul_self H) ht
/-- Hermiticity of `kroneckerLeftRes H t` for `0 ≤ t`. -/
theorem isHermitian_kroneckerLeftRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (kroneckerLeftRes H t).IsHermitian := (posDef_kroneckerLeftRes H ht).isHermitian
/-- Hermiticity of `kroneckerRightRes H t` for `0 ≤ t`. -/
theorem isHermitian_kroneckerRightRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (kroneckerRightRes H t).IsHermitian := (posDef_kroneckerRightRes H ht).isHermitian
/-- Conjugate-transpose invariance of `kroneckerLeftRes H t` for `0 ≤ t`. -/
theorem conjTranspose_kroneckerLeftRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (kroneckerLeftRes H t)ᴴ = kroneckerLeftRes H t := (isHermitian_kroneckerLeftRes H ht).eq
/-- Conjugate-transpose invariance of `kroneckerRightRes H t` for `0 ≤ t`. -/
theorem conjTranspose_kroneckerRightRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (kroneckerRightRes H t)ᴴ = kroneckerRightRes H t := (isHermitian_kroneckerRightRes H ht).eq
/-- Left inverse identity `(1 + t • (H * Hᴴ)) * Q = 1` for `0 ≤ t`. -/
theorem one_add_smul_mul_kroneckerLeftRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + (t : ℂ) • (H * Hᴴ)) * kroneckerLeftRes H t = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_det_one_add_smul_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose H) ht)
/-- Right inverse identity `Q * (1 + t • (H * Hᴴ)) = 1` for `0 ≤ t`. -/
theorem kroneckerLeftRes_mul_one_add_smul (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    kroneckerLeftRes H t * (1 + (t : ℂ) • (H * Hᴴ)) = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_det_one_add_smul_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose H) ht)
/-- Left inverse identity `(1 + t • (Hᴴ * H)) * Q̃ = 1` for `0 ≤ t`. -/
theorem one_add_smul_mul_kroneckerRightRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + (t : ℂ) • (Hᴴ * H)) * kroneckerRightRes H t = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_det_one_add_smul_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H) ht)
/-- Right inverse identity `Q̃ * (1 + t • (Hᴴ * H)) = 1` for `0 ≤ t`. -/
theorem kroneckerRightRes_mul_one_add_smul (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    kroneckerRightRes H t * (1 + (t : ℂ) • (Hᴴ * H)) = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_det_one_add_smul_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H) ht)
/-- Push-through identity `Q * H = H * Q̃`. -/
theorem kroneckerLeftRes_mul_eq_mul_kroneckerRightRes (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) : kroneckerLeftRes H t * H = H * kroneckerRightRes H t := by
  have h1 : (1 + (t : ℂ) • (H * Hᴴ)) * (H * kroneckerRightRes H t) = H := by
    rw [← Matrix.mul_assoc,
      show (1 + (t : ℂ) • (H * Hᴴ)) * H = H * (1 + (t : ℂ) • (Hᴴ * H)) by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.mul_assoc],
      Matrix.mul_assoc, one_add_smul_mul_kroneckerRightRes H ht, Matrix.mul_one]
  conv_lhs => arg 2; rw [← h1]
  rw [← Matrix.mul_assoc, kroneckerLeftRes_mul_one_add_smul H ht, Matrix.one_mul]
/-- Adjoint push-through identity `Hᴴ * Q = Q̃ * Hᴴ`. -/
theorem conjTranspose_mul_kroneckerLeftRes_eq (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) : Hᴴ * kroneckerLeftRes H t = kroneckerRightRes H t * Hᴴ := by
  simpa only [Matrix.conjTranspose_mul, conjTranspose_kroneckerLeftRes H ht,
    conjTranspose_kroneckerRightRes H ht] using
    congrArg Matrix.conjTranspose (kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht)
/-- Resolvent identity `1 - Q = t • (Q * H * Hᴴ)`. -/
theorem one_sub_kroneckerLeftRes (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    1 - kroneckerLeftRes H t = (t : ℂ) • (kroneckerLeftRes H t * H * Hᴴ) := by
  have h := kroneckerLeftRes_mul_one_add_smul H ht
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc] at h
  exact (eq_sub_of_add_eq' h).symm
/-- Left-form resolvent identity `1 - Q = t • (H * Hᴴ * Q)`. -/
theorem one_sub_kroneckerLeftRes_left (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    1 - kroneckerLeftRes H t = (t : ℂ) • (H * Hᴴ * kroneckerLeftRes H t) := by
  have h := one_add_smul_mul_kroneckerLeftRes H ht
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h
  exact (eq_sub_of_add_eq' h).symm
/-- Resolvent identity `1 - t • (Hᴴ * Q * H) = Q̃`. -/
theorem one_sub_smul_conjTranspose_mul_kroneckerLeftRes_mul (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - (t : ℂ) • (Hᴴ * kroneckerLeftRes H t * H) = kroneckerRightRes H t := by
  have h := one_add_smul_mul_kroneckerRightRes H ht
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    ← kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht, ← Matrix.mul_assoc] at h
  exact sub_eq_of_eq_add h.symm
/-- Resolvent identity `1 - t • (H * Q̃ * Hᴴ) = Q`. -/
theorem one_sub_smul_mul_kroneckerRightRes_mul_conjTranspose (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - (t : ℂ) • (H * kroneckerRightRes H t * Hᴴ) = kroneckerLeftRes H t := by
  have h := one_sub_kroneckerLeftRes H ht
  rw [kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht] at h
  exact sub_eq_of_eq_add (eq_add_of_sub_eq' h)
/-- Nonnegativity of `kroneckerDiagLogDetMI` for `0 ≤ t`. -/
theorem kroneckerDiagLogDetMI_nonneg {t : ℝ} (ht : 0 ≤ t)
    (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    0 ≤ kroneckerDiagLogDetMI t α lamR lamT z := by
  rw [kroneckerDiagLogDetMI_def,
    log_det_one_add_smul_re (Matrix.posSemidef_self_mul_conjTranspose _) ht]
  refine Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_
  have := (Matrix.posSemidef_self_mul_conjTranspose
    (kroneckerDiagChannel α lamR lamT z)).eigenvalues_nonneg i
  nlinarith

end BasicIdentities

/-! ### Section 2: Deterministic `ℓ²` operator-norm bounds -/
private lemma posSemidef_unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hA.isHermitian.eigenvectorUnitary.property
private lemma posSemidef_conjTranspose_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hA.isHermitian.eigenvectorUnitary.property
private lemma posSemidef_eq_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h; exact h
private lemma posSemidef_unitary_conj_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) =
      Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) := by
  set U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary.val
  conv_lhs => arg 1; arg 2; rw [posSemidef_eq_spectral hA]
  rw [show Uᴴ * (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) * U =
      (Uᴴ * U) * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * U) by
    simp only [Matrix.mul_assoc], posSemidef_conjTranspose_mul_unitary hA, Matrix.one_mul,
    Matrix.mul_one]
private lemma posSemidef_spectral_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (t : ℝ) :
    let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary.val
    1 + (t : ℂ) • A =
      U * Matrix.diagonal (fun i ↦ ((1 + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  intro U
  calc 1 + (t : ℂ) • A
      = U * (1 : Matrix n n ℂ) * Uᴴ +
          (t : ℂ) • (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) := by
        rw [Matrix.mul_one, posSemidef_unitary_mul_conjTranspose hA, ← posSemidef_eq_spectral hA]
    _ = U * (1 + (t : ℂ) • Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ))) * Uᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = U * Matrix.diagonal (fun i ↦ ((1 + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
private lemma kroneckerResolventR_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary.val
    kroneckerResolventR A t =
      U * Matrix.diagonal (fun i ↦ (((1 + t * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
  intro U
  set D : Matrix n n ℂ :=
    Matrix.diagonal (fun i ↦ (((1 + t * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))
  have hprod : (1 + (t : ℂ) • A) * (U * D * Uᴴ) = 1 := by
    rw [posSemidef_spectral_one_add_smul hA t]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, posSemidef_conjTranspose_mul_unitary hA, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    rw [show Matrix.diagonal (fun i ↦ ((1 + t * hA.isHermitian.eigenvalues i : ℝ) : ℂ) *
        (((1 + t * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) = 1 by
      ext i j; by_cases hij : i = j
      · subst hij; have hpos : (0 : ℝ) < 1 + t * hA.isHermitian.eigenvalues i := by
          have := hA.eigenvalues_nonneg i; nlinarith
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
      · simp [hij], Matrix.one_mul, posSemidef_unitary_mul_conjTranspose hA]
  calc kroneckerResolventR A t
      = kroneckerResolventR A t * ((1 + (t : ℂ) • A) * (U * D * Uᴴ)) := by
        rw [hprod, Matrix.mul_one]
    _ = U * D * Uᴴ := by
        rw [← Matrix.mul_assoc, kroneckerResolventR_def,
          Matrix.nonsing_inv_mul _ (isUnit_det_one_add_smul_of_posSemidef hA ht), Matrix.one_mul]

section OpNormBounds
open scoped Matrix.Norms.L2Operator
private lemma l2_opNorm_conj_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {v : n → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ C) : ‖U * Matrix.diagonal v * Uᴴ‖ ≤ C := by
  have hUn : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUhn : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hdn : ‖Matrix.diagonal v‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hC).2 hv
  calc ‖U * Matrix.diagonal v * Uᴴ‖ ≤ ‖U * Matrix.diagonal v‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal v‖) * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * C) * 1 := by gcongr
    _ = C := by ring
/-- Uniform operator-norm bound `‖kroneckerResolventR A t‖ ≤ 1`. -/
theorem norm_kroneckerResolventR_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖kroneckerResolventR A t‖ ≤ 1 := by
  rw [kroneckerResolventR_spectral hA ht]
  refine l2_opNorm_conj_diagonal_le (posSemidef_conjTranspose_mul_unitary hA) zero_le_one fun i ↦ ?_
  have hpos : (1 : ℝ) ≤ 1 + t * hA.isHermitian.eigenvalues i := by
    have := hA.eigenvalues_nonneg i; nlinarith
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  exact inv_le_one_of_one_le₀ hpos
/-- Uniform operator-norm bound `‖kroneckerLeftRes H t‖ ≤ 1` for `0 ≤ t`. -/
theorem norm_kroneckerLeftRes_le_one {Nr Nt : ℕ} (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) : ‖kroneckerLeftRes H t‖ ≤ 1 := by
  rw [kroneckerLeftRes_eq_kroneckerResolventR]
  exact norm_kroneckerResolventR_le_one (Matrix.posSemidef_self_mul_conjTranspose H) ht
/-- Uniform operator-norm bound `‖kroneckerRightRes H t‖ ≤ 1` for `0 ≤ t`. -/
theorem norm_kroneckerRightRes_le_one {Nr Nt : ℕ} (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) : ‖kroneckerRightRes H t‖ ≤ 1 := by
  rw [kroneckerRightRes_eq_kroneckerResolventR]
  exact norm_kroneckerResolventR_le_one (Matrix.posSemidef_conjTranspose_mul_self H) ht
/-- Uniform operator-norm bound `‖t • (Hᴴ * Q * H)‖ ≤ 1`. -/
theorem norm_smul_conjTranspose_mul_kroneckerLeftRes_mul_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) • (Hᴴ * kroneckerLeftRes H t * H)‖ ≤ 1 := by
  have hB := Matrix.posSemidef_conjTranspose_mul_self H
  set U : Matrix (Fin Nt) (Fin Nt) ℂ := hB.isHermitian.eigenvectorUnitary.val
  rw [show (t : ℂ) • (Hᴴ * kroneckerLeftRes H t * H) = U * Matrix.diagonal (fun j ↦
      (((t * hB.isHermitian.eigenvalues j) /
        (1 + t * hB.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Uᴴ by
    rw [Matrix.mul_assoc, kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht, ← Matrix.mul_assoc,
      kroneckerRightRes_eq_kroneckerResolventR, kroneckerResolventR_spectral hB ht]
    conv_lhs => arg 2; arg 1; rw [posSemidef_eq_spectral hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, posSemidef_conjTranspose_mul_unitary hB, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [hij]]
  refine l2_opNorm_conj_diagonal_le (posSemidef_conjTranspose_mul_unitary hB) zero_le_one fun j ↦ ?_
  have hnum : 0 ≤ t * hB.isHermitian.eigenvalues j := mul_nonneg ht (hB.eigenvalues_nonneg j)
  have hden : 0 < 1 + t * hB.isHermitian.eigenvalues j := by linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum hden.le), div_le_one hden]; linarith
/-- Uniform operator-norm bound `‖t • (Q * H * Hᴴ)‖ ≤ 1` for `0 ≤ t`. -/
theorem norm_smul_kroneckerLeftRes_mul_mul_conjTranspose_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) • (kroneckerLeftRes H t * H * Hᴴ)‖ ≤ 1 := by
  have h := norm_smul_conjTranspose_mul_kroneckerLeftRes_mul_le Hᴴ ht
  rw [Matrix.conjTranspose_conjTranspose, show kroneckerLeftRes Hᴴ t = kroneckerRightRes H t by
      simp [kroneckerLeftRes_def, kroneckerRightRes_def],
    ← kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht] at h
  exact h
/-- Operator-norm bounds `‖√t • (Q * H)‖ ≤ 1 / 2`, `‖√t • (Hᴴ * Q)‖ ≤ 1 / 2`, and right variants. -/
theorem norm_sqrt_smul_kroneckerLeftRes_mul_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Real.sqrt t : ℂ) • (kroneckerLeftRes H t * H)‖ ≤ 1 / 2 := by
  set M : Matrix (Fin Nr) (Fin Nt) ℂ := (Real.sqrt t : ℂ) • (kroneckerLeftRes H t * H)
  have hsq : ‖M‖ * ‖M‖ ≤ (1 / 2 : ℝ) * (1 / 2) := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hB := Matrix.posSemidef_conjTranspose_mul_self H
    set U : Matrix (Fin Nt) (Fin Nt) ℂ := hB.isHermitian.eigenvectorUnitary.val
    rw [show Mᴴ * M = (t : ℂ) • (Hᴴ * H * (kroneckerRightRes H t * kroneckerRightRes H t)) by
        simp only [M, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          conjTranspose_kroneckerLeftRes H ht, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) by
            exact_mod_cast Real.mul_self_sqrt ht]
        congr 1; rw [Matrix.mul_assoc _ (kroneckerLeftRes H t),
          kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht,
          ← Matrix.mul_assoc (kroneckerLeftRes H t),
          kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht]; simp only [Matrix.mul_assoc],
      kroneckerRightRes_eq_kroneckerResolventR, kroneckerResolventR_spectral hB ht]
    rw [show (t : ℂ) • (Hᴴ * H * (U * Matrix.diagonal (fun i ↦
        (((1 + t * hB.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun i ↦
        (((1 + t * hB.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ))) = U * Matrix.diagonal (fun j ↦
          (((t * hB.isHermitian.eigenvalues j) /
            (1 + t * hB.isHermitian.eigenvalues j) ^ 2 : ℝ) : ℂ)) * Uᴴ by
      conv_lhs => arg 2; arg 1; rw [posSemidef_eq_spectral hB]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, posSemidef_conjTranspose_mul_unitary hB, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, posSemidef_conjTranspose_mul_unitary hB, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        ← Matrix.mul_smul, ← Matrix.smul_mul]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        push_cast; rw [div_eq_mul_inv, ← inv_pow]; ring
      · simp [hij]]
    refine l2_opNorm_conj_diagonal_le (posSemidef_conjTranspose_mul_unitary hB) (by norm_num)
      fun j ↦ ?_
    have hnum : 0 ≤ t * hB.isHermitian.eigenvalues j := mul_nonneg ht (hB.eigenvalues_nonneg j)
    have hden : 0 < (1 + t * hB.isHermitian.eigenvalues j) ^ 2 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum hden.le), div_le_iff₀ hden]
    nlinarith [sq_nonneg (1 - t * hB.isHermitian.eigenvalues j)]
  nlinarith [norm_nonneg M]
/-- Half-power operator-norm bound `‖√t • (Hᴴ * Q)‖ ≤ 1 / 2` for `0 ≤ t`. -/
theorem norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Real.sqrt t : ℂ) • (Hᴴ * kroneckerLeftRes H t)‖ ≤ 1 / 2 := by
  have h := norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
  rw [← Matrix.l2_opNorm_conjTranspose] at h
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    conjTranspose_kroneckerLeftRes H ht, Complex.star_def, Complex.conj_ofReal] using h
/-- Half-power operator-norm bound `‖√t • (H * Q̃)‖ ≤ 1 / 2` for `0 ≤ t`. -/
theorem norm_sqrt_smul_mul_kroneckerRightRes_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Real.sqrt t : ℂ) • (H * kroneckerRightRes H t)‖ ≤ 1 / 2 := by
  rw [← kroneckerLeftRes_mul_eq_mul_kroneckerRightRes H ht]
  exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
/-- Half-power operator-norm bound `‖√t • (Q̃ * Hᴴ)‖ ≤ 1 / 2` for `0 ≤ t`. -/
theorem norm_sqrt_smul_kroneckerRightRes_mul_conjTranspose_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Real.sqrt t : ℂ) • (kroneckerRightRes H t * Hᴴ)‖ ≤ 1 / 2 := by
  rw [← conjTranspose_mul_kroneckerLeftRes_eq H ht]
  exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht

end OpNormBounds

/-! ### Section 3: Smoothness and exact Wirtinger derivatives -/
private lemma wirtinger_pair_of_hasFDerivAt_split {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : V → W} {L : V →L[ℝ] W} {x : V} (hg : HasFDerivAt g L x)
    {L₁ L₂ : V → W} (hsplit : ∀ v, L v = L₁ v + L₂ v)
    (hL₁ : ∀ v, L₁ (Complex.I • v) = Complex.I • L₁ v)
    (hL₂ : ∀ v, L₂ (Complex.I • v) = -(Complex.I • L₂ v)) (v : V) :
    wirtingerDeriv g x v = L₁ v ∧ conjWirtingerDeriv g x v = L₂ v := by
  constructor
  · rw [wirtingerDeriv_apply, hg.fderiv, hsplit v, hsplit (Complex.I • v), hL₁ v, hL₂ v]
    simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [show L₁ v + L₂ v - (-L₁ v + L₂ v) = (2 : ℂ) • L₁ v by rw [two_smul]; abel, smul_smul]
    norm_num
  · rw [conjWirtingerDeriv_apply, hg.fderiv, hsplit v, hsplit (Complex.I • v), hL₁ v, hL₂ v]
    simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [← smul_add, ← smul_neg, ← smul_add, ← smul_add,
      show L₁ v + L₂ v + (-L₁ v + L₂ v) = (2 : ℂ) • L₂ v by rw [two_smul]; abel, smul_smul]
    norm_num
private lemma kroneckerDiagChannel_smul {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (c : ℂ) (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagChannel α lamR lamT (c • z) = c • kroneckerDiagChannel α lamR lamT z := by
  ext i j; simp only [kroneckerDiagChannel_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring
private lemma kroneckerDiagChannel_single_mul_apply {Nr Nt m k : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (i : Fin Nr) (j : Fin Nt)
    (X : Matrix (Fin m) (Fin Nr) ℂ) (Y : Matrix (Fin Nt) (Fin k) ℂ) (a : Fin m) (b : Fin k) :
    (X * kroneckerDiagChannel α lamR lamT (Pi.single (i, j) 1) * Y) a b =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * X a i * Y j b := by
  simp only [Matrix.mul_apply, kroneckerDiagChannel_apply, Pi.single_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]; ring
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  · intro h; exact absurd (Finset.mem_univ i) h
private lemma kroneckerDiagChannel_single_conjTranspose_mul_apply {Nr Nt m k : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (i : Fin Nr) (j : Fin Nt)
    (X : Matrix (Fin m) (Fin Nt) ℂ) (Y : Matrix (Fin Nr) (Fin k) ℂ) (a : Fin m) (b : Fin k) :
    (X * (kroneckerDiagChannel α lamR lamT (Pi.single (i, j) 1))ᴴ * Y) a b =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * X a j * Y i b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerDiagChannel_apply,
    Pi.single_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, map_one, mul_one]; ring
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  · intro h; exact absurd (Finset.mem_univ j) h
private lemma trace_mul_kroneckerDiagChannel_single {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (i : Fin Nr) (j : Fin Nt)
    (X : Matrix (Fin Nt) (Fin Nr) ℂ) :
    (X * kroneckerDiagChannel α lamR lamT (Pi.single (i, j) 1)).trace =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * X j i := by
  have h := kroneckerDiagChannel_single_mul_apply α lamR lamT i j X (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
  rw [Matrix.trace, Finset.sum_congr rfl fun a _ ↦ by
      simpa only [Matrix.diag_apply, Matrix.mul_one] using h a a, Finset.sum_eq_single j]
  · simp
  · intro a _ ha; simp [Matrix.one_apply_ne (Ne.symm ha)]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem
private lemma trace_mul_kroneckerDiagChannel_single_conjTranspose {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (i : Fin Nr) (j : Fin Nt)
    (X : Matrix (Fin Nr) (Fin Nt) ℂ) :
    (X * (kroneckerDiagChannel α lamR lamT (Pi.single (i, j) 1))ᴴ).trace =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * X i j := by
  have h := kroneckerDiagChannel_single_conjTranspose_mul_apply α lamR lamT i j X
    (1 : Matrix (Fin Nr) (Fin Nr) ℂ)
  rw [Matrix.trace, Finset.sum_congr rfl fun a _ ↦ by
      simpa only [Matrix.diag_apply, Matrix.mul_one] using h a a, Finset.sum_eq_single i]
  · simp
  · intro a _ ha; simp [Matrix.one_apply_ne (Ne.symm ha)]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem
private lemma wirtinger_trace_of_split {Nr Nt : ℕ} {α : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} {f : (Fin Nr × Fin Nt → ℂ) → ℂ}
    {L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ} {z : Fin Nr × Fin Nt → ℂ}
    (hf : HasFDerivAt f L z) {c₁ c₂ : ℂ}
    {M₁ : Matrix (Fin Nt) (Fin Nr) ℂ} {M₂ : Matrix (Fin Nr) (Fin Nt) ℂ}
    (hLv : ∀ v, L v = c₁ * (M₁ * kroneckerDiagChannel α lamR lamT v).trace +
      c₂ * (M₂ * (kroneckerDiagChannel α lamR lamT v)ᴴ).trace) (i : Fin Nr) (j : Fin Nt) :
    wirtingerDeriv f z (Pi.single (i, j) 1) =
      c₁ * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * M₁ j i ∧
    conjWirtingerDeriv f z (Pi.single (i, j) 1) =
      c₂ * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * M₂ i j := by
  have hp := wirtinger_pair_of_hasFDerivAt_split hf hLv
    (fun v ↦ by rw [kroneckerDiagChannel_smul, Matrix.mul_smul, Matrix.trace_smul]; simp; ring)
    (fun v ↦ by
      rw [kroneckerDiagChannel_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        Matrix.mul_smul, Matrix.trace_smul]; simp; ring)
    (Pi.single (i, j) 1)
  exact ⟨by rw [hp.1, trace_mul_kroneckerDiagChannel_single]; ring,
    by rw [hp.2, trace_mul_kroneckerDiagChannel_single_conjTranspose]; ring⟩

section WirtingerCalculus
open scoped Matrix.Norms.L2Operator
private noncomputable local instance instKroneckerL2Alg {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
private noncomputable def entryCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (a : m) (b : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M a b, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    1 (fun M ↦ by change ‖M a b‖ ≤ 1 * ‖M‖; simpa only [one_mul] using
      Matrix.norm_apply_le_l2_opNorm M a b)
private noncomputable def kroneckerDiagChannelCLM {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nt) ℂ :=
  LinearMap.toContinuousLinearMap ⟨⟨kroneckerDiagChannel α lamR lamT,
    fun _ _ ↦ by ext i j; simp [mul_add]⟩, fun _ _ ↦ by ext i j; simp [Complex.real_smul]; ring⟩
private lemma wirtinger_entry_of_split {Nr Nt m k : ℕ} {α : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    {f : (Fin Nr × Fin Nt → ℂ) → Matrix (Fin m) (Fin k) ℂ}
    {L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin m) (Fin k) ℂ} {z : Fin Nr × Fin Nt → ℂ}
    (hf : HasFDerivAt f L z) {c₁ c₂ : ℂ}
    {X₁ : Matrix (Fin m) (Fin Nr) ℂ} {Y₁ : Matrix (Fin Nt) (Fin k) ℂ}
    {X₂ : Matrix (Fin m) (Fin Nt) ℂ} {Y₂ : Matrix (Fin Nr) (Fin k) ℂ}
    (hLv : ∀ v, L v = c₁ • (X₁ * kroneckerDiagChannel α lamR lamT v * Y₁) +
      c₂ • (X₂ * (kroneckerDiagChannel α lamR lamT v)ᴴ * Y₂))
    (a : Fin m) (b : Fin k) (i : Fin Nr) (j : Fin Nt) :
    wirtingerDeriv (fun w ↦ f w a b) z (Pi.single (i, j) 1) =
      c₁ * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * X₁ a i * Y₁ j b ∧
    conjWirtingerDeriv (fun w ↦ f w a b) z (Pi.single (i, j) 1) =
      c₂ * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * X₂ a j * Y₂ i b := by
  have he : HasFDerivAt (fun w ↦ f w a b) ((entryCLM a b).comp L) z :=
    (entryCLM a b).hasFDerivAt.comp z hf
  have hp := wirtinger_pair_of_hasFDerivAt_split he
    (fun v ↦ by change (L v) a b = _; rw [hLv v, Matrix.add_apply])
    (fun v ↦ by
      rw [kroneckerDiagChannel_smul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul]; ring)
    (fun v ↦ by
      rw [kroneckerDiagChannel_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul]; ring)
    (Pi.single (i, j) 1)
  exact ⟨by rw [hp.1]; simp only [Matrix.smul_apply, smul_eq_mul,
      kroneckerDiagChannel_single_mul_apply]; ring,
    by rw [hp.2]; simp only [Matrix.smul_apply, smul_eq_mul,
      kroneckerDiagChannel_single_conjTranspose_mul_apply]; ring⟩
private lemma contDiff_matrix_inv_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] {G : E → Matrix n n ℂ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hu : ∀ z, IsUnit (G z)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (G z)⁻¹) := by
  rw [contDiff_iff_contDiffAt]; intro z; obtain ⟨u, hzu⟩ := hu z
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun Y : Matrix n n ℂ ↦ Y⁻¹) (G z) := by
    rw [show (fun Y : Matrix n n ℂ ↦ Y⁻¹) =
      Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse, ← hzu]
    exact contDiffAt_ringInverse (𝕜 := ℝ) (n := (⊤ : ℕ∞)) u
  exact hinv.comp z hG.contDiffAt
variable {Nr Nt : ℕ} (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
private lemma contDiff_kroneckerDiagChannel :
    ContDiff ℝ (⊤ : ℕ∞) (kroneckerDiagChannel α lamR lamT) :=
  (kroneckerDiagChannelCLM α lamR lamT).contDiff
private lemma contDiff_kroneckerLeftRes_diag {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) := by
  have hH := contDiff_kroneckerDiagChannel α lamR lamT
  exact contDiff_matrix_inv_of_isUnit
    (contDiff_const.add ((Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
      (hH.prodMk ((Matrix.conjTransposeCLM (Fin Nr) (Fin Nt)).contDiff.comp hH))).const_smul
      (t : ℂ)))
    (fun z ↦ isUnit_one_add_smul_mul_conjTranspose _ ht)
private lemma contDiff_kroneckerRightRes_diag {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t) := by
  have hH := contDiff_kroneckerDiagChannel α lamR lamT
  exact contDiff_matrix_inv_of_isUnit
    (contDiff_const.add ((Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
      (((Matrix.conjTransposeCLM (Fin Nr) (Fin Nt)).contDiff.comp hH).prodMk hH)).const_smul
      (t : ℂ)))
    (fun z ↦ isUnit_one_add_smul_conjTranspose_mul _ ht)
private lemma hasFDerivAt_kroneckerLeftRes_split {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nr) ℂ,
      HasFDerivAt (fun w ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t) L z ∧
      ∀ v, L v = -(t : ℂ) • (Q * kroneckerDiagChannel α lamR lamT v * (Hᴴ * Q)) +
        -(t : ℂ) • (Q * H * (kroneckerDiagChannel α lamR lamT v)ᴴ * Q) := by
  intro H Q
  have hH : HasFDerivAt (kroneckerDiagChannel α lamR lamT)
      (kroneckerDiagChannelCLM α lamR lamT) z := (kroneckerDiagChannelCLM α lamR lamT).hasFDerivAt
  have hG := (hasFDerivAt_const (1 : Matrix (Fin Nr) (Fin Nr) ℂ) z).add
    ((hH.matrix_mul hH.conjTranspose).const_smul (t : ℂ))
  refine ⟨_, hG.matrix_inv (isUnit_one_add_smul_mul_conjTranspose H ht), fun v ↦ ?_⟩
  change -(Q * ((0 : Matrix (Fin Nr) (Fin Nr) ℂ) + (t : ℂ) • (H *
    (kroneckerDiagChannel α lamR lamT v)ᴴ + kroneckerDiagChannel α lamR lamT v * Hᴴ)) * Q) = _
  rw [zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
    neg_add, neg_smul, neg_smul, add_comm]; simp only [Matrix.mul_assoc]
private lemma hasFDerivAt_kroneckerRightRes_split {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin Nt) (Fin Nt) ℂ,
      HasFDerivAt (fun w ↦ kroneckerRightRes (kroneckerDiagChannel α lamR lamT w) t) L z ∧
      ∀ v, L v = -(t : ℂ) • (Qt * Hᴴ * kroneckerDiagChannel α lamR lamT v * Qt) +
        -(t : ℂ) • (Qt * (kroneckerDiagChannel α lamR lamT v)ᴴ * (H * Qt)) := by
  intro H Qt
  have hH : HasFDerivAt (kroneckerDiagChannel α lamR lamT)
      (kroneckerDiagChannelCLM α lamR lamT) z := (kroneckerDiagChannelCLM α lamR lamT).hasFDerivAt
  have hG := (hasFDerivAt_const (1 : Matrix (Fin Nt) (Fin Nt) ℂ) z).add
    ((hH.conjTranspose.matrix_mul hH).const_smul (t : ℂ))
  refine ⟨_, hG.matrix_inv (isUnit_one_add_smul_conjTranspose_mul H ht), fun v ↦ ?_⟩
  change -(Qt * ((0 : Matrix (Fin Nt) (Fin Nt) ℂ) + (t : ℂ) • (Hᴴ *
    kroneckerDiagChannel α lamR lamT v + (kroneckerDiagChannel α lamR lamT v)ᴴ * H)) * Qt) = _
  rw [zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
    neg_add, neg_smul, neg_smul]; simp only [Matrix.mul_assoc]

/-! #### Smoothness (`ContDiff ℝ 1` and `Differentiable ℝ`) -/
/-- `C¹` smoothness of entry `(a, b)` of `kroneckerLeftRes` for `0 ≤ t`. -/
theorem contDiff_kroneckerLeftRes_apply {t : ℝ} (ht : 0 ≤ t) (a b : Fin Nr) :
    ContDiff ℝ 1 (fun z ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b) :=
  ((entryCLM a b).contDiff.comp (contDiff_kroneckerLeftRes_diag α lamR lamT ht)).of_le (by simp)
/-- Real differentiability of entry `(a, b)` of `kroneckerLeftRes` for `0 ≤ t`. -/
theorem differentiable_kroneckerLeftRes_apply {t : ℝ} (ht : 0 ≤ t) (a b : Fin Nr) :
    Differentiable ℝ (fun z ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b) :=
  (contDiff_kroneckerLeftRes_apply α lamR lamT ht a b).differentiable one_ne_zero
/-- `C¹` smoothness of entry `(c, d)` of `kroneckerRightRes` for `0 ≤ t`. -/
theorem contDiff_kroneckerRightRes_apply {t : ℝ} (ht : 0 ≤ t) (c d : Fin Nt) :
    ContDiff ℝ 1 (fun z ↦ kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t c d) :=
  ((entryCLM c d).contDiff.comp (contDiff_kroneckerRightRes_diag α lamR lamT ht)).of_le (by simp)
/-- Real differentiability of entry `(c, d)` of `kroneckerRightRes` for `0 ≤ t`. -/
theorem differentiable_kroneckerRightRes_apply {t : ℝ} (ht : 0 ≤ t) (c d : Fin Nt) :
    Differentiable ℝ (fun z ↦ kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t c d) :=
  (contDiff_kroneckerRightRes_apply α lamR lamT ht c d).differentiable one_ne_zero
/-- `C¹` smoothness of entry `(a, k)` of `A * Q * H` for `0 ≤ t`. -/
theorem contDiff_mul_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (a : Fin Nr) (k : Fin Nt) :
    ContDiff ℝ 1 (fun z ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a k) :=
  ((entryCLM a k).contDiff.comp (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
    (((mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap.contDiff.comp
      (contDiff_kroneckerLeftRes_diag α lamR lamT ht)).prodMk
      (contDiff_kroneckerDiagChannel α lamR lamT)))).of_le (by simp)
/-- Real differentiability of entry `(a, k)` of `A * Q * H` for `0 ≤ t`. -/
theorem differentiable_mul_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (a : Fin Nr) (k : Fin Nt) :
    Differentiable ℝ (fun z ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a k) :=
  (contDiff_mul_kroneckerLeftRes_mul_apply α lamR lamT ht A a k).differentiable one_ne_zero
/-- `C¹` smoothness of entry `(a, k)` of `Q * H` for `0 ≤ t`. -/
theorem contDiff_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t) (a : Fin Nr) (k : Fin Nt) :
    ContDiff ℝ 1 (fun z ↦ (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a k) := by
  simpa only [Matrix.one_mul] using contDiff_mul_kroneckerLeftRes_mul_apply α lamR lamT ht 1 a k
/-- Real differentiability of entry `(a, k)` of `Q * H` for `0 ≤ t`. -/
theorem differentiable_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t) (a : Fin Nr) (k : Fin Nt) :
    Differentiable ℝ (fun z ↦ (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a k) :=
  (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a k).differentiable one_ne_zero
/-- `C¹` smoothness of `tr(A * Q)` for `0 ≤ t`. -/
theorem contDiff_trace_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ContDiff ℝ 1 (fun z ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) :=
  ((Matrix.traceCLM (Fin Nr)).contDiff.comp ((mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap
    |>.contDiff.comp (contDiff_kroneckerLeftRes_diag α lamR lamT ht))).of_le (by simp)
/-- Real differentiability of `tr(A * Q)` for `0 ≤ t`. -/
theorem differentiable_trace_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    Differentiable ℝ (fun z ↦
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) :=
  (contDiff_trace_mul_kroneckerLeftRes α lamR lamT ht A).differentiable one_ne_zero
/-- `C¹` smoothness of `tr(B * Q̃)` for `0 ≤ t`. -/
theorem contDiff_trace_mul_kroneckerRightRes {t : ℝ} (ht : 0 ≤ t)
    (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    ContDiff ℝ 1 (fun z ↦ (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) :=
  ((Matrix.traceCLM (Fin Nt)).contDiff.comp ((mulLeftLinearMap (Fin Nt) ℝ B).toContinuousLinearMap
    |>.contDiff.comp (contDiff_kroneckerRightRes_diag α lamR lamT ht))).of_le (by simp)
/-- Real differentiability of `tr(B * Q̃)` for `0 ≤ t`. -/
theorem differentiable_trace_mul_kroneckerRightRes {t : ℝ} (ht : 0 ≤ t)
    (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    Differentiable ℝ (fun z ↦
      (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) :=
  (contDiff_trace_mul_kroneckerRightRes α lamR lamT ht B).differentiable one_ne_zero
/-- `C¹` smoothness of `tr(A * Q * B * Q)` for `0 ≤ t`. -/
theorem contDiff_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ContDiff ℝ 1 (fun z ↦
      let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t; (A * Q * B * Q).trace) := by
  have hQ := contDiff_kroneckerLeftRes_diag α lamR lamT ht
  exact ((Matrix.traceCLM (Fin Nr)).contDiff.comp
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
      (((mulRightLinearMap (Fin Nr) ℝ B).toContinuousLinearMap.contDiff.comp
        ((mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap.contDiff.comp hQ)).prodMk
        hQ))).of_le (by simp)
/-- Real differentiability of `tr(A * Q * B * Q)` for `0 ≤ t`. -/
theorem differentiable_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    Differentiable ℝ (fun z ↦
      let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t; (A * Q * B * Q).trace) :=
  (contDiff_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B).differentiable
    one_ne_zero
/-- `C¹` smoothness of `t * tr(A * Q * H * B * Hᴴ * Q)` for `0 ≤ t`. -/
theorem contDiff_trace_kroneckerLeftRes_channel_quad {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    ContDiff ℝ 1 (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; (A * Q * H * B * Hᴴ * Q).trace) := by
  have hH := contDiff_kroneckerDiagChannel α lamR lamT
  have hQ := contDiff_kroneckerLeftRes_diag α lamR lamT ht
  have h2 := (mulRightLinearMap (Fin Nr) ℝ B).toContinuousLinearMap.contDiff.comp
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
      (((mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap.contDiff.comp hQ).prodMk hH))
  have h3 := Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
    (h2.prodMk ((Matrix.conjTransposeCLM (Fin Nr) (Fin Nt)).contDiff.comp hH))
  exact ((Matrix.traceCLM (Fin Nr)).contDiff.comp
    (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (h3.prodMk hQ))).of_le (by simp)
/-- Real differentiability of `t * tr(A * Q * H * B * Hᴴ * Q)` for `0 ≤ t`. -/
theorem differentiable_trace_kroneckerLeftRes_channel_quad {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    Differentiable ℝ (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; (A * Q * H * B * Hᴴ * Q).trace) :=
  (contDiff_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B).differentiable one_ne_zero
/-- `C¹` smoothness of `kroneckerDiagLogDetMI` for `0 ≤ t`. -/
theorem contDiff_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 1 (kroneckerDiagLogDetMI t α lamR lamT) := by
  have hH := contDiff_kroneckerDiagChannel α lamR lamT
  let G : (Fin Nr × Fin Nt → ℂ) → Matrix (Fin Nr) (Fin Nr) ℂ := fun z ↦
    1 + (t : ℂ) • (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_const.add
    ((Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
      (hH.prodMk ((Matrix.conjTransposeCLM (Fin Nr) (Fin Nt)).contDiff.comp hH))).const_smul
      (t : ℂ))
  have hprod : ∀ (s : Finset (Fin Nr)) (σ : Equiv.Perm (Fin Nr)),
      ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∏ i ∈ s, G z (σ i) i) := fun s σ ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.prod_empty] using contDiff_const
    | cons a s _ ih =>
      simp_rw [Finset.prod_cons]; exact ((entryCLM (σ a) a).contDiff.comp hG).mul ih
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (G z).det) := by
    rw [show (fun z ↦ (G z).det) = fun z ↦
        ∑ σ : Equiv.Perm (Fin Nr), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, G z (σ i) i by
      ext z; simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (hprod Finset.univ σ)
  refine ((Complex.reCLM.contDiff.comp hdet).log fun z ↦ ?_).of_le (by simp)
  exact (det_one_add_smul_re_pos (Matrix.posSemidef_self_mul_conjTranspose _) ht).ne'
/-- Real differentiability of `kroneckerDiagLogDetMI` for `0 ≤ t`. -/
theorem differentiable_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (kroneckerDiagLogDetMI t α lamR lamT) :=
  (contDiff_kroneckerDiagLogDetMI α lamR lamT ht).differentiable one_ne_zero
/-- `C¹` smoothness of `exp (I * u * (kroneckerDiagLogDetMI - m))` for `0 ≤ t`. -/
theorem contDiff_exp_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t) (u m : ℝ) :
    ContDiff ℝ 1 (fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_kroneckerDiagLogDetMI α lamR lamT ht).sub contDiff_const))).cexp
/-- Real differentiability of `exp (I * u * (I(t) - m))` for `0 ≤ t`. -/
theorem differentiable_exp_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t) (u m : ℝ) :
    Differentiable ℝ (fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))) :=
  (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m).differentiable one_ne_zero

/-! #### Exact Wirtinger derivatives -/
/-- Wirtinger derivatives `∂Q_{ab} / ∂z_{ij}` and `∂Q_{ab} / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_kroneckerLeftRes_apply {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (a b i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    wirtingerDeriv (fun w ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t a b)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * Q a i * (Hᴴ * Q) j b :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_kroneckerLeftRes_split α lamR lamT ht z
  (wirtinger_entry_of_split hL hLv a b i j).1
/-- Antiholomorphic Wirtinger derivative of entry `(a, b)` of `Q(z)`. -/
theorem conjWirtingerDeriv_kroneckerLeftRes_apply {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (a b i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv (fun w ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t a b)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Q * H) a j * Q i b :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_kroneckerLeftRes_split α lamR lamT ht z
  (wirtinger_entry_of_split hL hLv a b i j).2
/-- Wirtinger derivatives `∂Q̃_{cd} / ∂z_{ij}` and `∂Q̃_{cd} / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_kroneckerRightRes_apply {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (c d : Fin Nt) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
    wirtingerDeriv (fun w ↦ kroneckerRightRes (kroneckerDiagChannel α lamR lamT w) t c d)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Qt * Hᴴ) c i * Qt j d :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_kroneckerRightRes_split α lamR lamT ht z
  (wirtinger_entry_of_split hL hLv c d i j).1
/-- Antiholomorphic Wirtinger derivative of entry `(c, d)` of `Q̃(z)`. -/
theorem conjWirtingerDeriv_kroneckerRightRes_apply {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (c d : Fin Nt) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
    conjWirtingerDeriv (fun w ↦ kroneckerRightRes (kroneckerDiagChannel α lamR lamT w) t c d)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * Qt c j * (H * Qt) i d :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_kroneckerRightRes_split α lamR lamT ht z
  (wirtinger_entry_of_split hL hLv c d i j).2
private lemma hasFDerivAt_mul_kroneckerLeftRes_mul_split {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nt) ℂ,
      HasFDerivAt (fun w ↦ A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) L z ∧
      ∀ v, L v = (1 : ℂ) • (A * Q * kroneckerDiagChannel α lamR lamT v * Qt) +
        -(t : ℂ) • (A * Q * H * (kroneckerDiagChannel α lamR lamT v)ᴴ * (Q * H)) := by
  intro H Q Qt
  obtain ⟨LQ, hQ, hQv⟩ := hasFDerivAt_kroneckerLeftRes_split α lamR lamT ht z
  have hAQ := (mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap.hasFDerivAt.comp z hQ
  have hH : HasFDerivAt (kroneckerDiagChannel α lamR lamT)
      (kroneckerDiagChannelCLM α lamR lamT) z := (kroneckerDiagChannelCLM α lamR lamT).hasFDerivAt
  refine ⟨_, hAQ.matrix_mul hH, fun v ↦ ?_⟩
  change A * Q * kroneckerDiagChannel α lamR lamT v + A * (LQ v) * H = _
  rw [hQv v, one_smul, show Qt = 1 - (t : ℂ) • (Hᴴ * Q * H) from
      (one_sub_smul_conjTranspose_mul_kroneckerLeftRes_mul H ht).symm,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [neg_smul, sub_eq_add_neg, Matrix.mul_assoc]; abel
/-- Wirtinger derivatives `∂(A * Q * H)_{ak} / ∂z_{ij}` and `∂(A * Q * H)_{ak} / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_mul_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) (a i : Fin Nr) (k j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    wirtingerDeriv (fun w ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) a k) z (Pi.single (i, j) 1) =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (A * Q) a i * Qt j k := by
  obtain ⟨_, hL, hLv⟩ := hasFDerivAt_mul_kroneckerLeftRes_mul_split α lamR lamT ht A z
  simpa only [one_mul] using (wirtinger_entry_of_split hL hLv a k i j).1
/-- Antiholomorphic Wirtinger derivative of `(A * Q(z) * H(z)) a k`. -/
theorem conjWirtingerDeriv_mul_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) (a i : Fin Nr) (k j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv (fun w ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) a k) z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (A * Q * H) a j * (Q * H) i k :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_mul_kroneckerLeftRes_mul_split α lamR lamT ht A z
  (wirtinger_entry_of_split hL hLv a k i j).2
/-- Wirtinger derivatives `∂(Q * H)_{ak} / ∂z_{ij}` and `∂(Q * H)_{ak} / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (a i : Fin Nr) (k j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    wirtingerDeriv (fun w ↦ (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) a k) z (Pi.single (i, j) 1) =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * Q a i * Qt j k := by
  simpa only [Matrix.one_mul] using
    wirtingerDeriv_mul_kroneckerLeftRes_mul_apply α lamR lamT ht 1 z a i k j
/-- Antiholomorphic Wirtinger derivative of `(Q(z) * H(z)) a k`. -/
theorem conjWirtingerDeriv_kroneckerLeftRes_mul_apply {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (a i : Fin Nr) (k j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv (fun w ↦ (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) a k) z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Q * H) a j * (Q * H) i k := by
  simpa only [Matrix.one_mul] using
    conjWirtingerDeriv_mul_kroneckerLeftRes_mul_apply α lamR lamT ht 1 z a i k j
private lemma trace_mul_leftRes_deriv {t : ℝ} (M : Matrix (Fin Nr) (Fin Nr) ℂ)
    (z v : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let E := kroneckerDiagChannel α lamR lamT v
    (M * (-(t : ℂ) • (Q * E * (Hᴴ * Q)) + -(t : ℂ) • (Q * H * Eᴴ * Q))).trace =
      -(t : ℂ) * (Hᴴ * Q * M * Q * E).trace + -(t : ℂ) * (Q * M * Q * H * Eᴴ).trace := by
  intro H Q E
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul]; simp only [smul_eq_mul]
  rw [show (M * (Q * E * (Hᴴ * Q))).trace = (Hᴴ * Q * M * Q * E).trace by
      rw [← Matrix.mul_assoc M, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
    show (M * (Q * H * Eᴴ * Q)).trace = (Q * M * Q * H * Eᴴ).trace by
      rw [← Matrix.mul_assoc M, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
private lemma hasFDerivAt_trace_mul_kroneckerLeftRes_split {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun w ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace)
        L z ∧
      ∀ v, L v = -(t : ℂ) * (Hᴴ * Q * A * Q * kroneckerDiagChannel α lamR lamT v).trace +
        -(t : ℂ) * (Q * A * Q * H * (kroneckerDiagChannel α lamR lamT v)ᴴ).trace := by
  obtain ⟨LQ, hQ, hQv⟩ := hasFDerivAt_kroneckerLeftRes_split α lamR lamT ht z
  have hAQ := (mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap.hasFDerivAt.comp z hQ
  refine ⟨_, hAQ.trace, fun v ↦ ?_⟩
  change (A * LQ v).trace = _; rw [hQv v]; exact trace_mul_leftRes_deriv α lamR lamT A z v
/-- Wirtinger derivatives `∂ tr(A * Q) / ∂z_{ij}` and `∂ tr(A * Q) / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_trace_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    wirtingerDeriv (fun w ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Hᴴ * Q * A * Q) j i :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_trace_mul_kroneckerLeftRes_split α lamR lamT ht A z
  (wirtinger_trace_of_split hL hLv i j).1
/-- Antiholomorphic Wirtinger derivative of `tr(A * Q(z))`. -/
theorem conjWirtingerDeriv_trace_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv
      (fun w ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Q * A * Q * H) i j :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_trace_mul_kroneckerLeftRes_split α lamR lamT ht A z
  (wirtinger_trace_of_split hL hLv i j).2
private lemma hasFDerivAt_trace_mul_kroneckerRightRes_split {t : ℝ} (ht : 0 ≤ t)
    (B : Matrix (Fin Nt) (Fin Nt) ℂ) (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun w ↦ (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT w) t).trace)
        L z ∧
      ∀ v, L v = -(t : ℂ) * (Qt * B * Qt * Hᴴ * kroneckerDiagChannel α lamR lamT v).trace +
        -(t : ℂ) * (H * Qt * B * Qt * (kroneckerDiagChannel α lamR lamT v)ᴴ).trace := by
  intro H Qt
  obtain ⟨LQ, hQ, hQv⟩ := hasFDerivAt_kroneckerRightRes_split α lamR lamT ht z
  have hBQ := (mulLeftLinearMap (Fin Nt) ℝ B).toContinuousLinearMap.hasFDerivAt.comp z hQ
  refine ⟨_, hBQ.trace, fun v ↦ ?_⟩
  change (B * LQ v).trace = _
  rw [hQv v, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul]; simp only [smul_eq_mul]
  set E := kroneckerDiagChannel α lamR lamT v
  rw [show (B * (Qt * Hᴴ * E * Qt)).trace = (Qt * B * Qt * Hᴴ * E).trace by
      rw [← Matrix.mul_assoc B, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
    show (B * (Qt * Eᴴ * (H * Qt))).trace = (H * Qt * B * Qt * Eᴴ).trace by
      rw [← Matrix.mul_assoc B, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
/-- Wirtinger derivatives `∂ tr(B * Q̃) / ∂z_{ij}` and `∂ tr(B * Q̃) / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_trace_mul_kroneckerRightRes {t : ℝ} (ht : 0 ≤ t)
    (B : Matrix (Fin Nt) (Fin Nt) ℂ) (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
    wirtingerDeriv (fun w ↦ (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT w) t).trace)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Qt * B * Qt * Hᴴ) j i :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_trace_mul_kroneckerRightRes_split α lamR lamT ht B z
  (wirtinger_trace_of_split hL hLv i j).1
/-- Antiholomorphic Wirtinger derivative of `tr(B * Q̃(z))`. -/
theorem conjWirtingerDeriv_trace_mul_kroneckerRightRes {t : ℝ} (ht : 0 ≤ t)
    (B : Matrix (Fin Nt) (Fin Nt) ℂ) (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Qt := kroneckerRightRes H t
    conjWirtingerDeriv
      (fun w ↦ (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT w) t).trace)
      z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (H * Qt * B * Qt) i j :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_trace_mul_kroneckerRightRes_split α lamR lamT ht B z
  (wirtinger_trace_of_split hL hLv i j).2
private lemma hasFDerivAt_trace_AQBQ_split {t : ℝ} (ht : 0 ≤ t)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun w ↦ let Qw := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t
        (A * Qw * B * Qw).trace) L z ∧
      ∀ v, L v = -(t : ℂ) * ((Hᴴ * Q * B * Q * A * Q + Hᴴ * Q * A * Q * B * Q) *
            kroneckerDiagChannel α lamR lamT v).trace +
        -(t : ℂ) * ((Q * B * Q * A * Q * H + Q * A * Q * B * Q * H) *
            (kroneckerDiagChannel α lamR lamT v)ᴴ).trace := by
  intro H Q
  obtain ⟨LQ, hQ, hQv⟩ := hasFDerivAt_kroneckerLeftRes_split α lamR lamT ht z
  have hAQB := (mulRightLinearMap (Fin Nr) ℝ B).toContinuousLinearMap.hasFDerivAt.comp z
    ((mulLeftLinearMap (Fin Nr) ℝ A).toContinuousLinearMap.hasFDerivAt.comp z hQ)
  refine ⟨_, (hAQB.matrix_mul hQ).trace, fun v ↦ ?_⟩
  change (A * Q * B * LQ v + A * LQ v * B * Q).trace = _
  rw [show (A * Q * B * LQ v + A * LQ v * B * Q).trace =
        ((A * Q * B) * LQ v).trace + ((B * Q * A) * LQ v).trace by
      rw [Matrix.trace_add]; congr 1
      rw [Matrix.mul_assoc (A * LQ v) B Q, Matrix.mul_assoc A, Matrix.trace_mul_comm A,
        Matrix.mul_assoc, Matrix.trace_mul_comm (LQ v)],
    hQv v, trace_mul_leftRes_deriv α lamR lamT (A * Q * B) z v,
    trace_mul_leftRes_deriv α lamR lamT (B * Q * A) z v]
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]; ring
/-- Wirtinger derivatives `∂ tr(A * Q * B * Q) / ∂z_{ij}` and `∂ / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    wirtingerDeriv (fun w ↦ let Qw := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t
      (A * Qw * B * Qw).trace) z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) *
        ((Hᴴ * Q * B * Q * A * Q) j i + (Hᴴ * Q * A * Q * B * Q) j i) := by
  obtain ⟨_, hL, hLv⟩ := hasFDerivAt_trace_AQBQ_split α lamR lamT ht A B z
  simpa only [Matrix.add_apply] using (wirtinger_trace_of_split hL hLv i j).1
/-- Antiholomorphic Wirtinger derivative of `tr(A * Q(z) * B * Q(z))`. -/
theorem conjWirtingerDeriv_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes {t : ℝ} (ht : 0 ≤ t)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv (fun w ↦ let Qw := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t
      (A * Qw * B * Qw).trace) z (Pi.single (i, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) *
        ((Q * B * Q * A * Q * H) i j + (Q * A * Q * B * Q * H) i j) := by
  obtain ⟨_, hL, hLv⟩ := hasFDerivAt_trace_AQBQ_split α lamR lamT ht A B z
  simpa only [Matrix.add_apply] using (wirtinger_trace_of_split hL hLv i j).2
private lemma hasFDerivAt_trace_AQHBHQ_split {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun w ↦ let Hw := kroneckerDiagChannel α lamR lamT w
        let Qw := kroneckerLeftRes Hw t; (A * Qw * Hw * B * Hwᴴ * Qw).trace) L z ∧
      ∀ v, L v = (1 : ℂ) * ((Qt * B * Hᴴ * Q * A * Q -
            (t : ℂ) • (Hᴴ * Q * A * Q * H * B * Hᴴ * Q)) *
            kroneckerDiagChannel α lamR lamT v).trace +
        (1 : ℂ) * ((Q * A * Q * H * B * Qt - (t : ℂ) • (Q * H * B * Hᴴ * Q * A * Q * H)) *
            (kroneckerDiagChannel α lamR lamT v)ᴴ).trace := by
  intro H Q Qt
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_mul_kroneckerLeftRes_mul_split α lamR lamT ht 1 z
  have hF : HasFDerivAt (fun w ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
      kroneckerDiagChannel α lamR lamT w) L₁ z := by simpa only [Matrix.one_mul] using hL₁
  have hG : HasFDerivAt (fun w ↦ (kroneckerDiagChannel α lamR lamT w)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t)
      ((Matrix.conjTransposeCLM (Fin Nr) (Fin Nt)).comp L₁) z :=
    hF.conjTranspose.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [Matrix.conjTranspose_mul, conjTranspose_kroneckerLeftRes _ ht])
  have hAFB := (mulRightLinearMap (Fin Nr) ℝ B).toContinuousLinearMap.hasFDerivAt.comp z
    ((mulLeftLinearMap (Fin Nt) ℝ A).toContinuousLinearMap.hasFDerivAt.comp z hF)
  refine ⟨_, (hAFB.matrix_mul hG).trace.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
    by simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      mulRightLinearMap_apply, mulLeftLinearMap_apply, Matrix.mul_assoc]), fun v ↦ ?_⟩
  change (A * (Q * H) * B * (L₁ v)ᴴ + A * L₁ v * B * (Hᴴ * Q)).trace = _
  set E := kroneckerDiagChannel α lamR lamT v
  have hQ_adj : Qᴴ = Q := conjTranspose_kroneckerLeftRes H ht
  have hQt_adj : Qtᴴ = Qt := conjTranspose_kroneckerRightRes H ht
  have hL₁_eq : L₁ v = Q * E * Qt + -(t : ℂ) • (Q * H * Eᴴ * (Q * H)) := by
    simpa only [Matrix.one_mul, one_smul] using hL₁v v
  have hL₁adj_eq : (L₁ v)ᴴ = Qt * Eᴴ * Q + -(t : ℂ) • (Hᴴ * Q * E * Hᴴ * Q) := by
    rw [hL₁_eq]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ_adj, hQt_adj, star_neg,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  rw [hL₁adj_eq, hL₁_eq, one_mul, one_mul]
  rw [show (A * (Q * H) * B * (Qt * Eᴴ * Q + -(t : ℂ) • (Hᴴ * Q * E * Hᴴ * Q)) +
      A * (Q * E * Qt + -(t : ℂ) • (Q * H * Eᴴ * (Q * H))) * B * (Hᴴ * Q)).trace =
      (A * Q * H * B * Qt * Eᴴ * Q).trace - (t : ℂ) * (A * Q * H * B * Hᴴ * Q * E * Hᴴ * Q).trace +
      (A * Q * E * Qt * B * Hᴴ * Q).trace -
      (t : ℂ) * (A * Q * H * Eᴴ * Q * H * B * Hᴴ * Q).trace by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, neg_mul, Matrix.mul_assoc]; ring]
  rw [show (A * Q * H * B * Qt * Eᴴ * Q).trace = (Q * A * Q * H * B * Qt * Eᴴ).trace by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
    show (A * Q * H * B * Hᴴ * Q * E * Hᴴ * Q).trace =
        (Hᴴ * Q * A * Q * H * B * Hᴴ * Q * E).trace by
      rw [Matrix.mul_assoc (A * Q * H * B * Hᴴ * Q * E), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc],
    show (A * Q * E * Qt * B * Hᴴ * Q).trace = (Qt * B * Hᴴ * Q * A * Q * E).trace by
      rw [show A * Q * E * Qt * B * Hᴴ * Q = (A * Q * E) * (Qt * B * Hᴴ * Q) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
    show (A * Q * H * Eᴴ * Q * H * B * Hᴴ * Q).trace =
        (Q * H * B * Hᴴ * Q * A * Q * H * Eᴴ).trace by
      rw [show A * Q * H * Eᴴ * Q * H * B * Hᴴ * Q = (A * Q * H * Eᴴ) * (Q * H * B * Hᴴ * Q) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring
/-- Wirtinger derivatives `∂ tr(A * Q * H * B * Hᴴ * Q) / ∂z_{ij}` and `∂ / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_trace_kroneckerLeftRes_channel_quad {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    wirtingerDeriv (fun w ↦ let Hw := kroneckerDiagChannel α lamR lamT w
      let Qw := kroneckerLeftRes Hw t; (A * Qw * Hw * B * Hwᴴ * Qw).trace) z (Pi.single (i, j) 1) =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) *
        ((Qt * B * Hᴴ * Q * A * Q) j i - (t : ℂ) * (Hᴴ * Q * A * Q * H * B * Hᴴ * Q) j i) := by
  obtain ⟨_, hL, hLv⟩ := hasFDerivAt_trace_AQHBHQ_split α lamR lamT ht A B z
  simpa only [one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
    (wirtinger_trace_of_split hL hLv i j).1
/-- Antiholomorphic Wirtinger derivative of `t * tr(A * Q * H * B * Hᴴ * Q)`. -/
theorem conjWirtingerDeriv_trace_kroneckerLeftRes_channel_quad {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    conjWirtingerDeriv (fun w ↦ let Hw := kroneckerDiagChannel α lamR lamT w
      let Qw := kroneckerLeftRes Hw t; (A * Qw * Hw * B * Hwᴴ * Qw).trace) z (Pi.single (i, j) 1) =
      ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) *
        ((Q * A * Q * H * B * Qt) i j - (t : ℂ) * (Q * H * B * Hᴴ * Q * A * Q * H) i j) := by
  obtain ⟨_, hL, hLv⟩ := hasFDerivAt_trace_AQHBHQ_split α lamR lamT ht A B z
  simpa only [one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
    (wirtinger_trace_of_split hL hLv i j).2

end WirtingerCalculus

/-! #### Fréchet and Wirtinger derivatives of `kroneckerDiagLogDetMI` -/

section LogDetWirtinger
open scoped Matrix.Norms.Operator
variable {Nr Nt : ℕ} (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
private lemma hasFDerivAt_kroneckerDiagLogDetMI_split {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun w ↦ (kroneckerDiagLogDetMI t α lamR lamT w : ℂ)) L z ∧
      ∀ v, L v = (t : ℂ) * (Hᴴ * Q * kroneckerDiagChannel α lamR lamT v).trace +
        (t : ℂ) * (Q * H * (kroneckerDiagChannel α lamR lamT v)ᴴ).trace := by
  intro H Q
  let G : (Fin Nr × Fin Nt → ℂ) → Matrix (Fin Nr) (Fin Nr) ℂ := fun w ↦
    1 + (t : ℂ) • (kroneckerDiagChannel α lamR lamT w * (kroneckerDiagChannel α lamR lamT w)ᴴ)
  let Hop : (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nt) ℂ :=
    LinearMap.toContinuousLinearMap ⟨⟨kroneckerDiagChannel α lamR lamT,
      fun _ _ ↦ by ext i j; simp [mul_add]⟩, fun _ _ ↦ by ext i j; simp [Complex.real_smul]; ring⟩
  let Hadj : (Fin Nr × Fin Nt → ℂ) →L[ℝ] Matrix (Fin Nt) (Fin Nr) ℂ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun w ↦ (kroneckerDiagChannel α lamR lamT w)ᴴ,
      fun _ _ ↦ by rw [← Matrix.conjTranspose_add]; congr 1; ext i j; simp [mul_add]⟩,
      fun _ _ ↦ by ext j i; simp [Complex.real_smul]; ring⟩
  let mul₁ (X : Matrix (Fin Nr) (Fin Nt) ℂ) :
      Matrix (Fin Nt) (Fin Nr) ℂ →L[ℝ] Matrix (Fin Nr) (Fin Nr) ℂ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun Y ↦ X * Y, Matrix.mul_add X⟩,
      fun r Y ↦ Matrix.mul_smul X r Y⟩
  let mul₂ : Matrix (Fin Nr) (Fin Nt) ℂ →L[ℝ]
      Matrix (Fin Nt) (Fin Nr) ℂ →L[ℝ] Matrix (Fin Nr) (Fin Nr) ℂ :=
    LinearMap.toContinuousLinearMap ⟨⟨mul₁,
      fun _ _ ↦ by ext Y i j; exact congrFun (congrFun (Matrix.add_mul _ _ Y) i) j⟩,
      fun r X ↦ by ext Y i j; exact congrFun (congrFun (Matrix.smul_mul r X Y) i) j⟩
  have hHH : HasFDerivAt (fun w ↦ kroneckerDiagChannel α lamR lamT w *
      (kroneckerDiagChannel α lamR lamT w)ᴴ)
      ((mul₂.isBoundedBilinearMap.deriv (H, Hᴴ)).comp (Hop.prod Hadj)) z :=
    ((mul₂.isBoundedBilinearMap.hasFDerivAt (H, Hᴴ)).comp z
      (Hop.hasFDerivAt.prodMk Hadj.hasFDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hG : HasFDerivAt G
      ((t : ℂ) • ((mul₂.isBoundedBilinearMap.deriv (H, Hᴴ)).comp (Hop.prod Hadj))) z :=
    (((hasFDerivAt_const (1 : Matrix (Fin Nr) (Fin Nr) ℂ) z).add
      (hHH.const_smul (t : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (zero_add _)
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose H
  have hdet := ((Matrix.hasFDerivAt_det
    (isUnit_det_one_add_smul_of_posSemidef hPSD ht)).restrictScalars ℝ).comp z hG
  have hdet_pos : 0 < (G z).det.re := det_one_add_smul_re_pos hPSD ht
  refine ⟨_, Complex.ofRealCLM.hasFDerivAt.comp z
    ((Complex.reCLM.hasFDerivAt.comp z hdet).log hdet_pos.ne'), fun v ↦ ?_⟩
  have hdet_real : (G z).det = ((G z).det.re : ℂ) := by
    have hdet_eq : (G z).det =
      ∏ i : Fin Nr, ((1 + t * hPSD.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      change (1 + (t : ℂ) • (H * Hᴴ)).det = _
      rw [posSemidef_spectral_one_add_smul hPSD t, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
        ← Matrix.det_mul, posSemidef_unitary_mul_conjTranspose hPSD, Matrix.det_one, one_mul,
        Matrix.det_diagonal]
    rw [hdet_eq]; norm_cast
  set E := kroneckerDiagChannel α lamR lamT v
  set dGv : Matrix (Fin Nr) (Fin Nr) ℂ := (t : ℂ) • (H * Eᴴ + E * Hᴴ)
  have htr_eq : (Q * dGv).trace = (t : ℂ) * (Hᴴ * Q * E).trace + (t : ℂ) * (Q * H * Eᴴ).trace := by
    rw [show Q * dGv = (t : ℂ) • (Q * (H * Eᴴ) + Q * (E * Hᴴ)) by
      simp only [dGv, Matrix.mul_smul, Matrix.mul_add], Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, mul_add]
    rw [show (Q * (E * Hᴴ)).trace = (Hᴴ * Q * E).trace by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Q * E), Matrix.mul_assoc],
      Matrix.mul_assoc Q H Eᴴ, add_comm]
  have htr_real : ((Q * dGv).trace.re : ℂ) = (Q * dGv).trace := by
    have hconj : star (Q * dGv).trace = (Q * dGv).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        conjTranspose_kroneckerLeftRes H ht, show dGvᴴ = dGv by
          simp only [dGv, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
            Complex.conj_ofReal, add_comm], Matrix.trace_mul_comm]
    rw [Complex.star_def] at hconj; exact Complex.conj_eq_iff_re.1 hconj
  have hval : ((G z).det.re⁻¹ * ((G z).det * (Q * dGv).trace).re : ℝ) = (Q * dGv).trace.re := by
    rw [hdet_real, Complex.re_ofReal_mul]; simp only [Complex.ofReal_re]; field_simp [hdet_pos.ne']
  change (((G z).det.re⁻¹ * ((G z).det * (Q * dGv).trace).re : ℝ) : ℂ) = _
  rw [hval, htr_real, htr_eq]
/-- Wirtinger derivatives `∂(kroneckerDiagLogDetMI) / ∂z_{ij}` and `∂ / ∂z̄_{ij}`. -/
theorem wirtingerDeriv_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    wirtingerDeriv (fun w ↦ (kroneckerDiagLogDetMI t α lamR lamT w : ℂ)) z (Pi.single (i, j) 1) =
      (t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Hᴴ * Q) j i :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_kroneckerDiagLogDetMI_split α lamR lamT ht z
  (wirtinger_trace_of_split hL hLv i j).1
/-- Antiholomorphic Wirtinger derivative of `kroneckerDiagLogDetMI`. -/
theorem conjWirtingerDeriv_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv (fun w ↦ (kroneckerDiagLogDetMI t α lamR lamT w : ℂ))
      z (Pi.single (i, j) 1) =
      (t : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Q * H) i j :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_kroneckerDiagLogDetMI_split α lamR lamT ht z
  (wirtinger_trace_of_split hL hLv i j).2
private lemma hasFDerivAt_exp_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t)
    (u m : ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    let ψ := Complex.exp (Complex.I * (u : ℂ) *
      ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    ∃ L : (Fin Nr × Fin Nt → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun w ↦ Complex.exp
        (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT w - m : ℝ) : ℂ))) L z ∧
      ∀ v, L v = (Complex.I * (u : ℂ) * ψ * (t : ℂ)) *
          (Hᴴ * Q * kroneckerDiagChannel α lamR lamT v).trace +
        (Complex.I * (u : ℂ) * ψ * (t : ℂ)) *
          (Q * H * (kroneckerDiagChannel α lamR lamT v)ᴴ).trace := by
  intro H Q ψ
  obtain ⟨L₀, hL₀, hL₀v⟩ := hasFDerivAt_kroneckerDiagLogDetMI_split α lamR lamT ht z
  have hsub : HasFDerivAt (fun w ↦ ((kroneckerDiagLogDetMI t α lamR lamT w - m : ℝ) : ℂ)) L₀ z :=
    ((hL₀.sub (hasFDerivAt_const (m : ℂ) z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply, Complex.ofReal_sub]))
      |>.congr_fderiv (sub_zero _)
  have hmul : HasFDerivAt
      (fun w ↦ Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT w - m : ℝ) : ℂ))
      ((Complex.I * (u : ℂ)) • L₀) z :=
    (hsub.const_smul (Complex.I * (u : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨_, ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp z hmul, fun v ↦ ?_⟩
  change (Complex.I * (u : ℂ) * L₀ v) * ψ = _; rw [hL₀v v]; ring
/-- Wirtinger derivatives of the characteristic exponential of `kroneckerDiagLogDetMI`. -/
theorem wirtingerDeriv_exp_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    let ψ := Complex.exp (Complex.I * (u : ℂ) *
      ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    wirtingerDeriv (fun w ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT w - m : ℝ) : ℂ)))
      z (Pi.single (i, j) 1) =
      Complex.I * (u : ℂ) * ψ * (t : ℂ) *
        ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Hᴴ * Q) j i :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_exp_kroneckerDiagLogDetMI α lamR lamT ht u m z
  (wirtinger_trace_of_split hL hLv i j).1
/-- Antiholomorphic Wirtinger derivative of `exp (I * u * (I(t) - m))`. -/
theorem conjWirtingerDeriv_exp_kroneckerDiagLogDetMI {t : ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (z : Fin Nr × Fin Nt → ℂ) (i : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    let ψ := Complex.exp (Complex.I * (u : ℂ) *
      ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    conjWirtingerDeriv (fun w ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT w - m : ℝ) : ℂ)))
      z (Pi.single (i, j) 1) =
      Complex.I * (u : ℂ) * ψ * (t : ℂ) *
        ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (Q * H) i j :=
  let ⟨_, hL, hLv⟩ := hasFDerivAt_exp_kroneckerDiagLogDetMI α lamR lamT ht u m z
  (wirtinger_trace_of_split hL hLv i j).2

end LogDetWirtinger

/-! ### Section 4: Time derivative and FTC formula -/
/-- Time derivative of `t ↦ Real.log (1 + (t : ℂ) • (H * Hᴴ)).det.re` for `0 ≤ t`. -/
theorem hasDerivAt_log_det_one_add_smul_re {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + (s : ℂ) • (H * Hᴴ)).det.re)
      ((H * Hᴴ * kroneckerLeftRes H t).trace.re) t := by
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose H
  let lam : Fin Nr → ℝ := hPSD.isHermitian.eigenvalues
  have hpos_t : ∀ i : Fin Nr, 0 < 1 + t * lam i := fun i ↦ by
    have := hPSD.eigenvalues_nonneg i; nlinarith
  have hev_pos : ∀ᶠ s in nhds t, ∀ i : Fin Nr, 0 < 1 + s * lam i := by
    rw [Filter.eventually_all]; intro i
    exact (show Continuous (fun s : ℝ ↦ 1 + s * lam i) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (hpos_t i))
  have hev_eq : (fun s : ℝ ↦ Real.log (1 + (s : ℂ) • (H * Hᴴ)).det.re) =ᶠ[nhds t]
      (fun s : ℝ ↦ ∑ i : Fin Nr, Real.log (1 + s * lam i)) := by
    filter_upwards [hev_pos] with s hs
    rw [det_one_add_smul_re_eq_prod hPSD s, Real.log_prod fun i _ ↦ (hs i).ne']
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin Nr, Real.log (1 + s * lam i))
      (∑ i : Fin Nr, lam i / (1 + t * lam i)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * lam i) (lam i) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ 1 + s * lam i) (1 * lam i) t :=
        (((hasDerivAt_id t).mul_const (lam i)).const_add 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa only [one_mul] using h0
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * lam i)) ((1 + t * lam i)⁻¹ * lam i) t :=
      ((Real.hasDerivAt_log (hpos_t i).ne').comp t hlin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa only [div_eq_inv_mul] using hlog
  rw [kroneckerLeftRes_eq_kroneckerResolventR, trace_mul_kroneckerResolventR_re hPSD ht]
  exact hsum.congr_of_eventuallyEq hev_eq
/-- FTC representation for `Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re`. -/
theorem log_det_one_add_smul_re_eq_integral {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re =
      ∫ t in (0 : ℝ)..ρ, (H * Hᴴ * kroneckerLeftRes H t).trace.re := by
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose H
  let lam : Fin Nr → ℝ := hPSD.isHermitian.eigenvalues
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + (s : ℂ) • (H * Hᴴ)).det.re)
        ((H * Hᴴ * kroneckerLeftRes H t).trace.re) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hρ] at ht; exact hasDerivAt_log_det_one_add_smul_re H ht.1
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (H * Hᴴ * kroneckerLeftRes H t).trace.re) volume 0 ρ := by
    have hsum_cont : ∀ (s : Finset (Fin Nr)),
        ContinuousOn (fun t : ℝ ↦ ∑ i ∈ s, lam i / (1 + t * lam i)) (Set.Icc 0 ρ) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | cons a s _ ih =>
        simp_rw [Finset.sum_cons]
        refine (continuousOn_const.div
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun t ht ↦ ?_).add ih
        have := hPSD.eigenvalues_nonneg a; change (1 : ℝ) + t * lam a ≠ 0; nlinarith [ht.1]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hρ]
    exact (hsum_cont Finset.univ).congr fun t ht ↦ by
      rw [kroneckerLeftRes_eq_kroneckerResolventR, trace_mul_kroneckerResolventR_re hPSD ht.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.det_one, Complex.one_re,
    Real.log_one, sub_zero] at hftc
  exact hftc.symm

/-! ### Section 5: Exact diagonalization distributional invariance and integrability -/
private lemma det_one_add_smul_unitary_conj {Nr Nt : ℕ} (ρ : ℝ) (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {U : Matrix (Fin Nr) (Fin Nr) ℂ} (hU : Uᴴ * U = 1)
    {V : Matrix (Fin Nt) (Fin Nt) ℂ} (hV : V * Vᴴ = 1) :
    (1 + (ρ : ℂ) • ((Uᴴ * H * V) * (Uᴴ * H * V)ᴴ)).det = (1 + (ρ : ℂ) • (H * Hᴴ)).det := by
  have hHH : (Uᴴ * H * V) * (Uᴴ * H * V)ᴴ = Uᴴ * (H * Hᴴ) * U := by
    rw [show (Uᴴ * H * V) * (Uᴴ * H * V)ᴴ = Uᴴ * H * (V * Vᴴ) * Hᴴ * U by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc],
      hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hHH, show 1 + (ρ : ℂ) • (Uᴴ * (H * Hᴴ) * U) = Uᴴ * (1 + (ρ : ℂ) • (H * Hᴴ)) * U by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU, Matrix.det_one, one_mul]
private lemma kronecker_mulVec_eq_mul_mul {Nr Nt N M : ℕ}
    (A' : Matrix (Fin Nr) (Fin N) ℂ) (B' : Matrix (Fin M) (Fin Nt) ℂ)
    (w : Fin N × Fin M → ℂ) (a : Fin Nr) (b : Fin Nt) :
    ((A' ⊗ₖ B'ᵀ) *ᵥ w) (a, b) = (A' * Matrix.of (fun n m ↦ w (n, m)) * B') a b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
/-- Exact diagonalization distributional invariance on standard proper complex Gaussian vectors
`w : Fin N × Fin M → ℂ`. -/
theorem map_kroneckerLogDetMI_properGaussian_eq_map_diagLogDetMI {Nr Nt N M : ℕ} {ρ α : ℝ}
    (hα : 0 ≤ α) (A : Matrix (Fin Nr) (Fin N) ℂ) (B : Matrix (Fin M) (Fin Nt) ℂ) :
    (properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ) 1).map (fun w ↦
      let H := (Real.sqrt α : ℂ) • (A * Matrix.of (fun n m ↦ w (n, m)) * B)
      Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re) =
    (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1).map
      (kroneckerDiagLogDetMI ρ α
        (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues
        (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues) := by
  have hRR := Matrix.posSemidef_self_mul_conjTranspose A
  have hRT := Matrix.posSemidef_conjTranspose_mul_self B
  set lamR := hRR.isHermitian.eigenvalues; set lamT := hRT.isHermitian.eigenvalues
  set U : Matrix (Fin Nr) (Fin Nr) ℂ := hRR.isHermitian.eigenvectorUnitary.val
  set V : Matrix (Fin Nt) (Fin Nt) ℂ := hRT.isHermitian.eigenvectorUnitary.val
  let Φ : (Fin Nr × Fin Nt → ℂ) → ℝ := fun y ↦
    let X : Matrix (Fin Nr) (Fin Nt) ℂ := Matrix.of fun i j ↦ y (i, j)
    Real.log (1 + (ρ : ℂ) • (X * Xᴴ)).det.re
  have hΦ_meas : Measurable Φ := by
    have hX : Continuous (fun y : Fin Nr × Fin Nt → ℂ ↦
        (Matrix.of fun i j ↦ y (i, j) : Matrix (Fin Nr) (Fin Nt) ℂ)) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
    have hXadj : Continuous (fun y : Fin Nr × Fin Nt → ℂ ↦
        (Matrix.of fun i j ↦ y (i, j) : Matrix (Fin Nr) (Fin Nt) ℂ)ᴴ) :=
      continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_star.comp (continuous_apply (i, j))
    exact Real.measurable_log.comp (Complex.continuous_re.comp (Continuous.matrix_det
      (continuous_const.add ((hX.matrix_mul hXadj).const_smul (ρ : ℂ))))).measurable
  let A' : Matrix (Fin Nr) (Fin N) ℂ := (Real.sqrt α : ℂ) • (Uᴴ * A)
  let B' : Matrix (Fin M) (Fin Nt) ℂ := B * V
  let L₁ : Matrix (Fin Nr × Fin Nt) (Fin N × Fin M) ℂ := A' ⊗ₖ B'ᵀ
  have hcov₁ : L₁ * (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) * L₁ᴴ =
      Matrix.diagonal (fun p : Fin Nr × Fin Nt ↦ ((α * lamR p.1 * lamT p.2 : ℝ) : ℂ)) := by
    rw [Matrix.mul_one]; ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [L₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, star_mul]
    rw [show ∑ n : Fin N, ∑ m : Fin M, A' a n * B' m b * (star (B' m b') * star (A' a' n)) =
        (A' * A'ᴴ) a a' * (B'ᴴ * B') b' b by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring]
    have hA' : A' * A'ᴴ = (α : ℂ) • Matrix.diagonal (fun i ↦ (lamR i : ℂ)) := by
      simp only [A', Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) =
          (α : ℂ) by exact_mod_cast Real.mul_self_sqrt hα]
      congr 1; simpa only [Matrix.mul_assoc] using posSemidef_unitary_conj_eq_diagonal hRR
    have hB' : B'ᴴ * B' = Matrix.diagonal (fun j ↦ (lamT j : ℂ)) := by
      simpa only [B', Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        posSemidef_unitary_conj_eq_diagonal hRT
    rw [hA', hB']
    by_cases h : (a, b) = (a', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    · rw [Matrix.diagonal_apply_ne _ h]
      by_cases ha : a = a'
      · simp [Matrix.diagonal_apply_ne _ (Ne.symm fun hb ↦ h (Prod.ext ha hb))]
      · simp [Matrix.diagonal_apply_ne _ ha]
  let L₂ : Matrix (Fin Nr × Fin Nt) (Fin Nr × Fin Nt) ℂ :=
    Matrix.diagonal fun p ↦ ((Real.sqrt (α * lamR p.1 * lamT p.2) : ℝ) : ℂ)
  have hcov₂ : L₂ * (1 : Matrix (Fin Nr × Fin Nt) (Fin Nr × Fin Nt) ℂ) * L₂ᴴ =
      Matrix.diagonal (fun p : Fin Nr × Fin Nt ↦ ((α * lamR p.1 * lamT p.2 : ℝ) : ℂ)) := by
    rw [Matrix.mul_one, show L₂ᴴ = L₂ by
        ext p q; by_cases h : p = q <;> simp [L₂, h, Ne.symm], Matrix.diagonal_mul_diagonal]
    ext p q; by_cases h : p = q
    · subst h; simp only [Matrix.diagonal_apply_eq]
      exact_mod_cast Real.mul_self_sqrt (mul_nonneg (mul_nonneg hα (hRR.eigenvalues_nonneg p.1))
        (hRT.eigenvalues_nonneg p.2))
    · simp [h]
  have hLHS_eq : (fun w : Fin N × Fin M → ℂ ↦
      let H := (Real.sqrt α : ℂ) • (A * Matrix.of (fun n m ↦ w (n, m)) * B)
      Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re) = Φ ∘ (fun w ↦ L₁ *ᵥ w + 0) := by
    ext w; simp only [Function.comp_apply, add_zero, Φ]
    have hmat : Matrix.of (fun i j ↦ (L₁ *ᵥ w) (i, j)) =
        Uᴴ * ((Real.sqrt α : ℂ) • (A * Matrix.of (fun n m ↦ w (n, m)) * B)) * V := by
      ext i j; rw [Matrix.of_apply, kronecker_mulVec_eq_mul_mul]
      simp only [A', B', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hmat, det_one_add_smul_unitary_conj ρ _ (posSemidef_conjTranspose_mul_unitary hRR)
      (posSemidef_unitary_mul_conjTranspose hRT)]
  have hRHS_eq : kroneckerDiagLogDetMI ρ α lamR lamT = Φ ∘ (fun z ↦ L₂ *ᵥ z + 0) := by
    ext z; simp only [Function.comp_apply, add_zero, Φ, kroneckerDiagLogDetMI_def]
    rw [show Matrix.of (fun i j ↦ (L₂ *ᵥ z) (i, j)) = kroneckerDiagChannel α lamR lamT z by
      ext i j; simp [L₂, Matrix.mulVec_diagonal]]
  have hmeas_L₁ : Measurable (fun w : Fin N × Fin M → ℂ ↦ L₁ *ᵥ w + 0) :=
    ((Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const).measurable
  have hmeas_L₂ : Measurable (fun z : Fin Nr × Fin Nt → ℂ ↦ L₂ *ᵥ z + 0) :=
    ((Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const).measurable
  rw [hLHS_eq, hRHS_eq, ← Measure.map_map hΦ_meas hmeas_L₁,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L₁ 0,
    ← Measure.map_map hΦ_meas hmeas_L₂,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L₂ 0]
  simp only [Matrix.mulVec_zero, add_zero, hcov₁, hcov₂]
/-- Integrability of `kroneckerDiagLogDetMI` under the standard proper complex Gaussian measure. -/
theorem integrable_kroneckerDiagLogDetMI {Nr Nt : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    Integrable (kroneckerDiagLogDetMI t α lamR lamT)
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  let g : (Fin Nr × Fin Nt → ℂ) → ℝ := fun z ↦
    t * ∑ i : Fin Nr, ∑ j : Fin Nt, (Real.sqrt (α * lamR i * lamT j)) ^ 2 * ‖z (i, j)‖ ^ 2
  have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin Nr × Fin Nt → ℂ) → ℝ),
      (∀ a ∈ s, Integrable (f a) (properComplexGaussianMeasure 0 1)) →
      Integrable (fun z ↦ ∑ a ∈ s, f a z) (properComplexGaussianMeasure 0 1) := fun s f hf ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : Integrable (fun _ : Fin Nr × Fin Nt → ℂ ↦ (0 : ℝ))
          (properComplexGaussianMeasure 0 1) :=
        integrable_zero (Fin Nr × Fin Nt → ℂ) ℝ (properComplexGaussianMeasure 0 1)
      simpa only [Finset.sum_empty] using h0
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
  have hg_int : Integrable g (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
    refine Integrable.const_mul (hsum_int Finset.univ _ fun i _ ↦
      hsum_int Finset.univ _ fun j _ ↦ Integrable.const_mul ?_ _) t
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin Nr × Fin Nt → ℂ) (1 : Matrix (Fin Nr × Fin Nt) (Fin Nr × Fin Nt) ℂ) (i, j)
  refine hg_int.mono'
    (contDiff_kroneckerDiagLogDetMI α lamR lamT ht).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (kroneckerDiagLogDetMI_nonneg ht α lamR lamT z)]
  set H := kroneckerDiagChannel α lamR lamT z
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose H
  have hsum_eig : ∑ i : Fin Nr, hPSD.isHermitian.eigenvalues i = (H * Hᴴ).trace.re := by
    have htr : (H * Hᴴ).trace = ∑ i : Fin Nr, (hPSD.isHermitian.eigenvalues i : ℂ) := by
      conv_lhs => rw [posSemidef_eq_spectral hPSD]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        posSemidef_conjTranspose_mul_unitary hPSD, Matrix.one_mul, Matrix.trace_diagonal]
    simpa only [Complex.re_sum, Complex.ofReal_re] using (congrArg Complex.re htr).symm
  calc kroneckerDiagLogDetMI t α lamR lamT z
      = ∑ i : Fin Nr, Real.log (1 + t * hPSD.isHermitian.eigenvalues i) := by
        rw [kroneckerDiagLogDetMI_def, log_det_one_add_smul_re hPSD ht]
    _ ≤ ∑ i : Fin Nr, t * hPSD.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦ by
        have := hPSD.eigenvalues_nonneg i
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t * hPSD.isHermitian.eigenvalues i by
          nlinarith)]
    _ = t * (H * Hᴴ).trace.re := by rw [← Finset.mul_sum, hsum_eig]
    _ = g z := by
        congr 1; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, H, kroneckerDiagChannel_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * z (i, j) *
            (((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (starRingEnd ℂ) (z (i, j))) =
            (((Real.sqrt (α * lamR i * lamT j)) ^ 2 * ‖z (i, j)‖ ^ 2 : ℝ) : ℂ) := by
          have hz : z (i, j) * (starRingEnd ℂ) (z (i, j)) = ((‖z (i, j)‖ : ℂ) ^ 2) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          push_cast; linear_combination ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) ^ 2 * hz
        rw [hmul, Complex.ofReal_re]

end PaperLib.ProbabilityTheory
