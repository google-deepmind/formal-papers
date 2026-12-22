module

public import PaperLib.Analysis.ODE.OperatorRiccati
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous-Time Matrix Differential Riccati Equations and Finite-Horizon LQR
Continuous-time finite-horizon LQR and time-varying matrix DREs on `Matrix` over `ℝ` for finite
`ι`, `κ` (without nonemptyness assumptions): time-reversal bridge via `Matrix.toEuclideanCLM` to
`ODE.IsOperatorRiccatiSolOn`, global existence/uniqueness/symmetry/PSD/PD, backward Sylvester
reduction, LQR completion of squares, optimal feedback uniqueness, observability PD criterion, and
block Schur complement PD equivalences.

## References

* Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming Hu, *Inverse Continuous-Time Linear Quadratic
  Regulator: From Control Cost Matrix to Entire Cost Reconstruction*, arXiv:2510.04083 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Matrix

section PrivateHelpers
private def clampIcc (a b s : ℝ) : ℝ := max a (min s b)
private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)
private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
private lemma clampIcc_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]
private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]
private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
  simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg v
private lemma mulVec_eq_zero_of_quad_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ (M *ᵥ x) = 0) : M *ᵥ x = 0 :=
  hM.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hx)
private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : v ⬝ᵥ (R *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hR.mulVec_injective ((mulVec_eq_zero_of_quad_eq_zero hR.posSemidef h).trans
    (mulVec_zero R).symm), fun h ↦ by simp [h]⟩
private lemma isSymm_mul_mul_transpose {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
private lemma posSemidef_mul_mul_transpose {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.mul_mul_conjTranspose_same M
private lemma continuousOn_matrix_mul {X l m n : Type*} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun t ↦ A t * B t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)
private lemma continuousOn_matrix_mulVec {X m n : Type*} [TopologicalSpace X] [Fintype n]
    {A : X → Matrix m n ℝ} {v : X → n → ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) : ContinuousOn (fun t ↦ A t *ᵥ v t) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.prodMk hv)
private lemma continuousOn_dotProduct {X n : Type*} [TopologicalSpace X] [Fintype n]
    {u v : X → n → ℝ} {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ u t ⬝ᵥ v t) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hu.prodMk hv)
private lemma continuousOn_matrix_inv_of_isUnit {X m : Type*} [TopologicalSpace X]
    [Fintype m] [DecidableEq m] {R : X → Matrix m m ℝ} {s : Set X}
    (hR : ContinuousOn R s) (hunit : ∀ t ∈ s, IsUnit (R t)) :
    ContinuousOn (fun t ↦ (R t)⁻¹) s := fun t ht ↦
  (continuousAt_matrix_inv (R t) (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hunit t ht))))).continuousWithinAt.comp
    (hR t ht) (fun _ _ ↦ mem_univ _)
private lemma hasDerivWithinAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ}
    {df dg : n → ℝ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f df s t)
    (hg : HasDerivWithinAt g dg s t) :
    HasDerivWithinAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) s t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using HasDerivWithinAt.fun_sum
    fun i _ ↦ (hasDerivWithinAt_pi.mp hf i).mul (hasDerivWithinAt_pi.mp hg i)
private lemma hasDerivWithinAt_quadForm_curve {n : Type*} [Fintype n] {z : ℝ → n → ℝ}
    {dz : n → ℝ} {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hPsymm : (P t).IsSymm) (hz : HasDerivWithinAt z dz s t) (hP : HasDerivWithinAt P dP s t) :
    HasDerivWithinAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) s t := by
  have hPz : HasDerivWithinAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) s t :=
    hasDerivWithinAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivWithinAt.fun_sum fun j _ ↦
          (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hP i) j).mul (hasDerivWithinAt_pi.mp hz j)
  convert hasDerivWithinAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]; ring
private lemma isSelfAdjoint_toEuclideanCLM_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    IsSelfAdjoint (toEuclideanCLM (n := n) (𝕜 := ℝ) M) ↔ M.IsSymm := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_toEuclideanCLM,
    conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ (toEuclideanCLM (n := n) (𝕜 := ℝ)).injective h, fun h ↦ congrArg _ h⟩
private lemma nonneg_toEuclideanCLM_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ≤
      toEuclideanCLM (n := n) (𝕜 := ℝ) M ↔ M.PosSemidef := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
    isSelfAdjoint_toEuclideanCLM_iff, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (WithLp.toLp 2 x)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      inner_toEuclideanCLM] at hx; simpa only [star_trivial] using hx
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      inner_toEuclideanCLM]; simpa only [star_trivial] using h x.ofLp
private lemma hasDerivWithinAt_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt P dP s t) :
    HasDerivWithinAt (fun τ ↦ toEuclideanCLM (n := n) (𝕜 := ℝ) (P τ))
      (toEuclideanCLM (n := n) (𝕜 := ℝ) dP) s t := by
  open scoped Matrix.Norms.Elementwise in
  exact (toEuclideanCLM (n := n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
    |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hP
private lemma continuousOn_rev_transpose_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t₀ t_f : ℝ} {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc t₀ t_f)) :
    ContinuousOn (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (Icc 0 (t_f - t₀)) :=
  continuous_toEuclideanCLM.comp_continuousOn <| continuous_id.matrix_transpose.comp_continuousOn <|
    hA.comp (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ t_f - τ))
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
private lemma continuousOn_rev_B_Rinv_Bt_toEuclideanCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t₀ t_f : ℝ} {B : ℝ → Matrix ι κ ℝ}
    {R : ℝ → Matrix κ κ ℝ} (hB : ContinuousOn B (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t)) :
    ContinuousOn (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ)) (Icc 0 (t_f - t₀)) :=
  continuous_toEuclideanCLM.comp_continuousOn <|
    (continuousOn_matrix_mul (continuousOn_matrix_mul hB (continuousOn_matrix_inv_of_isUnit hR
      hR_unit)) (continuous_id.matrix_transpose.comp_continuousOn hB)).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ t_f - τ))
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
end PrivateHelpers

/-! ### 1. Matrix Differential Riccati Equations and Time-Reversal Bridge -/

section MatrixDRE
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Right-hand side of the matrix DRE: `-(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q`. -/
@[expose] def matrixDRERHS (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (RInv : Matrix κ κ ℝ)
    (Q P : Matrix ι ι ℝ) : Matrix ι ι ℝ := -(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q
/-- Definitional formula for `Matrix.matrixDRERHS`. -/
theorem matrixDRERHS_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (RInv : Matrix κ κ ℝ)
    (Q P : Matrix ι ι ℝ) :
    matrixDRERHS A B RInv Q P = -(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q := rfl
@[simp, grind =]
theorem matrixDRERHS_apply (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (RInv : Matrix κ κ ℝ)
    (Q P : Matrix ι ι ℝ) (i j : ι) :
    matrixDRERHS A B RInv Q P i j = (-(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q) i j := rfl
/-- Symmetry preservation of `Matrix.matrixDRERHS` when `RInv`, `Q`, and `P` are symmetric. -/
theorem isSymm_matrixDRERHS (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {RInv : Matrix κ κ ℝ} {Q P : Matrix ι ι ℝ}
    (hR : RInv.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (matrixDRERHS A B RInv Q P).IsSymm := by
  rw [matrixDRERHS_def, IsSymm, transpose_sub, transpose_add, transpose_sub, transpose_neg]
  simp only [transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR.eq, Matrix.mul_assoc]; abel

section WithDecidableEqKappa
variable [DecidableEq κ]
/-- Predicate that `P` solves `P'(t) = matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)` on
`Set.Icc t₀ t_f`. -/
@[expose] def IsTimeVaryingMatrixDREOn (A Q : ℝ → Matrix ι ι ℝ)
    (B : ℝ → Matrix ι κ ℝ) (R : ℝ → Matrix κ κ ℝ)
    (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f,
    HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) (Icc t₀ t_f) t
/-- Definitional formula for `Matrix.IsTimeVaryingMatrixDREOn`. -/
theorem isTimeVaryingMatrixDREOn_def (A Q : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (R : ℝ → Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f = (∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) (Icc t₀ t_f) t) := rfl
@[simp, grind =]
theorem isTimeVaryingMatrixDREOn_iff {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ} :
    IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) (Icc t₀ t_f) t :=
  Iff.rfl
/-- Every solution of `Matrix.IsTimeVaryingMatrixDREOn` is continuous on `Set.Icc t₀ t_f`. -/
theorem IsTimeVaryingMatrixDREOn.continuousOn {A Q : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ}
    {t₀ t_f : ℝ} (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) :
    ContinuousOn P (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t ht).continuousWithinAt
/-- Subset monotonicity for `Matrix.IsTimeVaryingMatrixDREOn` on nested closed intervals. -/
theorem IsTimeVaryingMatrixDREOn.mono {A Q : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ}
    {t₀ t_f t₀' t_f' : ℝ} (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f)
    (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) : IsTimeVaryingMatrixDREOn A Q B R P t₀' t_f' := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t (hsub ht)).mono hsub
/-- Constant-coefficient continuous-time matrix DRE predicate on `Set.Icc t₀ t_f`. -/
@[expose] def IsMatrixDREOn (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) : Prop :=
  IsTimeVaryingMatrixDREOn (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) P t₀ t_f
/-- Definitional formula for `Matrix.IsMatrixDREOn`. -/
theorem isMatrixDREOn_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    IsMatrixDREOn A B Q R P t₀ t_f = IsTimeVaryingMatrixDREOn
      (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) P t₀ t_f := rfl
@[simp, grind =]
theorem isMatrixDREOn_iff {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ} :
    IsMatrixDREOn A B Q R P t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt P (matrixDRERHS A B R⁻¹ Q (P t)) (Icc t₀ t_f) t := Iff.rfl
/-- Every solution of `Matrix.IsMatrixDREOn` is continuous on `Set.Icc t₀ t_f`. -/
theorem IsMatrixDREOn.continuousOn {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsMatrixDREOn A B Q R P t₀ t_f) : ContinuousOn P (Icc t₀ t_f) :=
  IsTimeVaryingMatrixDREOn.continuousOn hP
/-- Subset monotonicity for `Matrix.IsMatrixDREOn` on nested closed intervals. -/
theorem IsMatrixDREOn.mono {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hP : IsMatrixDREOn A B Q R P t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsMatrixDREOn A B Q R P t₀' t_f' := IsTimeVaryingMatrixDREOn.mono hP hsub
/-- **Time-reversal bridge from `Matrix.IsTimeVaryingMatrixDREOn` to `ODE.IsOperatorRiccatiSolOn`**:
`τ ↦ (P (t_f - τ)).toEuclideanCLM` solves the operator Riccati ODE on `[0, t_f - t₀]`. -/
theorem isOperatorRiccatiSolOn_toEuclideanCLM [DecidableEq ι]
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) :
    ODE.IsOperatorRiccatiSolOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q (t_f - τ)))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (P (t_f - τ))) (Icc 0 (t_f - t₀)) := by
  rw [ODE.isOperatorRiccatiSolOn_iff]; intro τ hτ
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hrev : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc 0 (t_f - t₀)) τ :=
    ((hasDerivAt_id' τ).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
  open scoped Matrix.Norms.Elementwise in
  refine (hasDerivWithinAt_toEuclideanCLM
    ((hP (t_f - τ) (hmaps hτ)).scomp τ hrev hmaps)).congr_deriv ?_
  change toEuclideanCLM (n := ι) (𝕜 := ℝ) ((-1 : ℝ) • matrixDRERHS
    (A (t_f - τ)) (B (t_f - τ)) (R (t_f - τ))⁻¹ (Q (t_f - τ)) (P (t_f - τ))) = _
  rw [neg_one_smul, adjoint_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]
  simp only [← ContinuousLinearMap.mul_def, ← map_mul, ← map_add, ← map_sub]
  congr 1; rw [matrixDRERHS_def]; simp only [Matrix.mul_assoc]; noncomm_ring
/-- **Converse time-reversal bridge from `ODE.IsOperatorRiccatiSolOn` to
`Matrix.IsTimeVaryingMatrixDREOn`**: `Y (t_f - t)` pulls back to a backward matrix DRE solution.
-/
theorem isTimeVaryingMatrixDREOn_of_isOperatorRiccatiSolOn [DecidableEq ι]
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {Y : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)} {t₀ t_f : ℝ}
    (hY : ODE.IsOperatorRiccatiSolOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q (t_f - τ)))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ)) Y (Icc 0 (t_f - t₀))) :
    IsTimeVaryingMatrixDREOn A Q B R
      (fun t ↦ (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (Y (t_f - t))) t₀ t_f := by
  rw [isTimeVaryingMatrixDREOn_iff]; intro t ht
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc t₀ t_f) (Icc 0 (t_f - t₀)) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hrev : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc t₀ t_f) t :=
    ((hasDerivAt_id' t).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
  open scoped Matrix.Norms.Elementwise in
  let S : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] Matrix ι ι ℝ :=
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap
      |>.toContinuousLinearMap
  refine (S.hasFDerivAt.comp_hasDerivWithinAt t
    ((hY (t_f - t) (hmaps ht)).scomp t hrev hmaps)).congr_deriv ?_
  change S ((-1 : ℝ) • _) = _
  rw [map_smul, neg_one_smul, adjoint_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]; change -((toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm _) = _
  simp only [← ContinuousLinearMap.mul_def, map_sub, map_add, map_mul,
    StarAlgEquiv.symm_apply_apply, sub_sub_cancel, matrixDRERHS_def, Matrix.mul_assoc]; noncomm_ring
/-- **Uniqueness of time-varying matrix DRE solutions on `[t₀, t_f]`**. -/
theorem eqOn_Icc_of_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ}
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P₁ P₂ : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t))
    (hP₁ : IsTimeVaryingMatrixDREOn A Q B R P₁ t₀ t_f)
    (hP₂ : IsTimeVaryingMatrixDREOn A Q B R P₂ t₀ t_f) (hf : P₁ t_f = P₂ t_f) :
    EqOn P₁ P₂ (Icc t₀ t_f) := by
  let _ := Classical.decEq ι; intro t ht
  simpa using congrArg (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm <|
    ODE.eqOn_Icc_of_isOperatorRiccatiSolOn (continuousOn_rev_transpose_toEuclideanCLM hA)
      (continuousOn_rev_B_Rinv_Bt_toEuclideanCLM hB hR hR_unit)
      (isOperatorRiccatiSolOn_toEuclideanCLM hP₁) (isOperatorRiccatiSolOn_toEuclideanCLM hP₂)
      (by simp [hf]) (⟨by linarith [ht.2], by linarith [ht.1]⟩ : t_f - t ∈ Icc 0 (t_f - t₀))
/-- **Symmetry preservation for time-varying matrix DRE solutions on `[t₀, t_f]`**. -/
theorem isSymm_of_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ}
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_symm : ∀ t ∈ Icc t₀ t_f, (R t).IsSymm)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hF : (P t_f).IsSymm) :
    ∀ t ∈ Icc t₀ t_f, (P t).IsSymm := by
  let _ := Classical.decEq ι
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsa := ODE.isSelfAdjoint_of_isOperatorRiccatiSolOn
    (continuousOn_rev_transpose_toEuclideanCLM hA)
    (continuousOn_rev_B_Rinv_Bt_toEuclideanCLM hB hR hR_unit)
    (fun τ hτ ↦ (isSelfAdjoint_toEuclideanCLM_iff _).mpr (hQ_symm _ (hmaps hτ)))
    (fun τ hτ ↦ (isSelfAdjoint_toEuclideanCLM_iff _).mpr
      (isSymm_mul_mul_transpose (B (t_f - τ)) (hR_symm _ (hmaps hτ)).inv))
    (isOperatorRiccatiSolOn_toEuclideanCLM hP)
    (by simpa [isSelfAdjoint_toEuclideanCLM_iff] using hF)
  intro t ht; simpa [isSelfAdjoint_toEuclideanCLM_iff] using
    hsa (t_f - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
/-- **Positive semidefiniteness preservation for time-varying matrix DRE solutions on
`[t₀, t_f]`** when `Q t ≥ 0`, `R t > 0` on `[t₀, t_f]`, and `P t_f ≥ 0`. -/
theorem posSemidef_of_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ}
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hF : (P t_f).PosSemidef) :
    ∀ t ∈ Icc t₀ t_f, (P t).PosSemidef := by
  let _ := Classical.decEq ι
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hnn := ODE.nonneg_of_isOperatorRiccatiSolOn
    (continuousOn_rev_transpose_toEuclideanCLM hA)
    (continuousOn_rev_B_Rinv_Bt_toEuclideanCLM hB hR fun t ht ↦ (hR_pd t ht).isUnit)
    (fun τ hτ ↦ (nonneg_toEuclideanCLM_iff _).mpr (hQ_psd _ (hmaps hτ)))
    (fun τ hτ ↦ (nonneg_toEuclideanCLM_iff _).mpr
      (posSemidef_mul_mul_transpose (B (t_f - τ)) (hR_pd _ (hmaps hτ)).inv.posSemidef))
    (isOperatorRiccatiSolOn_toEuclideanCLM hP) (by simpa [nonneg_toEuclideanCLM_iff] using hF)
  intro t ht; simpa [nonneg_toEuclideanCLM_iff] using
    hnn (t_f - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
/-- **Global existence and uniqueness on `[t₀, t_f]` for the time-varying matrix DRE**. -/
theorem existsUnique_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {F : Matrix ι ι ℝ} (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hQ : ContinuousOn Q (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef) :
    ∃ P : ℝ → Matrix ι ι ℝ, P t_f = F ∧ IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f ∧
      (∀ t ∈ Icc t₀ t_f, (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' t_f = F →
        IsTimeVaryingMatrixDREOn A Q B R P' t₀ t_f → EqOn P' P (Icc t₀ t_f) := by
  let _ := Classical.decEq ι; let φ : ℝ → ℝ := fun τ ↦ clampIcc t₀ t_f (t_f - τ)
  have hφ_cont : Continuous φ :=
    (continuous_clampIcc t₀ t_f).comp (continuous_const.sub continuous_id)
  have hφ_mem (τ : ℝ) : φ τ ∈ Icc t₀ t_f := clampIcc_mem ht (t_f - τ)
  have hφ_eq {τ : ℝ} (hτ : τ ∈ Icc 0 (t_f - t₀)) : φ τ = t_f - τ :=
    clampIcc_eq ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hB_c := hB.comp_continuous hφ_cont hφ_mem
  have hRinv_c : Continuous (fun τ ↦ (R (φ τ))⁻¹) := continuousOn_univ.mp <|
    continuousOn_matrix_inv_of_isUnit (hR.comp_continuous hφ_cont hφ_mem).continuousOn
      fun τ _ ↦ (hR_pd _ (hφ_mem τ)).isUnit
  obtain ⟨Y, hY0, hY_sol, hY_nn⟩ := ODE.exists_nonneg_operatorRiccati_Ici (t₀ := 0)
    (continuous_toEuclideanCLM.comp (continuous_id.matrix_transpose.comp
      (hA.comp_continuous hφ_cont hφ_mem))).continuousOn
    (continuous_toEuclideanCLM.comp (hQ.comp_continuous hφ_cont hφ_mem)).continuousOn
    (continuous_toEuclideanCLM.comp ((hB_c.matrix_mul hRinv_c).matrix_mul
      (continuous_id.matrix_transpose.comp hB_c))).continuousOn
    (fun τ _ ↦ (nonneg_toEuclideanCLM_iff _).mpr (hQ_psd _ (hφ_mem τ)))
    (fun τ _ ↦ (nonneg_toEuclideanCLM_iff _).mpr
      (posSemidef_mul_mul_transpose (B (φ τ)) (hR_pd _ (hφ_mem τ)).inv.posSemidef))
    ((nonneg_toEuclideanCLM_iff F).mpr hF_psd)
  have hY_sub : ODE.IsOperatorRiccatiSolOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q (t_f - τ)))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ))
      Y (Icc 0 (t_f - t₀)) := (hY_sol.mono Icc_subset_Ici_self).congr
    (fun τ hτ ↦ by dsimp only [Function.comp_def, id_eq]; rw [hφ_eq hτ])
    (fun τ hτ ↦ by dsimp only [Function.comp_def]; rw [hφ_eq hτ])
    (fun τ hτ ↦ by dsimp only [Function.comp_def, id_eq]; rw [hφ_eq hτ]) (fun _ _ ↦ rfl)
  let P : ℝ → Matrix ι ι ℝ :=
    fun t ↦ (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (Y (t_f - t))
  have hP_end : P t_f = F := by simp only [P, sub_self, hY0, StarAlgEquiv.symm_apply_apply]
  have hP_sol := isTimeVaryingMatrixDREOn_of_isOperatorRiccatiSolOn hY_sub
  refine ⟨P, hP_end, hP_sol, fun t ht' ↦ ?_, fun P' hP'_end hP'_sol ↦
    eqOn_Icc_of_isTimeVaryingMatrixDREOn hA hB hR (fun t ht' ↦ (hR_pd t ht').isUnit)
      hP'_sol hP_sol (hP'_end.trans hP_end.symm)⟩
  simpa only [P, ← nonneg_toEuclideanCLM_iff, StarAlgEquiv.apply_symm_apply] using
    hY_nn (t_f - t) (by simp only [mem_Ici]; linarith [ht'.2])
/-- Canonical solution of the time-varying matrix DRE on `[t₀, t_f]` with `P t_f = F`. -/
@[expose] noncomputable def timeVaryingMatrixDRESol (A Q : ℝ → Matrix ι ι ℝ)
    (B : ℝ → Matrix ι κ ℝ) (R : ℝ → Matrix κ κ ℝ) (F : Matrix ι ι ℝ)
    (t₀ t_f : ℝ) : ℝ → Matrix ι ι ℝ := by
  classical
  exact if h : t₀ ≤ t_f ∧ ContinuousOn A (Icc t₀ t_f) ∧ ContinuousOn B (Icc t₀ t_f) ∧
      ContinuousOn Q (Icc t₀ t_f) ∧ ContinuousOn R (Icc t₀ t_f) ∧
      (∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) ∧
      (∀ t ∈ Icc t₀ t_f, (R t).PosDef) ∧ F.PosSemidef
    then Classical.choose (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2) else fun _ ↦ F
/-- Definitional formula for `Matrix.timeVaryingMatrixDRESol`. -/
theorem timeVaryingMatrixDRESol_def (A Q : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (R : ℝ → Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    timeVaryingMatrixDRESol A Q B R F t₀ t_f = by
      classical
      exact if h : t₀ ≤ t_f ∧ ContinuousOn A (Icc t₀ t_f) ∧ ContinuousOn B (Icc t₀ t_f) ∧
          ContinuousOn Q (Icc t₀ t_f) ∧ ContinuousOn R (Icc t₀ t_f) ∧
          (∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) ∧ (∀ t ∈ Icc t₀ t_f, (R t).PosDef) ∧
          F.PosSemidef
        then Classical.choose (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2) else fun _ ↦ F := rfl

section TimeVaryingDRESolProps
variable {t₀ t_f : ℝ} {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
  {R : ℝ → Matrix κ κ ℝ} {F : Matrix ι ι ℝ}
/-- Full specification of `Matrix.timeVaryingMatrixDRESol` under well-posedness hypotheses. -/
theorem timeVaryingMatrixDRESol_spec (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef) :
    let P := timeVaryingMatrixDRESol A Q B R F t₀ t_f
    P t_f = F ∧ IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f ∧
      (∀ t ∈ Icc t₀ t_f, (P t).PosSemidef) ∧ ∀ P' : ℝ → Matrix ι ι ℝ,
        P' t_f = F → IsTimeVaryingMatrixDREOn A Q B R P' t₀ t_f →
          EqOn P' P (Icc t₀ t_f) := by
  classical
  have h : t₀ ≤ t_f ∧ ContinuousOn A (Icc t₀ t_f) ∧ ContinuousOn B (Icc t₀ t_f) ∧
      ContinuousOn Q (Icc t₀ t_f) ∧ ContinuousOn R (Icc t₀ t_f) ∧
      (∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) ∧ (∀ t ∈ Icc t₀ t_f, (R t).PosDef) ∧
      F.PosSemidef := ⟨ht, hA, hB, hQ, hR, hQ_psd, hR_pd, hF_psd⟩
  dsimp only [timeVaryingMatrixDRESol]; rw [dite_eq_left h]
  exact Classical.choose_spec (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
/-- `Matrix.timeVaryingMatrixDRESol` solves `Matrix.IsTimeVaryingMatrixDREOn` on `[t₀, t_f]`. -/
theorem isTimeVaryingMatrixDREOn_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef) :
    IsTimeVaryingMatrixDREOn A Q B R (timeVaryingMatrixDRESol A Q B R F t₀ t_f) t₀ t_f :=
  (timeVaryingMatrixDRESol_spec ht hA hB hQ hR hQ_psd hR_pd hF_psd).2.1
/-- `Matrix.timeVaryingMatrixDRESol` attains the terminal matrix `F` at `t_f`. -/
@[simp] theorem timeVaryingMatrixDRESol_end :
    timeVaryingMatrixDRESol A Q B R F t₀ t_f t_f = F := by
  classical
  dsimp only [timeVaryingMatrixDRESol]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)).1
  · rfl
/-- `Matrix.timeVaryingMatrixDRESol` is positive semidefinite throughout `[t₀, t_f]`. -/
theorem posSemidef_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef) :
    ∀ t ∈ Icc t₀ t_f, (timeVaryingMatrixDRESol A Q B R F t₀ t_f t).PosSemidef :=
  (timeVaryingMatrixDRESol_spec ht hA hB hQ hR hQ_psd hR_pd hF_psd).2.2.1
/-- `Matrix.timeVaryingMatrixDRESol` is symmetric throughout `[t₀, t_f]`. -/
theorem isSymm_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef) :
    ∀ t ∈ Icc t₀ t_f, (timeVaryingMatrixDRESol A Q B R F t₀ t_f t).IsSymm := fun t ht' ↦
  (posSemidef_timeVaryingMatrixDRESol ht hA hB hQ hR hQ_psd hR_pd hF_psd t ht').isHermitian.isSymm
/-- `Matrix.timeVaryingMatrixDRESol` is continuous on `Set.Icc t₀ t_f`. -/
theorem continuousOn_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef) :
    ContinuousOn (timeVaryingMatrixDRESol A Q B R F t₀ t_f) (Icc t₀ t_f) :=
  (isTimeVaryingMatrixDREOn_timeVaryingMatrixDRESol ht hA hB hQ hR hQ_psd hR_pd hF_psd).continuousOn
/-- Uniqueness of `Matrix.timeVaryingMatrixDRESol` on `Set.Icc t₀ t_f`. -/
theorem eqOn_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_psd : F.PosSemidef)
    {P : ℝ → Matrix ι ι ℝ} (hP_end : P t_f = F)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) :
    EqOn P (timeVaryingMatrixDRESol A Q B R F t₀ t_f) (Icc t₀ t_f) :=
  (timeVaryingMatrixDRESol_spec ht hA hB hQ hR hQ_psd hR_pd hF_psd).2.2.2 P hP_end hP
end TimeVaryingDRESolProps
/-- Canonical constant-coefficient matrix DRE solution on `[t₀, t_f]` with `P t_f = F`. -/
@[expose] noncomputable def matrixDRESol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) : ℝ → Matrix ι ι ℝ :=
  timeVaryingMatrixDRESol (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) F t₀ t_f
/-- Definitional formula for `Matrix.matrixDRESol`. -/
theorem matrixDRESol_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    matrixDRESol A B Q R F t₀ t_f = timeVaryingMatrixDRESol
      (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) F t₀ t_f := rfl

section MatrixDRESolProps
variable {t₀ t_f : ℝ} {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
  {R : Matrix κ κ ℝ} {F : Matrix ι ι ℝ}
/-- Full spec of `Matrix.matrixDRESol` under `t₀ ≤ t_f`, `Q ≥ 0`, `R > 0`, `F ≥ 0`. -/
theorem matrixDRESol_spec (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef) (hF : F.PosSemidef) :
    let P := matrixDRESol A B Q R F t₀ t_f
    P t_f = F ∧ IsMatrixDREOn A B Q R P t₀ t_f ∧ (∀ t ∈ Icc t₀ t_f, (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' t_f = F → IsMatrixDREOn A B Q R P' t₀ t_f →
        EqOn P' P (Icc t₀ t_f) :=
  timeVaryingMatrixDRESol_spec ht continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ hQ) (fun _ _ ↦ hR) hF
/-- `Matrix.matrixDRESol` solves `Matrix.IsMatrixDREOn` on `[t₀, t_f]`. -/
theorem isMatrixDREOn_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : IsMatrixDREOn A B Q R (matrixDRESol A B Q R F t₀ t_f) t₀ t_f :=
  (matrixDRESol_spec ht hQ hR hF).2.1
/-- `Matrix.matrixDRESol` attains the terminal matrix `F` at `t_f`. -/
@[simp] theorem matrixDRESol_end : matrixDRESol A B Q R F t₀ t_f t_f = F :=
  timeVaryingMatrixDRESol_end
/-- `Matrix.matrixDRESol` is positive semidefinite throughout `[t₀, t_f]`. -/
theorem posSemidef_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : ∀ t ∈ Icc t₀ t_f, (matrixDRESol A B Q R F t₀ t_f t).PosSemidef :=
  (matrixDRESol_spec ht hQ hR hF).2.2.1
/-- `Matrix.matrixDRESol` is symmetric throughout `[t₀, t_f]`. -/
theorem isSymm_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : ∀ t ∈ Icc t₀ t_f, (matrixDRESol A B Q R F t₀ t_f t).IsSymm :=
  fun t ht' ↦ (posSemidef_matrixDRESol ht hQ hR hF t ht').isHermitian.isSymm
/-- `Matrix.matrixDRESol` is continuous on `Set.Icc t₀ t_f`. -/
theorem continuousOn_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : ContinuousOn (matrixDRESol A B Q R F t₀ t_f) (Icc t₀ t_f) :=
  (isMatrixDREOn_matrixDRESol ht hQ hR hF).continuousOn
/-- Uniqueness of `Matrix.matrixDRESol` on `Set.Icc t₀ t_f`. -/
theorem eqOn_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) {P : ℝ → Matrix ι ι ℝ} (hP_end : P t_f = F)
    (hP : IsMatrixDREOn A B Q R P t₀ t_f) : EqOn P (matrixDRESol A B Q R F t₀ t_f) (Icc t₀ t_f) :=
  (matrixDRESol_spec ht hQ hR hF).2.2.2 P hP_end hP
end MatrixDRESolProps
end WithDecidableEqKappa
end MatrixDRE

/-! ### 2. Backward Linear Matrix Sylvester ODE -/

section BackwardSylvester
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Predicate that `P` solves `P'(t) = -(Aᵀ * P t) - P t * (A + B * K t) - Q` on
`Set.Icc t₀ t_f`. -/
@[expose] def IsBackwardSylvesterOn (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (K : ℝ → Matrix κ ι ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt P (-(Aᵀ * P t) - P t * (A + B * K t) - Q) (Icc t₀ t_f) t
/-- Definitional formula for `Matrix.IsBackwardSylvesterOn`. -/
theorem isBackwardSylvesterOn_def (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : ℝ → Matrix κ ι ℝ)
    (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    IsBackwardSylvesterOn A Q B K P t₀ t_f = (∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt P (-(Aᵀ * P t) - P t * (A + B * K t) - Q) (Icc t₀ t_f) t) := rfl
@[simp, grind =]
theorem isBackwardSylvesterOn_iff {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ} :
    IsBackwardSylvesterOn A Q B K P t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt P (-(Aᵀ * P t) - P t * (A + B * K t) - Q) (Icc t₀ t_f) t := Iff.rfl
/-- Every solution of `Matrix.IsBackwardSylvesterOn` is continuous on `Set.Icc t₀ t_f`. -/
theorem IsBackwardSylvesterOn.continuousOn {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) : ContinuousOn P (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t ht).continuousWithinAt
/-- Subset monotonicity for `Matrix.IsBackwardSylvesterOn` on nested closed intervals. -/
theorem IsBackwardSylvesterOn.mono {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsBackwardSylvesterOn A Q B K P t₀' t_f' := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t (hsub ht)).mono hsub
private noncomputable def sylvOpRev (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : ℝ → Matrix κ ι ℝ)
    (t_f τ : ℝ) :
    let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ Aᵀ * X + X * (A + B * K (t_f - τ))
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] }
private lemma continuousOn_sylvOpRev (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {K : ℝ → Matrix κ ι ℝ} {t₀ t_f : ℝ} (hK : ContinuousOn K (Icc t₀ t_f)) :
    let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
    ContinuousOn (sylvOpRev A B K t_f) (Icc 0 (t_f - t₀)) := by
  open scoped Matrix.Norms.Elementwise in
  exact
    let l : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
      { toFun := (Aᵀ * ·), map_add' := Matrix.mul_add Aᵀ, map_smul' := Matrix.mul_smul Aᵀ }
    let r : Matrix ι ι ℝ →L[ℝ] (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap
          { toFun := (· * M), map_add' := fun X Y ↦ Matrix.add_mul X Y M,
            map_smul' := fun c X ↦ Matrix.smul_mul c X M }
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun X ↦ Matrix.mul_add X M N
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun X ↦ Matrix.mul_smul X c M }
    (continuousOn_const (c := l)).add (r.continuous.comp_continuousOn <|
      (continuousOn_const (c := A)).add <| continuousOn_matrix_mul (continuousOn_const (c := B))
        (hK.comp (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ t_f - τ))
          fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)) |>.congr fun _ _ ↦
      ContinuousLinearMap.ext fun _ ↦ rfl
/-- **Uniqueness for the backward linear matrix Sylvester ODE** on `Set.Icc t₀ t_f`. -/
theorem eqOn_Icc_of_isBackwardSylvesterOn {t₀ t_f : ℝ} {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P₁ P₂ : ℝ → Matrix ι ι ℝ} (hK : ContinuousOn K (Icc t₀ t_f))
    (hP₁ : IsBackwardSylvesterOn A Q B K P₁ t₀ t_f)
    (hP₂ : IsBackwardSylvesterOn A Q B K P₂ t₀ t_f) (hf : P₁ t_f = P₂ t_f) :
    EqOn P₁ P₂ (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in
  have hmaps : MapsTo (fun τ : ℝ ↦ t_f - τ) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrev_deriv {P : ℝ → Matrix ι ι ℝ} (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) :
      ∀ τ ∈ Icc 0 (t_f - t₀), HasDerivWithinAt (fun u ↦ P (t_f - u))
        (sylvOpRev A B K t_f τ (P (t_f - τ)) + Q) (Icc 0 (t_f - t₀)) τ := fun τ hτ ↦ by
    have hd : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc 0 (t_f - t₀)) τ :=
      ((hasDerivAt_id' τ).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
    refine ((hP (t_f - τ) (hmaps hτ)).scomp τ hd hmaps).congr_deriv ?_
    change (-1 : ℝ) • (-(Aᵀ * P (t_f - τ)) - P (t_f - τ) * (A + B * K (t_f - τ)) - Q) =
      (Aᵀ * P (t_f - τ) + P (t_f - τ) * (A + B * K (t_f - τ))) + Q
    rw [neg_one_smul]; abel
  intro t ht; simpa using ODE.eqOn_Icc_of_hasDerivWithinAt_linear (continuousOn_sylvOpRev A B hK)
    (hrev_deriv hP₁) (hrev_deriv hP₂) (by simp [hf])
    (⟨by linarith [ht.2], by linarith [ht.1]⟩ : t_f - t ∈ Icc 0 (t_f - t₀))
/-- **Existence and uniqueness for the backward linear matrix Sylvester ODE** on `[t₀, t_f]`. -/
theorem existsUnique_isBackwardSylvesterOn {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) {A Q : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {K : ℝ → Matrix κ ι ℝ} (hK : ContinuousOn K (Icc t₀ t_f))
    (F : Matrix ι ι ℝ) :
    ∃ P : ℝ → Matrix ι ι ℝ, P t_f = F ∧ IsBackwardSylvesterOn A Q B K P t₀ t_f ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' t_f = F → IsBackwardSylvesterOn A Q B K P' t₀ t_f →
        EqOn P' P (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨Y, hY0, hY_deriv, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc (sub_nonneg.mpr ht)
    (continuousOn_sylvOpRev A B hK) (continuousOn_const (c := Q)) F
  let P : ℝ → Matrix ι ι ℝ := fun t ↦ Y (t_f - t)
  have hP_end : P t_f = F := by simp [P, hY0]
  have hP_sol : IsBackwardSylvesterOn A Q B K P t₀ t_f := fun t ht' ↦ by
    have hmaps_fwd : MapsTo (fun u : ℝ ↦ t_f - u) (Icc t₀ t_f) (Icc 0 (t_f - t₀)) :=
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc t₀ t_f) t :=
      ((hasDerivAt_id' t).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
    refine ((hY_deriv (t_f - t) (hmaps_fwd ht')).scomp t hd hmaps_fwd).congr_deriv ?_
    change (-1 : ℝ) • ((Aᵀ * Y (t_f - t) + Y (t_f - t) * (A + B * K (t_f - (t_f - t)))) + Q) =
      -(Aᵀ * P t) - P t * (A + B * K t) - Q
    rw [sub_sub_cancel, neg_one_smul]; dsimp only [P]; abel
  refine ⟨P, hP_end, hP_sol, fun P' hP'_end hP'_sol ↦
    eqOn_Icc_of_isBackwardSylvesterOn hK hP'_sol hP_sol (hP'_end.trans hP_end.symm)⟩
/-- Canonical solution of the backward linear matrix Sylvester ODE on `[t₀, t_f]`. -/
@[expose] noncomputable def backwardSylvesterSol (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (K : ℝ → Matrix κ ι ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) : ℝ → Matrix ι ι ℝ := by
  classical
  exact if h : t₀ ≤ t_f ∧ ContinuousOn K (Icc t₀ t_f) then Classical.choose
    (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F) else fun _ ↦ F
/-- Definitional formula for `Matrix.backwardSylvesterSol`. -/
theorem backwardSylvesterSol_def (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : ℝ → Matrix κ ι ℝ)
    (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    backwardSylvesterSol A Q B K F t₀ t_f = by
      classical
      exact if h : t₀ ≤ t_f ∧ ContinuousOn K (Icc t₀ t_f) then Classical.choose
        (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)
      else fun _ ↦ F := rfl

section BackwardSylvesterSolProps
variable {t₀ t_f : ℝ} {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
  {K : ℝ → Matrix κ ι ℝ} {F : Matrix ι ι ℝ}
/-- Full specification of `Matrix.backwardSylvesterSol` under `t₀ ≤ t_f` and continuous `K`. -/
theorem backwardSylvesterSol_spec (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) :
    let P := backwardSylvesterSol A Q B K F t₀ t_f
    P t_f = F ∧ IsBackwardSylvesterOn A Q B K P t₀ t_f ∧ ∀ P' : ℝ → Matrix ι ι ℝ,
      P' t_f = F → IsBackwardSylvesterOn A Q B K P' t₀ t_f → EqOn P' P (Icc t₀ t_f) := by
  classical
  have h : t₀ ≤ t_f ∧ ContinuousOn K (Icc t₀ t_f) := ⟨ht, hK⟩
  dsimp only [backwardSylvesterSol]; rw [dite_eq_left h]
  exact Classical.choose_spec
    (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)
/-- `Matrix.backwardSylvesterSol` solves `Matrix.IsBackwardSylvesterOn` on `[t₀, t_f]`. -/
theorem isBackwardSylvesterOn_backwardSylvesterSol (ht : t₀ ≤ t_f)
    (hK : ContinuousOn K (Icc t₀ t_f)) :
    IsBackwardSylvesterOn A Q B K (backwardSylvesterSol A Q B K F t₀ t_f) t₀ t_f :=
  (backwardSylvesterSol_spec ht hK).2.1
/-- `Matrix.backwardSylvesterSol` attains the terminal matrix `F` at `t_f`. -/
@[simp] theorem backwardSylvesterSol_end : backwardSylvesterSol A Q B K F t₀ t_f t_f = F := by
  classical
  dsimp only [backwardSylvesterSol]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)).1
  · rfl
/-- `Matrix.backwardSylvesterSol` is continuous on `Set.Icc t₀ t_f`. -/
theorem continuousOn_backwardSylvesterSol (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) :
    ContinuousOn (backwardSylvesterSol A Q B K F t₀ t_f) (Icc t₀ t_f) :=
  (isBackwardSylvesterOn_backwardSylvesterSol ht hK).continuousOn
/-- Any backward Sylvester solution with `P t_f = F` agrees with `Matrix.backwardSylvesterSol`. -/
theorem eqOn_backwardSylvesterSol (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f))
    {P : ℝ → Matrix ι ι ℝ} (hP_end : P t_f = F) (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) :
    EqOn P (backwardSylvesterSol A Q B K F t₀ t_f) (Icc t₀ t_f) :=
  (backwardSylvesterSol_spec ht hK).2.2 P hP_end hP
end BackwardSylvesterSolProps
/-- **Reduction from backward Sylvester ODE to constant-coefficient DRE**. -/
theorem isMatrixDREOn_of_isBackwardSylvesterOn [DecidableEq κ] {A Q : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ} {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ}
    {t₀ t_f : ℝ} (hR : IsUnit R) (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f)
    (hK : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t) : IsMatrixDREOn A B Q R P t₀ t_f := by
  rw [isMatrixDREOn_iff]; intro t ht
  have hKt : K t = -(R⁻¹ * (Bᵀ * P t)) := by
    have hmul := congrArg (R⁻¹ * ·) (hK t ht)
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R (K t),
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hR), Matrix.one_mul] at hmul
    rw [hmul, neg_neg]
  open scoped Matrix.Norms.Elementwise in refine (hP t ht).congr_deriv ?_
  rw [hKt, matrixDRERHS_def]; simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]; abel
/-- Backward Sylvester solution matching `Bᵀ * P t = -R * K t` agrees with `matrixDRESol`. -/
theorem eqOn_matrixDRESol_of_isBackwardSylvesterOn [DecidableEq κ] {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {F : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hF : F.PosSemidef)
    (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f)
    (hK : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t) (hPf : P t_f = F) :
    EqOn P (matrixDRESol A B Q R F t₀ t_f) (Icc t₀ t_f) :=
  eqOn_matrixDRESol ht hQ hR hF hPf (isMatrixDREOn_of_isBackwardSylvesterOn hR.isUnit hP hK)
end BackwardSylvester

/-! ### 3. Continuous-Time Finite-Horizon LQR Completion of Squares and Optimality -/

section FiniteHorizonLQR
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Finite-horizon continuous-time LQR cost
`x(t_f)ᵀ F x(t_f) + ∫ t in t₀..t_f, (x(t)ᵀ Q(t) x(t) + u(t)ᵀ R(t) u(t))`. -/
@[expose] noncomputable def lqrContinuousCost (Q : ℝ → Matrix ι ι ℝ)
    (R : ℝ → Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) (x : ℝ → ι → ℝ)
    (u : ℝ → κ → ℝ) : ℝ :=
  x t_f ⬝ᵥ (F *ᵥ x t_f) +
    ∫ t in t₀..t_f, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))
/-- Definitional formula for `Matrix.lqrContinuousCost`. -/
theorem lqrContinuousCost_def (Q : ℝ → Matrix ι ι ℝ) (R : ℝ → Matrix κ κ ℝ)
    (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) :
    lqrContinuousCost Q R F t₀ t_f x u = x t_f ⬝ᵥ (F *ᵥ x t_f) +
      ∫ t in t₀..t_f, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) := rfl
@[simp, grind =]
theorem lqrContinuousCost_same (Q : ℝ → Matrix ι ι ℝ) (R : ℝ → Matrix κ κ ℝ)
    (F : Matrix ι ι ℝ) (t₀ : ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) :
    lqrContinuousCost Q R F t₀ t₀ x u = x t₀ ⬝ᵥ (F *ᵥ x t₀) := by
  simp [lqrContinuousCost_def]
/-- Nonnegativity of `Matrix.lqrContinuousCost` when `t₀ ≤ t_f` and `Q t`, `R t`, `F` PSD. -/
theorem lqrContinuousCost_nonneg {Q : ℝ → Matrix ι ι ℝ} {R : ℝ → Matrix κ κ ℝ}
    {F : Matrix ι ι ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hQ : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR : ∀ t ∈ Icc t₀ t_f, (R t).PosSemidef)
    (hF : F.PosSemidef) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) :
    0 ≤ lqrContinuousCost Q R F t₀ t_f x u :=
  add_nonneg (posSemidef_quad_nonneg hF _) (intervalIntegral.integral_nonneg ht fun t ht' ↦
    add_nonneg (posSemidef_quad_nonneg (hQ t ht') _) (posSemidef_quad_nonneg (hR t ht') _))
/-- Congruence of `Matrix.lqrContinuousCost` under agreement on `Set.uIcc t₀ t_f`. -/
theorem lqrContinuousCost_congr {Q : ℝ → Matrix ι ι ℝ} {R : ℝ → Matrix κ κ ℝ}
    {F : Matrix ι ι ℝ} {t₀ t_f : ℝ} {x₁ x₂ : ℝ → ι → ℝ}
    {u₁ u₂ : ℝ → κ → ℝ} (hx : EqOn x₁ x₂ (uIcc t₀ t_f)) (hu : EqOn u₁ u₂ (uIcc t₀ t_f)) :
    lqrContinuousCost Q R F t₀ t_f x₁ u₁ = lqrContinuousCost Q R F t₀ t_f x₂ u₂ := by
  rw [lqrContinuousCost_def, lqrContinuousCost_def, hx right_mem_uIcc]
  congr 1; exact intervalIntegral.integral_congr fun t ht' ↦ by rw [hx ht', hu ht']
/-- Predicate that `x` solves `x'(t) = A(t) *ᵥ x(t) + B(t) *ᵥ u(t)` within `Set.Icc t₀ t_f`.
-/
@[expose] def IsControlledStateTrajectoryOn (A : ℝ → Matrix ι ι ℝ)
    (B : ℝ → Matrix ι κ ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc t₀ t_f) t
/-- Definitional formula for `Matrix.IsControlledStateTrajectoryOn`. -/
theorem isControlledStateTrajectoryOn_def (A : ℝ → Matrix ι ι ℝ)
    (B : ℝ → Matrix ι κ ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ t_f : ℝ) :
    IsControlledStateTrajectoryOn A B x u t₀ t_f = (∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc t₀ t_f) t) := rfl
@[simp, grind =]
theorem isControlledStateTrajectoryOn_iff {A : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {t₀ t_f : ℝ} :
    IsControlledStateTrajectoryOn A B x u t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc t₀ t_f) t := Iff.rfl
/-- Every solution of `Matrix.IsControlledStateTrajectoryOn` is continuous on `Set.Icc t₀ t_f`.
-/
theorem IsControlledStateTrajectoryOn.continuousOn {A : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    {t₀ t_f : ℝ} (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f) :
    ContinuousOn x (Icc t₀ t_f) := fun t ht ↦ (hx t ht).continuousWithinAt
/-- Subset monotonicity for `Matrix.IsControlledStateTrajectoryOn` on nested closed intervals.
-/
theorem IsControlledStateTrajectoryOn.mono {A : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsControlledStateTrajectoryOn A B x u t₀' t_f' := fun t ht ↦ (hx t (hsub ht)).mono hsub

section WithDecidableEqKappa
variable [DecidableEq κ]
/-- The optimal continuous-time LQR state-feedback control law `-(R⁻¹ * Bᵀ * P *ᵥ x)`. -/
@[expose] noncomputable def lqrContinuousFeedback (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) : κ → ℝ := -((R⁻¹ * Bᵀ * P) *ᵥ x)
/-- Definitional formula for `Matrix.lqrContinuousFeedback`. -/
theorem lqrContinuousFeedback_def (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    lqrContinuousFeedback B R P x = -((R⁻¹ * Bᵀ * P) *ᵥ x) := rfl
@[simp, grind =]
theorem lqrContinuousFeedback_apply (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) (j : κ) :
    lqrContinuousFeedback B R P x j = -(((R⁻¹ * Bᵀ * P) *ᵥ x) j) := rfl
@[simp] theorem lqrContinuousFeedback_zero (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) : lqrContinuousFeedback B R P 0 = 0 := by
  simp [lqrContinuousFeedback_def]
private lemma continuousOn_lqrContinuousFeedback {B : ℝ → Matrix ι κ ℝ}
    {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    {t₀ t_f : ℝ} (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t)) (hP : ContinuousOn P (Icc t₀ t_f))
    (hx : ContinuousOn x (Icc t₀ t_f)) :
    ContinuousOn (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) (Icc t₀ t_f) :=
  (continuousOn_matrix_mulVec (continuousOn_matrix_mul (continuousOn_matrix_mul
    (continuousOn_matrix_inv_of_isUnit hR hR_unit)
    (continuous_id.matrix_transpose.comp_continuousOn hB)) hP) hx).neg
private lemma pointwise_lqr_completion_of_squares (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hR_symm : R.IsSymm)
    (hR_unit : R * R⁻¹ = 1) (hP : P.IsSymm) (x : ι → ℝ) (u : κ → ℝ) :
    (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) + (2 * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ x)) +
        x ⬝ᵥ (matrixDRERHS A B R⁻¹ Q P *ᵥ x)) =
      (u - lqrContinuousFeedback B R P x) ⬝ᵥ
        (R *ᵥ (u - lqrContinuousFeedback B R P x)) := by
  set uStar := lqrContinuousFeedback B R P x
  have hRu : R *ᵥ uStar = -(Bᵀ *ᵥ (P *ᵥ x)) := by
    dsimp only [uStar]; rw [lqrContinuousFeedback_def, mulVec_neg, mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR_unit, Matrix.one_mul, mulVec_mulVec]
  have hcross : u ⬝ᵥ (R *ᵥ uStar) = -((B *ᵥ u) ⬝ᵥ (P *ᵥ x)) := by
    rw [hRu, dotProduct_neg, dotProduct_comm u _, transpose_mulVec_dotProduct, dotProduct_comm]
  have hquad : uStar ⬝ᵥ (R *ᵥ uStar) = x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [hRu]; dsimp only [uStar]; rw [lqrContinuousFeedback_def, neg_dotProduct, dotProduct_neg,
      neg_neg, dotProduct_comm _ (Bᵀ *ᵥ (P *ᵥ x)), transpose_mulVec_dotProduct, dotProduct_comm,
      dotProduct_mulVec_symm hP]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hAx1 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_comm x _, transpose_mulVec_dotProduct, dotProduct_comm]
  have hAx2 : x ⬝ᵥ ((P * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_symm hP]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hR_symm uStar u, hcross, hquad, matrixDRERHS_def, sub_mulVec,
    add_mulVec, sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_add, dotProduct_sub,
    dotProduct_neg, add_dotProduct, hAx1, hAx2]; ring
private lemma hasDerivWithinAt_lqrQuadForm {A Q : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {s : Set ℝ} {t : ℝ} (hPs : (P t).IsSymm)
    (hRs : (R t).IsSymm) (hRu : R t * (R t)⁻¹ = 1)
    (hP : HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) s t)
    (hx : HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) s t) :
    HasDerivWithinAt (fun τ ↦ x τ ⬝ᵥ (P τ *ᵥ x τ))
      ((u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
          (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) -
        (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) s t := by
  refine (hasDerivWithinAt_quadForm_curve hPs hx hP).congr_deriv ?_
  linarith [pointwise_lqr_completion_of_squares (A t) (B t) (Q t) hRs hRu hPs (x t) (u t)]

section LQROptimalityProps
variable {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
  {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ}
  {F : Matrix ι ι ℝ} {t₀ t_f : ℝ}
/-- **Unordered-interval completion-of-squares identity** along `HasDerivAt` solutions. -/
theorem lqrContinuousCost_eq_completion_of_squares_of_hasDerivAt {x : ℝ → ι → ℝ}
    {u : ℝ → κ → ℝ} (hP_symm : ∀ t ∈ uIcc t₀ t_f, (P t).IsSymm)
    (hR_symm : ∀ t ∈ uIcc t₀ t_f, (R t).IsSymm)
    (hR_unit : ∀ t ∈ uIcc t₀ t_f, R t * (R t)⁻¹ = 1) (hPf : P t_f = F)
    (hP : ∀ t ∈ uIcc t₀ t_f, HasDerivAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) t)
    (hx : ∀ t ∈ uIcc t₀ t_f, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) volume t₀ t_f)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
        (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)))) volume t₀ t_f) :
    lqrContinuousCost Q R F t₀ t_f x u =
      x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀) + ∫ t in t₀..t_f,
        (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
          (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) := by
  have hderiv : ∀ t ∈ uIcc t₀ t_f, HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P τ *ᵥ x τ))
      ((u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
          (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) -
        (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) t := fun t ht' ↦
    hasDerivWithinAt_univ.mp <| hasDerivWithinAt_lqrQuadForm (A := A) (Q := Q) (B := B)
      (R := R) (s := univ) (hP_symm t ht') (hR_symm t ht') (hR_unit t ht')
      (hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP t ht') i) j).hasDerivWithinAt)
      (hasDerivWithinAt_pi.mpr fun i ↦ (hasDerivAt_pi.mp (hx t ht') i).hasDerivWithinAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_stage)
  rw [hPf, intervalIntegral.integral_sub hint_res hint_stage] at hftc
  rw [lqrContinuousCost_def]; linarith
/-- **Continuous-time finite-horizon LQR completion-of-squares identity** on `Icc t₀ t_f`. -/
theorem lqrContinuousCost_eq_completion_of_squares {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    (ht : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f) (hu : ContinuousOn u (Icc t₀ t_f)) :
    lqrContinuousCost Q R F t₀ t_f x u =
      x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀) + ∫ t in t₀..t_f,
        (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
          (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) := by
  have hP_symm := isSymm_of_isTimeVaryingMatrixDREOn hA hB hR (fun t ht' ↦ (hR_pd t ht').isUnit)
    hQ_symm (fun t ht' ↦ (hR_pd t ht').isHermitian.isSymm) hP (hPf ▸ hF_symm)
  have hx_cont := hx.continuousOn
  have huStar_cont := continuousOn_lqrContinuousFeedback hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hP.continuousOn hx_cont
  have hint_stage : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) volume t₀ t_f :=
    ((continuousOn_dotProduct hx_cont (continuousOn_matrix_mulVec hQ hx_cont)).add
      (continuousOn_dotProduct hu (continuousOn_matrix_mulVec hR hu))).intervalIntegrable_of_Icc
      ht
  have hint_res : IntervalIntegrable
      (fun t ↦ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
        (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)))) volume t₀ t_f :=
    (continuousOn_dotProduct (hu.sub huStar_cont)
      (continuousOn_matrix_mulVec hR (hu.sub huStar_cont))).intervalIntegrable_of_Icc ht
  have hφ_deriv : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt (fun t ↦ x t ⬝ᵥ (P t *ᵥ x t))
      ((u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
          (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) -
        (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) (Icc t₀ t_f) t := fun t ht' ↦
    hasDerivWithinAt_lqrQuadForm (hP_symm t ht') (hR_pd t ht').isHermitian.isSymm
      (Matrix.mul_nonsing_inv (R t) ((isUnit_iff_isUnit_det _).mp (hR_pd t ht').isUnit))
      (hP t ht') (hx t ht')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun t ht' ↦ (hφ_deriv t ht').continuousWithinAt)
    (fun t ht' ↦ ((hφ_deriv t (Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt) (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage] at hftc
  simp only [hPf] at hftc; rw [lqrContinuousCost_def]; linarith
private noncomputable def closedLoopLinOp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (R : ℝ → Matrix κ κ ℝ)
    (P : ℝ → Matrix ι ι ℝ) (t : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A t - B t * (R t)⁻¹ * (B t)ᵀ * P t))
private lemma closedLoopLinOp_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (R : ℝ → Matrix κ κ ℝ)
    (P : ℝ → Matrix ι ι ℝ) (t : ℝ) (z : ι → ℝ) :
    closedLoopLinOp A B R P t z =
      A t *ᵥ z + B t *ᵥ lqrContinuousFeedback (B t) (R t) (P t) z := by
  change (A t - B t * (R t)⁻¹ * (B t)ᵀ * P t) *ᵥ z = _
  simp only [sub_eq_add_neg, lqrContinuousFeedback_def, Matrix.add_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_neg, Matrix.mul_assoc, Matrix.mulVec_mulVec]
private lemma continuousOn_closedLoopLinOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) (hR : ContinuousOn R s)
    (hR_unit : ∀ t ∈ s, IsUnit (R t)) (hP : ContinuousOn P s) :
    ContinuousOn (closedLoopLinOp A B R P) s := by
  let mulVecCLM : Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun z ↦ Matrix.add_mulVec M N z
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun z ↦ Matrix.smul_mulVec c M z }
  exact (mulVecCLM.continuous.comp_continuousOn <| hA.sub (continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_matrix_mul hB (continuousOn_matrix_inv_of_isUnit hR
      hR_unit)) (continuous_id.matrix_transpose.comp_continuousOn hB)) hP)).congr fun _ _ ↦ rfl
/-- **Existence and uniqueness of the closed-loop optimal state trajectory** on `Set.Icc t₀ t_f`.
-/
theorem existsUnique_lqrClosedLoopTrajectoryOn (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hP : ContinuousOn P (Icc t₀ t_f)) (x₀ : ι → ℝ) :
    ∃ xStar : ℝ → ι → ℝ, xStar t₀ = x₀ ∧
      IsControlledStateTrajectoryOn A B xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f ∧
      ContinuousOn (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) (Icc t₀ t_f) ∧
      ∀ x : ℝ → ι → ℝ, x t₀ = x₀ →
        IsControlledStateTrajectoryOn A B x
          (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) t₀ t_f →
        EqOn x xStar (Icc t₀ t_f) := by
  let L := closedLoopLinOp A B R P
  have hL : ContinuousOn L (Icc t₀ t_f) :=
    continuousOn_closedLoopLinOp hA hB hR (fun t ht' ↦ (hR_pd t ht').isUnit) hP
  obtain ⟨xStar, hx₀, hx_deriv, -⟩ :=
    ODE.exists_hasDerivWithinAt_linear_Icc ht hL (continuousOn_const (c := (0 : ι → ℝ))) x₀
  have hrew (x : ℝ → ι → ℝ) (t : ℝ) :
      L t (x t) + 0 = A t *ᵥ x t + B t *ᵥ lqrContinuousFeedback (B t) (R t) (P t) (x t) := by
    rw [add_zero, closedLoopLinOp_apply]
  have hx_traj : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f := fun t ht' ↦
    (hx_deriv t ht').congr_deriv (hrew xStar t)
  exact ⟨xStar, hx₀, hx_traj, continuousOn_lqrContinuousFeedback hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hP hx_traj.continuousOn, fun x hx0 hx_traj' ↦
    ODE.eqOn_Icc_of_hasDerivWithinAt_linear hL (fun t ht' ↦
      (hx_traj' t ht').congr_deriv (hrew x t).symm) hx_deriv (hx0.trans hx₀.symm)⟩
/-- **Exact value of the closed-loop Riccati feedback trajectory**:
`x₀ ⬝ᵥ (P t₀ *ᵥ x₀)`. -/
theorem lqrContinuousCost_feedback_eq {xStar : ℝ → ι → ℝ} {x₀ : ι → ℝ}
    (ht : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hxStar₀ : xStar t₀ = x₀)
    (hxStar : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f) :
    lqrContinuousCost Q R F t₀ t_f xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) =
      x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
  have hu_cont := continuousOn_lqrContinuousFeedback hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hP.continuousOn hxStar.continuousOn
  rw [lqrContinuousCost_eq_completion_of_squares ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf
    hxStar hu_cont, hxStar₀]; simp
/-- **Global optimality of continuous-time finite-horizon LQR feedback**. -/
theorem lqrContinuousCost_feedback_le {xStar x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    {x₀ : ι → ℝ} (ht : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hQ : ContinuousOn Q (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_symm : F.IsSymm)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hxStar₀ : xStar t₀ = x₀)
    (hxStar : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f)
    (hx₀ : x t₀ = x₀) (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f)
    (hu : ContinuousOn u (Icc t₀ t_f)) :
    lqrContinuousCost Q R F t₀ t_f xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) ≤
      lqrContinuousCost Q R F t₀ t_f x u := by
  rw [lqrContinuousCost_feedback_eq ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf hxStar₀ hxStar,
    lqrContinuousCost_eq_completion_of_squares ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf hx hu,
    hx₀]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun t ht' ↦
    posSemidef_quad_nonneg (hR_pd t ht').posSemidef _)
/-- **Feedback uniqueness of optimal controls for continuous-time finite-horizon LQR** on
`t₀ < t_f`. -/
theorem eqOn_feedback_of_lqrContinuousCost_eq {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    {x₀ : ι → ℝ} (ht : t₀ < t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hQ : ContinuousOn Q (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_symm : F.IsSymm)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hx₀ : x t₀ = x₀) (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f)
    (hu : ContinuousOn u (Icc t₀ t_f))
    (hcost : lqrContinuousCost Q R F t₀ t_f x u = x₀ ⬝ᵥ (P t₀ *ᵥ x₀)) :
    EqOn u (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) (Icc t₀ t_f) := by
  have hcomp := lqrContinuousCost_eq_completion_of_squares ht.le hA hB hQ hR hQ_symm hR_pd
    hF_symm hP hPf hx hu
  rw [hx₀, hcost] at hcomp
  let g : ℝ → ℝ := fun t ↦ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
    (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)))
  have hint_zero : ∫ t in t₀..t_f, g t = 0 := by dsimp only [g]; linarith
  have hg_cont : ContinuousOn g (Icc t₀ t_f) :=
    let huS := continuousOn_lqrContinuousFeedback hB hR
      (fun t ht' ↦ (hR_pd t ht').isUnit) hP.continuousOn hx.continuousOn
    continuousOn_dotProduct (hu.sub huS) (continuousOn_matrix_mulVec hR (hu.sub huS))
  have hg_nn : ∀ t ∈ Icc t₀ t_f, 0 ≤ g t := fun t ht' ↦
    posSemidef_quad_nonneg (hR_pd t ht').posSemidef _
  intro t ht'
  have hgt : g t = 0 := le_antisymm (by
    by_contra! hpos
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht continuousOn_const hg_cont (fun s hs ↦ hg_nn s ⟨hs.1.le, hs.2⟩) ⟨t, ht', hpos⟩
    rw [intervalIntegral.integral_zero] at hlt; exact hlt.ne' hint_zero) (hg_nn t ht')
  exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff (hR_pd t ht') _).mp hgt)
/-- **Joint state-control uniqueness for continuous-time finite-horizon LQR** on `t₀ < t_f`. -/
theorem eqOn_closedLoop_of_lqrContinuousCost_eq {xStar x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    {x₀ : ι → ℝ} (ht : t₀ < t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hxStar₀ : xStar t₀ = x₀)
    (hxStar : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f)
    (hx₀ : x t₀ = x₀) (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f)
    (hu : ContinuousOn u (Icc t₀ t_f))
    (hcost : lqrContinuousCost Q R F t₀ t_f x u =
      lqrContinuousCost Q R F t₀ t_f xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t))) :
    EqOn x xStar (Icc t₀ t_f) ∧
      EqOn u (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) (Icc t₀ t_f) := by
  rw [lqrContinuousCost_feedback_eq ht.le hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf
    hxStar₀ hxStar] at hcost
  have hu_eq := eqOn_feedback_of_lqrContinuousCost_eq ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf
    hx₀ hx hu hcost
  have hx_fb : IsControlledStateTrajectoryOn A B x
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) t₀ t_f := fun t ht' ↦
    (hx t ht').congr_deriv (by rw [hu_eq ht'])
  obtain ⟨y, _, _, -, hy_uniq⟩ := existsUnique_lqrClosedLoopTrajectoryOn ht.le hA hB hR
    hR_pd hP.continuousOn x₀
  have hx_eq : EqOn x xStar (Icc t₀ t_f) := fun t ht' ↦
    (hy_uniq x hx₀ hx_fb ht').trans (hy_uniq xStar hxStar₀ hxStar ht').symm
  exact ⟨hx_eq, fun t ht' ↦ (hu_eq ht').trans (by dsimp only; rw [hx_eq ht'])⟩
end LQROptimalityProps
end WithDecidableEqKappa
end FiniteHorizonLQR

/-! ### 4. Positive-Definiteness Cone Invariance and Observability Criterion -/

section ObservabilityCriterion
private lemma lqrClosedLoop_quad_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} {F : Matrix ι ι ℝ} {t₀ t_f t : ℝ} (ht_lt : t < t_f)
    (hsub : Icc t t_f ⊆ Icc t₀ t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hQ : ContinuousOn Q (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hQ_psd : ∀ τ ∈ Icc t₀ t_f, (Q τ).PosSemidef)
    (hR_pd : ∀ τ ∈ Icc t₀ t_f, (R τ).PosDef) (hF : F.PosSemidef)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F) {x₀ : ι → ℝ}
    (hquad0 : x₀ ⬝ᵥ (P t *ᵥ x₀) = 0) :
    ∃ xStar : ℝ → ι → ℝ, xStar t = x₀ ∧ IsControlledStateTrajectoryOn A B xStar
        (fun τ ↦ lqrContinuousFeedback (B τ) (R τ) (P τ) (xStar τ)) t t_f ∧
      xStar t_f ⬝ᵥ (F *ᵥ xStar t_f) = 0 ∧ ∀ τ ∈ Icc t t_f,
        lqrContinuousFeedback (B τ) (R τ) (P τ) (xStar τ) = 0 ∧ Q τ *ᵥ xStar τ = 0 := by
  have hP_sub := hP.mono hsub
  obtain ⟨xStar, hx_init, hx_traj, hu_cont, _⟩ :=
    existsUnique_lqrClosedLoopTrajectoryOn ht_lt.le (hA.mono hsub) (hB.mono hsub)
      (hR.mono hsub) (fun τ hτ ↦ hR_pd τ (hsub hτ)) hP_sub.continuousOn x₀
  let uStar : ℝ → κ → ℝ := fun τ ↦ lqrContinuousFeedback (B τ) (R τ) (P τ) (xStar τ)
  have hopt := lqrContinuousCost_feedback_eq ht_lt.le (hA.mono hsub) (hB.mono hsub)
    (hQ.mono hsub) (hR.mono hsub) (fun τ hτ ↦ (hQ_psd τ (hsub hτ)).isHermitian.isSymm)
    (fun τ hτ ↦ hR_pd τ (hsub hτ)) hF.isHermitian.isSymm hP_sub hPf hx_init hx_traj
  rw [hquad0, lqrContinuousCost_def] at hopt
  have hF_nn := posSemidef_quad_nonneg hF (xStar t_f)
  let φ : ℝ → ℝ :=
    fun τ ↦ xStar τ ⬝ᵥ (Q τ *ᵥ xStar τ) + uStar τ ⬝ᵥ (R τ *ᵥ uStar τ)
  have hφ_cont : ContinuousOn φ (Icc t t_f) := (continuousOn_dotProduct hx_traj.continuousOn
    (continuousOn_matrix_mulVec (hQ.mono hsub) hx_traj.continuousOn)).add
    (continuousOn_dotProduct hu_cont (continuousOn_matrix_mulVec (hR.mono hsub) hu_cont))
  have hφ_nn : ∀ τ ∈ Icc t t_f, 0 ≤ φ τ := fun τ hτ ↦ add_nonneg
    (posSemidef_quad_nonneg (hQ_psd τ (hsub hτ)) _)
    (posSemidef_quad_nonneg (hR_pd τ (hsub hτ)).posSemidef _)
  have hint_le : ∫ τ in t..t_f, φ τ ≤ 0 := by dsimp only [φ]; linarith
  have hφ_zero : ∀ τ ∈ Icc t t_f, φ τ = 0 := fun τ hτ ↦ le_antisymm (by
    by_contra! hpos
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht_lt
      continuousOn_const hφ_cont (fun s hs ↦ hφ_nn s ⟨hs.1.le, hs.2⟩) ⟨τ, hτ, hpos⟩
    rw [intervalIntegral.integral_zero] at hlt; linarith) (hφ_nn τ hτ)
  have hu_zero : ∀ τ ∈ Icc t t_f, uStar τ = 0 := fun τ hτ ↦ by
    have hq1 := posSemidef_quad_nonneg (hQ_psd τ (hsub hτ)) (xStar τ); by_contra hne
    have hpos : 0 < uStar τ ⬝ᵥ (R τ *ᵥ uStar τ) := by
      simpa only [star_trivial] using (hR_pd τ (hsub hτ)).dotProduct_mulVec_pos hne
    linarith [hφ_zero τ hτ]
  have hint_nn : 0 ≤ ∫ τ in t..t_f, φ τ := intervalIntegral.integral_nonneg ht_lt.le hφ_nn
  exact ⟨xStar, hx_init, hx_traj, by dsimp only [φ] at hint_nn; linarith, fun τ hτ ↦
    ⟨hu_zero τ hτ, mulVec_eq_zero_of_quad_eq_zero (hQ_psd τ (hsub hτ))
      (by simpa [φ, hu_zero τ hτ] using hφ_zero τ hτ)⟩⟩
/-- **Strict positive-definiteness cone invariance for time-varying matrix DRE solutions**:
if `Q t ≥ 0`, `R t > 0` on `[t₀, t_f]`, and `(P t_f).PosDef`, then `(P t).PosDef`
on `Icc t₀ t_f`. -/
theorem posDef_of_isTimeVaryingMatrixDREOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {t₀ t_f : ℝ} {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hF : (P t_f).PosDef) :
    ∀ t ∈ Icc t₀ t_f, (P t).PosDef := by
  intro t ht; rcases eq_or_lt_of_le ht.2 with rfl | htf; · exact hF
  have hP_psd := posSemidef_of_isTimeVaryingMatrixDREOn hA hB hR hQ_psd hR_pd hP hF.posSemidef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hP_psd t ht).isHermitian, fun x₀ hx₀ ↦ ?_⟩; rw [star_trivial]
  refine lt_of_le_of_ne (posSemidef_quad_nonneg (hP_psd t ht) x₀) fun hquad0 ↦ ?_
  have hsub : Icc t t_f ⊆ Icc t₀ t_f := Icc_subset_Icc_left ht.1
  obtain ⟨xStar, hx_init, hx_traj, hF0, _⟩ := lqrClosedLoop_quad_zero htf hsub hA hB hQ hR
    hQ_psd hR_pd hF.posSemidef hP rfl hquad0.symm
  have hx_end : xStar t_f = 0 := by
    by_contra hne; have : 0 < xStar t_f ⬝ᵥ (P t_f *ᵥ xStar t_f) := by
      simpa only [star_trivial] using hF.dotProduct_mulVec_pos hne
    linarith
  let L : ℝ → ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    fun s ↦ -closedLoopLinOp A B R P (t_f - s)
  have hmaps : MapsTo (fun s : ℝ ↦ t_f - s) (Icc 0 (t_f - t)) (Icc t t_f) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hL : ContinuousOn L (Icc 0 (t_f - t)) := ((continuousOn_closedLoopLinOp (hA.mono hsub)
    (hB.mono hsub) (hR.mono hsub) (fun τ hτ ↦ (hR_pd τ (hsub hτ)).isUnit)
    (hP.mono hsub).continuousOn).comp (Continuous.continuousOn (by fun_prop)) hmaps).neg
  have hy_deriv : ∀ s ∈ Icc 0 (t_f - t), HasDerivWithinAt (fun u ↦ xStar (t_f - u))
      (L s (xStar (t_f - s)) + 0) (Icc 0 (t_f - t)) s := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc 0 (t_f - t)) s :=
      ((hasDerivAt_id' s).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
    refine ((hx_traj (t_f - s) (hmaps hs)).scomp s hd hmaps).congr_deriv ?_
    simp only [L, neg_one_smul, add_zero, neg_apply, closedLoopLinOp_apply]
  have h0_deriv : ∀ s ∈ Icc 0 (t_f - t), HasDerivWithinAt (fun _ : ℝ ↦ (0 : ι → ℝ))
      (L s 0 + 0) (Icc 0 (t_f - t)) s := fun s _ ↦ by
    simpa only [map_zero, add_zero] using
      hasDerivWithinAt_const s (Icc 0 (t_f - t)) (0 : ι → ℝ)
  exact hx₀ <| by
    simpa [hx_init] using ODE.eqOn_Icc_of_hasDerivWithinAt_linear hL hy_deriv h0_deriv
      (by simp [hx_end]) (⟨sub_nonneg.mpr htf.le, le_rfl⟩ : t_f - t ∈ Icc 0 (t_f - t))
/-- Constant-coefficient specialization of `Matrix.posDef_of_isTimeVaryingMatrixDREOn`. -/
theorem posDef_of_isMatrixDREOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {t₀ t_f : ℝ} {A Q F : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hF : F.PosDef)
    (hPf : P t_f = F) (hP : IsMatrixDREOn A B Q R P t₀ t_f) :
    ∀ t ∈ Icc t₀ t_f, (P t).PosDef :=
  posDef_of_isTimeVaryingMatrixDREOn continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ hQ) (fun _ _ ↦ hR) hP (hPf ▸ hF)
/-- **Observability implies positive definiteness of backward matrix DRE solutions for
`t < t_f`**. For constant `A`, `Q ≥ 0` with `IsObservable A Q`, continuous `B, R` on `[t₀, t_f]`
with `R τ > 0`, `F ≥ 0`, and DRE solution `P` with `P t_f = F`, `(P t).PosDef` on `Ico t₀ t_f`.
-/
theorem posDef_of_isTimeVaryingMatrixDREOn_of_isObservable {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A Q F : Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ}
    {t₀ t_f t : ℝ} (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ : Q.PosSemidef) (hobs : IsObservable A Q)
    (hR_pd : ∀ τ ∈ Icc t₀ t_f, (R τ).PosDef) (hF : F.PosSemidef) (hPf : P t_f = F)
    (hP : IsTimeVaryingMatrixDREOn (fun _ ↦ A) (fun _ ↦ Q) B R P t₀ t_f)
    (ht : t ∈ Ico t₀ t_f) : (P t).PosDef := by
  have hP_psd := posSemidef_of_isTimeVaryingMatrixDREOn continuousOn_const hB hR
    (fun _ _ ↦ hQ) hR_pd hP (hPf ▸ hF)
  have ht_mem : t ∈ Icc t₀ t_f := ⟨ht.1, ht.2.le⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hP_psd t ht_mem).isHermitian, fun x₀ hx₀ ↦ ?_⟩; rw [star_trivial]
  refine lt_of_le_of_ne (posSemidef_quad_nonneg (hP_psd t ht_mem) x₀) fun hquad0 ↦ ?_
  obtain ⟨xStar, hx_init, hx_traj, -, hzero⟩ := lqrClosedLoop_quad_zero ht.2
    (Icc_subset_Icc_left ht.1) continuousOn_const hB continuousOn_const hR (fun _ _ ↦ hQ)
    hR_pd hF hP hPf hquad0.symm
  have hx_exp :=
    eq_exp_smul_mulVec_of_hasDerivAt_zero ht.2.le hx_traj.continuousOn fun τ hτ ↦ by
      have hτ' := Ioo_subset_Icc_self hτ
      simpa only [(hzero τ hτ').1, mulVec_zero, add_zero] using
        (hx_traj τ hτ').hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hiter : ∀ k : ℕ, ∀ τ ∈ Ioo t t_f,
      (Q * A ^ k) *ᵥ (NormedSpace.exp ((τ - t) • A) *ᵥ x₀) = 0 := fun k ↦ by
    induction k with
    | zero => intro τ hτ; simpa [hx_exp τ (Ioo_subset_Icc_self hτ), hx_init] using
        (hzero τ (Ioo_subset_Icc_self hτ)).2
    | succ k ih =>
      intro τ hτ
      have hd0 : HasDerivAt (fun r : ℝ ↦
          (Q * A ^ k) *ᵥ (NormedSpace.exp ((r - t) • A) *ᵥ x₀)) 0 τ :=
        (hasDerivAt_const τ (0 : ι → ℝ)).congr_of_eventuallyEq <| by
          filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr; exact ih r hr
      have hd1 : HasDerivAt (fun r : ℝ ↦
          (Q * A ^ k) *ᵥ (NormedSpace.exp ((r - t) • A) *ᵥ x₀))
          ((Q * A ^ (k + 1)) *ᵥ (NormedSpace.exp ((τ - t) • A) *ᵥ x₀)) τ := by
        have hsub_d : HasDerivAt (fun r : ℝ ↦ r - t) 1 τ := by
          simpa using (hasDerivAt_id τ).sub_const t
        refine ((Q * A ^ k).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_exp_smul_mulVec A x₀ (τ - t)).scomp τ hsub_d)).congr_deriv ?_
        change (Q * A ^ k) *ᵥ (1 • ((A * NormedSpace.exp ((τ - t) • A)) *ᵥ x₀)) = _
        rw [one_smul, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_assoc Q (A ^ k) A, ← pow_succ]
      exact hd1.unique hd0
  have hy0 : NormedSpace.exp (((t + t_f) / 2 - t) • A) *ᵥ x₀ = 0 :=
    isObservable_iff_forall_eq_zero.mp hobs _ fun k ↦
      hiter k ((t + t_f) / 2) ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hexp_inv : NormedSpace.exp ((-((t + t_f) / 2 - t)) • A) *
      NormedSpace.exp (((t + t_f) / 2 - t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  exact hx₀ <| by
    calc x₀ = (NormedSpace.exp ((-((t + t_f) / 2 - t)) • A) *
            NormedSpace.exp (((t + t_f) / 2 - t) • A)) *ᵥ x₀ := by rw [hexp_inv, one_mulVec]
      _ = NormedSpace.exp ((-((t + t_f) / 2 - t)) • A) *ᵥ
            (NormedSpace.exp (((t + t_f) / 2 - t) • A) *ᵥ x₀) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hy0, mulVec_zero]
/-- Constant-coefficient observability criterion for `Matrix.IsMatrixDREOn`. -/
theorem posDef_of_isMatrixDREOn_of_isObservable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A F Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f t : ℝ} (hQ : Q.PosSemidef)
    (hobs : IsObservable A Q) (hR : R.PosDef) (hF : F.PosSemidef) (hPf : P t_f = F)
    (hP : IsMatrixDREOn A B Q R P t₀ t_f) (ht : t ∈ Ico t₀ t_f) : (P t).PosDef :=
  posDef_of_isTimeVaryingMatrixDREOn_of_isObservable continuousOn_const continuousOn_const hQ hobs
    (fun _ _ ↦ hR) hF hPf hP ht
/-- Under observability of `(A, Q)`, `Matrix.matrixDRESol A B Q R F t₀ t_f t` is positive
definite at every `t ∈ Set.Ico t₀ t_f`. -/
theorem posDef_matrixDRESol_of_isObservable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A F Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} {t₀ t_f t : ℝ} (hQ : Q.PosSemidef) (hobs : IsObservable A Q)
    (hR : R.PosDef) (hF : F.PosSemidef) (ht : t ∈ Ico t₀ t_f) :
    (matrixDRESol A B Q R F t₀ t_f t).PosDef :=
  posDef_of_isMatrixDREOn_of_isObservable hQ hobs hR hF matrixDRESol_end
    (isMatrixDREOn_matrixDRESol (ht.1.trans ht.2.le) hQ hR hF) ht
end ObservabilityCriterion

/-! ### 5. Schur Complement Positive-Definiteness Equivalences over `ℝ` -/

section SchurComplementPosDef
/-- **Block positive-definiteness via upper-left Schur complement** over `ℝ`. -/
theorem posDef_fromBlocks_iff_schurComplement₁₁ {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have := Fintype.ofFinite κ
  have hcomp_quad (u : ι → ℝ) (y : κ → ℝ) (hA : A.PosDef) : (u ⊕ᵥ y) ⬝ᵥ
      (fromBlocks A B Bᵀ D *ᵥ (u ⊕ᵥ y)) = (u + (A⁻¹ * B) *ᵥ y) ⬝ᵥ
        (A *ᵥ (u + (A⁻¹ * B) *ᵥ y)) + y ⬝ᵥ ((D - Bᵀ * A⁻¹ * B) *ᵥ y) := by
    have hA_mul : A *ᵥ ((A⁻¹ * B) *ᵥ y) = B *ᵥ y := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mul]
    have hcross : u ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (Bᵀ *ᵥ u) := by
      rw [← transpose_mulVec_dotProduct B u y, dotProduct_comm]
    have hquad : ((A⁻¹ * B) *ᵥ y) ⬝ᵥ (B *ᵥ y) =
        y ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ y) := by
      rw [← transpose_mulVec_dotProduct B, dotProduct_comm, Matrix.mul_assoc, mulVec_mulVec]
    simp only [fromBlocks_mulVec, dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_add, add_dotProduct, dotProduct_add, sub_mulVec, dotProduct_sub, hA_mul,
      dotProduct_mulVec_symm hA.isHermitian.isSymm ((A⁻¹ * B) *ᵥ y) u, hcross, hquad]; ring
  constructor
  · intro hM
    have hA : A.PosDef := (show (fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A from by
      ext; rfl) ▸ hM.submatrix Sum.inl_injective
    refine ⟨hA, PosDef.of_dotProduct_mulVec_pos ((isHermitian_fromBlocks_iff.mp hM.isHermitian
      ).2.2.2.sub (isHermitian_conjTranspose_mul_mul B hA.inv.isHermitian)) fun y hy ↦ ?_⟩
    set u := -((A⁻¹ * B) *ᵥ y)
    have hne : u ⊕ᵥ y ≠ 0 := fun h0 ↦ hy (funext fun j ↦ by
      simpa only [Sum.elim_inr, Pi.zero_apply] using congrFun h0 (Sum.inr j))
    simpa only [star_trivial, hcomp_quad u y hA, u, neg_add_cancel, mulVec_zero, dotProduct_zero,
      zero_add] using hM.dotProduct_mulVec_pos hne
  · rintro ⟨hA, hS⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, rfl,
      rfl, by rw [← sub_add_cancel D (Bᵀ * A⁻¹ * B)]
              exact hS.isHermitian.add (isHermitian_conjTranspose_mul_mul B hA.inv.isHermitian)⟩)
      fun z hz ↦ ?_
    set u : ι → ℝ := z ∘ Sum.inl; set y : κ → ℝ := z ∘ Sum.inr
    have hz_eq : z = u ⊕ᵥ y := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq, star_trivial, hcomp_quad u y hA]
    by_cases hy : y = 0
    · simpa [hy] using hA.dotProduct_mulVec_pos (fun hu0 ↦ hz (hz_eq.trans (by simp [hu0, hy])))
    · exact add_pos_of_nonneg_of_pos (posSemidef_quad_nonneg hA.posSemidef _)
        (by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hy)
/-- **Block positive-definiteness via lower-right Schur complement** over `ℝ`. -/
theorem posDef_fromBlocks_iff_schurComplement₂₂ {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have := Fintype.ofFinite ι
  have heq : (fromBlocks A B Bᵀ D).submatrix (Equiv.sumComm κ ι) (Equiv.sumComm κ ι) =
      fromBlocks D Bᵀ Bᵀᵀ A := by ext (i | i) (j | j) <;> rfl
  have hiff : (fromBlocks A B Bᵀ D).PosDef ↔ (fromBlocks D Bᵀ Bᵀᵀ A).PosDef := by
    rw [← heq]
    refine ⟨fun h ↦ h.submatrix (Equiv.sumComm κ ι).injective, fun h ↦ ?_⟩
    have hsub := h.submatrix (Equiv.sumComm κ ι).symm.injective
    rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at hsub
  rw [hiff, posDef_fromBlocks_iff_schurComplement₁₁, transpose_transpose]
end SchurComplementPosDef

/-! ### 6. Concrete `Fin 2` Non-Vacuity Witnesses -/

section FinTwoWitnesses
private def rotFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1
private lemma hasDeriv_inv_two_sub_smul_one_fin2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ (2 - s)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (((2 - t)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Icc 0 1) t := by
  have hne : 2 - t ≠ 0 := by linarith [ht.2]
  have hd : HasDerivWithinAt (fun s : ℝ ↦ (2 - s)⁻¹) ((2 - t)⁻¹ ^ 2) (Icc 0 1) t := by
    refine (((hasDerivAt_id' t).const_sub (2 : ℝ)).inv hne).hasDerivWithinAt.congr_deriv ?_
    simp only [neg_neg]; field_simp [hne]
  open scoped Matrix.Norms.Elementwise in
  exact hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ by
    simpa using hd.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
private theorem continuousFiniteHorizonLQR_fin2_witness :
    let A := rotFin2; let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0; let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • 1
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    Nontrivial (Fin 2) ∧ A ≠ 0 ∧ P 0 ≠ P 1 ∧ IsMatrixDREOn A B Q R P 0 1 ∧ P 1 = F ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (P t).PosSemidef) ∧
      EqOn P (matrixDRESol A B Q R F 0 1) (Icc 0 1) ∧ ∃ xStar xSub : ℝ → Fin 2 → ℝ,
        xStar 0 = x₀ ∧ IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) 0 1 ∧ xSub 0 = x₀ ∧
        IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) xSub (fun _ _ ↦ 0) 0 1 ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) = (5 / 2 : ℝ) ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xSub (fun _ _ ↦ 0) = 5 ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) <
          lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xSub (fun _ _ ↦ 0) := by
  intro A B Q R F P x₀
  have hP_end : P 1 = F := by simp only [P, F]; norm_num
  have hP_dre : IsMatrixDREOn A B Q R P 0 1 := fun t ht ↦ by
    open scoped Matrix.Norms.Elementwise in
    refine (hasDeriv_inv_two_sub_smul_one_fin2 ht).congr_deriv ?_
    have h0 : -(Aᵀ * P t) - P t * A = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, rotFin2, P]
    rw [matrixDRERHS_def, h0, zero_add]; ext i j; simp [P, B, R, Q, sq]; ring
  let r : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then 2 * Real.cos t + Real.sin t else -2 * Real.sin t + Real.cos t
  let xStar : ℝ → Fin 2 → ℝ := fun t ↦ ((2 - t) / 2) • r t
  have hr_d : ∀ t : ℝ, HasDerivAt r (A *ᵥ r t) t := fun t ↦ hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · convert ((Real.hasDerivAt_cos t).const_mul 2).add (Real.hasDerivAt_sin t) using 1
      · ext; simp [r]
      · simp [A, rotFin2, r, mulVec, dotProduct]
    · convert ((Real.hasDerivAt_sin t).const_mul (-2)).add (Real.hasDerivAt_cos t) using 1
      · ext; simp [r]
      · simp [A, rotFin2, r, mulVec, dotProduct]; ring
  have hr_n : ∀ t : ℝ, r t ⬝ᵥ r t = 5 := fun t ↦ by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, r, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]; nlinarith [Real.sin_sq_add_cos_sq t]
  have hx₀ : xStar 0 = x₀ := by ext i; fin_cases i <;> simp [xStar, r, x₀]
  have hx_tr : IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) xStar
      (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) 0 1 := fun t ht ↦ by
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have hsc : HasDerivWithinAt (fun s : ℝ ↦ (2 - s) / 2) (-1 / 2 : ℝ) (Icc 0 1) t :=
      (((hasDerivAt_id' t).const_sub (2 : ℝ)).div_const (2 : ℝ)).hasDerivWithinAt.congr_deriv
        (by ring)
    refine (hsc.smul (hr_d t).hasDerivWithinAt).congr_deriv ?_; ext i
    simp only [xStar, lqrContinuousFeedback_def, B, R, P, inv_one, transpose_one, Matrix.one_mul,
      Matrix.mulVec_smul, one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h2t]
  have hcs : lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xStar
      (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) = (5 / 2 : ℝ) := by
    rw [lqrContinuousCost_feedback_eq zero_le_one continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ ↦ isSymm_zero) (fun _ _ ↦ PosDef.one)
      isSymm_one hP_dre hP_end hx₀ hx_tr]
    simp [P, dotProduct, mulVec, Fin.sum_univ_two, x₀]; norm_num
  have hcb : lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 r (fun _ _ ↦ 0) = 5 := by
    rw [lqrContinuousCost_def]; simp [F, Q, R, hr_n 1]
  exact ⟨inferInstance, fun h ↦ by simpa [A, rotFin2] using congr_fun₂ h 0 1,
    fun h ↦ by have h00 := congr_fun₂ h 0 0; norm_num [P] at h00,
    hP_dre, hP_end, fun t ht ↦ PosSemidef.one.smul (inv_nonneg.mpr (by linarith [ht.2])),
    eqOn_matrixDRESol zero_le_one PosSemidef.zero PosDef.one PosDef.one.posSemidef hP_end hP_dre,
    xStar, r, hx₀, hx_tr, by ext i; fin_cases i <;> simp [r, x₀],
    fun t _ ↦ by convert (hr_d t).hasDerivWithinAt using 1; ext i; simp [B], hcs, hcb,
    by linarith⟩
private theorem posDef_fromBlocks_fin2_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1; let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D_pos : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D_bad : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    Nontrivial (Fin 2) ∧ (fromBlocks A B Bᵀ D_pos).PosDef ∧
      ¬ (fromBlocks A B Bᵀ D_bad).PosDef := by
  intro A B D_pos D_bad
  have hA : A.PosDef := PosDef.one.smul (by norm_num)
  have hAi : A⁻¹ = (1 / 2 : ℝ) • 1 :=
    inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
  have hS1 : (D_pos - Bᵀ * A⁻¹ * B).PosDef := by
    rw [show D_pos - Bᵀ * A⁻¹ * B = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [hAi]; ext i j; fin_cases i <;> fin_cases j <;> simp [D_pos, B] <;> norm_num]
    exact PosDef.one.smul (by norm_num)
  have hS2 : ¬ (D_bad - Bᵀ * A⁻¹ * B).PosDef := by
    rw [show D_bad - Bᵀ * A⁻¹ * B = 0 by
      rw [hAi]; ext i j; fin_cases i <;> fin_cases j <;> simp [D_bad, B]]
    exact fun h0 ↦ (h0.diag_pos (i := (0 : Fin 2))).ne' rfl
  exact ⟨inferInstance, posDef_fromBlocks_iff_schurComplement₁₁.mpr ⟨hA, hS1⟩,
    fun hb ↦ hS2 (posDef_fromBlocks_iff_schurComplement₁₁.mp hb).2⟩
private theorem backwardSylvester_fin2_witness :
    let A := rotFin2; let B : Matrix (Fin 2) (Fin 2) ℝ := 1; let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • 1
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ -P t
    Nontrivial (Fin 2) ∧ IsBackwardSylvesterOn A Q B K P 0 1 ∧
      EqOn P (backwardSylvesterSol A Q B K F 0 1) (Icc 0 1) ∧
      EqOn P (matrixDRESol A B Q R F 0 1) (Icc 0 1) := by
  intro A B Q R F P K
  have hP_end : P 1 = F := by simp only [P, F]; norm_num
  have hP_sylv : IsBackwardSylvesterOn A Q B K P 0 1 := fun t ht ↦ by
    open scoped Matrix.Norms.Elementwise in
    refine (hasDeriv_inv_two_sub_smul_one_fin2 ht).congr_deriv ?_
    have h0 : -(Aᵀ * P t) - P t * A = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, rotFin2, P]
    rw [show -(Aᵀ * P t) - P t * (A + B * K t) - Q = -(Aᵀ * P t) - P t * A + P t * P t by
      simp only [K, B, Q, Matrix.one_mul, Matrix.mul_add, Matrix.mul_neg, sub_zero]; abel,
      h0, zero_add]; ext i j; simp [P, sq]; ring
  exact ⟨inferInstance, hP_sylv,
    eqOn_backwardSylvesterSol zero_le_one hP_sylv.continuousOn.neg hP_end hP_sylv,
    eqOn_matrixDRESol_of_isBackwardSylvesterOn zero_le_one PosSemidef.zero PosDef.one
      PosDef.one.posSemidef hP_sylv (fun t _ ↦ by simp [B, R, K]) hP_end⟩
private theorem harmonicOscillator_lqr_fin2_witness :
    let A := rotFin2
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1; let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let P := matrixDRESol A B Q R 0 0 1
    Q.PosSemidef ∧ ¬ Q.PosDef ∧ IsObservable A Q ∧ (P 0).PosDef ∧ 0 < x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
      ∃ xStar : ℝ → Fin 2 → ℝ, xStar 0 = x₀ ∧ IsControlledStateTrajectoryOn (fun _ ↦ A)
          (fun _ ↦ B) xStar (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) 0 1 ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) 0 0 1 xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  intro A B Q R x₀ P
  have hQ_psd : Q.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun v ↦ by
      rw [star_trivial, show v ⬝ᵥ (Q *ᵥ v) = (v 0) ^ 2 by
        simp [Q, dotProduct, mulVec, Fin.sum_univ_two, sq]]; exact sq_nonneg _⟩
  have hQ_not_pd : ¬ Q.PosDef := fun hpd ↦ by
    have hp : 0 < (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ⬝ᵥ
        (Q *ᵥ fun i ↦ if i = 1 then 1 else 0) := by
      simpa only [star_trivial] using
        hpd.dotProduct_mulVec_pos fun h ↦ by simpa using congrFun h 1
    simp [Q, dotProduct, mulVec] at hp
  have hobs : IsObservable A Q := isObservable_iff_forall_eq_zero.mpr fun v hv ↦ by
    have hv0 : v 0 = 0 := by
      simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using congrFun (hv 0) 0
    have hv1 : v 1 = 0 := by
      simpa [Q, A, rotFin2, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (hv 1) 0
    ext i; fin_cases i <;> assumption
  have hP0_pd : (P 0).PosDef :=
    posDef_matrixDRESol_of_isObservable hQ_psd hobs PosDef.one PosSemidef.zero ⟨le_rfl, zero_lt_one⟩
  have hcost_pos : 0 < x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
    simpa only [star_trivial] using
      hP0_pd.dotProduct_mulVec_pos fun h ↦ by simpa [x₀] using congrFun h 0
  obtain ⟨xStar, hx0, hx_traj, -, _⟩ := existsUnique_lqrClosedLoopTrajectoryOn zero_le_one
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef))
    (continuousOn_matrixDRESol (B := B) zero_le_one hQ_psd PosDef.one PosSemidef.zero) x₀
  exact ⟨hQ_psd, hQ_not_pd, hobs, hP0_pd, hcost_pos, xStar, hx0, hx_traj,
    lqrContinuousCost_feedback_eq zero_le_one continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ ↦ hQ_psd.isHermitian.isSymm)
      (fun _ _ ↦ PosDef.one) isSymm_zero
      (isMatrixDREOn_matrixDRESol zero_le_one hQ_psd PosDef.one PosSemidef.zero)
      matrixDRESol_end hx0 hx_traj⟩
private theorem unobservable_dre_fin2_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0; let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    matrixDRESol Z I₂ Z I₂ Z 0 1 0 = 0 ∧ ¬ (matrixDRESol Z I₂ Z I₂ Z 0 1 0).PosDef := by
  intro Z I₂
  have h0 : matrixDRESol Z I₂ Z I₂ Z 0 1 0 = 0 := (eqOn_matrixDRESol zero_le_one PosSemidef.zero
    PosDef.one PosSemidef.zero rfl (fun t _ ↦ by
      rw [show matrixDRERHS Z I₂ I₂⁻¹ Z (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
        rw [matrixDRERHS_def]; simp [Z]]
      exact hasDerivWithinAt_pi.mpr fun _ ↦ hasDerivWithinAt_pi.mpr fun _ ↦
        hasDerivWithinAt_const t (Icc 0 1) (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).symm
  exact ⟨h0, fun hpd ↦ by rw [h0] at hpd; exact (hpd.diag_pos (i := (0 : Fin 2))).ne' rfl⟩
end FinTwoWitnesses
end Matrix
