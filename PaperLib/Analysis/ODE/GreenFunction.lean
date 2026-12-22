module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.Analysis.ODE.LinearScalar

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Higher-Order Linear ODE Wronskians and Green's Functions

Wronskian numerator determinants over `Real.smoothWronskianMatrix` / `Real.smoothWronskian`,
companion-matrix Cauchy uniqueness, retarded and advanced Green's functions, and
variation-of-parameters particular solutions for `d`-th order scalar linear ODEs
`L_d(y)(x) = ∑ k : Fin (d + 1), a k x * y^{(k)}(x) = ρ(x)` with `[NeZero d]`.

## Main declarations

* **Wronskian Numerator & Matrix Transformations**: `ODE.wronskianNumeratorMatrix`,
  `ODE.wronskianNumerator`, `ODE.wronskianNumerator_self_eq_zero_of_two_le`,
  `ODE.smoothWronskianMatrix_mul_matrix`, `ODE.smoothWronskian_mul_matrix`,
  `ODE.wronskianNumeratorMatrix_mul_matrix`, `ODE.wronskianNumerator_mul_matrix`,
  `ODE.wronskianNumerator_div_smoothWronskian_mul_matrix`, `ODE.nthOrderCompanionMatrix`,
  `ODE.hasDerivAt_smoothWronskianMatrix`,
  `ODE.eq_zero_of_isNthOrderLinearSol_of_iteratedDeriv_eq_zero`,
  `ODE.smoothWronskian_ne_zero_of_linearIndependent`,
  `ODE.wronskianNumerator_div_smoothWronskian_invariant`.
* **Retarded & Advanced Green's Functions**: `ODE.retardedGreen`, `ODE.advancedGreen`,
  `ODE.retardedGreen_of_lt`, `ODE.retardedGreen_of_le`, `ODE.advancedGreen_of_gt`,
  `ODE.advancedGreen_of_le`, `ODE.wronskianNumerator_div_smoothWronskian_eq_sum`,
  `ODE.isNthOrderLinearSolOn_Ioi_retardedGreen`, `ODE.isNthOrderLinearSolOn_Iio_advancedGreen`,
  `ODE.iteratedDerivWithin_Ici_retardedGreen_of_lt`,
  `ODE.iteratedDerivWithin_Ici_retardedGreen_pred`,
  `ODE.iteratedDerivWithin_Iic_advancedGreen_of_lt`,
  `ODE.iteratedDerivWithin_Iic_advancedGreen_pred`, `ODE.continuousAt_retardedGreen`,
  `ODE.continuousAt_advancedGreen`.
* **Green's Integral Particular Solution**: `ODE.greenParticular`,
  `ODE.greenParticular_eq_integral_cramer`, `ODE.contDiff_greenParticular`,
  `ODE.isNthOrderLinearSol_greenParticular`, `ODE.iteratedDeriv_greenParticular_eq_zero`,
  `ODE.eq_greenParticular_of_isNthOrderLinearSol`, `ODE.greenParticular_invariant`.
* **Witnesses**: `ODE.expHyperbolic_wronskian_witness`, `ODE.expHyperbolic_greenParticular_witness`,
  `ODE.wronskian_dependent_zero_witness`, `ODE.not_continuousAt_retardedGreen_one_witness`.

## References

* S. R. Mane, *Solutions of inhomogeneous linear difference equations using Green's functions*,
  arXiv:2503.19231 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace ODE

/-! ### 1. Wronskian Numerator Determinant and Companion Reduction -/

section WronskianDefs

/-- The **Wronskian numerator matrix**, obtained from `Real.smoothWronskianMatrix Y ξ` by replacing
its final row `d - 1` with `fun j ↦ Y j x`. -/
noncomputable def wronskianNumeratorMatrix (d : ℕ) [NeZero d] (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Real.smoothWronskianMatrix Y ξ).updateRow ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
    (fun j ↦ Y j x)

theorem wronskianNumeratorMatrix_def (d : ℕ) [NeZero d] (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) :
    wronskianNumeratorMatrix d Y x ξ =
      (Real.smoothWronskianMatrix Y ξ).updateRow ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
        (fun j ↦ Y j x) := rfl

@[simp, grind =] theorem wronskianNumeratorMatrix_apply_last (d : ℕ) [NeZero d]
    (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) (j : Fin d) :
    wronskianNumeratorMatrix d Y x ξ ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ j = Y j x := by
  simp [wronskianNumeratorMatrix_def]

/-- Entry evaluation of `ODE.wronskianNumeratorMatrix` off the final row `d - 1`. -/
theorem wronskianNumeratorMatrix_apply_of_ne {d : ℕ} [NeZero d] (Y : Fin d → ℝ → ℝ)
    (x ξ : ℝ) {i : Fin d} (hi : i ≠ ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩) (j : Fin d) :
    wronskianNumeratorMatrix d Y x ξ i j = iteratedDeriv i (Y j) ξ := by
  simp [wronskianNumeratorMatrix_def, Matrix.updateRow_ne hi]

/-- The **Wronskian numerator determinant** `(wronskianNumeratorMatrix d Y x ξ).det`. -/
noncomputable def wronskianNumerator (d : ℕ) [NeZero d] (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) : ℝ :=
  (wronskianNumeratorMatrix d Y x ξ).det

theorem wronskianNumerator_def (d : ℕ) [NeZero d] (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) :
    wronskianNumerator d Y x ξ = (wronskianNumeratorMatrix d Y x ξ).det := rfl

@[simp, grind =] theorem wronskianNumerator_one (Y : Fin 1 → ℝ → ℝ) (x ξ : ℝ) :
    wronskianNumerator 1 Y x ξ = Y 0 x := by
  simp [wronskianNumerator_def, wronskianNumeratorMatrix_def]

/-- Explicit `2 × 2` formula for `ODE.wronskianNumerator 2 Y x ξ`. -/
theorem wronskianNumerator_two (Y : Fin 2 → ℝ → ℝ) (x ξ : ℝ) :
    wronskianNumerator 2 Y x ξ = Y 0 ξ * Y 1 x - Y 1 ξ * Y 0 x := by
  simp [wronskianNumerator_def, wronskianNumeratorMatrix_def, Matrix.det_fin_two]

/-- For `2 ≤ d`, the Wronskian numerator determinant vanishes along the diagonal `x = ξ`. -/
@[simp, grind =] theorem wronskianNumerator_self_eq_zero_of_two_le {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) : wronskianNumerator d Y ξ ξ = 0 := by
  let r₀ : Fin d := ⟨0, NeZero.pos d⟩; let r₁ : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
  have hne : r₀ ≠ r₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [r₀, r₁] at hv; omega
  refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
  rw [wronskianNumeratorMatrix_apply_of_ne Y ξ ξ hne j, wronskianNumeratorMatrix_apply_last]
  simp [r₀]

end WronskianDefs

section MatrixTransformation

private lemma contDiffAt_of_le {m n : ℕ} {f : ℝ → ℝ} {ξ : ℝ}
    (hf : ContDiffAt ℝ (n : ℕ) f ξ) (hmn : m ≤ n) : ContDiffAt ℝ (m : ℕ) f ξ :=
  hf.of_le (Nat.cast_le.mpr hmn)

private lemma iteratedDeriv_linearComb {d : ℕ} {Y : Fin d → ℝ → ℝ} {ξ : ℝ}
    (hY : ∀ k, ContDiffAt ℝ (d - 1 : ℕ) (Y k) ξ) (c : Fin d → ℝ) {i : ℕ} (hi : i ≤ d - 1) :
    iteratedDeriv i (fun t ↦ ∑ k : Fin d, c k * Y k t) ξ =
      ∑ k : Fin d, c k * iteratedDeriv i (Y k) ξ := by
  rw [iteratedDeriv_fun_sum fun k _ ↦ contDiffAt_const.mul (contDiffAt_of_le (hY k) hi)]
  exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_const_mul_field (c k) (Y k)

/-- Right-multiplying a `C^{d-1}` tuple `Y` by `M` multiplies `Real.smoothWronskianMatrix` on the
right. -/
theorem smoothWronskianMatrix_mul_matrix {d : ℕ} {Y : Fin d → ℝ → ℝ} {ξ : ℝ}
    (hY : ∀ k, ContDiffAt ℝ (d - 1 : ℕ) (Y k) ξ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Real.smoothWronskianMatrix (fun j t ↦ ∑ k, M k j * Y k t) ξ =
      Real.smoothWronskianMatrix Y ξ * M := by
  ext i j; simp only [Real.smoothWronskianMatrix_apply, Matrix.mul_apply]
  rw [iteratedDeriv_linearComb hY (fun k ↦ M k j) (Nat.le_pred_of_lt i.isLt)]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Right-multiplying a `C^{d-1}` tuple `Y` by `M` scales `Real.smoothWronskian` by `M.det`. -/
theorem smoothWronskian_mul_matrix {d : ℕ} {Y : Fin d → ℝ → ℝ} {ξ : ℝ}
    (hY : ∀ k, ContDiffAt ℝ (d - 1 : ℕ) (Y k) ξ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Real.smoothWronskian (fun j t ↦ ∑ k, M k j * Y k t) ξ =
      Real.smoothWronskian Y ξ * M.det := by
  rw [Real.smoothWronskian_def, smoothWronskianMatrix_mul_matrix hY M, Matrix.det_mul,
    Real.smoothWronskian_def]

/-- Right-multiplying a `C^{d-1}` tuple `Y` by `M` multiplies `wronskianNumeratorMatrix` on the
right by `M`. -/
theorem wronskianNumeratorMatrix_mul_matrix {d : ℕ} [NeZero d] {Y : Fin d → ℝ → ℝ}
    {x ξ : ℝ} (hY : ∀ k, ContDiffAt ℝ (d - 1 : ℕ) (Y k) ξ) (M : Matrix (Fin d) (Fin d) ℝ) :
    wronskianNumeratorMatrix d (fun j t ↦ ∑ k, M k j * Y k t) x ξ =
      wronskianNumeratorMatrix d Y x ξ * M := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hi : i = ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
  · subst hi; simp only [wronskianNumeratorMatrix_apply_last]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rw [wronskianNumeratorMatrix_apply_of_ne _ x ξ hi j,
      iteratedDeriv_linearComb hY (fun k ↦ M k j) (Nat.le_pred_of_lt i.isLt)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [wronskianNumeratorMatrix_apply_of_ne Y x ξ hi k, mul_comm]

/-- Right-multiplying a `C^{d-1}` tuple `Y` by `M` scales `wronskianNumerator` by `M.det`. -/
theorem wronskianNumerator_mul_matrix {d : ℕ} [NeZero d] {Y : Fin d → ℝ → ℝ}
    {x ξ : ℝ} (hY : ∀ k, ContDiffAt ℝ (d - 1 : ℕ) (Y k) ξ) (M : Matrix (Fin d) (Fin d) ℝ) :
    wronskianNumerator d (fun j t ↦ ∑ k, M k j * Y k t) x ξ =
      wronskianNumerator d Y x ξ * M.det := by
  rw [wronskianNumerator_def, wronskianNumeratorMatrix_mul_matrix hY M, Matrix.det_mul,
    wronskianNumerator_def]

/-- Invariance of `wronskianNumerator / Real.smoothWronskian` under any invertible constant matrix
`M`. -/
theorem wronskianNumerator_div_smoothWronskian_mul_matrix {d : ℕ} [NeZero d] {Y : Fin d → ℝ → ℝ}
    {x ξ : ℝ} (hY : ∀ k, ContDiffAt ℝ (d - 1 : ℕ) (Y k) ξ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    wronskianNumerator d (fun j t ↦ ∑ k, M k j * Y k t) x ξ /
        Real.smoothWronskian (fun j t ↦ ∑ k, M k j * Y k t) ξ =
      wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ := by
  rw [wronskianNumerator_mul_matrix hY M, smoothWronskian_mul_matrix hY M, mul_div_mul_right _ _ hM]

end MatrixTransformation

section CompanionAndUniqueness

/-- The `d × d` **companion matrix** of `∑ k : Fin (d + 1), a k x * y^{(k)}(x) = 0`. -/
noncomputable def nthOrderCompanionMatrix (d : ℕ) (a : Fin (d + 1) → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0)
    else -(a j.castSucc x / a (Fin.last d) x)

theorem nthOrderCompanionMatrix_def (d : ℕ) (a : Fin (d + 1) → ℝ → ℝ) (x : ℝ) :
    nthOrderCompanionMatrix d a x = Matrix.of fun i j ↦
      if i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0)
      else -(a j.castSucc x / a (Fin.last d) x) := rfl

@[simp, grind =] theorem nthOrderCompanionMatrix_apply (d : ℕ) (a : Fin (d + 1) → ℝ → ℝ)
    (x : ℝ) (i j : Fin d) : nthOrderCompanionMatrix d a x i j =
      if i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0)
      else -(a j.castSucc x / a (Fin.last d) x) := rfl

/-- Continuity of `ODE.nthOrderCompanionMatrix d a` when each `a k` is continuous and
`a (Fin.last d)` never vanishes. -/
theorem continuous_nthOrderCompanionMatrix {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) :
    Continuous (nthOrderCompanionMatrix d a) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hi : i.val + 1 < d
  · simp only [nthOrderCompanionMatrix_apply, hi, ↓reduceIte]; exact continuous_const
  · simp only [nthOrderCompanionMatrix_apply, hi, ↓reduceIte]
    exact ((ha j.castSucc).div (ha (Fin.last d)) had).neg

private lemma hasDerivAt_iteratedDeriv_of_contDiff {k d : ℕ} {y : ℝ → ℝ}
    (hk : k < d) (hy : ContDiff ℝ (d : ℕ) y) (x : ℝ) :
    HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y x) x := by
  simpa only [iteratedDeriv_succ] using
    ((hy.differentiable_iteratedDeriv k (Nat.cast_lt.mpr hk)) x).hasDerivAt

private lemma nthOrderCompanionMatrix_mulVec_jet {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    {y : ℝ → ℝ} {x : ℝ} (had : a (Fin.last d) x ≠ 0) (heq : nthOrderLinearOp d a y x = 0)
    (i : Fin d) :
    (nthOrderCompanionMatrix d a x *ᵥ (fun j : Fin d ↦ iteratedDeriv j y x)) i =
      iteratedDeriv (i.val + 1) y x := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val + 1 < d
  · simp only [nthOrderCompanionMatrix_apply, hi, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp
    · intro j _ hj; simp [show j.val ≠ i.val + 1 from fun h ↦ hj (Fin.ext h)]
    · simp
  · have hid : i.val + 1 = d := by omega
    rw [nthOrderLinearOp_apply, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hsolve : a (Fin.last d) x * iteratedDeriv d y x =
        -∑ j : Fin d, a j.castSucc x * iteratedDeriv j y x := by linear_combination heq
    have hlast : iteratedDeriv d y x =
        -∑ j : Fin d, (a j.castSucc x / a (Fin.last d) x) * iteratedDeriv j y x := by
      rw [← mul_div_cancel_left₀ (iteratedDeriv d y x) had, hsolve, neg_div, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [nthOrderCompanionMatrix_apply, hi, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
    rw [hid, hlast]

/-- The smooth Wronskian matrix `Z(x) = Real.smoothWronskianMatrix Y x` of `d` solutions of
`L_d(y) = 0` solves `Z'(x) = nthOrderCompanionMatrix d a x * Z(x)`. -/
theorem hasDerivAt_smoothWronskianMatrix {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    {Y : Fin d → ℝ → ℝ} {x : ℝ} (had : a (Fin.last d) x ≠ 0)
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) :
    HasDerivAt (Real.smoothWronskianMatrix Y)
      (nthOrderCompanionMatrix d a x * Real.smoothWronskianMatrix Y x) x := by
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  refine (hasDerivAt_iteratedDeriv_of_contDiff i.isLt (hY j).1 x).congr_deriv ?_
  simpa only [Matrix.mul_apply, Real.smoothWronskianMatrix_apply, Matrix.mulVec, dotProduct] using
    (nthOrderCompanionMatrix_mulVec_jet (d := d) had ((hY j).2 x) i).symm

private noncomputable def companionCLM (d : ℕ) (a : Fin (d + 1) → ℝ → ℝ) (x : ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (Matrix.mulVecLin (nthOrderCompanionMatrix d a x)).toContinuousLinearMap

private lemma continuous_companionCLM {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) :
    Continuous (companionCLM d a) :=
  ((LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).toContinuousLinearMap
      ).continuous.comp (continuous_nthOrderCompanionMatrix ha had)

/-- **Cauchy uniqueness for homogeneous `d`-th order linear ODEs**: if `y` is a `C^d` solution of
`L_d(y) = 0` whose derivatives up to order `d - 1` vanish at `x₀`, then `y` vanishes identically. -/
theorem eq_zero_of_isNthOrderLinearSol_of_iteratedDeriv_eq_zero {d : ℕ} [NeZero d]
    {a : Fin (d + 1) → ℝ → ℝ} (ha : ∀ k, Continuous (a k))
    (had : ∀ x, a (Fin.last d) x ≠ 0) {y : ℝ → ℝ} (hy : IsNthOrderLinearSol d a 0 y) {x₀ : ℝ}
    (hx₀ : ∀ k < d, iteratedDeriv k y x₀ = 0) (x : ℝ) : y x = 0 := by
  let w : ℝ → Fin d → ℝ := fun t i ↦ iteratedDeriv i y t
  have hw_deriv : ∀ t, HasDerivAt w (companionCLM d a t (w t)) t := fun t ↦
    hasDerivAt_pi.2 fun i ↦ (hasDerivAt_iteratedDeriv_of_contDiff i.isLt hy.1 t).congr_deriv
      (nthOrderCompanionMatrix_mulVec_jet (d := d) (had t) (hy.2 t) i).symm
  have hprop := TauCeti.eq_linearPropagator_apply (continuous_companionCLM ha had) hw_deriv x x₀
  rw [show w x₀ = 0 from funext fun i ↦ hx₀ i.val i.isLt, map_zero] at hprop
  simpa [w] using congrFun hprop ⟨0, NeZero.pos d⟩

/-- **Nonvanishing of the smooth Wronskian**: if each `a k` is continuous with `a (Fin.last d)`
nowhere zero and `Y : Fin d → ℝ → ℝ` is a linearly independent tuple of `C^d` solutions of
`L_d(y) = 0`, then `Real.smoothWronskian Y ξ ≠ 0` for all `ξ : ℝ`. -/
theorem smoothWronskian_ne_zero_of_linearIndependent {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y) (ξ : ℝ) :
    Real.smoothWronskian Y ξ ≠ 0 := by
  intro hW
  obtain ⟨c, hc_ne, hc_mul⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (by rwa [← Real.smoothWronskian_def])
  let y : ℝ → ℝ := ∑ j : Fin d, c j • Y j
  have hy_sol : IsNthOrderLinearSol d a 0 y :=
    (mem_nthOrderHomSolSubmodule_iff d a y).mp ((nthOrderHomSolSubmodule d a).sum_mem fun j _ ↦
      (nthOrderHomSolSubmodule d a).smul_mem (c j)
        ((mem_nthOrderHomSolSubmodule_iff d a _).mpr (hY j)))
  have hy_init : ∀ k < d, iteratedDeriv k y ξ = 0 := fun k hk ↦ by
    rw [show y = fun t ↦ ∑ j : Fin d, c j * Y j t from by ext t; simp [y],
      iteratedDeriv_linearComb (fun j ↦ contDiffAt_of_le (hY j).1.contDiffAt
        (Nat.sub_le d 1)) c (Nat.le_pred_of_lt hk)]
    simpa [Matrix.mulVec, dotProduct, Real.smoothWronskianMatrix_apply, mul_comm] using
      congrFun hc_mul ⟨k, hk⟩
  exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hlin) c
    (funext fun x ↦ eq_zero_of_isNthOrderLinearSol_of_iteratedDeriv_eq_zero ha had hy_sol
      hy_init x)))

/-- **Basis invariance of the Wronskian quotient**: any two `d`-tuples `Y, Y'` of `ℝ`-linearly
independent `C^d` solutions of `L_d(y) = 0` satisfy
`wronskianNumerator d Y' x ξ / Real.smoothWronskian Y' ξ =
wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ`. -/
theorem wronskianNumerator_div_smoothWronskian_invariant {d : ℕ} [NeZero d]
    {a : Fin (d + 1) → ℝ → ℝ} (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0)
    {Y Y' : Fin d → ℝ → ℝ} (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j))
    (hlin : LinearIndependent ℝ Y) (hY' : ∀ j, IsNthOrderLinearSol d a 0 (Y' j))
    (hlin' : LinearIndependent ℝ Y') (x ξ : ℝ) :
    wronskianNumerator d Y' x ξ / Real.smoothWronskian Y' ξ =
      wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ := by
  have hW := smoothWronskian_ne_zero_of_linearIndependent ha had hY hlin ξ
  have hW' := smoothWronskian_ne_zero_of_linearIndependent ha had hY' hlin' ξ
  let Z := Real.smoothWronskianMatrix Y ξ
  let Z' := Real.smoothWronskianMatrix Y' ξ
  let M := Z⁻¹ * Z'
  have hZ_det : Z.det ≠ 0 := by rwa [← Real.smoothWronskian_def]
  have hZ'_det : Z'.det ≠ 0 := by rwa [← Real.smoothWronskian_def]
  have hZM : Z * M = Z' := by
    simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ_det),
      Matrix.one_mul]
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hZ_det) hZ'_det
  have hU_eq : ∀ j, (fun t ↦ ∑ k : Fin d, M k j * Y k t) = Y' j := fun j ↦ by
    let Uj : ℝ → ℝ := ∑ k : Fin d, M k j • Y k
    have hUj_sol : IsNthOrderLinearSol d a 0 Uj :=
      (mem_nthOrderHomSolSubmodule_iff d a Uj).mp ((nthOrderHomSolSubmodule d a).sum_mem fun k _ ↦
        (nthOrderHomSolSubmodule d a).smul_mem (M k j)
          ((mem_nthOrderHomSolSubmodule_iff d a _).mpr (hY k)))
    have hdiff_sol : IsNthOrderLinearSol d a 0 (Y' j - Uj) :=
      (mem_nthOrderHomSolSubmodule_iff d a _).mp ((nthOrderHomSolSubmodule d a).sub_mem
        ((mem_nthOrderHomSolSubmodule_iff d a _).mpr (hY' j))
        ((mem_nthOrderHomSolSubmodule_iff d a _).mpr hUj_sol))
    have hdiff_init : ∀ k < d, iteratedDeriv k (Y' j - Uj) ξ = 0 := fun k hk ↦ by
      rw [iteratedDeriv_sub (contDiffAt_of_le (hY' j).1.contDiffAt hk.le)
          (contDiffAt_of_le hUj_sol.1.contDiffAt hk.le),
        show Uj = fun t ↦ ∑ m : Fin d, M m j * Y m t from by ext t; simp [Uj],
        iteratedDeriv_linearComb (fun m ↦ contDiffAt_of_le (hY m).1.contDiffAt
          (Nat.sub_le d 1)) (fun m ↦ M m j) (Nat.le_pred_of_lt hk)]
      have hZM_kj := congrFun (congrFun hZM ⟨k, hk⟩) j
      simp only [Z, Z', Matrix.mul_apply, Real.smoothWronskianMatrix_apply] at hZM_kj
      linarith [show ∑ m : Fin d, M m j * iteratedDeriv k (Y m) ξ =
        ∑ m : Fin d, iteratedDeriv k (Y m) ξ * M m j from
          Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]
    ext t; simpa [Uj] using (sub_eq_zero.mp
      (eq_zero_of_isNthOrderLinearSol_of_iteratedDeriv_eq_zero ha had hdiff_sol hdiff_init t)).symm
  rw [show Y' = fun j t ↦ ∑ k : Fin d, M k j * Y k t from funext fun j ↦ (hU_eq j).symm]
  exact wronskianNumerator_div_smoothWronskian_mul_matrix
    (fun k ↦ contDiffAt_of_le (hY k).1.contDiffAt (Nat.sub_le d 1)) hM_det

end CompanionAndUniqueness

/-! ### 2. Retarded and Advanced ODE Green's Functions -/

section GreenFunctions

/-- The **retarded (causal) Green's function**: `0` for `x < ξ` and
`(a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)` for `ξ ≤ x`. -/
noncomputable def retardedGreen (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (x ξ : ℝ) : ℝ :=
  if x < ξ then 0 else (a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)

theorem retardedGreen_def (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) :
    retardedGreen d a_d Y x ξ =
      if x < ξ then 0 else
        (a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ) := rfl

@[simp, grind =] theorem retardedGreen_of_lt {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : x < ξ) : retardedGreen d a_d Y x ξ = 0 := by
  simp [retardedGreen_def, h]

@[simp, grind =] theorem retardedGreen_of_le {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : ξ ≤ x) :
    retardedGreen d a_d Y x ξ =
      (a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ) := by
  simp [retardedGreen_def, not_lt.mpr h]

theorem retardedGreen_self_of_two_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) : retardedGreen d a_d Y ξ ξ = 0 := by simp [hd]

/-- The **advanced (anticausal) Green's function**: `0` for `ξ < x` and
`-((a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ))` for `x ≤ ξ`. -/
noncomputable def advancedGreen (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (x ξ : ℝ) : ℝ :=
  if ξ < x then 0 else -((a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ))

theorem advancedGreen_def (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (x ξ : ℝ) :
    advancedGreen d a_d Y x ξ =
      if ξ < x then 0 else
        -((a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)) := rfl

@[simp, grind =] theorem advancedGreen_of_gt {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : ξ < x) : advancedGreen d a_d Y x ξ = 0 := by
  simp [advancedGreen_def, h]

@[simp, grind =] theorem advancedGreen_of_le {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) {x ξ : ℝ} (h : x ≤ ξ) :
    advancedGreen d a_d Y x ξ =
      -((a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)) := by
  simp [advancedGreen_def, not_lt.mpr h]

theorem advancedGreen_self_of_two_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) : advancedGreen d a_d Y ξ ξ = 0 := by simp [hd]

/-- Basis invariance of `ODE.retardedGreen` across linearly independent `C^d` bases of `L_d = 0`.
-/
theorem retardedGreen_invariant {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y Y' : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y)
    (hY' : ∀ j, IsNthOrderLinearSol d a 0 (Y' j)) (hlin' : LinearIndependent ℝ Y')
    (a_d : ℝ → ℝ) (x ξ : ℝ) : retardedGreen d a_d Y' x ξ = retardedGreen d a_d Y x ξ := by
  rw [retardedGreen_def, retardedGreen_def,
    wronskianNumerator_div_smoothWronskian_invariant ha had hY hlin hY' hlin' x ξ]

/-- Basis invariance of `ODE.advancedGreen` across linearly independent `C^d` bases of `L_d = 0`.
-/
theorem advancedGreen_invariant {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y Y' : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y)
    (hY' : ∀ j, IsNthOrderLinearSol d a 0 (Y' j)) (hlin' : LinearIndependent ℝ Y')
    (a_d : ℝ → ℝ) (x ξ : ℝ) : advancedGreen d a_d Y' x ξ = advancedGreen d a_d Y x ξ := by
  rw [advancedGreen_def, advancedGreen_def,
    wronskianNumerator_div_smoothWronskian_invariant ha had hY hlin hY' hlin' x ξ]

/-- Cramer expansion of `wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ` when
`Real.smoothWronskian Y ξ ≠ 0`. -/
theorem wronskianNumerator_div_smoothWronskian_eq_sum {d : ℕ} [NeZero d] (Y : Fin d → ℝ → ℝ)
    {ξ : ℝ} (hW : Real.smoothWronskian Y ξ ≠ 0) (x : ℝ) :
    wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ =
      ∑ j : Fin d, Y j x *
        (Real.smoothWronskianMatrix Y ξ)⁻¹ j ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
  let Z := Real.smoothWronskianMatrix Y ξ
  let A := wronskianNumeratorMatrix d Y x ξ
  have hZ_det : Z.det ≠ 0 := by rwa [← Real.smoothWronskian_def]
  have hZZinv : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ_det)
  have hrow_eq : ∀ i : Fin d, i ≠ lastIdx → ∀ k : Fin d, (A * Z⁻¹) i k = (Z * Z⁻¹) i k :=
    fun i hi k ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [A, Z]
        rw [wronskianNumeratorMatrix_apply_of_ne Y x ξ hi j, Real.smoothWronskianMatrix_apply]
  have hlt : (A * Z⁻¹).IsLowerTriangular := fun i k hik ↦ by
    have hik' : i < k := OrderDual.toDual_lt_toDual.mp hik
    have hi_ne : i ≠ lastIdx := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [lastIdx] at hv; have := k.isLt; omega
    rw [hrow_eq i hi_ne k, hZZinv, Matrix.one_apply_ne hik'.ne]
  have hdet_prod : (A * Z⁻¹).det = (A * Z⁻¹) lastIdx lastIdx := by
    rw [Matrix.det_of_isLowerTriangular (A * Z⁻¹) hlt]
    exact Finset.prod_eq_single lastIdx (fun i _ hi ↦ by
      rw [hrow_eq i hi i, hZZinv, Matrix.one_apply_eq]) (by simp)
  have hdet_lhs : (A * Z⁻¹).det = wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv,
      wronskianNumerator_def, Real.smoothWronskian_def]
  rw [← hdet_lhs, hdet_prod, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    dsimp only [A, Z]; rw [wronskianNumeratorMatrix_apply_last]

private lemma det_updateRow_sum_basis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin d)
    (v : Fin d → ℝ) :
    (A.updateRow r v).det = ∑ j : Fin d, (A.updateRow r (Pi.single j 1)).det * v j := by
  have hv : ∀ s : Finset (Fin d),
      (A.updateRow r (∑ j ∈ s, v j • Pi.single (M := fun _ ↦ ℝ) j 1)).det =
        ∑ j ∈ s, (A.updateRow r (Pi.single (M := fun _ ↦ ℝ) j 1)).det * v j := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty,
        show (0 : Fin d → ℝ) = (0 : ℝ) • (0 : Fin d → ℝ) from by simp,
        Matrix.det_updateRow_smul, zero_mul]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih, mul_comm (v j)]
  have hsum : v = ∑ j : Fin d, v j • Pi.single (M := fun _ ↦ ℝ) j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum]; exact hv Finset.univ

private noncomputable def greenRawKernel (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (ξ x : ℝ) : ℝ :=
  (a_d ξ)⁻¹ * (wronskianNumerator d Y x ξ / Real.smoothWronskian Y ξ)

private lemma greenRawKernel_eq_cofactor_sum {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ξ x : ℝ) :
    greenRawKernel d a_d Y ξ x =
      ((a_d ξ)⁻¹ / Real.smoothWronskian Y ξ) * ∑ j : Fin d,
        ((Real.smoothWronskianMatrix Y ξ).updateRow
          ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ (Pi.single j 1)).det * Y j x := by
  rw [greenRawKernel, wronskianNumerator_def, wronskianNumeratorMatrix_def,
    det_updateRow_sum_basis]; ring

private lemma isNthOrderLinearSol_greenRawKernel {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (ξ : ℝ) :
    IsNthOrderLinearSol d a 0 (greenRawKernel d (a (Fin.last d)) Y ξ) := by
  let c : Fin d → ℝ := fun j ↦ ((a (Fin.last d) ξ)⁻¹ / Real.smoothWronskian Y ξ) *
    ((Real.smoothWronskianMatrix Y ξ).updateRow
      ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ (Pi.single j 1)).det
  rw [show greenRawKernel d (a (Fin.last d)) Y ξ = ∑ j : Fin d, c j • Y j from by
      ext x; rw [greenRawKernel_eq_cofactor_sum, Finset.mul_sum]; simp [c, mul_assoc],
    ← mem_nthOrderHomSolSubmodule_iff]
  exact (nthOrderHomSolSubmodule d a).sum_mem fun j _ ↦
    (nthOrderHomSolSubmodule d a).smul_mem (c j)
      ((mem_nthOrderHomSolSubmodule_iff d a _).mpr (hY j))

private lemma isNthOrderLinearSolOn_of_eventuallyEq {d : ℕ} {a : Fin (d + 1) → ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ} (hfg : ∀ x ∈ s, f x = g x)
    (hg : IsNthOrderLinearSol d a 0 g) : IsNthOrderLinearSolOn d a 0 s f := by
  have hev : ∀ x ∈ s, f =ᶠ[𝓝 x] g := fun x hx ↦
    eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ hfg y hy
  refine ⟨fun x hx ↦ hg.1.contDiffAt.congr_of_eventuallyEq (hev x hx), fun x hx ↦ ?_⟩
  rw [show nthOrderLinearOp d a f x = nthOrderLinearOp d a g x from by
    simp only [nthOrderLinearOp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hev x hx).iteratedDeriv_eq k], hg.2 x]

/-- For `x > ξ`, `x ↦ retardedGreen d (a (Fin.last d)) Y x ξ` solves `L_d(y) = 0` on
`Set.Ioi ξ`. -/
theorem isNthOrderLinearSolOn_Ioi_retardedGreen {d : ℕ} [NeZero d]
    {a : Fin (d + 1) → ℝ → ℝ} {Y : Fin d → ℝ → ℝ} (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j))
    (ξ : ℝ) :
    IsNthOrderLinearSolOn d a 0 (Set.Ioi ξ) (fun x ↦ retardedGreen d (a (Fin.last d)) Y x ξ) :=
  isNthOrderLinearSolOn_of_eventuallyEq isOpen_Ioi
    (fun _ hx ↦ retardedGreen_of_le _ _ (Set.mem_Ioi.mp hx).le)
    (isNthOrderLinearSol_greenRawKernel hY ξ)

/-- For `x < ξ`, `x ↦ retardedGreen d (a (Fin.last d)) Y x ξ` solves `L_d(y) = 0` on
`Set.Iio ξ`. -/
theorem isNthOrderLinearSolOn_Iio_retardedGreen {d : ℕ} [NeZero d]
    (a : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) :
    IsNthOrderLinearSolOn d a 0 (Set.Iio ξ) (fun x ↦ retardedGreen d (a (Fin.last d)) Y x ξ) :=
  isNthOrderLinearSolOn_of_eventuallyEq isOpen_Iio
    (fun _ hx ↦ retardedGreen_of_lt _ _ (Set.mem_Iio.mp hx))
    ⟨contDiff_const, fun t ↦ nthOrderLinearOp_zero_fun a t⟩

/-- For `x < ξ`, `x ↦ advancedGreen d (a (Fin.last d)) Y x ξ` solves `L_d(y) = 0` on
`Set.Iio ξ`. -/
theorem isNthOrderLinearSolOn_Iio_advancedGreen {d : ℕ} [NeZero d]
    {a : Fin (d + 1) → ℝ → ℝ} {Y : Fin d → ℝ → ℝ} (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j))
    (ξ : ℝ) :
    IsNthOrderLinearSolOn d a 0 (Set.Iio ξ) (fun x ↦ advancedGreen d (a (Fin.last d)) Y x ξ) :=
  isNthOrderLinearSolOn_of_eventuallyEq isOpen_Iio
    (fun x hx ↦ by rw [advancedGreen_of_le _ _ (Set.mem_Iio.mp hx).le]; rfl)
    ((mem_nthOrderHomSolSubmodule_iff d a _).mp ((nthOrderHomSolSubmodule d a).neg_mem
      ((mem_nthOrderHomSolSubmodule_iff d a _).mpr (isNthOrderLinearSol_greenRawKernel hY ξ))))

/-- For `x > ξ`, `x ↦ advancedGreen d (a (Fin.last d)) Y x ξ` solves `L_d(y) = 0` on
`Set.Ioi ξ`. -/
theorem isNthOrderLinearSolOn_Ioi_advancedGreen {d : ℕ} [NeZero d]
    (a : Fin (d + 1) → ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) :
    IsNthOrderLinearSolOn d a 0 (Set.Ioi ξ) (fun x ↦ advancedGreen d (a (Fin.last d)) Y x ξ) :=
  isNthOrderLinearSolOn_of_eventuallyEq isOpen_Ioi
    (fun _ hx ↦ advancedGreen_of_gt _ _ (Set.mem_Ioi.mp hx))
    ⟨contDiff_const, fun t ↦ nthOrderLinearOp_zero_fun a t⟩

private lemma iteratedDeriv_wronskianNumerator_self {d : ℕ} [NeZero d] {Y : Fin d → ℝ → ℝ}
    {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ) {k : ℕ} (hk : k < d) :
    iteratedDeriv k (fun x ↦ wronskianNumerator d Y x ξ) ξ =
      ((Real.smoothWronskianMatrix Y ξ).updateRow ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
        (fun j ↦ iteratedDeriv k (Y j) ξ)).det := by
  let c : Fin d → ℝ := fun j ↦ ((Real.smoothWronskianMatrix Y ξ).updateRow
    ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ (Pi.single j 1)).det
  have hlin : (fun x ↦ wronskianNumerator d Y x ξ) = fun x ↦ ∑ j : Fin d, c j * Y j x := by
    ext x; rw [wronskianNumerator_def, wronskianNumeratorMatrix_def, det_updateRow_sum_basis]
  rw [hlin, iteratedDeriv_linearComb hY c (Nat.le_pred_of_lt hk), det_updateRow_sum_basis]

private lemma greenRawKernel_eq_mul {d : ℕ} [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) :
    greenRawKernel d a_d Y ξ =
      fun x ↦ ((a_d ξ)⁻¹ / Real.smoothWronskian Y ξ) * wronskianNumerator d Y x ξ :=
  funext fun x ↦ by simp [greenRawKernel, div_eq_mul_inv]; ring

private lemma iteratedDeriv_greenRawKernel_of_lt {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ)
    {k : ℕ} (hk : k < d - 1) : iteratedDeriv k (greenRawKernel d a_d Y ξ) ξ = 0 := by
  have hk_d : k < d := lt_of_lt_of_le hk (Nat.sub_le d 1)
  have hdet0 : iteratedDeriv k (fun x ↦ wronskianNumerator d Y x ξ) ξ = 0 := by
    rw [iteratedDeriv_wronskianNumerator_self hY hk_d]
    let rk : Fin d := ⟨k, hk_d⟩; let rl : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
    have hne : rk ≠ rl := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [rk, rl] at hv; omega
    exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by
      rw [Matrix.updateRow_ne hne, Matrix.updateRow_self, Real.smoothWronskianMatrix_apply])
  rw [greenRawKernel_eq_mul, iteratedDeriv_const_mul_field, hdet0, mul_zero]

private lemma iteratedDeriv_greenRawKernel_pred {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ)
    (hW : Real.smoothWronskian Y ξ ≠ 0) :
    iteratedDeriv (d - 1) (greenRawKernel d a_d Y ξ) ξ = (a_d ξ)⁻¹ := by
  have hd_pos : d - 1 < d := Nat.sub_lt (NeZero.pos d) one_pos
  have hmat : (Real.smoothWronskianMatrix Y ξ).updateRow ⟨d - 1, hd_pos⟩
      (fun j ↦ iteratedDeriv (d - 1) (Y j) ξ) = Real.smoothWronskianMatrix Y ξ := by
    ext i j; by_cases hi : i = ⟨d - 1, hd_pos⟩ <;> simp [hi, Matrix.updateRow_ne]
  rw [greenRawKernel_eq_mul, iteratedDeriv_const_mul_field,
    iteratedDeriv_wronskianNumerator_self hY hd_pos, hmat, ← Real.smoothWronskian_def,
    div_mul_cancel₀ _ hW]

private lemma contDiffAt_greenRawKernel {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ) :
    ContDiffAt ℝ (d - 1 : ℕ) (greenRawKernel d a_d Y ξ) ξ := by
  rw [show greenRawKernel d a_d Y ξ = fun x ↦ ((a_d ξ)⁻¹ / Real.smoothWronskian Y ξ) * ∑ j : Fin d,
      ((Real.smoothWronskianMatrix Y ξ).updateRow ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
        (Pi.single j 1)).det * Y j x from funext (greenRawKernel_eq_cofactor_sum a_d Y ξ)]
  exact contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hY j))

private lemma iteratedDerivWithin_eq_zero_of_eqOn {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {ξ : ℝ} (hξ : ξ ∈ s) (hf : Set.EqOn f (fun _ ↦ 0) s) (k : ℕ) :
    iteratedDerivWithin k f s ξ = 0 := by
  rw [iteratedDerivWithin_congr hf hξ, iteratedDerivWithin_eq_iteratedDeriv hs contDiffAt_const hξ,
    iteratedDeriv_const]; simp

/-- Right-sided iterated derivatives of `ODE.retardedGreen` at `ξ` vanish for `k < d - 1`. -/
theorem iteratedDerivWithin_Ici_retardedGreen_of_lt {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ)
    {k : ℕ} (hk : k < d - 1) :
    iteratedDerivWithin k (fun x ↦ retardedGreen d a_d Y x ξ) (Set.Ici ξ) ξ = 0 := by
  rw [iteratedDerivWithin_congr (s := Set.Ici ξ) (g := greenRawKernel d a_d Y ξ)
      (fun _ hx ↦ retardedGreen_of_le a_d Y (Set.mem_Ici.mp hx)) Set.self_mem_Ici,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici ξ)
      (contDiffAt_of_le (contDiffAt_greenRawKernel a_d hY) hk.le) Set.self_mem_Ici]
  exact iteratedDeriv_greenRawKernel_of_lt a_d hY hk

/-- Right-sided `(d - 1)`-th derivative value of `ODE.retardedGreen` at `ξ` is `(a_d ξ)⁻¹`. -/
theorem iteratedDerivWithin_Ici_retardedGreen_pred {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ)
    (hW : Real.smoothWronskian Y ξ ≠ 0) :
    iteratedDerivWithin (d - 1) (fun x ↦ retardedGreen d a_d Y x ξ) (Set.Ici ξ) ξ = (a_d ξ)⁻¹ := by
  rw [iteratedDerivWithin_congr (s := Set.Ici ξ) (g := greenRawKernel d a_d Y ξ)
      (fun _ hx ↦ retardedGreen_of_le a_d Y (Set.mem_Ici.mp hx)) Set.self_mem_Ici,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici ξ)
      (contDiffAt_greenRawKernel a_d hY) Set.self_mem_Ici]
  exact iteratedDeriv_greenRawKernel_pred a_d hY hW

/-- For `2 ≤ d`, all left-sided iterated derivatives of `ODE.retardedGreen` at `ξ` vanish. -/
theorem iteratedDerivWithin_Iic_retardedGreen_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) (k : ℕ) :
    iteratedDerivWithin k (fun x ↦ retardedGreen d a_d Y x ξ) (Set.Iic ξ) ξ = 0 :=
  iteratedDerivWithin_eq_zero_of_eqOn (uniqueDiffOn_Iic ξ) Set.self_mem_Iic (fun _ hx ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | heqx
    · exact retardedGreen_of_lt a_d Y hlt
    · subst heqx; exact retardedGreen_self_of_two_le hd a_d Y _) k

/-- Left-sided iterated derivatives of `ODE.advancedGreen` at `ξ` vanish for `k < d - 1`. -/
theorem iteratedDerivWithin_Iic_advancedGreen_of_lt {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ)
    {k : ℕ} (hk : k < d - 1) :
    iteratedDerivWithin k (fun x ↦ advancedGreen d a_d Y x ξ) (Set.Iic ξ) ξ = 0 := by
  rw [iteratedDerivWithin_congr (s := Set.Iic ξ) (g := fun x ↦ -greenRawKernel d a_d Y ξ x)
      (fun _ hx ↦ advancedGreen_of_le a_d Y (Set.mem_Iic.mp hx)) Set.self_mem_Iic,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic ξ)
      (contDiffAt_of_le (contDiffAt_greenRawKernel a_d hY) hk.le).neg Set.self_mem_Iic,
    iteratedDeriv_fun_neg, iteratedDeriv_greenRawKernel_of_lt a_d hY hk, neg_zero]

/-- Left-sided `(d - 1)`-th derivative value of `ODE.advancedGreen` at `ξ` is `-(a_d ξ)⁻¹`. -/
theorem iteratedDerivWithin_Iic_advancedGreen_pred {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContDiffAt ℝ (d - 1 : ℕ) (Y j) ξ)
    (hW : Real.smoothWronskian Y ξ ≠ 0) :
    iteratedDerivWithin (d - 1) (fun x ↦ advancedGreen d a_d Y x ξ) (Set.Iic ξ) ξ =
      -(a_d ξ)⁻¹ := by
  rw [iteratedDerivWithin_congr (s := Set.Iic ξ) (g := fun x ↦ -greenRawKernel d a_d Y ξ x)
      (fun _ hx ↦ advancedGreen_of_le a_d Y (Set.mem_Iic.mp hx)) Set.self_mem_Iic,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic ξ)
      (contDiffAt_greenRawKernel a_d hY).neg Set.self_mem_Iic,
    iteratedDeriv_fun_neg, iteratedDeriv_greenRawKernel_pred a_d hY hW]

/-- For `2 ≤ d`, all right-sided iterated derivatives of `ODE.advancedGreen` at `ξ` vanish. -/
theorem iteratedDerivWithin_Ici_advancedGreen_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ) (ξ : ℝ) (k : ℕ) :
    iteratedDerivWithin k (fun x ↦ advancedGreen d a_d Y x ξ) (Set.Ici ξ) ξ = 0 :=
  iteratedDerivWithin_eq_zero_of_eqOn (uniqueDiffOn_Ici ξ) Set.self_mem_Ici (fun _ hx ↦ by
    rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with hgt | heqx
    · exact advancedGreen_of_gt a_d Y hgt
    · subst heqx; exact advancedGreen_self_of_two_le hd a_d Y _) k

private lemma continuousAt_greenRawKernel {d : ℕ} [NeZero d] (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ x : ℝ} (hY : ∀ j, ContinuousAt (Y j) x) :
    ContinuousAt (greenRawKernel d a_d Y ξ) x := by
  rw [show greenRawKernel d a_d Y ξ = fun t ↦ ((a_d ξ)⁻¹ / Real.smoothWronskian Y ξ) * ∑ j : Fin d,
      ((Real.smoothWronskianMatrix Y ξ).updateRow ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
        (Pi.single j 1)).det * Y j t from funext (greenRawKernel_eq_cofactor_sum a_d Y ξ)]
  exact continuousAt_const.mul
    (tendsto_finsetSum Finset.univ fun j _ ↦ continuousAt_const.mul (hY j))

/-- For `2 ≤ d`, `x ↦ retardedGreen d a_d Y x ξ` is continuous at `x = ξ`. -/
theorem continuousAt_retardedGreen {d : ℕ} [NeZero d] (hd : 2 ≤ d) (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContinuousAt (Y j) ξ) :
    ContinuousAt (fun x ↦ retardedGreen d a_d Y x ξ) ξ := by
  have hIic : ContinuousWithinAt (fun x ↦ retardedGreen d a_d Y x ξ) (Set.Iic ξ) ξ := by
    refine continuousWithinAt_const.congr (fun x hx ↦ ?_) (retardedGreen_self_of_two_le hd a_d Y ξ)
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | heqx
    · exact retardedGreen_of_lt a_d Y hlt
    · subst heqx; exact retardedGreen_self_of_two_le hd a_d Y _
  have hIci : ContinuousWithinAt (fun x ↦ retardedGreen d a_d Y x ξ) (Set.Ici ξ) ξ :=
    (continuousAt_greenRawKernel (ξ := ξ) a_d hY).continuousWithinAt.congr
      (fun x hx ↦ retardedGreen_of_le a_d Y (Set.mem_Ici.mp hx)) (retardedGreen_of_le a_d Y le_rfl)
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]; exact hIic.union hIci

/-- For `2 ≤ d`, `x ↦ advancedGreen d a_d Y x ξ` is continuous at `x = ξ`. -/
theorem continuousAt_advancedGreen {d : ℕ} [NeZero d] (hd : 2 ≤ d) (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} {ξ : ℝ} (hY : ∀ j, ContinuousAt (Y j) ξ) :
    ContinuousAt (fun x ↦ advancedGreen d a_d Y x ξ) ξ := by
  have hIci : ContinuousWithinAt (fun x ↦ advancedGreen d a_d Y x ξ) (Set.Ici ξ) ξ := by
    refine continuousWithinAt_const.congr (fun x hx ↦ ?_) (advancedGreen_self_of_two_le hd a_d Y ξ)
    rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with hgt | heqx
    · exact advancedGreen_of_gt a_d Y hgt
    · subst heqx; exact advancedGreen_self_of_two_le hd a_d Y _
  have hIic : ContinuousWithinAt (fun x ↦ advancedGreen d a_d Y x ξ) (Set.Iic ξ) ξ :=
    (continuousAt_greenRawKernel (ξ := ξ) a_d hY).neg.continuousWithinAt.congr
      (fun x hx ↦ advancedGreen_of_le a_d Y (Set.mem_Iic.mp hx)) (advancedGreen_of_le a_d Y le_rfl)
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]; exact hIic.union hIci

/-- For `2 ≤ d` and continuous `Y`, `x ↦ retardedGreen d a_d Y x ξ` is globally continuous. -/
theorem continuous_retardedGreen {d : ℕ} [NeZero d] (hd : 2 ≤ d) (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, Continuous (Y j)) (ξ : ℝ) :
    Continuous (fun x ↦ retardedGreen d a_d Y x ξ) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x ξ with hlt | rfl | hgt
  · exact continuousAt_const.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun _ ht ↦ retardedGreen_of_lt a_d Y ht)
  · exact continuousAt_retardedGreen hd a_d (fun j ↦ (hY j).continuousAt)
  · exact (continuousAt_greenRawKernel (ξ := ξ) a_d
        fun j ↦ (hY j).continuousAt).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ ht ↦ by
        dsimp only; rw [retardedGreen_of_le a_d Y (Set.mem_Ioi.mp ht).le]; rfl)

/-- For `2 ≤ d` and continuous `Y`, `x ↦ advancedGreen d a_d Y x ξ` is globally continuous. -/
theorem continuous_advancedGreen {d : ℕ} [NeZero d] (hd : 2 ≤ d) (a_d : ℝ → ℝ)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, Continuous (Y j)) (ξ : ℝ) :
    Continuous (fun x ↦ advancedGreen d a_d Y x ξ) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x ξ with hlt | rfl | hgt
  · exact (continuousAt_greenRawKernel (ξ := ξ) a_d
        fun j ↦ (hY j).continuousAt).neg.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun _ ht ↦ by
        dsimp only; rw [advancedGreen_of_le a_d Y (Set.mem_Iio.mp ht).le]; rfl)
  · exact continuousAt_advancedGreen hd a_d (fun j ↦ (hY j).continuousAt)
  · exact continuousAt_const.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ ht ↦ advancedGreen_of_gt a_d Y ht)

end GreenFunctions

/-! ### 3. Variation-of-Parameters / Green's Integral Particular Solution -/

section GreenParticular

/-- The **variation-of-parameters / Green's integral particular solution** anchored at `x₀`:
`∫ ξ in x₀..x, retardedGreen d a_d Y x ξ * ρ ξ` for `x₀ ≤ x` and
`∫ ξ in x..x₀, advancedGreen d a_d Y x ξ * ρ ξ` for `x < x₀`. -/
noncomputable def greenParticular (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (ρ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  if x₀ ≤ x then ∫ ξ in x₀..x, retardedGreen d a_d Y x ξ * ρ ξ
  else ∫ ξ in x..x₀, advancedGreen d a_d Y x ξ * ρ ξ

theorem greenParticular_def (d : ℕ) [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (ρ : ℝ → ℝ) (x₀ x : ℝ) :
    greenParticular d a_d Y ρ x₀ x =
      if x₀ ≤ x then ∫ ξ in x₀..x, retardedGreen d a_d Y x ξ * ρ ξ
      else ∫ ξ in x..x₀, advancedGreen d a_d Y x ξ * ρ ξ := rfl

@[simp, grind =] theorem greenParticular_self (d : ℕ) [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ρ : ℝ → ℝ) (x₀ : ℝ) : greenParticular d a_d Y ρ x₀ x₀ = 0 := by
  simp [greenParticular_def]

/-- Evaluation of `ODE.greenParticular` in the forward regime `x₀ ≤ x`. -/
theorem greenParticular_of_le {d : ℕ} [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (ρ : ℝ → ℝ) {x₀ x : ℝ} (h : x₀ ≤ x) :
    greenParticular d a_d Y ρ x₀ x = ∫ ξ in x₀..x, retardedGreen d a_d Y x ξ * ρ ξ := by
  simp [greenParticular_def, h]

/-- Evaluation of `ODE.greenParticular` in the backward regime `x < x₀`. -/
theorem greenParticular_of_lt {d : ℕ} [NeZero d] (a_d : ℝ → ℝ) (Y : Fin d → ℝ → ℝ)
    (ρ : ℝ → ℝ) {x₀ x : ℝ} (h : x < x₀) :
    greenParticular d a_d Y ρ x₀ x = ∫ ξ in x..x₀, advancedGreen d a_d Y x ξ * ρ ξ := by
  simp [greenParticular_def, not_le.mpr h]

private noncomputable def greenCramerWeight (d : ℕ) [NeZero d] (a_d : ℝ → ℝ)
    (Y : Fin d → ℝ → ℝ) (ρ : ℝ → ℝ) (j : Fin d) (ξ : ℝ) : ℝ :=
  (a_d ξ)⁻¹ *
    (Real.smoothWronskianMatrix Y ξ)⁻¹ j ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ * ρ ξ

private lemma continuous_greenCramerWeight {d : ℕ} [NeZero d] {a_d : ℝ → ℝ}
    (ha_d : Continuous a_d) (had : ∀ x, a_d x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ContDiff ℝ (d : ℕ) (Y j)) (hW : ∀ ξ, Real.smoothWronskian Y ξ ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (j : Fin d) :
    Continuous (greenCramerWeight d a_d Y ρ j) := by
  change Continuous fun ξ ↦ (a_d ξ)⁻¹ *
    (Real.smoothWronskianMatrix Y ξ)⁻¹ j ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ * ρ ξ
  have hZ : Continuous (Real.smoothWronskianMatrix Y) := continuous_matrix fun i k ↦
    (hY k).continuous_iteratedDeriv i.val (Nat.cast_le.mpr i.isLt.le)
  have hZ_inv : Continuous (fun ξ ↦ (Real.smoothWronskianMatrix Y ξ)⁻¹) := by
    rw [show (fun ξ ↦ (Real.smoothWronskianMatrix Y ξ)⁻¹) =
        fun ξ ↦ (Real.smoothWronskian Y ξ)⁻¹ • (Real.smoothWronskianMatrix Y ξ).adjugate from by
      ext ξ; rw [Matrix.inv_def, Ring.inverse_eq_inv', Real.smoothWronskian_def]]
    exact ((hZ.matrix_det).inv₀ hW).smul hZ.matrix_adjugate
  exact ((ha_d.inv₀ had).mul ((continuous_apply ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩).comp
    ((continuous_apply j).comp hZ_inv))).mul hρ

/-- Cramer decomposition of `ODE.greenParticular` valid for all `x, x₀ : ℝ`. -/
theorem greenParticular_eq_integral_cramer {d : ℕ} [NeZero d] {a_d : ℝ → ℝ}
    (ha_d : Continuous a_d) (had : ∀ x, a_d x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ContDiff ℝ (d : ℕ) (Y j)) (hW : ∀ ξ, Real.smoothWronskian Y ξ ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ x : ℝ) :
    greenParticular d a_d Y ρ x₀ x =
      ∑ j : Fin d, Y j x *
        ∫ ξ in x₀..x, (a_d ξ)⁻¹ *
          (Real.smoothWronskianMatrix Y ξ)⁻¹ j ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ *
            ρ ξ := by
  have hint : ∀ j : Fin d, IntervalIntegrable (fun ξ ↦ Y j x * greenCramerWeight d a_d Y ρ j ξ)
      MeasureTheory.volume x₀ x := fun j ↦
    (continuous_const.mul (continuous_greenCramerWeight ha_d had hY hW hρ j)).intervalIntegrable
      x₀ x
  have hsum_int : ∫ ξ in x₀..x, ∑ j : Fin d, Y j x * greenCramerWeight d a_d Y ρ j ξ =
      ∑ j : Fin d, Y j x * ∫ ξ in x₀..x, greenCramerWeight d a_d Y ρ j ξ := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hraw : ∀ ξ : ℝ, greenRawKernel d a_d Y ξ x * ρ ξ =
      ∑ j : Fin d, Y j x * greenCramerWeight d a_d Y ρ j ξ := fun ξ ↦ by
    rw [greenRawKernel, wronskianNumerator_div_smoothWronskian_eq_sum Y (hW ξ) x, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [greenCramerWeight]; ring
  change greenParticular d a_d Y ρ x₀ x =
    ∑ j : Fin d, Y j x * ∫ ξ in x₀..x, greenCramerWeight d a_d Y ρ j ξ
  rw [← hsum_int]
  by_cases hx : x₀ ≤ x
  · rw [greenParticular_of_le a_d Y ρ hx]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hx] at hξ; rw [retardedGreen_of_le a_d Y hξ.2, ← hraw ξ, greenRawKernel]
  · have hlt : x < x₀ := not_le.mp hx
    rw [greenParticular_of_lt a_d Y ρ hlt, intervalIntegral.integral_symm x₀ x,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_ge hlt.le] at hξ
    rw [advancedGreen_of_le a_d Y hξ.1, ← hraw ξ, greenRawKernel]; ring

private lemma sum_iteratedDeriv_mul_greenCramerWeight {d : ℕ} [NeZero d] {a_d : ℝ → ℝ}
    {Y : Fin d → ℝ → ℝ} {ρ : ℝ → ℝ} {x : ℝ} (hW : Real.smoothWronskian Y x ≠ 0) (i : Fin d) :
    ∑ j : Fin d, iteratedDeriv i (Y j) x * greenCramerWeight d a_d Y ρ j x =
      if i.val + 1 = d then ρ x / a_d x else 0 := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
  let Z := Real.smoothWronskianMatrix Y x
  have hZ_det : Z.det ≠ 0 := by rwa [← Real.smoothWronskian_def]
  have hZZinv : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ_det)
  have hmul : ∑ j : Fin d, iteratedDeriv i (Y j) x * Z⁻¹ j lastIdx =
      (1 : Matrix (Fin d) (Fin d) ℝ) i lastIdx := by
    simpa only [Matrix.mul_apply, Z, Real.smoothWronskianMatrix_apply] using
      congrFun (congrFun hZZinv i) lastIdx
  rw [show ∑ j : Fin d, iteratedDeriv i (Y j) x * greenCramerWeight d a_d Y ρ j x =
      (ρ x * (a_d x)⁻¹) * ∑ j : Fin d, iteratedDeriv i (Y j) x * Z⁻¹ j lastIdx from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [greenCramerWeight, Z, lastIdx]; ring, hmul]
  by_cases hi : i.val + 1 = d
  · simp only [hi, ↓reduceIte]
    rw [show i = lastIdx from by ext; simp [lastIdx]; omega,
      Matrix.one_apply_eq, mul_one, div_eq_mul_inv]
  · simp only [hi, ↓reduceIte]
    have hne : i ≠ lastIdx := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [lastIdx] at hv; omega
    rw [Matrix.one_apply_ne hne, mul_zero]

private lemma greenParticular_iteratedDeriv_lt {d : ℕ} [NeZero d] {a_d : ℝ → ℝ}
    (ha_d : Continuous a_d) (had : ∀ x, a_d x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ContDiff ℝ (d : ℕ) (Y j)) (hW : ∀ ξ, Real.smoothWronskian Y ξ ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    ∀ k : ℕ, k < d → iteratedDeriv k (greenParticular d a_d Y ρ x₀) = fun x ↦
      ∑ j : Fin d, iteratedDeriv k (Y j) x * ∫ ξ in x₀..x, greenCramerWeight d a_d Y ρ j ξ := by
  let C : Fin d → ℝ → ℝ := fun j x ↦ ∫ ξ in x₀..x, greenCramerWeight d a_d Y ρ j ξ
  have hC_deriv : ∀ j x, HasDerivAt (C j) (greenCramerWeight d a_d Y ρ j x) x := fun j x ↦
    ((continuous_greenCramerWeight ha_d had hY hW hρ j).integral_hasStrictDerivAt x₀ x).hasDerivAt
  intro k hk; induction k with
  | zero => ext x; simpa [C, greenCramerWeight] using
      greenParticular_eq_integral_cramer ha_d had hY hW hρ x₀ x
  | succ k ih =>
    have hk_lt : k < d := Nat.lt_of_succ_lt hk
    ext x; rw [iteratedDeriv_succ, ih hk_lt]
    have hsum_deriv : HasDerivAt (fun t ↦ ∑ j : Fin d, iteratedDeriv k (Y j) t * C j t)
        (∑ j : Fin d, (iteratedDeriv (k + 1) (Y j) x * C j x +
          iteratedDeriv k (Y j) x * greenCramerWeight d a_d Y ρ j x)) x :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_iteratedDeriv_of_contDiff hk_lt (hY j) x).mul (hC_deriv j x)
    have hvanish : ∑ j : Fin d, iteratedDeriv k (Y j) x * greenCramerWeight d a_d Y ρ j x = 0 := by
      simpa [Nat.ne_of_lt hk] using sum_iteratedDeriv_mul_greenCramerWeight (hW x) ⟨k, hk_lt⟩
    rw [hsum_deriv.deriv, Finset.sum_add_distrib, hvanish, add_zero]

private lemma greenParticular_iteratedDeriv_last {d : ℕ} [NeZero d] {a_d : ℝ → ℝ}
    (ha_d : Continuous a_d) (had : ∀ x, a_d x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, ContDiff ℝ (d : ℕ) (Y j)) (hW : ∀ ξ, Real.smoothWronskian Y ξ ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    iteratedDeriv d (greenParticular d a_d Y ρ x₀) = fun x ↦
      (∑ j : Fin d, iteratedDeriv d (Y j) x *
        ∫ ξ in x₀..x, greenCramerWeight d a_d Y ρ j ξ) + ρ x / a_d x := by
  let C : Fin d → ℝ → ℝ := fun j x ↦ ∫ ξ in x₀..x, greenCramerWeight d a_d Y ρ j ξ
  have hd_pred : d - 1 < d := Nat.sub_lt (NeZero.pos d) one_pos
  have hd_succ : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  ext x
  rw [show iteratedDeriv d (greenParticular d a_d Y ρ x₀) x =
      deriv (iteratedDeriv (d - 1) (greenParticular d a_d Y ρ x₀)) x by
    rw [← iteratedDeriv_succ, hd_succ],
    greenParticular_iteratedDeriv_lt ha_d had hY hW hρ x₀ (d - 1) hd_pred]
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ j : Fin d, iteratedDeriv (d - 1) (Y j) t * C j t)
      (∑ j : Fin d, (iteratedDeriv d (Y j) x * C j x +
        iteratedDeriv (d - 1) (Y j) x * greenCramerWeight d a_d Y ρ j x)) x :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hdY := hasDerivAt_iteratedDeriv_of_contDiff hd_pred (hY j) x; rw [hd_succ] at hdY
      exact hdY.mul (((continuous_greenCramerWeight ha_d had hY hW hρ j).integral_hasStrictDerivAt
        x₀ x).hasDerivAt)
  have hlast : ∑ j : Fin d, iteratedDeriv (d - 1) (Y j) x *
      greenCramerWeight d a_d Y ρ j x = ρ x / a_d x := by
    simpa [hd_succ] using sum_iteratedDeriv_mul_greenCramerWeight (hW x) ⟨d - 1, hd_pred⟩
  rw [hsum_deriv.deriv, Finset.sum_add_distrib, hlast]

/-- Under continuous coefficients `a` with `a (Fin.last d)` everywhere nonzero, linearly
independent `C^d` homogeneous solutions `Y`, and continuous forcing `ρ`, `ODE.greenParticular`
is globally `C^d` on `ℝ`. -/
theorem contDiff_greenParticular {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    ContDiff ℝ d (greenParticular d (a (Fin.last d)) Y ρ x₀) := by
  have ha_d := ha (Fin.last d); have hYc : ∀ j, ContDiff ℝ (d : ℕ) (Y j) := fun j ↦ (hY j).1
  have hW := smoothWronskian_ne_zero_of_linearIndependent ha had hY hlin
  let C : Fin d → ℝ → ℝ := fun j x ↦ ∫ ξ in x₀..x, greenCramerWeight d (a (Fin.last d)) Y ρ j ξ
  have hC_diff : ∀ j : Fin d, Differentiable ℝ (C j) := fun j x ↦
    ((continuous_greenCramerWeight ha_d had hYc hW hρ j).integral_hasStrictDerivAt
      x₀ x).hasDerivAt.differentiableAt
  have hdiff_lt : ∀ m : ℕ, m < d →
      Differentiable ℝ (iteratedDeriv m (greenParticular d (a (Fin.last d)) Y ρ x₀)) :=
    fun m hm ↦ by
      rw [greenParticular_iteratedDeriv_lt ha_d had hYc hW hρ x₀ m hm]
      exact Differentiable.fun_sum fun j _ ↦
        ((hYc j).differentiable_iteratedDeriv m (Nat.cast_lt.mpr hm)).mul (hC_diff j)
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, hdiff_lt⟩
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact (hdiff_lt m hlt).continuous
  · rw [heq, greenParticular_iteratedDeriv_last ha_d had hYc hW hρ x₀]
    exact (continuous_finsetSum _ fun j _ ↦
      ((hYc j).continuous_iteratedDeriv d (le_refl _)).mul (hC_diff j).continuous).add
      (hρ.div ha_d had)

/-- All derivatives of `ODE.greenParticular ... x₀` of order `k < d` vanish at the anchor `x₀`. -/
theorem iteratedDeriv_greenParticular_eq_zero {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) {k : ℕ} (hk : k < d) :
    iteratedDeriv k (greenParticular d (a (Fin.last d)) Y ρ x₀) x₀ = 0 := by
  have hW := smoothWronskian_ne_zero_of_linearIndependent ha had hY hlin
  rw [greenParticular_iteratedDeriv_lt (ha (Fin.last d)) had (fun j ↦ (hY j).1) hW hρ x₀ k hk]
  simp

/-- **Variation-of-parameters existence theorem**: `ODE.greenParticular d (a (Fin.last d)) Y ρ x₀`
is a global `C^d` solution of the inhomogeneous `d`-th order linear ODE `L_d(y) = ρ`. -/
theorem isNthOrderLinearSol_greenParticular {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ : ℝ) :
    IsNthOrderLinearSol d a ρ (greenParticular d (a (Fin.last d)) Y ρ x₀) := by
  refine ⟨contDiff_greenParticular ha had hY hlin hρ x₀, fun x ↦ ?_⟩
  have ha_d := ha (Fin.last d); have hYc : ∀ j, ContDiff ℝ (d : ℕ) (Y j) := fun j ↦ (hY j).1
  have hW := smoothWronskian_ne_zero_of_linearIndependent ha had hY hlin
  let C : Fin d → ℝ → ℝ := fun j t ↦ ∫ ξ in x₀..t, greenCramerWeight d (a (Fin.last d)) Y ρ j ξ
  rw [nthOrderLinearOp_apply, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  have hlow : ∑ k : Fin d, a k.castSucc x *
      iteratedDeriv k.val (greenParticular d (a (Fin.last d)) Y ρ x₀) x =
      ∑ k : Fin d, a k.castSucc x * ∑ j : Fin d, iteratedDeriv k.val (Y j) x * C j x :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [greenParticular_iteratedDeriv_lt ha_d had hYc hW hρ x₀ k.val k.isLt]
  rw [hlow, greenParticular_iteratedDeriv_last ha_d had hYc hW hρ x₀, mul_add,
    mul_div_cancel₀ _ (had x)]
  have hsol_sum : ∑ j : Fin d, C j x * nthOrderLinearOp d a (Y j) x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp only [(hY j).2 x, Pi.zero_apply, mul_zero]
  have hrearrange :
      (∑ k : Fin d, a k.castSucc x * ∑ j : Fin d, iteratedDeriv k.val (Y j) x * C j x) +
        a (Fin.last d) x * ∑ j : Fin d, iteratedDeriv d (Y j) x * C j x =
      ∑ j : Fin d, C j x * nthOrderLinearOp d a (Y j) x := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nthOrderLinearOp_apply, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  linarith [hrearrange, hsol_sum]

/-- **Cauchy uniqueness for the Green particular solution**: any global `C^d` solution `y` of
`L_d(y) = ρ` whose derivatives of order `< d` vanish at `x₀` coincides identically with
`ODE.greenParticular d (a (Fin.last d)) Y ρ x₀`. -/
theorem eq_greenParticular_of_isNthOrderLinearSol {d : ℕ} [NeZero d]
    {a : Fin (d + 1) → ℝ → ℝ} (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0)
    {Y : Fin d → ℝ → ℝ} (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j))
    (hlin : LinearIndependent ℝ Y) {ρ y : ℝ → ℝ} (hρ : Continuous ρ)
    (hy : IsNthOrderLinearSol d a ρ y) {x₀ : ℝ} (hy₀ : ∀ k < d, iteratedDeriv k y x₀ = 0)
    (x : ℝ) : y x = greenParticular d (a (Fin.last d)) Y ρ x₀ x := by
  let u := greenParticular d (a (Fin.last d)) Y ρ x₀
  have hu_sol := isNthOrderLinearSol_greenParticular ha had hY hlin hρ x₀
  have hdiff_init : ∀ k < d, iteratedDeriv k (y - u) x₀ = 0 := fun k hk ↦ by
    rw [iteratedDeriv_sub (contDiffAt_of_le hy.1.contDiffAt hk.le)
        (contDiffAt_of_le hu_sol.1.contDiffAt hk.le), hy₀ k hk,
      iteratedDeriv_greenParticular_eq_zero ha had hY hlin hρ x₀ hk, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_isNthOrderLinearSol_of_iteratedDeriv_eq_zero ha had
    ((isNthOrderLinearSol_iff_sub_homogeneous hu_sol).mp hy) hdiff_init x)

/-- Basis invariance of `ODE.greenParticular` across linearly independent `C^d` bases of
`L_d = 0`. -/
theorem greenParticular_invariant {d : ℕ} [NeZero d] {a : Fin (d + 1) → ℝ → ℝ}
    (ha : ∀ k, Continuous (a k)) (had : ∀ x, a (Fin.last d) x ≠ 0) {Y Y' : Fin d → ℝ → ℝ}
    (hY : ∀ j, IsNthOrderLinearSol d a 0 (Y j)) (hlin : LinearIndependent ℝ Y)
    (hY' : ∀ j, IsNthOrderLinearSol d a 0 (Y' j)) (hlin' : LinearIndependent ℝ Y')
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x₀ x : ℝ) :
    greenParticular d (a (Fin.last d)) Y' ρ x₀ x =
      greenParticular d (a (Fin.last d)) Y ρ x₀ x :=
  eq_greenParticular_of_isNthOrderLinearSol ha had hY hlin hρ
    (isNthOrderLinearSol_greenParticular ha had hY' hlin' hρ x₀)
    (fun _ hk ↦ iteratedDeriv_greenParticular_eq_zero ha had hY' hlin' hρ x₀ hk) x

end GreenParticular

/-! ### 4. Concrete Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

private lemma iteratedDeriv_exp_self (k : ℕ) (x : ℝ) : iteratedDeriv k Real.exp x = Real.exp x := by
  simpa using congrFun (iteratedDeriv_exp_const_mul k 1) x

private lemma deriv_exp_neg (x : ℝ) : deriv (fun s : ℝ ↦ Real.exp (-s)) x = -Real.exp (-x) :=
  (by simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x).deriv

private lemma iteratedDeriv_exp_neg (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t)) x = (-1 : ℝ) ^ k * Real.exp (-x) := by
  simpa [neg_one_mul] using congrFun (iteratedDeriv_exp_const_mul k (-1 : ℝ)) x

private lemma linearIndependent_exp_pair :
    LinearIndependent ℝ ![Real.exp, fun x : ℝ ↦ Real.exp (-x)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 : c 0 * Real.exp 0 + c 1 * Real.exp (-0) = 0 := by
    simpa [Fin.sum_univ_two] using congrFun hc 0
  have h1 : c 0 * Real.exp 1 + c 1 * Real.exp (-1) = 0 := by
    simpa [Fin.sum_univ_two] using congrFun hc 1
  have hc1 : c 1 = -c 0 := by simp at h0; linarith
  rw [hc1, Real.exp_neg] at h1
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hne : Real.exp 1 - (Real.exp 1)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hgt]
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linarith :
    c 0 * (Real.exp 1 - (Real.exp 1)⁻¹) = 0)).resolve_right hne
  have hc1' : c 1 = 0 := by linarith
  fin_cases j <;> assumption

/-- Concrete `d = 2` positive witness for `y'' - y = 0`: exponential basis, smooth Wronskian `-2`,
numerator `-2 sinh (x - ξ)`, and causal/anticausal Green's functions `±sinh (x - ξ)`. -/
theorem expHyperbolic_wronskian_witness :
    let a : Fin 3 → ℝ → ℝ := ![fun _ ↦ (-1 : ℝ), 0, fun _ ↦ 1]
    let Y : Fin 2 → ℝ → ℝ := ![Real.exp, fun x ↦ Real.exp (-x)]
    (∀ j, IsNthOrderLinearSol 2 a 0 (Y j)) ∧ LinearIndependent ℝ Y ∧
      (∀ ξ, Real.smoothWronskian Y ξ = -2) ∧
      (∀ x ξ, wronskianNumerator 2 Y x ξ = -2 * Real.sinh (x - ξ)) ∧
      (∀ x ξ, retardedGreen 2 (a (Fin.last 2)) Y x ξ =
        if x < ξ then 0 else Real.sinh (x - ξ)) ∧
      (∀ x ξ, advancedGreen 2 (a (Fin.last 2)) Y x ξ =
        if ξ < x then 0 else -Real.sinh (x - ξ)) := by
  intro a Y
  have hsol : ∀ j, IsNthOrderLinearSol 2 a 0 (Y j) := fun j ↦ by
    fin_cases j
    · exact ⟨Real.contDiff_exp, fun t ↦ by
        simp [a, Y, nthOrderLinearOp_apply, Fin.sum_univ_three, iteratedDeriv_exp_self 2 t]⟩
    · exact ⟨Real.contDiff_exp.comp contDiff_neg, fun t ↦ by
        simp [a, Y, nthOrderLinearOp_apply, Fin.sum_univ_three, iteratedDeriv_exp_neg 2 t]⟩
  have hW : ∀ ξ, Real.smoothWronskian Y ξ = -2 := fun ξ ↦ by
    dsimp only [Y]
    rw [Real.smoothWronskian_two, deriv_exp_neg, Real.deriv_exp]
    have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hnum : ∀ x ξ, wronskianNumerator 2 Y x ξ = -2 * Real.sinh (x - ξ) := fun x ξ ↦ by
    rw [wronskianNumerator_two, Real.sinh_eq]
    simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.exp ξ * Real.exp (-x) = Real.exp (-(x - ξ)) from by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-ξ) * Real.exp x = Real.exp (x - ξ) from by
        rw [← Real.exp_add]; congr 1; ring]; ring
  refine ⟨hsol, linearIndependent_exp_pair, hW, hnum, fun x ξ ↦ ?_, fun x ξ ↦ ?_⟩ <;>
    [rw [retardedGreen_def]; rw [advancedGreen_def]] <;>
    (rw [hnum x ξ, hW ξ, show a (Fin.last 2) ξ = 1 from rfl, inv_one, one_mul,
      mul_div_cancel_left₀ _ (by norm_num : (-2 : ℝ) ≠ 0)])

/-- Concrete `d = 2` inhomogeneous witness: for `y'' - y = 1` with vanishing Cauchy data at
`x₀ = 0`, `ODE.greenParticular` equals `x ↦ Real.cosh x - 1` on `ℝ`. -/
theorem expHyperbolic_greenParticular_witness :
    let a : Fin 3 → ℝ → ℝ := ![fun _ ↦ (-1 : ℝ), 0, fun _ ↦ 1]
    let Y : Fin 2 → ℝ → ℝ := ![Real.exp, fun x ↦ Real.exp (-x)]
    IsNthOrderLinearSol 2 a (fun _ ↦ 1) (greenParticular 2 (a (Fin.last 2)) Y (fun _ ↦ 1) 0) ∧
      ∀ x, greenParticular 2 (a (Fin.last 2)) Y (fun _ ↦ 1) 0 x = Real.cosh x - 1 := by
  intro a Y
  obtain ⟨hY, hlin, _, _, _, _⟩ := expHyperbolic_wronskian_witness
  have ha : ∀ k, Continuous (a k) := fun k ↦ by fin_cases k <;> exact continuous_const
  have had : ∀ x, a (Fin.last 2) x ≠ 0 := fun x ↦ by simp [a]
  have hsol_green : IsNthOrderLinearSol 2 a (fun _ ↦ 1)
      (greenParticular 2 (a (Fin.last 2)) Y (fun _ ↦ 1) 0) :=
    isNthOrderLinearSol_greenParticular ha had hY hlin continuous_const 0
  have hcosh_sol : IsNthOrderLinearSol 2 a (fun _ ↦ 1) (fun x ↦ Real.cosh x - 1) := by
    refine ⟨Real.contDiff_cosh.sub contDiff_const, fun t ↦ ?_⟩
    have hd2 : iteratedDeriv 2 (fun x ↦ Real.cosh x - 1) t = Real.cosh t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun x ↦ Real.cosh x - 1) = Real.sinh from by ext s; simp, Real.deriv_sinh]
    simp [a, nthOrderLinearOp_apply, Fin.sum_univ_three, hd2]
  have hcosh_init : ∀ k < 2, iteratedDeriv k (fun x ↦ Real.cosh x - 1) 0 = 0 := fun k hk ↦ by
    interval_cases k <;> simp [iteratedDeriv_one]
  exact ⟨hsol_green, fun x ↦ (eq_greenParticular_of_isNthOrderLinearSol ha had hY hlin
    continuous_const hcosh_sol hcosh_init x).symm⟩

/-- Sharpness witness for `ODE.smoothWronskian_ne_zero_of_linearIndependent`: the linearly dependent
pair `![Real.exp, fun x ↦ 2 * Real.exp x]` of solutions of `y'' - y = 0` has identically zero smooth
Wronskian. -/
theorem wronskian_dependent_zero_witness :
    let a : Fin 3 → ℝ → ℝ := ![fun _ ↦ (-1 : ℝ), 0, fun _ ↦ 1]
    let Y_dep : Fin 2 → ℝ → ℝ := ![Real.exp, fun x ↦ 2 * Real.exp x]
    (∀ j, IsNthOrderLinearSol 2 a 0 (Y_dep j)) ∧ ¬ LinearIndependent ℝ Y_dep ∧
      ∀ ξ, Real.smoothWronskian Y_dep ξ = 0 := by
  intro a Y_dep
  refine ⟨fun j ↦ by fin_cases j <;> [exact ⟨Real.contDiff_exp, fun t ↦ by
      simp [a, Y_dep, nthOrderLinearOp_apply, Fin.sum_univ_three, iteratedDeriv_exp_self 2 t]⟩;
    exact ⟨contDiff_const.mul Real.contDiff_exp, fun t ↦ by
      simp [a, Y_dep, nthOrderLinearOp_apply, Fin.sum_univ_three, iteratedDeriv_exp_self 2 t]⟩],
    fun hlin ↦ by
      have hc := (Fintype.linearIndependent_iff.mp hlin) ![2, -1]
        (by ext x; simp [Y_dep, Fin.sum_univ_two]) 0
      norm_num at hc,
    fun ξ ↦ by dsimp only [Y_dep]; rw [Real.smoothWronskian_two]; simp⟩

/-- Sharpness witness for `2 ≤ d` in `ODE.continuousAt_retardedGreen`: for `d = 1`, the retarded
Green's function of `y' - y = 0` jumps from `0` to `1` at `x = 0` and fails to be continuous there.
-/
theorem not_continuousAt_retardedGreen_one_witness :
    ¬ ContinuousAt (fun x ↦ retardedGreen 1 (fun _ ↦ 1) ![Real.exp] x 0) 0 := by
  intro hcont
  have h0 : retardedGreen 1 (fun _ ↦ 1) ![Real.exp] 0 0 = 1 := by simp [retardedGreen_of_le]
  have htend : Tendsto (fun x ↦ retardedGreen 1 (fun _ ↦ 1) ![Real.exp] x 0) (𝓝[<] 0) (𝓝 1) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    rwa [h0] at ht
  have hzero : Tendsto (fun x ↦ retardedGreen 1 (fun _ ↦ 1) ![Real.exp] x 0) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
      (retardedGreen_of_lt _ _ hx).symm)
  exact one_ne_zero (tendsto_nhds_unique htend hzero)

end Witnesses

end ODE
