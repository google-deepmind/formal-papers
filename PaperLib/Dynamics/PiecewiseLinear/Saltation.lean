/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Affine Propagators, Saltation Matrices, and Piecewise-Linear Floquet Theory

This module develops the general analytical and algebraic foundations of piecewise-linear (PWL)
and hybrid dynamical systems across codimension-one switching manifolds:

1. **Affine linear propagator (`Dynamics.affineIntegral`, `Dynamics.affineFlow`)**: interval
   integral propagator $K(t; A) = \int_0^t \mathrm{e}^{s A} \,\mathrm{d}s$ and affine flow
   $x(t; A, b, x_0) = \mathrm{e}^{t A} x_0 + K(t; A) b$, commuting identities
   $A K(t; A) = K(t; A) A = \mathrm{e}^{t A} - I$, explicit inverse formula for nonsingular $A$,
   global differentiability, ODE uniqueness, and semigroup law.
2. **Saltation matrices and adjoint jump laws (`Dynamics.saltationMatrix`)**: the rank-one
   corrected variational jump operator
   $S(D\mathcal{J}, f^-, f^+, \nabla h) = D\mathcal{J}
   + (\nabla h \cdot f^-)^{-1} (f^+ - D\mathcal{J} f^-) (\nabla h)^{\top}$,
   velocity mapping $S f^- = f^+$, tangent-space action, continuous-crossing identity, exact
   determinant formula via the matrix determinant lemma, planar
   coordinate specializations, and adjoint inner-product jump conservation for iPRC/iIRC covectors.
3. **Piecewise-linear monodromy and planar Floquet exponents (`Dynamics.pwlMonodromy`,
   `Dynamics.pwlAdjointMonodromy`)**: $M$-stage state and adjoint monodromy products, exact
   monodromy determinant $\det(\Psi) = (\prod_i \det S_i) \exp(\sum_i T_i \mathrm{tr}\, A_i)$,
   planar nontrivial Floquet exponent formula with saltation log-determinant corrections, and the
   adjoint inverse-transpose identity $\Psi_{\mathrm{adj}} = (\Psi^{\top})^{-1}$.

## Main declarations

- `Dynamics.affineIntegral`, `Dynamics.affineFlow`, `Dynamics.affineFlow_eq_add_integral`,
  `Dynamics.mul_affineIntegral_eq_exp_sub_one`, `Dynamics.affineIntegral_mul_eq_exp_sub_one`,
  `Dynamics.affineIntegral_eq_inv_mul_exp_sub_one`, `Dynamics.hasDerivAt_affineIntegral`,
  `Dynamics.hasDerivAt_affineFlow`, `Dynamics.eq_affineFlow_of_hasDerivAt`,
  `Dynamics.affineFlow_add`
- `Dynamics.saltationMatrix`, `Dynamics.saltationMatrix_mulVec`,
  `Dynamics.saltationMatrix_mulVec_pre`, `Dynamics.saltationMatrix_one_of_eq`,
  `Dynamics.saltationMatrix_mulVec_of_dotProduct_eq_zero`, `Dynamics.det_saltationMatrix_one`,
  `Dynamics.det_saltationMatrix`, `Dynamics.saltationMatrix_finTwo_fst`,
  `Dynamics.saltationMatrix_finTwo_snd`, `Dynamics.isUnit_det_saltationMatrix_one`,
  `Dynamics.isUnit_det_saltationMatrix`, `Dynamics.dotProduct_inv_transpose_mulVec_saltationMatrix`,
  `Dynamics.dotProduct_saltationMatrix_inv_transpose_mulVec_post`
- `Dynamics.pwlMonodromy`, `Dynamics.pwlAdjointMonodromy`, `Dynamics.pwlMonodromy_zero`,
  `Dynamics.pwlMonodromy_succ`, `Dynamics.pwlMonodromy_two`, `Dynamics.det_pwlMonodromy`,
  `Dynamics.planar_floquetExponent_eq`, `Dynamics.planar_floquetExponent_eq_of_charpoly`,
  `Dynamics.planar_floquetExponent_smooth_eq`, `Dynamics.pwlAdjointMonodromy_eq_inv_transpose`
- `Dynamics.exists_finTwo_saltationMatrix_det_ne_one`,
  `Dynamics.exists_finTwo_saltationMatrix_grazing_failure`,
  `Dynamics.exists_finTwo_pwlMonodromy_floquetExponent`

## References

* Stephen Coombes, Mustafa Sayli, Rüdiger Thul, Rachel Nicks, Mason A Porter, et al.,
  *Oscillatory networks: Insights from piecewise-linear modeling*, arXiv:2308.09655 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Dynamics

private lemma det_one_add_vecMulVec_dot {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (u v : n → R) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]

/-! ### 1. Affine Linear Propagator -/

section AffineFlow

attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def mulVecCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  (LinearMap.applyₗ v).comp (Matrix.mulVecBilin ℝ ℝ) |>.toContinuousLinearMap

private lemma hasDerivAt_matrix_mulVec {n : Type*} [Fintype n] {f : ℝ → Matrix n n ℝ}
    {f' : Matrix n n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (v : n → ℝ) :
    HasDerivAt (fun s ↦ f s *ᵥ v) (f' *ᵥ v) t :=
  (mulVecCLM v).hasFDerivAt.comp_hasDerivAt t hf

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_matrix (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  (differentiable_exp_smul_const ℝ A).continuous

/-- The affine integral propagator $K(t; A) = \int_0^t \mathrm{e}^{s A} \,\mathrm{d}s$ of a real
square matrix $A$. -/
noncomputable def affineIntegral (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)

/-- Definitional unfolding of `Dynamics.affineIntegral`. -/
theorem affineIntegral_def (A : Matrix n n ℝ) (t : ℝ) :
    affineIntegral A t = ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A) := by
  rfl

/-- The affine flow $x(t; A, b, x_0) = \mathrm{e}^{t A} x_0 + K(t; A) b$ of the affine differential
equation $\dot{x} = A x + b$ from initial state $x_0$ at $t = 0$. -/
noncomputable def affineFlow (A : Matrix n n ℝ) (b : n → ℝ) (t : ℝ) (x₀ : n → ℝ) : n → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x₀ + affineIntegral A t *ᵥ b

/-- Definitional unfolding of `Dynamics.affineFlow`. -/
theorem affineFlow_def (A : Matrix n n ℝ) (b : n → ℝ) (t : ℝ) (x₀ : n → ℝ) :
    affineFlow A b t x₀ = NormedSpace.exp (t • A) *ᵥ x₀ + affineIntegral A t *ᵥ b := by
  rfl

@[simp, grind =]
theorem affineIntegral_zero (A : Matrix n n ℝ) : affineIntegral A 0 = 0 := by
  simp [affineIntegral]

@[simp, grind =]
theorem affineFlow_zero (A : Matrix n n ℝ) (b x₀ : n → ℝ) : affineFlow A b 0 x₀ = x₀ := by
  simp [affineFlow]

/-- Variation-of-constants integral representation of `Dynamics.affineFlow`:
$x(t; A, b, x_0) = \mathrm{e}^{t A} x_0 + \int_0^t \mathrm{e}^{s A} b \,\mathrm{d}s$. -/
theorem affineFlow_eq_add_integral (A : Matrix n n ℝ) (b : n → ℝ) (t : ℝ) (x₀ : n → ℝ) :
    affineFlow A b t x₀ =
      NormedSpace.exp (t • A) *ᵥ x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A) *ᵥ b := by
  rw [affineFlow_def, affineIntegral_def]
  congr 1
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A)) MeasureTheory.volume 0 t :=
    (continuous_exp_smul_matrix A).intervalIntegrable 0 t
  exact ((mulVecCLM b).intervalIntegral_comp_comm hint).symm

/-- Left multiplication of `Dynamics.affineIntegral` by $A$:
$A K(t; A) = \mathrm{e}^{t A} - I$. -/
theorem mul_affineIntegral_eq_exp_sub_one (A : Matrix n n ℝ) (t : ℝ) :
    A * affineIntegral A t = NormedSpace.exp (t • A) - 1 := by
  rw [affineIntegral_def]
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A)) MeasureTheory.volume 0 t :=
    (continuous_exp_smul_matrix A).intervalIntegrable 0 t
  have hclm := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) A).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.mul_apply'] at hclm
  rw [← hclm]
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (A * NormedSpace.exp (s • A)) s :=
    fun s _ ↦ hasDerivAt_exp_smul_const' A s
  have hint' : IntervalIntegrable (fun s : ℝ ↦ A * NormedSpace.exp (s • A))
      MeasureTheory.volume 0 t :=
    (continuous_const.mul (continuous_exp_smul_matrix A)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint', zero_smul, NormedSpace.exp_zero]

/-- Right multiplication of `Dynamics.affineIntegral` by $A$:
$K(t; A) A = \mathrm{e}^{t A} - I$. -/
theorem affineIntegral_mul_eq_exp_sub_one (A : Matrix n n ℝ) (t : ℝ) :
    affineIntegral A t * A = NormedSpace.exp (t • A) - 1 := by
  rw [affineIntegral_def]
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A)) MeasureTheory.volume 0 t :=
    (continuous_exp_smul_matrix A).intervalIntegrable 0 t
  have hclm := ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip A).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hclm
  rw [← hclm]
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (NormedSpace.exp (s • A) * A) s :=
    fun s _ ↦ hasDerivAt_exp_smul_const A s
  have hint' : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A) * A)
      MeasureTheory.volume 0 t :=
    ((continuous_exp_smul_matrix A).mul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint', zero_smul, NormedSpace.exp_zero]

/-- Closed-form inverse formula for `Dynamics.affineIntegral` when $A$ is nonsingular:
$K(t; A) = A^{-1} (\mathrm{e}^{t A} - I)$. -/
theorem affineIntegral_eq_inv_mul_exp_sub_one {A : Matrix n n ℝ} (hA : IsUnit A.det) (t : ℝ) :
    affineIntegral A t = A⁻¹ * (NormedSpace.exp (t • A) - 1) := by
  rw [← mul_affineIntegral_eq_exp_sub_one A t, Matrix.nonsing_inv_mul_cancel_left A _ hA]

/-- Time derivative of `Dynamics.affineIntegral`:
$\frac{\mathrm{d}}{\mathrm{d}t} K(t; A) = \mathrm{e}^{t A}$. -/
theorem hasDerivAt_affineIntegral (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (affineIntegral A) (NormedSpace.exp (t • A)) t := by
  have hcont := continuous_exp_smul_matrix A
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Time derivative of `Dynamics.affineFlow`:
$\frac{\mathrm{d}}{\mathrm{d}t} x(t; A, b, x_0) = A x(t; A, b, x_0) + b$. -/
theorem hasDerivAt_affineFlow (A : Matrix n n ℝ) (b : n → ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ affineFlow A b s x₀) (A *ᵥ affineFlow A b t x₀ + b) t := by
  have h1 := hasDerivAt_matrix_mulVec (hasDerivAt_exp_smul_const' A t) x₀
  have h2 := hasDerivAt_matrix_mulVec (hasDerivAt_affineIntegral A t) b
  refine (h1.add h2).congr_deriv ?_
  have hK : NormedSpace.exp (t • A) = A * affineIntegral A t + 1 := by
    rw [mul_affineIntegral_eq_exp_sub_one, sub_add_cancel]
  rw [affineFlow_def, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  nth_rw 2 [hK]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← add_assoc]

/-- Global uniqueness for the affine ODE $\dot{x} = A x + b$: if $x(t_0) = x_0$ and
$x'(t) = A x(t) + b$ for all $t \in \mathbb{R}$, then $x(t) = x(t - t_0; A, b, x_0)$. -/
theorem eq_affineFlow_of_hasDerivAt {A : Matrix n n ℝ} {b x₀ : n → ℝ} {t₀ : ℝ} {x : ℝ → n → ℝ}
    (hx₀ : x t₀ = x₀) (hx : ∀ t, HasDerivAt x (A *ᵥ x t + b) t) (t : ℝ) :
    x t = affineFlow A b (t - t₀) x₀ := by
  let z : ℝ → n → ℝ := fun s ↦ x s - affineFlow A b (s - t₀) x₀
  have hz_deriv (s : ℝ) : HasDerivAt z (A *ᵥ z s) s := by
    have hshift : HasDerivAt (fun u : ℝ ↦ affineFlow A b (u - t₀) x₀)
        (A *ᵥ affineFlow A b (s - t₀) x₀ + b) s :=
      (hasDerivAt_affineFlow A b x₀ (s - t₀)).comp_sub_const s t₀
    refine ((hx s).sub hshift).congr_deriv ?_
    simp only [z, Matrix.mulVec_sub]
    abel
  let w : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ z s
  have hw_deriv (s : ℝ) : HasDerivAt w 0 s := by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_id s).neg
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hprod (j : n) : HasDerivAt (fun u ↦ NormedSpace.exp ((-u) • A) i j * z u j)
        ((-(NormedSpace.exp ((-s) • A) * A)) i j * z s j +
          NormedSpace.exp ((-s) • A) i j * (A *ᵥ z s) j) s := by
      have he_ij : HasDerivAt (fun u ↦ NormedSpace.exp ((-u) • A) i j)
          ((-(NormedSpace.exp ((-s) • A) * A)) i j) s :=
        (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hexp
      have hz_j : HasDerivAt (fun u ↦ z u j) ((A *ᵥ z s) j) s :=
        (hasDerivAt_pi.mp (hz_deriv s)) j
      exact he_ij.mul hz_j
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hprod j
    have hzero : ∑ j, ((-(NormedSpace.exp ((-s) • A) * A)) i j * z s j +
        NormedSpace.exp ((-s) • A) i j * (A *ᵥ z s) j) = 0 := by
      have hvec : (-(NormedSpace.exp ((-s) • A) * A)) *ᵥ z s +
          NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ z s) = 0 := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
      have hi := congrFun hvec i
      simpa only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib] using hi
    exact hsum.congr_deriv hzero
  have hw_const : w t = w t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t t₀
  have hwt₀ : w t₀ = 0 := by
    simp [w, z, hx₀]
  have hzt : z t = 0 := by
    have h1 := congrArg (NormedSpace.exp (t • A) *ᵥ ·) (hw_const.trans hwt₀)
    have hmul : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    simpa only [w, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using h1
  exact sub_eq_zero.mp hzt

/-- Semigroup property of `Dynamics.affineFlow`:
$x(t_1 + t_2; A, b, x_0) = x(t_1; A, b, x(t_2; A, b, x_0))$. -/
theorem affineFlow_add (A : Matrix n n ℝ) (b : n → ℝ) (t₁ t₂ : ℝ) (x₀ : n → ℝ) :
    affineFlow A b (t₁ + t₂) x₀ = affineFlow A b t₁ (affineFlow A b t₂ x₀) := by
  have hderiv : ∀ s, HasDerivAt (fun u ↦ affineFlow A b (u + t₂) x₀)
      (A *ᵥ affineFlow A b (s + t₂) x₀ + b) s := fun s ↦
    (hasDerivAt_affineFlow A b x₀ (s + t₂)).comp_add_const s t₂
  have h := eq_affineFlow_of_hasDerivAt (t₀ := 0)
    (show affineFlow A b (0 + t₂) x₀ = affineFlow A b t₂ x₀ by rw [zero_add]) hderiv t₁
  rwa [sub_zero] at h

end AffineFlow

/-! ### 2. General Saltation Matrix and Adjoint Jump Laws -/

section Saltation

variable {n : Type*} [Fintype n]

/-- The **saltation matrix** across a switching manifold with reset Jacobian $D\mathcal{J}$,
pre-impact vector field $f^-$, post-impact vector field $f^+$, and switching-manifold normal
$\nabla h$:
$$S(D\mathcal{J}, f^-, f^+, \nabla h)
  = D\mathcal{J} + (\nabla h \cdot f^-)^{-1} (f^+ - D\mathcal{J} f^-) (\nabla h)^{\top}.$$ -/
noncomputable def saltationMatrix (DJ : Matrix n n ℝ) (fMinus fPlus gradH : n → ℝ) :
    Matrix n n ℝ :=
  DJ + (gradH ⬝ᵥ fMinus)⁻¹ • Matrix.vecMulVec (fPlus - DJ *ᵥ fMinus) gradH

/-- Definitional unfolding of `Dynamics.saltationMatrix`. -/
theorem saltationMatrix_def (DJ : Matrix n n ℝ) (fMinus fPlus gradH : n → ℝ) :
    saltationMatrix DJ fMinus fPlus gradH =
      DJ + (gradH ⬝ᵥ fMinus)⁻¹ • Matrix.vecMulVec (fPlus - DJ *ᵥ fMinus) gradH := by
  rfl

@[simp, grind =]
theorem saltationMatrix_apply (DJ : Matrix n n ℝ) (fMinus fPlus gradH : n → ℝ) (i j : n) :
    saltationMatrix DJ fMinus fPlus gradH i j =
      DJ i j + (gradH ⬝ᵥ fMinus)⁻¹ * ((fPlus - DJ *ᵥ fMinus) i * gradH j) := by
  simp [saltationMatrix_def, Matrix.vecMulVec_apply]

/-- Action of `Dynamics.saltationMatrix` on a tangent perturbation vector $w$:
$S w = D\mathcal{J} w + \frac{\nabla h \cdot w}{\nabla h \cdot f^-} (f^+ - D\mathcal{J} f^-)$. -/
theorem saltationMatrix_mulVec (DJ : Matrix n n ℝ) (fMinus fPlus gradH w : n → ℝ) :
    saltationMatrix DJ fMinus fPlus gradH *ᵥ w =
      DJ *ᵥ w + ((gradH ⬝ᵥ w) / (gradH ⬝ᵥ fMinus)) • (fPlus - DJ *ᵥ fMinus) := by
  rw [saltationMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  congr 1
  have hv : (Matrix.vecMulVec (fPlus - DJ *ᵥ fMinus) gradH *ᵥ w) i =
      (fPlus - DJ *ᵥ fMinus) i * (gradH ⬝ᵥ w) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [hv]
  ring

/-- **Velocity mapping property**: under the transversality condition $\nabla h \cdot f^- \neq 0$,
`Dynamics.saltationMatrix` maps the pre-impact velocity $f^-$ to the post-impact velocity $f^+$. -/
theorem saltationMatrix_mulVec_pre (DJ : Matrix n n ℝ) {fMinus : n → ℝ} (fPlus : n → ℝ)
    {gradH : n → ℝ} (htrans : gradH ⬝ᵥ fMinus ≠ 0) :
    saltationMatrix DJ fMinus fPlus gradH *ᵥ fMinus = fPlus := by
  rw [saltationMatrix_mulVec, div_self htrans, one_smul, add_sub_cancel]

/-- **Tangent invariance**: perturbations $w$ tangent to the switching manifold
($\nabla h \cdot w = 0$) are mapped directly by the reset Jacobian $D\mathcal{J}$. -/
theorem saltationMatrix_mulVec_of_dotProduct_eq_zero (DJ : Matrix n n ℝ) (fMinus fPlus : n → ℝ)
    {gradH w : n → ℝ} (hw : gradH ⬝ᵥ w = 0) :
    saltationMatrix DJ fMinus fPlus gradH *ᵥ w = DJ *ᵥ w := by
  rw [saltationMatrix_mulVec, hw, zero_div, zero_smul, add_zero]

section Decidable

variable [DecidableEq n]

/-- **Continuous crossing**: when the reset map is the identity ($D\mathcal{J} = I$) and the vector
field is continuous across the switching manifold ($f^+ = f^-$), the saltation matrix is $I$. -/
theorem saltationMatrix_one_of_eq {fMinus fPlus : n → ℝ} (h : fPlus = fMinus) (gradH : n → ℝ) :
    saltationMatrix (1 : Matrix n n ℝ) fMinus fPlus gradH = 1 := by
  ext i j
  simp [saltationMatrix_apply, h]

/-- **Saltation determinant** for identity reset ($D\mathcal{J} = I$): under transversality
$\nabla h \cdot f^- \neq 0$,
$\det S(I, f^-, f^+, \nabla h) = (\nabla h \cdot f^+) / (\nabla h \cdot f^-)$. -/
theorem det_saltationMatrix_one {fMinus : n → ℝ} (fPlus : n → ℝ) {gradH : n → ℝ}
    (htrans : gradH ⬝ᵥ fMinus ≠ 0) :
    (saltationMatrix (1 : Matrix n n ℝ) fMinus fPlus gradH).det =
      (gradH ⬝ᵥ fPlus) / (gradH ⬝ᵥ fMinus) := by
  rw [saltationMatrix_def, Matrix.one_mulVec, ← Matrix.smul_vecMulVec, det_one_add_vecMulVec_dot,
    dotProduct_smul, smul_eq_mul, dotProduct_sub]
  field_simp [htrans]
  ring

/-- **General saltation determinant**: when $D\mathcal{J}$ is invertible and
$\nabla h \cdot f^- \neq 0$,
$\det S(D\mathcal{J}, f^-, f^+, \nabla h)
  = \det(D\mathcal{J}) \, \frac{\nabla h \cdot ((D\mathcal{J})^{-1} f^+)}{\nabla h \cdot f^-}$. -/
theorem det_saltationMatrix {DJ : Matrix n n ℝ} (hDJ : IsUnit DJ.det) {fMinus : n → ℝ}
    (fPlus : n → ℝ) {gradH : n → ℝ} (htrans : gradH ⬝ᵥ fMinus ≠ 0) :
    (saltationMatrix DJ fMinus fPlus gradH).det =
      DJ.det * ((gradH ⬝ᵥ (DJ⁻¹ *ᵥ fPlus)) / (gradH ⬝ᵥ fMinus)) := by
  have hfac : saltationMatrix DJ fMinus fPlus gradH =
      DJ * (1 + Matrix.vecMulVec ((gradH ⬝ᵥ fMinus)⁻¹ • (DJ⁻¹ *ᵥ fPlus - fMinus)) gradH) := by
    rw [saltationMatrix_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDJ,
      Matrix.one_mulVec, Matrix.smul_vecMulVec]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec_dot, dotProduct_smul, smul_eq_mul,
    dotProduct_sub]
  congr 1
  field_simp [htrans]
  ring

/-- Invertibility criterion for `Dynamics.saltationMatrix` with $D\mathcal{J} = I$: under
$\nabla h \cdot f^- \neq 0$, $\det S$ is a unit iff $\nabla h \cdot f^+ \neq 0$. -/
theorem isUnit_det_saltationMatrix_one {fMinus fPlus gradH : n → ℝ}
    (htrans : gradH ⬝ᵥ fMinus ≠ 0) :
    IsUnit (saltationMatrix (1 : Matrix n n ℝ) fMinus fPlus gradH).det ↔
      gradH ⬝ᵥ fPlus ≠ 0 := by
  rw [det_saltationMatrix_one fPlus htrans, isUnit_iff_ne_zero, div_ne_zero_iff]
  exact and_iff_left htrans

/-- Invertibility criterion for `Dynamics.saltationMatrix` with invertible $D\mathcal{J}$: under
$\nabla h \cdot f^- \neq 0$, $\det S$ is a unit iff
$\nabla h \cdot ((D\mathcal{J})^{-1} f^+) \neq 0$. -/
theorem isUnit_det_saltationMatrix {DJ : Matrix n n ℝ} (hDJ : IsUnit DJ.det)
    {fMinus fPlus gradH : n → ℝ} (htrans : gradH ⬝ᵥ fMinus ≠ 0) :
    IsUnit (saltationMatrix DJ fMinus fPlus gradH).det ↔
      gradH ⬝ᵥ (DJ⁻¹ *ᵥ fPlus) ≠ 0 := by
  rw [det_saltationMatrix hDJ fPlus htrans, isUnit_iff_ne_zero, mul_ne_zero_iff, div_ne_zero_iff]
  simp [isUnit_iff_ne_zero.mp hDJ, htrans]

/-- **Adjoint pairing conservation**: for any nonsingular matrix $S \in \mathbb{R}^{n \times n}$,
pushing covectors by $(S^{\top})^{-1}$ and vectors by $S$ preserves the Euclidean dot product:
$((S^{\top})^{-1} z) \cdot (S \delta) = z \cdot \delta$. -/
theorem dotProduct_inv_transpose_mulVec_saltationMatrix {S : Matrix n n ℝ} (hS : IsUnit S.det)
    (z δ : n → ℝ) :
    (Sᵀ⁻¹ *ᵥ z) ⬝ᵥ (S *ᵥ δ) = z ⬝ᵥ δ := by
  have hST : IsUnit Sᵀ.det := by simpa using hS
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hST, Matrix.one_mulVec]

/-- **Adjoint / iPRC / iIRC velocity jump conservation**: across a transverse switching manifold
($\nabla h \cdot f^- \neq 0$) with invertible saltation matrix $S$, the post-impact adjoint covector
$z^+ = (S^{\top})^{-1} z^-$ satisfies $z^+ \cdot f^+ = z^- \cdot f^-$. -/
theorem dotProduct_saltationMatrix_inv_transpose_mulVec_post {DJ : Matrix n n ℝ}
    {fMinus fPlus gradH : n → ℝ} (htrans : gradH ⬝ᵥ fMinus ≠ 0)
    (hS : IsUnit (saltationMatrix DJ fMinus fPlus gradH).det) (zMinus : n → ℝ) :
    ((saltationMatrix DJ fMinus fPlus gradH)ᵀ⁻¹ *ᵥ zMinus) ⬝ᵥ fPlus = zMinus ⬝ᵥ fMinus := by
  have hpre := saltationMatrix_mulVec_pre DJ fPlus htrans
  calc
    ((saltationMatrix DJ fMinus fPlus gradH)ᵀ⁻¹ *ᵥ zMinus) ⬝ᵥ fPlus =
        ((saltationMatrix DJ fMinus fPlus gradH)ᵀ⁻¹ *ᵥ zMinus) ⬝ᵥ
          (saltationMatrix DJ fMinus fPlus gradH *ᵥ fMinus) := by rw [hpre]
    _ = zMinus ⬝ᵥ fMinus := dotProduct_inv_transpose_mulVec_saltationMatrix hS zMinus fMinus

end Decidable

/-- **Planar vertical-switching specialization** ($\nabla h = (1, 0)^{\top}$, $D\mathcal{J} = I_2$):
when $f^-_0 \neq 0$,
$$S = \begin{bmatrix} f^+_0 / f^-_0 & 0 \\ (f^+_1 - f^-_1) / f^-_0 & 1 \end{bmatrix}.$$ -/
theorem saltationMatrix_finTwo_fst {fMinus : Fin 2 → ℝ} (fPlus : Fin 2 → ℝ)
    (hf₀ : fMinus 0 ≠ 0) :
    saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0] =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => fPlus 0 / fMinus 0
        | 0, 1 => 0
        | 1, 0 => (fPlus 1 - fMinus 1) / fMinus 0
        | 1, 1 => 1) := by
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ fMinus = fMinus 0 := by
    rw [Matrix.vec2_dotProduct]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [saltationMatrix_apply, hdot, Matrix.one_mulVec]
    field_simp [hf₀]; ring
  · simp [saltationMatrix_apply, hdot]
  · simp [saltationMatrix_apply, hdot, Matrix.one_mulVec]
    ring
  · simp [saltationMatrix_apply, hdot]

/-- **Planar horizontal-switching specialization** ($\nabla h = (0, 1)^{\top}$,
$D\mathcal{J} = I_2$): when $f^-_1 \neq 0$,
$$S = \begin{bmatrix} 1 & (f^+_0 - f^-_0) / f^-_1 \\ 0 & f^+_1 / f^-_1 \end{bmatrix}.$$ -/
theorem saltationMatrix_finTwo_snd {fMinus : Fin 2 → ℝ} (fPlus : Fin 2 → ℝ)
    (hf₁ : fMinus 1 ≠ 0) :
    saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![0, 1] =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => (fPlus 0 - fMinus 0) / fMinus 1
        | 1, 0 => 0
        | 1, 1 => fPlus 1 / fMinus 1) := by
  have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ fMinus = fMinus 1 := by
    rw [Matrix.vec2_dotProduct]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [saltationMatrix_apply, hdot]
  · simp [saltationMatrix_apply, hdot, Matrix.one_mulVec]
    ring
  · simp [saltationMatrix_apply, hdot]
  · simp [saltationMatrix_apply, hdot, Matrix.one_mulVec]
    field_simp [hf₁]; ring

end Saltation

/-! ### 3. Piecewise-Linear Monodromy and Planar Floquet Exponents -/

section Monodromy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **$M$-stage piecewise-linear monodromy matrix**
$\Psi = S_{M-1} \mathrm{e}^{T_{M-1} A_{M-1}} \cdots S_0 \mathrm{e}^{T_0 A_0}$. -/
noncomputable def pwlMonodromy {M : ℕ} (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) :
    Matrix n n ℝ :=
  (List.ofFn fun i : Fin M ↦ S i * NormedSpace.exp (T i • A i)).reverse.prod

/-- Definitional unfolding of `Dynamics.pwlMonodromy`. -/
theorem pwlMonodromy_def {M : ℕ} (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) :
    pwlMonodromy A S T =
      (List.ofFn fun i : Fin M ↦ S i * NormedSpace.exp (T i • A i)).reverse.prod := by
  rfl

/-- The **$M$-stage piecewise-linear adjoint monodromy matrix**
$\Psi_{\mathrm{adj}} = (S_{M-1}^{\top})^{-1} \mathrm{e}^{-T_{M-1} A_{M-1}^{\top}}
\cdots (S_0^{\top})^{-1} \mathrm{e}^{-T_0 A_0^{\top}}$. -/
noncomputable def pwlAdjointMonodromy {M : ℕ} (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) :
    Matrix n n ℝ :=
  (List.ofFn fun i : Fin M ↦ (S i)ᵀ⁻¹ * NormedSpace.exp (T i • -(A i)ᵀ)).reverse.prod

/-- Definitional unfolding of `Dynamics.pwlAdjointMonodromy`. -/
theorem pwlAdjointMonodromy_def {M : ℕ} (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) :
    pwlAdjointMonodromy A S T =
      (List.ofFn fun i : Fin M ↦ (S i)ᵀ⁻¹ * NormedSpace.exp (T i • -(A i)ᵀ)).reverse.prod := by
  rfl

@[simp, grind =]
theorem pwlMonodromy_zero (A S : Fin 0 → Matrix n n ℝ) (T : Fin 0 → ℝ) :
    pwlMonodromy A S T = 1 := by
  simp [pwlMonodromy_def]

/-- Stage recursion for `Dynamics.pwlMonodromy`: appending stage `Fin.last M` left-multiplies the
$M$-stage monodromy matrix by
$S_{\mathrm{last}} \mathrm{e}^{T_{\mathrm{last}} A_{\mathrm{last}}}$. -/
theorem pwlMonodromy_succ {M : ℕ} (A S : Fin (M + 1) → Matrix n n ℝ) (T : Fin (M + 1) → ℝ) :
    pwlMonodromy A S T =
      (S (Fin.last M) * NormedSpace.exp (T (Fin.last M) • A (Fin.last M))) *
        pwlMonodromy (A ∘ Fin.castSucc) (S ∘ Fin.castSucc) (T ∘ Fin.castSucc) := by
  rw [pwlMonodromy_def, pwlMonodromy_def, List.ofFn_succ']
  simp

/-- Explicit two-stage formula for `Dynamics.pwlMonodromy`:
$\Psi = (S_1 \mathrm{e}^{T_1 A_1}) (S_0 \mathrm{e}^{T_0 A_0})$. -/
theorem pwlMonodromy_two (A S : Fin 2 → Matrix n n ℝ) (T : Fin 2 → ℝ) :
    pwlMonodromy A S T =
      S 1 * NormedSpace.exp (T 1 • A 1) * (S 0 * NormedSpace.exp (T 0 • A 0)) := by
  rw [pwlMonodromy_succ, pwlMonodromy_succ, pwlMonodromy_zero, mul_one]
  rfl

/-- **Exact determinant of the $M$-stage PWL monodromy matrix**:
$\det(\Psi) = \bigl(\prod_{i} \det(S_i)\bigr) \exp\bigl(\sum_{i} T_i \,\mathrm{tr}(A_i)\bigr)$. -/
theorem det_pwlMonodromy {M : ℕ} (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ) :
    (pwlMonodromy A S T).det =
      (∏ i : Fin M, (S i).det) * Real.exp (∑ i : Fin M, T i * (A i).trace) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pwlMonodromy_succ, Matrix.det_mul, Matrix.det_mul, Matrix.det_exp, Matrix.trace_smul,
      smul_eq_mul, ← Real.exp_eq_exp_ℝ, ih, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      Real.exp_add]
    simp only [Function.comp_apply]
    ring

/-- **Planar nontrivial Floquet exponent formula**: for a planar ($n = \mathrm{Fin}\,2$) $M$-stage
PWL cycle of period $T_{\mathrm{tot}} > 0$ with invertible saltation matrices ($\det S_i \neq 0$)
and $|\det \Psi| = \mathrm{e}^{\kappa T_{\mathrm{tot}}}$,
$$\kappa = \frac{1}{T_{\mathrm{tot}}}
  \sum_{i=0}^{M-1} \bigl(T_i \,\mathrm{tr}(A_i) + \ln |\det(S_i)|\bigr).$$ -/
theorem planar_floquetExponent_eq {M : ℕ} (A S : Fin M → Matrix (Fin 2) (Fin 2) ℝ)
    (T : Fin M → ℝ) {Ttot κ : ℝ} (hT : 0 < Ttot) (hS : ∀ i, (S i).det ≠ 0)
    (hdet : |(pwlMonodromy A S T).det| = Real.exp (κ * Ttot)) :
    κ = Ttot⁻¹ * ∑ i : Fin M, (T i * (A i).trace + Real.log |(S i).det|) := by
  have habs : |(pwlMonodromy A S T).det| =
      (∏ i : Fin M, |(S i).det|) * Real.exp (∑ i : Fin M, T i * (A i).trace) := by
    rw [det_pwlMonodromy, abs_mul, Finset.abs_prod, abs_of_pos (Real.exp_pos _)]
  have hprod_pos : 0 < ∏ i : Fin M, |(S i).det| :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (hS i)
  have hlog := congrArg Real.log (hdet.symm.trans habs)
  rw [Real.log_exp, Real.log_mul hprod_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_prod fun i _ ↦ abs_pos.mpr (hS i) |>.ne', ← Finset.sum_add_distrib] at hlog
  have hcomm : ∑ i : Fin M, (|(S i).det|.log + T i * (A i).trace) =
      ∑ i : Fin M, (T i * (A i).trace + Real.log |(S i).det|) :=
    Finset.sum_congr rfl fun i _ ↦ add_comm _ _
  rw [hcomm] at hlog
  calc
    κ = Ttot⁻¹ * (κ * Ttot) := by field_simp [hT.ne']
    _ = Ttot⁻¹ * ∑ i : Fin M, (T i * (A i).trace + Real.log |(S i).det|) := by rw [hlog]

/-- **Planar nontrivial Floquet exponent from the characteristic polynomial**: if a planar PWL
monodromy matrix $\Psi$ has characteristic polynomial $(X - 1)(X - \mu)$ (unit tangent multiplier
and transverse multiplier $\mu$) with $|\mu| = \mathrm{e}^{\kappa T_{\mathrm{tot}}}$, then
$\kappa = T_{\mathrm{tot}}^{-1} \sum_i (T_i \,\mathrm{tr}(A_i) + \ln |\det(S_i)|)$. -/
theorem planar_floquetExponent_eq_of_charpoly {M : ℕ} (A S : Fin M → Matrix (Fin 2) (Fin 2) ℝ)
    (T : Fin M → ℝ) {Ttot μ κ : ℝ} (hT : 0 < Ttot) (hS : ∀ i, (S i).det ≠ 0)
    (hchar : (pwlMonodromy A S T).charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C μ))
    (hμ : |μ| = Real.exp (κ * Ttot)) :
    κ = Ttot⁻¹ * ∑ i : Fin M, (T i * (A i).trace + Real.log |(S i).det|) := by
  have heval := congrArg (Polynomial.eval 0) hchar
  rw [Matrix.charpoly_fin_two] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at heval
  have hdet_eq : (pwlMonodromy A S T).det = μ := by linarith
  exact planar_floquetExponent_eq A S T hT hS (hdet_eq ▸ hμ)

/-- **Smooth planar Floquet exponent specialization**: when every saltation matrix is the identity
($S_i = I_2$), the saltation log-determinants vanish and
$\kappa = T_{\mathrm{tot}}^{-1} \sum_i T_i \,\mathrm{tr}(A_i)$. -/
theorem planar_floquetExponent_smooth_eq {M : ℕ} (A S : Fin M → Matrix (Fin 2) (Fin 2) ℝ)
    (T : Fin M → ℝ) {Ttot κ : ℝ} (hT : 0 < Ttot) (hS : ∀ i, S i = 1)
    (hdet : |(pwlMonodromy A S T).det| = Real.exp (κ * Ttot)) :
    κ = Ttot⁻¹ * ∑ i : Fin M, T i * (A i).trace := by
  have hSne : ∀ i, (S i).det ≠ 0 := fun i ↦ by simp [hS i]
  rw [planar_floquetExponent_eq A S T hT hSne hdet]
  simp [hS]

private lemma pwlAdjointMonodromy_succ {M : ℕ} (A S : Fin (M + 1) → Matrix n n ℝ)
    (T : Fin (M + 1) → ℝ) :
    pwlAdjointMonodromy A S T =
      ((S (Fin.last M))ᵀ⁻¹ * NormedSpace.exp (T (Fin.last M) • -(A (Fin.last M))ᵀ)) *
        pwlAdjointMonodromy (A ∘ Fin.castSucc) (S ∘ Fin.castSucc) (T ∘ Fin.castSucc) := by
  rw [pwlAdjointMonodromy_def, pwlAdjointMonodromy_def, List.ofFn_succ']
  simp

private lemma inv_transpose_mul_matrix {X Y : Matrix n n ℝ} :
    (X * Y)ᵀ⁻¹ = Xᵀ⁻¹ * Yᵀ⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.mul_inv_rev]

/-- **Adjoint monodromy inverse-transpose law**: when all saltation matrices $S_i$ are invertible,
the $M$-stage adjoint monodromy matrix equals the inverse transpose of the state monodromy matrix:
$\Psi_{\mathrm{adj}} = (\Psi^{\top})^{-1}$. -/
theorem pwlAdjointMonodromy_eq_inv_transpose {M : ℕ} (A S : Fin M → Matrix n n ℝ) (T : Fin M → ℝ)
    (hS : ∀ i, IsUnit (S i).det) :
    pwlAdjointMonodromy A S T = (pwlMonodromy A S T)ᵀ⁻¹ := by
  induction M with
  | zero =>
    simp [pwlAdjointMonodromy_def]
  | succ M ih =>
    rw [pwlAdjointMonodromy_succ, pwlMonodromy_succ, inv_transpose_mul_matrix,
      inv_transpose_mul_matrix,
      ih (A ∘ Fin.castSucc) (S ∘ Fin.castSucc) (T ∘ Fin.castSucc) fun i ↦ hS i.castSucc]
    congr 2
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, ← Matrix.exp_neg, smul_neg]

end Monodromy

/-! ### 4. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness of a discontinuous vertical crossing where
`Dynamics.saltationMatrix` has determinant $\det S = 2 \neq 1$, demonstrating genuine saltation
volume jump across the switching manifold. -/
theorem exists_finTwo_saltationMatrix_det_ne_one :
    ∃ fMinus fPlus gradH : Fin 2 → ℝ,
      gradH ⬝ᵥ fMinus ≠ 0 ∧
      (saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus gradH).det = 2 ∧
      (saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus gradH).det ≠ 1 := by
  have htrans : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] ≠ 0 := by simp
  have hdet : (saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] ![1, 0]).det = 2 := by
    rw [det_saltationMatrix_one ![2, 1] htrans]
    simp
  exact ⟨![1, 0], ![2, 1], ![1, 0], htrans, hdet, by rw [hdet]; norm_num⟩

/-- Sharpness of the transversality hypothesis $\nabla h \cdot f^- \neq 0$ in
`Dynamics.saltationMatrix_mulVec_pre`: at a grazing tangency ($\nabla h \cdot f^- = 0$) with
$f^+ \neq f^-$, `saltationMatrix 1 fMinus fPlus gradH *ᵥ fMinus` fails to equal `fPlus`. -/
theorem exists_finTwo_saltationMatrix_grazing_failure :
    ∃ fMinus fPlus gradH : Fin 2 → ℝ,
      gradH ⬝ᵥ fMinus = 0 ∧
      saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus gradH *ᵥ fMinus ≠ fPlus := by
  have hgraz : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 0 := by simp
  refine ⟨![0, 1], ![1, 1], ![1, 0], hgraz, ?_⟩
  rw [saltationMatrix_mulVec_of_dotProduct_eq_zero _ _ _ hgraz, Matrix.one_mulVec]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- Concrete 2-stage planar PWL limit-cycle monodromy witness with non-identity saltation matrices
($\det S_0 = 2$, $\det S_1 = 3$) and nontrivial segment matrices, verifying
`Dynamics.planar_floquetExponent_eq` with $\kappa = \frac{1}{2}(-3 + \ln 6)$. -/
theorem exists_finTwo_pwlMonodromy_floquetExponent :
    ∃ (A S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) (κ : ℝ),
      (∀ i, (S i).det ≠ 0) ∧
      |(pwlMonodromy A S T).det| = Real.exp (κ * 2) ∧
      κ = (2 : ℝ)⁻¹ * (-3 + Real.log 6) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![-1, 0], Matrix.diagonal ![0, -2]]
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 3]]
  let T : Fin 2 → ℝ := ![1, 1]
  let κ : ℝ := (2 : ℝ)⁻¹ * (-3 + Real.log 6)
  refine ⟨A, S, T, κ, ?_, ?_, rfl⟩
  · intro i
    fin_cases i <;> simp [S, Matrix.det_diagonal, Fin.prod_univ_two]
  · have hdet : (pwlMonodromy A S T).det = 6 * Real.exp (-3) := by
      rw [det_pwlMonodromy, Fin.prod_univ_two, Fin.sum_univ_two]
      simp only [A, S, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_diagonal,
        Matrix.trace_diagonal, Fin.prod_univ_two, Fin.sum_univ_two]
      norm_num
    rw [hdet, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
    have hexp : κ * 2 = Real.log 6 + (-3) := by
      dsimp [κ]
      ring
    rw [hexp, Real.exp_add, Real.exp_log (by norm_num)]

end Witnesses

end Dynamics
