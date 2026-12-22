module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Three-Dimensional Vector, Form, Pullback, and Lie-Derivative Calculus

This module develops classical three-dimensional Euclidean vector and differential-form proxy
calculus on $\mathbb{R}^3 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$ under the
metric-volume Hodge--de Rham identifications of scalar functions ($0$-forms), vector fields,
$1$-forms, and $2$-forms, building on Mathlib's `gradient`, `VectorField.lieBracket`,
`VectorField.pullback`, `Matrix.toEuclideanLin`, and `Matrix.vecMulVec`, together with TauCeti's
`TauCeti.euclideanCrossProduct` and `TauCeti.coordinateDeriv`:

- Matrix algebra on `Vec3` and `Mat3`: symmetric and skew-symmetric parts (`symPart3D`,
  `skewPart3D`), anticommutativity and self-annihilation of `TauCeti.euclideanCrossProduct`, and
  the adjugate/cofactor cross-product equivariance identities
  $(M a) \times (M b) = M^{\mathrm{adj}\,\top}(a \times b) = (\det M)\,M^{-\top}(a \times b)$.
- Classical 3D differential operators: vector divergence `div3D`, matrix row-divergence `matDiv3D`,
  curl `curl3D`, and the cross-gradient matrix `crossGradMat3D`
  ($(F \times \nabla v)^{ij} = \varepsilon^{ikl} F^k \partial_l v^j$).
- Proxy pullbacks, pushforwards, and Lie derivatives: `pullbackOneForm3D`
  ($\Psi^{1*} F = (\mathrm{D}\Psi)^*(F \circ \Psi)$), `pullbackTwoForm3D`
  ($\Psi^{2*} F = \det(\mathrm{D}\Psi)\,\Psi^* F$), `pushforwardVec3D` ($\Psi_* F$),
  `lieDerivOneForm3D` ($\mathcal{L}^1_v F$), and
  `lieDerivTwoForm3D` ($\mathcal{L}^{2\mathrm{f}}_v F$).
- Product, Schwarz, Cartan, and divergence-free intertwining identities:
  $\mathrm{div}(a \otimes b) = \mathrm{D}a(b) + (\mathrm{div}\,b)a$,
  $\mathrm{curl}(a \times b) = [b, a] + (\mathrm{div}\,b)a - (\mathrm{div}\,a)b$,
  $\mathrm{div}[(F \times \nabla v)^\top] = \mathrm{D}v(\mathrm{curl}\,F)$,
  Cartan formulas for $\mathcal{L}^1_v F$ and $\mathcal{L}^{2\mathrm{f}}_v F$, pullback wedge and
  pairing identities, and
  $\mathrm{curl}(\mathcal{L}^1_v \Theta) = \mathcal{L}_v(\mathrm{curl}\,\Theta)$
  for divergence-free vector fields $v$.

## Main declarations

- `VectorCalculus3D.Vec3`, `VectorCalculus3D.Mat3`, `VectorCalculus3D.symPart3D`,
  `VectorCalculus3D.skewPart3D`.
- `VectorCalculus3D.euclideanCrossProduct_self`, `VectorCalculus3D.euclideanCrossProduct_anticomm`,
  `VectorCalculus3D.euclideanCrossProduct_toEuclideanLin_eq_adjugate`,
  `VectorCalculus3D.euclideanCrossProduct_toEuclideanLin_of_isUnit_det`.
- `VectorCalculus3D.div3D`, `VectorCalculus3D.matDiv3D`, `VectorCalculus3D.curl3D`,
  `VectorCalculus3D.crossGradMat3D`.
- `VectorCalculus3D.pullbackOneForm3D`, `VectorCalculus3D.pullbackTwoForm3D`,
  `VectorCalculus3D.pushforwardVec3D`, `VectorCalculus3D.lieDerivOneForm3D`,
  `VectorCalculus3D.lieDerivTwoForm3D`.
- `VectorCalculus3D.curl3D_gradient`, `VectorCalculus3D.div3D_curl3D`,
  `VectorCalculus3D.div3D_euclideanCrossProduct`, `VectorCalculus3D.matDiv3D_vecMulVec`,
  `VectorCalculus3D.curl3D_euclideanCrossProduct`,
  `VectorCalculus3D.matDiv3D_transpose_crossGradMat3D`,
  `VectorCalculus3D.lieDerivOneForm3D_eq_curl_cross_add_gradient_inner`,
  `VectorCalculus3D.lieDerivTwoForm3D_eq_curl_cross_add_div_smul`,
  `VectorCalculus3D.pullbackTwoForm3D_cross_pullback`,
  `VectorCalculus3D.pullbackOneForm3D_cross_pullbackOneForm3D`,
  `VectorCalculus3D.inner_pullbackOneForm3D_pullback`,
  `VectorCalculus3D.pullbackTwoForm3D_eq_pullback_of_det_eq_one`,
  `VectorCalculus3D.lieDerivTwoForm3D_eq_lieBracket_of_div3D_eq_zero`,
  `VectorCalculus3D.curl3D_lieDerivOneForm3D_of_div3D_eq_zero`,
  `VectorCalculus3D.curl3D_helical_witness`,
  `VectorCalculus3D.not_curl3D_lieDerivOneForm3D_of_nonzero_div`.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Matrix
open TauCeti

namespace VectorCalculus3D

/-! ### 1. Three-Dimensional Euclidean Vector and Matrix Algebra -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$ equipped with the $\ell^2$ norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real $3 \times 3$ matrices acting on three-dimensional Euclidean vectors. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

lemma euclideanCrossProduct_apply_zero (a b : Vec3) :
    euclideanCrossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := by
  rw [euclideanCrossProduct_apply]; rfl

lemma euclideanCrossProduct_apply_one (a b : Vec3) :
    euclideanCrossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := by
  rw [euclideanCrossProduct_apply]; rfl

lemma euclideanCrossProduct_apply_two (a b : Vec3) :
    euclideanCrossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := by
  rw [euclideanCrossProduct_apply]; rfl

/-- Self-annihilation $a \times a = 0$ of the three-dimensional Euclidean cross product. -/
theorem euclideanCrossProduct_self (a : Vec3) : euclideanCrossProduct a a = 0 := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      euclideanCrossProduct_apply_zero, euclideanCrossProduct_apply_one,
      euclideanCrossProduct_apply_two] <;>
    ring

/-- Skew-symmetry $a \times b = -(b \times a)$ of the three-dimensional Euclidean cross product. -/
theorem euclideanCrossProduct_anticomm (a b : Vec3) :
    euclideanCrossProduct a b = -euclideanCrossProduct b a := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.neg_apply,
      euclideanCrossProduct_apply_zero, euclideanCrossProduct_apply_one,
      euclideanCrossProduct_apply_two] <;>
    ring

/-- Symmetric part $\frac{1}{2}(M + M^\top)$ of a $3 \times 3$ matrix. -/
def symPart3D (M : Mat3) : Mat3 := (1 / 2 : ℝ) • (M + Mᵀ)

lemma symPart3D_def (M : Mat3) : symPart3D M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =] lemma symPart3D_apply (M : Mat3) (i j : Fin 3) :
    symPart3D M i j = (1 / 2 : ℝ) * (M i j + M j i) := by rfl

/-- Skew-symmetric part $\frac{1}{2}(M - M^\top)$ of a $3 \times 3$ matrix. -/
def skewPart3D (M : Mat3) : Mat3 := (1 / 2 : ℝ) • (M - Mᵀ)

lemma skewPart3D_def (M : Mat3) : skewPart3D M = (1 / 2 : ℝ) • (M - Mᵀ) := by rfl

@[simp, grind =] lemma skewPart3D_apply (M : Mat3) (i j : Fin 3) :
    skewPart3D M i j = (1 / 2 : ℝ) * (M i j - M j i) := by rfl

/-- Decomposition $M = \mathrm{sym}(M) + \mathrm{skew}(M)$ of any $3 \times 3$ matrix. -/
theorem symPart3D_add_skewPart3D (M : Mat3) : symPart3D M + skewPart3D M = M := by
  ext i j; simp; ring

theorem isSymm_symPart3D (M : Mat3) : (symPart3D M).IsSymm := by
  ext i j; simp [add_comm]

/-- Cofactor equivariance $(M a) \times (M b) = M^{\mathrm{adj}\,\top}(a \times b)$ on `Vec3` for
all $M \in M_{3 \times 3}(\mathbb{R})$ and $a, b \in \mathbb{R}^3$. -/
theorem euclideanCrossProduct_toEuclideanLin_eq_adjugate (M : Mat3) (a b : Vec3) :
    euclideanCrossProduct (Matrix.toEuclideanLin M a) (Matrix.toEuclideanLin M b) =
      Matrix.toEuclideanLin M.adjugateᵀ (euclideanCrossProduct a b) := by
  simp only [euclideanCrossProduct_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_cross_mulVec]

/-- Invertible cofactor cross-product identity
$(M a) \times (M b) = (\det M)\,M^{-\top}(a \times b)$ when $\det M \ne 0$. -/
theorem euclideanCrossProduct_toEuclideanLin_of_isUnit_det {M : Mat3} (hM : IsUnit M.det)
    (a b : Vec3) :
    euclideanCrossProduct (Matrix.toEuclideanLin M a) (Matrix.toEuclideanLin M b) =
      M.det • Matrix.toEuclideanLin (M⁻¹)ᵀ (euclideanCrossProduct a b) := by
  rw [euclideanCrossProduct_toEuclideanLin_eq_adjugate]
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [M.nonsing_inv_apply hM, smul_smul]
    nth_rw 1 [← hM.unit_spec]
    rw [Units.mul_inv, one_smul]
  rw [hadj, Matrix.transpose_smul, map_smul, LinearMap.smul_apply]

/-! ### 2. Classical Spatial Differential Operators on $\mathbb{R}^3$ -/

/-- Classical divergence $\mathrm{div}\,a(x) = \sum_{i=0}^2 \partial_i a_i(x)$ of a vector field. -/
def div3D (a : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, coordinateDeriv [i] (fun y ↦ a y i) x

lemma div3D_def (a : Vec3 → Vec3) :
    div3D a = fun x ↦ ∑ i : Fin 3, coordinateDeriv [i] (fun y ↦ a y i) x := by rfl

@[simp, grind =] lemma div3D_apply (a : Vec3 → Vec3) (x : Vec3) :
    div3D a x = ∑ i : Fin 3, coordinateDeriv [i] (fun y ↦ a y i) x := by rfl

/-- Row-wise divergence $(\mathrm{div}\,A(x))_i = \sum_{j=0}^2 \partial_j A_{ij}(x)$ of a matrix
field $A : \mathbb{R}^3 \to M_{3 \times 3}(\mathbb{R})$. -/
def matDiv3D (A : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, coordinateDeriv [j] (fun y ↦ A y i j) x

lemma matDiv3D_def (A : Vec3 → Mat3) :
    matDiv3D A =
      fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, coordinateDeriv [j] (fun y ↦ A y i j) x := by
  rfl

@[simp, grind =] lemma matDiv3D_apply (A : Vec3 → Mat3) (x : Vec3) (i : Fin 3) :
    matDiv3D A x i = ∑ j : Fin 3, coordinateDeriv [j] (fun y ↦ A y i j) x := by rfl

/-- Classical curl $\mathrm{curl}\,F : \mathbb{R}^3 \to \mathbb{R}^3$ of a vector field. -/
def curl3D (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![
    coordinateDeriv [1] (fun y ↦ F y 2) x - coordinateDeriv [2] (fun y ↦ F y 1) x,
    coordinateDeriv [2] (fun y ↦ F y 0) x - coordinateDeriv [0] (fun y ↦ F y 2) x,
    coordinateDeriv [0] (fun y ↦ F y 1) x - coordinateDeriv [1] (fun y ↦ F y 0) x]

lemma curl3D_def (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x = WithLp.toLp 2 ![
      coordinateDeriv [1] (fun y ↦ F y 2) x - coordinateDeriv [2] (fun y ↦ F y 1) x,
      coordinateDeriv [2] (fun y ↦ F y 0) x - coordinateDeriv [0] (fun y ↦ F y 2) x,
      coordinateDeriv [0] (fun y ↦ F y 1) x - coordinateDeriv [1] (fun y ↦ F y 0) x] := by rfl

@[simp, grind =] lemma curl3D_apply_zero (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x 0 =
      coordinateDeriv [1] (fun y ↦ F y 2) x - coordinateDeriv [2] (fun y ↦ F y 1) x := by rfl

@[simp, grind =] lemma curl3D_apply_one (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x 1 =
      coordinateDeriv [2] (fun y ↦ F y 0) x - coordinateDeriv [0] (fun y ↦ F y 2) x := by rfl

@[simp, grind =] lemma curl3D_apply_two (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x 2 =
      coordinateDeriv [0] (fun y ↦ F y 1) x - coordinateDeriv [1] (fun y ↦ F y 0) x := by rfl

/-- Cross-gradient matrix $(F \times \nabla v)_{ij} = (F \times \nabla v_j)_i
= \varepsilon^{ikl} F_k \partial_l v_j$. -/
def crossGradMat3D (F v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ euclideanCrossProduct (F x) (gradient (fun y ↦ v y j) x) i

lemma crossGradMat3D_def (F v : Vec3 → Vec3) :
    crossGradMat3D F v =
      fun x ↦ Matrix.of fun i j ↦ euclideanCrossProduct (F x) (gradient (fun y ↦ v y j) x) i := by
  rfl

@[simp, grind =] lemma crossGradMat3D_apply (F v : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    crossGradMat3D F v x i j = euclideanCrossProduct (F x) (gradient (fun y ↦ v y j) x) i := by
  rfl

/-! ### 3. Private Calculus Helpers and Fundamental Vector-Calculus Identities -/

private lemma differentiableAt_coord {a : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ a y i) x :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x ha

private lemma contDiffAt_coord {n : ℕ∞ω} {a : Vec3 → Vec3} {x : Vec3}
    (ha : ContDiffAt ℝ n a x) (i : Fin 3) :
    ContDiffAt ℝ n (fun y ↦ a y i) x :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x ha

private lemma gradient_coord (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    gradient f x i = coordinateDeriv [i] f x := by
  rw [coordinateDeriv_singleton]
  exact gradient_apply_eq_fderiv_apply_single f x i

private lemma coordinateDeriv_add_at {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv [j] (fun y ↦ f y + g y) x =
      coordinateDeriv [j] f x + coordinateDeriv [j] g x := by
  simp only [coordinateDeriv_singleton]
  rw [fderiv_fun_add hf hg, add_apply]

private lemma coordinateDeriv_sub_at {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv [j] (fun y ↦ f y - g y) x =
      coordinateDeriv [j] f x - coordinateDeriv [j] g x := by
  simp only [coordinateDeriv_singleton]
  rw [fderiv_fun_sub hf hg, sub_apply]

private lemma coordinateDeriv_mul_at {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv [j] (fun y ↦ f y * g y) x =
      coordinateDeriv [j] f x * g x + f x * coordinateDeriv [j] g x := by
  simp only [coordinateDeriv_singleton]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma coordinateDeriv_comm_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → F} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    coordinateDeriv [i] (coordinateDeriv [j] f) x =
      coordinateDeriv [j] (coordinateDeriv [i] f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)) := by
    ext y; exact coordinateDeriv_singleton j f y
  have h2 : coordinateDeriv [i] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) := by
    ext y; exact coordinateDeriv_singleton i f y
  rw [coordinateDeriv_singleton, coordinateDeriv_singleton, h1, h2]
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma differentiableAt_coordinateDeriv_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec3 → F} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (j : Fin 3) :
    DifferentiableAt ℝ (coordinateDeriv [j] f) x := by
  have h1 : coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)) := by
    ext y; exact coordinateDeriv_singleton j f y
  rw [h1]
  exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

private lemma fderiv_apply_single_coord {a : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (i j : Fin 3) :
    (fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) i =
      coordinateDeriv [j] (fun y ↦ a y i) x := by
  rw [coordinateDeriv_singleton]
  have hp : (fun y : Vec3 ↦ a y i) = (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ a := rfl
  rw [hp, fderiv_comp x (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt ha,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma fderiv_apply_coord {a : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (v : Vec3) (i : Fin 3) :
    (fderiv ℝ a x v) i = ∑ j : Fin 3, coordinateDeriv [j] (fun y ↦ a y i) x * v j := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, PiLp.add_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    fderiv_apply_single_coord ha, fderiv_apply_single_coord ha, fderiv_apply_single_coord ha,
    Fin.sum_univ_three]
  ring

private lemma adjoint_fderiv_apply_coord {v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) (w : Vec3) (i : Fin 3) :
    ((fderiv ℝ v x).adjoint w) i =
      ∑ j : Fin 3, coordinateDeriv [i] (fun y ↦ v y j) x * w j := by
  have h1 : ((fderiv ℝ v x).adjoint w) i =
      ⟪(fderiv ℝ v x).adjoint w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply]
  rw [h1, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, fderiv_apply_single_coord hv j i]

private lemma toEuclideanLin_symm_apply (L : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    Matrix.toEuclideanLin.symm L.toLinearMap i j = (L (EuclideanSpace.single j (1 : ℝ))) i := by
  have h := congrArg (fun w : Vec3 ↦ w i)
    (congrArg (fun f : Vec3 →ₗ[ℝ] Vec3 ↦ f (EuclideanSpace.single j (1 : ℝ)))
      (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap))
  have hL : (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm L.toLinearMap)
      (EuclideanSpace.single j (1 : ℝ))) i = Matrix.toEuclideanLin.symm L.toLinearMap i j := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct]
  exact hL.symm.trans h

private lemma toEuclideanLin_symm_det (L : Vec3 →L[ℝ] Vec3) :
    (Matrix.toEuclideanLin.symm L.toLinearMap).det = L.toLinearMap.det := by
  have h := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap
  convert h using 2
  ext i j
  rw [toEuclideanLin_symm_apply, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply]

private lemma toEuclideanLin_symm_transpose (L : Vec3 →L[ℝ] Vec3) (v : Vec3) :
    Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm L.toLinearMap)ᵀ v = L.adjoint v := by
  have h1 : (Matrix.toEuclideanLin.symm L.toLinearMap)ᵀ =
      (Matrix.toEuclideanLin.symm L.toLinearMap)ᴴ := rfl
  rw [h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearEquiv.apply_symm_apply]
  rfl

private lemma toEuclideanLin_symm_inv {L : Vec3 →L[ℝ] Vec3} (hL : IsUnit L.toLinearMap.det)
    (v : Vec3) :
    L.inverse v = Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm L.toLinearMap)⁻¹ v := by
  set M := Matrix.toEuclideanLin.symm L.toLinearMap
  have hM : IsUnit M.det := by rwa [toEuclideanLin_symm_det]
  let eL : Vec3 ≃ₗ[ℝ] Vec3 := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin M)
    (Matrix.toEuclideanLin M⁻¹)
    (by
      rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), Matrix.mul_nonsing_inv _ hM,
        Matrix.toLpLin_one])
    (by
      rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), Matrix.nonsing_inv_mul _ hM,
        Matrix.toLpLin_one])
  let e : Vec3 ≃L[ℝ] Vec3 := eL.toContinuousLinearEquiv
  have hLe : (e : Vec3 →L[ℝ] Vec3) = L := ContinuousLinearMap.ext fun x ↦ by
    change Matrix.toEuclideanLin M x = L x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [← hLe, ContinuousLinearMap.inverse_equiv]
  rfl

/-- Annihilation $\mathrm{curl}(\nabla f) = 0$ for any $C^2$ scalar function $f$. -/
theorem curl3D_gradient {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    curl3D (gradient f) x = 0 := by
  have hc (i j : Fin 3) := coordinateDeriv_comm_at hf i j
  have hg (i : Fin 3) : (fun y ↦ gradient f y i) = coordinateDeriv [i] f := by
    ext y; exact gradient_coord f y i
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two, hg,
      hc 1 2, hc 2 0, hc 0 1, sub_self]

/-- Annihilation $\mathrm{div}(\mathrm{curl}\,F) = 0$ for any $C^2$ vector field $F$. -/
theorem div3D_curl3D {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiffAt ℝ 2 F x) :
    div3D (curl3D F) x = 0 := by
  have hc (m : Fin 3) := contDiffAt_coord hF m
  have hd (j m : Fin 3) := differentiableAt_coordinateDeriv_of_contDiffAt (hc m) j
  have hcomm (m i j : Fin 3) := coordinateDeriv_comm_at (hc m) i j
  rw [div3D_apply, Fin.sum_univ_three]
  simp only [curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  rw [coordinateDeriv_sub_at 0 (hd 1 2) (hd 2 1),
    coordinateDeriv_sub_at 1 (hd 2 0) (hd 0 2),
    coordinateDeriv_sub_at 2 (hd 0 1) (hd 1 0),
    hcomm 2 0 1, hcomm 0 1 2, hcomm 1 2 0]
  ring

/-- Divergence of a cross product:
$\mathrm{div}(a \times b) = \langle b, \mathrm{curl}\,a \rangle
  - \langle a, \mathrm{curl}\,b \rangle$. -/
theorem div3D_euclideanCrossProduct {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    div3D (fun y ↦ euclideanCrossProduct (a y) (b y)) x =
      ⟪b x, curl3D a x⟫_ℝ - ⟪a x, curl3D b x⟫_ℝ := by
  have hda (i : Fin 3) := differentiableAt_coord ha i
  have hdb (i : Fin 3) := differentiableAt_coord hb i
  rw [div3D_apply, Fin.sum_univ_three, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [euclideanCrossProduct_apply_zero, euclideanCrossProduct_apply_one,
    euclideanCrossProduct_apply_two, curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two,
    RCLike.inner_apply, conj_trivial]
  rw [coordinateDeriv_sub_at 0 ((hda 1).fun_mul (hdb 2)) ((hda 2).fun_mul (hdb 1)),
    coordinateDeriv_sub_at 1 ((hda 2).fun_mul (hdb 0)) ((hda 0).fun_mul (hdb 2)),
    coordinateDeriv_sub_at 2 ((hda 0).fun_mul (hdb 1)) ((hda 1).fun_mul (hdb 0)),
    coordinateDeriv_mul_at 0 (hda 1) (hdb 2), coordinateDeriv_mul_at 0 (hda 2) (hdb 1),
    coordinateDeriv_mul_at 1 (hda 2) (hdb 0), coordinateDeriv_mul_at 1 (hda 0) (hdb 2),
    coordinateDeriv_mul_at 2 (hda 0) (hdb 1), coordinateDeriv_mul_at 2 (hda 1) (hdb 0)]
  ring

/-- Divergence of a dyadic outer product:
$\mathrm{div}(a \otimes b) = \mathrm{D}a(b) + (\mathrm{div}\,b)\,a$. -/
theorem matDiv3D_vecMulVec {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    matDiv3D (fun y ↦ Matrix.vecMulVec (a y).ofLp (b y).ofLp) x =
      fderiv ℝ a x (b x) + div3D b x • a x := by
  have hda (i : Fin 3) := differentiableAt_coord ha i
  have hdb (i : Fin 3) := differentiableAt_coord hb i
  ext i
  rw [matDiv3D_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fderiv_apply_coord ha,
    div3D_apply]
  simp only [Fin.sum_univ_three, Matrix.vecMulVec_apply]
  rw [coordinateDeriv_mul_at 0 (hda i) (hdb 0),
    coordinateDeriv_mul_at 1 (hda i) (hdb 1),
    coordinateDeriv_mul_at 2 (hda i) (hdb 2)]
  ring

/-- Curl of a cross product:
$\mathrm{curl}(a \times b) =
  [b, a] + (\mathrm{div}\,b)a - (\mathrm{div}\,a)b$. -/
theorem curl3D_euclideanCrossProduct {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    curl3D (fun y ↦ euclideanCrossProduct (a y) (b y)) x =
      VectorField.lieBracket ℝ b a x + div3D b x • a x - div3D a x • b x := by
  have hda (i : Fin 3) := differentiableAt_coord ha i
  have hdb (i : Fin 3) := differentiableAt_coord hb i
  ext i
  rw [VectorField.lieBracket]
  fin_cases i
  · simp only [Fin.zero_eta, curl3D_apply_zero, euclideanCrossProduct_apply_one,
      euclideanCrossProduct_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, fderiv_apply_coord ha, fderiv_apply_coord hb, div3D_apply, Fin.sum_univ_three]
    rw [coordinateDeriv_sub_at 1 ((hda 0).fun_mul (hdb 1)) ((hda 1).fun_mul (hdb 0)),
      coordinateDeriv_sub_at 2 ((hda 2).fun_mul (hdb 0)) ((hda 0).fun_mul (hdb 2)),
      coordinateDeriv_mul_at 1 (hda 0) (hdb 1), coordinateDeriv_mul_at 1 (hda 1) (hdb 0),
      coordinateDeriv_mul_at 2 (hda 2) (hdb 0), coordinateDeriv_mul_at 2 (hda 0) (hdb 2)]
    ring
  · simp only [Fin.mk_one, curl3D_apply_one, euclideanCrossProduct_apply_zero,
      euclideanCrossProduct_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, fderiv_apply_coord ha, fderiv_apply_coord hb, div3D_apply, Fin.sum_univ_three]
    rw [coordinateDeriv_sub_at 2 ((hda 1).fun_mul (hdb 2)) ((hda 2).fun_mul (hdb 1)),
      coordinateDeriv_sub_at 0 ((hda 0).fun_mul (hdb 1)) ((hda 1).fun_mul (hdb 0)),
      coordinateDeriv_mul_at 2 (hda 1) (hdb 2), coordinateDeriv_mul_at 2 (hda 2) (hdb 1),
      coordinateDeriv_mul_at 0 (hda 0) (hdb 1), coordinateDeriv_mul_at 0 (hda 1) (hdb 0)]
    ring
  · simp only [Fin.reduceFinMk, curl3D_apply_two, euclideanCrossProduct_apply_zero,
      euclideanCrossProduct_apply_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, fderiv_apply_coord ha, fderiv_apply_coord hb, div3D_apply, Fin.sum_univ_three]
    rw [coordinateDeriv_sub_at 0 ((hda 2).fun_mul (hdb 0)) ((hda 0).fun_mul (hdb 2)),
      coordinateDeriv_sub_at 1 ((hda 1).fun_mul (hdb 2)) ((hda 2).fun_mul (hdb 1)),
      coordinateDeriv_mul_at 0 (hda 2) (hdb 0), coordinateDeriv_mul_at 0 (hda 0) (hdb 2),
      coordinateDeriv_mul_at 1 (hda 1) (hdb 2), coordinateDeriv_mul_at 1 (hda 2) (hdb 1)]
    ring

/-- Cross-gradient divergence identity
$\mathrm{div}[(F \times \nabla v)^\top] = \mathrm{D}v(\mathrm{curl}\,F)$ for $C^1$ field $F$
and $C^2$ field $v$. -/
theorem matDiv3D_transpose_crossGradMat3D {F v : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) (hv : ContDiffAt ℝ 2 v x) :
    matDiv3D (fun y ↦ (crossGradMat3D F v y)ᵀ) x = fderiv ℝ v x (curl3D F x) := by
  ext i
  have hvi : ContDiffAt ℝ 2 (fun y ↦ v y i) x := contDiffAt_coord hv i
  have hdgrad : DifferentiableAt ℝ (gradient (fun y ↦ v y i)) x :=
    (hvi.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiv_eq : matDiv3D (fun y ↦ (crossGradMat3D F v y)ᵀ) x i =
      div3D (fun y ↦ euclideanCrossProduct (F y) (gradient (fun z ↦ v z i) y)) x := by
    simp [matDiv3D_apply, div3D_apply, crossGradMat3D_apply]
  rw [hdiv_eq, div3D_euclideanCrossProduct hF hdgrad, curl3D_gradient hvi, inner_zero_right,
    sub_zero, PiLp.inner_apply, fderiv_apply_coord (hv.differentiableAt (by norm_num))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, gradient_coord, mul_comm]

/-! ### 4. Proxy Pullbacks, Pushforwards, and Lie Derivatives -/

/-- Pullback $(\Psi^{1*} F)(x) = (\mathrm{D}\Psi(x))^* F(\Psi(x))$ of a $1$-form proxy
along $\Psi$. -/
def pullbackOneForm3D (Ψ F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (fderiv ℝ Ψ x).adjoint (F (Ψ x))

lemma pullbackOneForm3D_def (Ψ F : Vec3 → Vec3) :
    pullbackOneForm3D Ψ F = fun x ↦ (fderiv ℝ Ψ x).adjoint (F (Ψ x)) := by rfl

@[simp, grind =] lemma pullbackOneForm3D_apply (Ψ F : Vec3 → Vec3) (x : Vec3) :
    pullbackOneForm3D Ψ F x = (fderiv ℝ Ψ x).adjoint (F (Ψ x)) := by rfl

/-- Pullback $(\Psi^{2*} F)(x) = \det(\mathrm{D}\Psi(x))\,(\Psi^* F)(x)$ of a
$2$-form proxy along $\Psi$. -/
def pullbackTwoForm3D (Ψ F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (fderiv ℝ Ψ x).toLinearMap.det • VectorField.pullback ℝ Ψ F x

lemma pullbackTwoForm3D_def (Ψ F : Vec3 → Vec3) :
    pullbackTwoForm3D Ψ F =
      fun x ↦ (fderiv ℝ Ψ x).toLinearMap.det • VectorField.pullback ℝ Ψ F x := by rfl

@[simp, grind =] lemma pullbackTwoForm3D_apply (Ψ F : Vec3 → Vec3) (x : Vec3) :
    pullbackTwoForm3D Ψ F x =
      (fderiv ℝ Ψ x).toLinearMap.det • VectorField.pullback ℝ Ψ F x := by rfl

/-- Pushforward $(\Psi_* F)(x) = \mathrm{D}\Psi(\Psi^{-1}(x))\,F(\Psi^{-1}(x))$ of a vector field
along a diffeomorphism $\Psi$ with explicit inverse $\Psi_{\mathrm{inv}}$. -/
def pushforwardVec3D (Ψ Ψ_inv F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fderiv ℝ Ψ (Ψ_inv x) (F (Ψ_inv x))

lemma pushforwardVec3D_def (Ψ Ψ_inv F : Vec3 → Vec3) :
    pushforwardVec3D Ψ Ψ_inv F = fun x ↦ fderiv ℝ Ψ (Ψ_inv x) (F (Ψ_inv x)) := by rfl

@[simp, grind =] lemma pushforwardVec3D_apply (Ψ Ψ_inv F : Vec3 → Vec3) (x : Vec3) :
    pushforwardVec3D Ψ Ψ_inv F x = fderiv ℝ Ψ (Ψ_inv x) (F (Ψ_inv x)) := by rfl

/-- $1$-form proxy Lie derivative $\mathcal{L}^1_v F = \mathrm{D}F(v) + (\mathrm{D}v)^* F$. -/
def lieDerivOneForm3D (v F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fderiv ℝ F x (v x) + (fderiv ℝ v x).adjoint (F x)

lemma lieDerivOneForm3D_def (v F : Vec3 → Vec3) :
    lieDerivOneForm3D v F = fun x ↦ fderiv ℝ F x (v x) + (fderiv ℝ v x).adjoint (F x) := by rfl

@[simp, grind =] lemma lieDerivOneForm3D_apply (v F : Vec3 → Vec3) (x : Vec3) :
    lieDerivOneForm3D v F x = fderiv ℝ F x (v x) + (fderiv ℝ v x).adjoint (F x) := by rfl

/-- $2$-form proxy Lie derivative $\mathcal{L}^{2\mathrm{f}}_v F = [v, F] + (\mathrm{div}\,v) F$. -/
def lieDerivTwoForm3D (v F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  VectorField.lieBracket ℝ v F x + div3D v x • F x

lemma lieDerivTwoForm3D_def (v F : Vec3 → Vec3) :
    lieDerivTwoForm3D v F = fun x ↦ VectorField.lieBracket ℝ v F x + div3D v x • F x := by rfl

@[simp, grind =] lemma lieDerivTwoForm3D_apply (v F : Vec3 → Vec3) (x : Vec3) :
    lieDerivTwoForm3D v F x = VectorField.lieBracket ℝ v F x + div3D v x • F x := by rfl

/-! ### 5. Cartan, Pullback-Product, Pairing, and Curl-Intertwining Theorems -/

/-- Cartan's magic formula on $1$-form proxies:
$\mathcal{L}^1_v F = (\mathrm{curl}\,F) \times v + \nabla \langle F, v \rangle$. -/
theorem lieDerivOneForm3D_eq_curl_cross_add_gradient_inner {v F : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) (hF : DifferentiableAt ℝ F x) :
    lieDerivOneForm3D v F x =
      euclideanCrossProduct (curl3D F x) (v x) + gradient (fun y ↦ ⟪F y, v y⟫_ℝ) x := by
  have hdv (i : Fin 3) := differentiableAt_coord hv i
  have hdF (i : Fin 3) := differentiableAt_coord hF i
  have h_inner_eq : (fun y ↦ ⟪F y, v y⟫_ℝ) =
      fun y ↦ F y 0 * v y 0 + F y 1 * v y 1 + F y 2 * v y 2 := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, mul_comm]
  ext i
  rw [lieDerivOneForm3D_apply, PiLp.add_apply, PiLp.add_apply, fderiv_apply_coord hF,
    adjoint_fderiv_apply_coord hv, gradient_coord, h_inner_eq]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
      euclideanCrossProduct_apply_zero, euclideanCrossProduct_apply_one,
      euclideanCrossProduct_apply_two, curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  · rw [coordinateDeriv_add_at 0 (((hdF 0).fun_mul (hdv 0)).fun_add ((hdF 1).fun_mul (hdv 1)))
        ((hdF 2).fun_mul (hdv 2)),
      coordinateDeriv_add_at 0 ((hdF 0).fun_mul (hdv 0)) ((hdF 1).fun_mul (hdv 1)),
      coordinateDeriv_mul_at 0 (hdF 0) (hdv 0),
      coordinateDeriv_mul_at 0 (hdF 1) (hdv 1),
      coordinateDeriv_mul_at 0 (hdF 2) (hdv 2)]
    ring
  · rw [coordinateDeriv_add_at 1 (((hdF 0).fun_mul (hdv 0)).fun_add ((hdF 1).fun_mul (hdv 1)))
        ((hdF 2).fun_mul (hdv 2)),
      coordinateDeriv_add_at 1 ((hdF 0).fun_mul (hdv 0)) ((hdF 1).fun_mul (hdv 1)),
      coordinateDeriv_mul_at 1 (hdF 0) (hdv 0),
      coordinateDeriv_mul_at 1 (hdF 1) (hdv 1),
      coordinateDeriv_mul_at 1 (hdF 2) (hdv 2)]
    ring
  · rw [coordinateDeriv_add_at 2 (((hdF 0).fun_mul (hdv 0)).fun_add ((hdF 1).fun_mul (hdv 1)))
        ((hdF 2).fun_mul (hdv 2)),
      coordinateDeriv_add_at 2 ((hdF 0).fun_mul (hdv 0)) ((hdF 1).fun_mul (hdv 1)),
      coordinateDeriv_mul_at 2 (hdF 0) (hdv 0),
      coordinateDeriv_mul_at 2 (hdF 1) (hdv 1),
      coordinateDeriv_mul_at 2 (hdF 2) (hdv 2)]
    ring

/-- Cartan's magic formula on $2$-form proxies:
$\mathcal{L}^{2\mathrm{f}}_v F = \mathrm{curl}(F \times v) + (\mathrm{div}\,F)\,v$. -/
theorem lieDerivTwoForm3D_eq_curl_cross_add_div_smul {v F : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) (hF : DifferentiableAt ℝ F x) :
    lieDerivTwoForm3D v F x =
      curl3D (fun y ↦ euclideanCrossProduct (F y) (v y)) x + div3D F x • v x := by
  rw [curl3D_euclideanCrossProduct hF hv, lieDerivTwoForm3D_apply, sub_add_cancel]

/-- Wedge-product identity for $2$-form and vector-field pullbacks:
$\Psi^{2*} F \times \Psi^* G = \Psi^{1*}(F \times G)$ whenever $\det(\mathrm{D}\Psi(x))$
is a unit. -/
theorem pullbackTwoForm3D_cross_pullback {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : IsUnit (fderiv ℝ Ψ x).toLinearMap.det) (F G : Vec3 → Vec3) :
    euclideanCrossProduct (pullbackTwoForm3D Ψ F x) (VectorField.pullback ℝ Ψ G x) =
      pullbackOneForm3D Ψ (fun y ↦ euclideanCrossProduct (F y) (G y)) x := by
  set M := Matrix.toEuclideanLin.symm (fderiv ℝ Ψ x).toLinearMap
  have hM : IsUnit M.det := by rwa [toEuclideanLin_symm_det]
  have hinv_det : IsUnit M⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hM.ringInverse
  rw [pullbackTwoForm3D_apply, map_smul, LinearMap.smul_apply, VectorField.pullback,
    VectorField.pullback, toEuclideanLin_symm_inv hΨ, toEuclideanLin_symm_inv hΨ,
    ← toEuclideanLin_symm_det, euclideanCrossProduct_toEuclideanLin_of_isUnit_det hinv_det,
    Matrix.nonsing_inv_nonsing_inv _ hM, smul_smul, Matrix.det_nonsing_inv,
    Ring.mul_inverse_cancel _ hM, one_smul, pullbackOneForm3D_apply,
    ← toEuclideanLin_symm_transpose]

/-- Wedge-product identity for $1$-form pullbacks:
$\Psi^{1*} F \times \Psi^{1*} G = \Psi^{2*}(F \times G)$ whenever $\det(\mathrm{D}\Psi(x))$
is a unit. -/
theorem pullbackOneForm3D_cross_pullbackOneForm3D {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : IsUnit (fderiv ℝ Ψ x).toLinearMap.det) (F G : Vec3 → Vec3) :
    euclideanCrossProduct (pullbackOneForm3D Ψ F x) (pullbackOneForm3D Ψ G x) =
      pullbackTwoForm3D Ψ (fun y ↦ euclideanCrossProduct (F y) (G y)) x := by
  set M := Matrix.toEuclideanLin.symm (fderiv ℝ Ψ x).toLinearMap
  have hM : IsUnit M.det := by rwa [toEuclideanLin_symm_det]
  have htr_det : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]; exact hM
  rw [pullbackOneForm3D_apply, pullbackOneForm3D_apply, ← toEuclideanLin_symm_transpose,
    ← toEuclideanLin_symm_transpose, euclideanCrossProduct_toEuclideanLin_of_isUnit_det htr_det,
    Matrix.det_transpose, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    pullbackTwoForm3D_apply, VectorField.pullback, toEuclideanLin_symm_inv hΨ,
    ← toEuclideanLin_symm_det]

/-- Naturality of the pairing between $1$-form and vector-field pullbacks:
$\langle \Psi^{1*} X, \Psi^* Y \rangle = \langle X \circ \Psi, Y \circ \Psi \rangle$ whenever
$\det(\mathrm{D}\Psi(x))$ is a unit. -/
theorem inner_pullbackOneForm3D_pullback {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : IsUnit (fderiv ℝ Ψ x).toLinearMap.det) (X Y : Vec3 → Vec3) :
    ⟪pullbackOneForm3D Ψ X x, VectorField.pullback ℝ Ψ Y x⟫_ℝ =
      ⟪X (Ψ x), Y (Ψ x)⟫_ℝ := by
  set M := Matrix.toEuclideanLin.symm (fderiv ℝ Ψ x).toLinearMap
  have hM : IsUnit M.det := by rwa [toEuclideanLin_symm_det]
  rw [pullbackOneForm3D_apply, ContinuousLinearMap.adjoint_inner_left, VectorField.pullback,
    toEuclideanLin_symm_inv hΨ]
  have hact : (fderiv ℝ Ψ x) (Matrix.toEuclideanLin M⁻¹ (Y (Ψ x))) = Y (Ψ x) := by
    have hL : (fderiv ℝ Ψ x).toLinearMap = Matrix.toEuclideanLin M :=
      (Matrix.toEuclideanLin.apply_symm_apply _).symm
    change (fderiv ℝ Ψ x).toLinearMap (Matrix.toEuclideanLin M⁻¹ (Y (Ψ x))) = Y (Ψ x)
    rw [hL, ← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul (q := 2),
      Matrix.mul_nonsing_inv _ hM, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hact]

/-- For volume-preserving maps ($\det(\mathrm{D}\Psi(x)) = 1$), $2$-form and vector-field pullbacks
coincide: $\Psi^{2*} F(x) = \Psi^* F(x)$. -/
theorem pullbackTwoForm3D_eq_pullback_of_det_eq_one {Ψ : Vec3 → Vec3} {x : Vec3}
    (hdet : (fderiv ℝ Ψ x).toLinearMap.det = 1) (F : Vec3 → Vec3) :
    pullbackTwoForm3D Ψ F x = VectorField.pullback ℝ Ψ F x := by
  rw [pullbackTwoForm3D_apply, hdet, one_smul]

/-- Along a divergence-free vector field ($\mathrm{div}\,v(x) = 0$), the $2$-form Lie derivative
coincides with the vector-field Lie bracket:
$\mathcal{L}^{2\mathrm{f}}_v F(x) = [v, F](x)$. -/
theorem lieDerivTwoForm3D_eq_lieBracket_of_div3D_eq_zero {v : Vec3 → Vec3} {x : Vec3}
    (hdiv : div3D v x = 0) (F : Vec3 → Vec3) :
    lieDerivTwoForm3D v F x = VectorField.lieBracket ℝ v F x := by
  rw [lieDerivTwoForm3D_apply, hdiv, zero_smul, add_zero]

/-- Intertwining of $\mathrm{curl}$ and Lie derivatives along a divergence-free field:
if $v \in C^2$, $\Theta \in C^3$, and $\mathrm{div}\,v(x) = 0$, then
$\mathrm{curl}(\mathcal{L}^1_v \Theta)(x) = [v, \mathrm{curl}\,\Theta](x)$. -/
theorem curl3D_lieDerivOneForm3D_of_div3D_eq_zero {v Θ : Vec3 → Vec3} {x : Vec3}
    (hv : ContDiff ℝ 2 v) (hΘ : ContDiff ℝ 3 Θ) (hdiv : div3D v x = 0) :
    curl3D (lieDerivOneForm3D v Θ) x = VectorField.lieBracket ℝ v (curl3D Θ) x := by
  have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hΘ_diff : Differentiable ℝ Θ := hΘ.differentiable (by norm_num)
  have hcartan : lieDerivOneForm3D v Θ =
      fun y ↦ euclideanCrossProduct (curl3D Θ y) (v y) + gradient (fun z ↦ ⟪Θ z, v z⟫_ℝ) y := by
    ext y i
    rw [lieDerivOneForm3D_eq_curl_cross_add_gradient_inner (hv_diff y) (hΘ_diff y)]
  have hΘ2 : ContDiff ℝ 2 Θ := hΘ.of_le (by norm_num)
  have h_inner_c2 : ContDiff ℝ 2 (fun z ↦ ⟪Θ z, v z⟫_ℝ) := hΘ2.inner ℝ hv
  have h_curl_c2 : ContDiff ℝ 2 (curl3D Θ) := by
    have hpd (i j : Fin 3) : ContDiff ℝ 2 (coordinateDeriv [i] (fun z ↦ Θ z j)) := by
      have hj : ContDiff ℝ 3 (fun z ↦ Θ z j) :=
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hΘ
      have h1 : coordinateDeriv [i] (fun z ↦ Θ z j) =
          fun y ↦ fderiv ℝ (fun z ↦ Θ z j) y (EuclideanSpace.single i (1 : ℝ)) := by
        ext y; exact coordinateDeriv_singleton i _ y
      rw [h1]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        (hj.fderiv_right (m := 2) (by norm_num))
    refine contDiff_piLp' 2 fun k ↦ ?_
    fin_cases k
    · exact (hpd 1 2).sub (hpd 2 1)
    · exact (hpd 2 0).sub (hpd 0 2)
    · exact (hpd 0 1).sub (hpd 1 0)
  have h_curl_diff : Differentiable ℝ (curl3D Θ) := h_curl_c2.differentiable (by norm_num)
  have hd_cross : DifferentiableAt ℝ (fun y ↦ euclideanCrossProduct (curl3D Θ y) (v y)) x := by
    have heq : (fun y ↦ euclideanCrossProduct (curl3D Θ y) (v y)) =
        fun y ↦ euclideanCrossProductCLM (curl3D Θ y) (v y) := by
      ext y i; simp [euclideanCrossProductCLM_apply]
    rw [heq]
    exact (euclideanCrossProductCLM.differentiableAt.comp x (h_curl_diff x)).clm_apply (hv_diff x)
  have hd_grad : DifferentiableAt ℝ (gradient (fun z ↦ ⟪Θ z, v z⟫_ℝ)) x :=
    (h_inner_c2.contDiffAt.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcurl_add : curl3D (fun y ↦ euclideanCrossProduct (curl3D Θ y) (v y) +
      gradient (fun z ↦ ⟪Θ z, v z⟫_ℝ) y) x =
      curl3D (fun y ↦ euclideanCrossProduct (curl3D Θ y) (v y)) x +
        curl3D (gradient (fun z ↦ ⟪Θ z, v z⟫_ℝ)) x := by
    have h1 (i : Fin 3) := differentiableAt_coord hd_cross i
    have h2 (i : Fin 3) := differentiableAt_coord hd_grad i
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
    · rw [coordinateDeriv_add_at 1 (h1 2) (h2 2), coordinateDeriv_add_at 2 (h1 1) (h2 1)]; ring
    · rw [coordinateDeriv_add_at 2 (h1 0) (h2 0), coordinateDeriv_add_at 0 (h1 2) (h2 2)]; ring
    · rw [coordinateDeriv_add_at 0 (h1 1) (h2 1), coordinateDeriv_add_at 1 (h1 0) (h2 0)]; ring
  rw [hcartan, hcurl_add, curl3D_gradient h_inner_c2.contDiffAt, add_zero,
    curl3D_euclideanCrossProduct (h_curl_diff x) (hv_diff x),
    hdiv, zero_smul, add_zero, div3D_curl3D hΘ2.contDiffAt, zero_smul, sub_zero]

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

private lemma coordinateDeriv_sin_coord2 (j : Fin 3) (x : Vec3) :
    coordinateDeriv [j] (fun y : Vec3 ↦ Real.sin (y 2)) x =
      if j = 2 then Real.cos (x 2) else 0 := by
  have hd := (Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  rw [coordinateDeriv_singleton]
  change fderiv ℝ (Real.sin ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x
      (EuclideanSpace.single j (1 : ℝ)) = _
  rw [hd.fderiv]
  fin_cases j <;> simp

private lemma coordinateDeriv_cos_coord2 (j : Fin 3) (x : Vec3) :
    coordinateDeriv [j] (fun y : Vec3 ↦ Real.cos (y 2)) x =
      if j = 2 then -Real.sin (x 2) else 0 := by
  have hd := (Real.hasDerivAt_cos (x 2)).hasFDerivAt.comp x
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  rw [coordinateDeriv_singleton]
  change fderiv ℝ (Real.cos ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x
      (EuclideanSpace.single j (1 : ℝ)) = _
  rw [hd.fderiv]
  fin_cases j <;> simp

/-- Beltrami eigenfield witness: $A(x) = (\sin x_2, \cos x_2, 0)$ satisfies
$\mathrm{curl}\,A = A \ne 0$ and $\mathrm{div}\,A = 0$. -/
theorem curl3D_helical_witness :
    let A : Vec3 → Vec3 := fun x ↦ WithLp.toLp 2 ![Real.sin (x 2), Real.cos (x 2), 0]
    (∀ x, curl3D A x = A x) ∧ (∀ x, div3D A x = 0) ∧ A 0 ≠ 0 := by
  intro A
  have hA0 : (fun y : Vec3 ↦ A y 0) = fun y ↦ Real.sin (y 2) := by ext y; simp [A]
  have hA1 : (fun y : Vec3 ↦ A y 1) = fun y ↦ Real.cos (y 2) := by ext y; simp [A]
  have hA2 : (fun y : Vec3 ↦ A y 2) = fun _ ↦ 0 := by ext y; simp [A]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [curl3D_apply_zero, hA2, hA1, coordinateDeriv_const (0 : ℝ) (by simp), Pi.zero_apply,
        coordinateDeriv_cos_coord2]; simp [A]
    · rw [curl3D_apply_one, hA0, hA2, coordinateDeriv_const (0 : ℝ) (by simp), Pi.zero_apply,
        coordinateDeriv_sin_coord2]; simp [A]
    · rw [curl3D_apply_two, hA1, hA0, coordinateDeriv_cos_coord2,
        coordinateDeriv_sin_coord2]; simp [A]
  · rw [div3D_apply, Fin.sum_univ_three, hA0, hA1, hA2,
      coordinateDeriv_sin_coord2, coordinateDeriv_cos_coord2,
      coordinateDeriv_const (0 : ℝ) (by simp)]
    simp
  · intro h0
    have h1 := congrArg (fun w : Vec3 ↦ w 1) h0
    simp [A] at h1

/-- Sharpness of $\mathrm{div}\,v = 0$ in `curl3D_lieDerivOneForm3D_of_div3D_eq_zero`:
for the radial dilation $v(x) = x$ ($\mathrm{div}\,v = 3 \ne 0$) and $\Theta(x) = (0, x_0, 0)$,
$\mathrm{curl}(\mathcal{L}^1_v \Theta)(0) = (0, 0, 2) \ne (0, 0, -1) =
[v, \mathrm{curl}\,\Theta](0)$. -/
theorem not_curl3D_lieDerivOneForm3D_of_nonzero_div :
    ∃ v Θ : Vec3 → Vec3, ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ Θ ∧
      curl3D (lieDerivOneForm3D v Θ) 0 ≠ VectorField.lieBracket ℝ v (curl3D Θ) 0 := by
  let LΘ : Vec3 →L[ℝ] Vec3 :=
    (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  refine ⟨id, LΘ, contDiff_id, LΘ.contDiff, ?_⟩
  intro h_eq
  have hLΘ_apply (y : Vec3) (k : Fin 3) : LΘ y k = if k = 1 then y 0 else 0 := by
    fin_cases k <;> simp [LΘ]
  have hp_coord (i j : Fin 3) (y : Vec3) :
      coordinateDeriv [j] (fun z : Vec3 ↦ z i) y = if i = j then 1 else 0 := by
    have hd := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := y)
    rw [coordinateDeriv_singleton]
    change fderiv ℝ (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) y
        (EuclideanSpace.single j (1 : ℝ)) = _
    rw [hd.fderiv]; simp
  have hΘ0 : (fun z : Vec3 ↦ LΘ z 0) = fun _ ↦ 0 := by ext z; simp [hLΘ_apply]
  have hΘ1 : (fun z : Vec3 ↦ LΘ z 1) = fun z ↦ z 0 := by ext z; simp [hLΘ_apply]
  have hΘ2 : (fun z : Vec3 ↦ LΘ z 2) = fun _ ↦ 0 := by ext z; simp [hLΘ_apply]
  have hΘ_curl : curl3D LΘ = fun _ ↦ WithLp.toLp 2 ![0, 0, 1] := by
    ext y k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [curl3D_apply_zero, hΘ2, hΘ1, coordinateDeriv_const (0 : ℝ) (by simp), hp_coord]; simp
    · rw [curl3D_apply_one, hΘ0, hΘ2, coordinateDeriv_const (0 : ℝ) (by simp),
        coordinateDeriv_const (0 : ℝ) (by simp)]; simp
    · rw [curl3D_apply_two, hΘ1, hΘ0, hp_coord, coordinateDeriv_const (0 : ℝ) (by simp)]; simp
  have h_lie1 : lieDerivOneForm3D id LΘ = fun y ↦ (2 : ℝ) • LΘ y := by
    ext y k
    rw [lieDerivOneForm3D_apply, LΘ.fderiv, fderiv_id, ContinuousLinearMap.adjoint_id]
    simp [two_smul]
  have hlhs : curl3D (lieDerivOneForm3D id LΘ) 0 2 = 2 := by
    rw [h_lie1, curl3D_apply_two]
    have hL1 : (fun y : Vec3 ↦ ((2 : ℝ) • LΘ y) 1) = fun y ↦ 2 * y 0 := by
      ext y; simp [hLΘ_apply]
    have hL0 : (fun y : Vec3 ↦ ((2 : ℝ) • LΘ y) 0) = fun _ ↦ 0 := by
      ext y; simp [hLΘ_apply]
    rw [hL1, hL0, coordinateDeriv_const (0 : ℝ) (by simp), Pi.zero_apply, sub_zero]
    have hd : HasFDerivAt (fun z : Vec3 ↦ 2 * z 0)
        ((2 : ℝ) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)) 0 := by
      simpa using
        ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := (0 : Vec3))).const_mul 2
    rw [coordinateDeriv_singleton, hd.fderiv]; simp
  have hrhs : VectorField.lieBracket ℝ id (curl3D LΘ) 0 2 = -1 := by
    rw [hΘ_curl, VectorField.lieBracket, fderiv_fun_const, fderiv_id]
    simp
  have h2 := congrArg (fun w : Vec3 ↦ w 2) h_eq
  linarith

end VectorCalculus3D
