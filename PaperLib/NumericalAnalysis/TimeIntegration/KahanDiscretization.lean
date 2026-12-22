module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Kahan–Hirota–Kimura Discretization of Quadratic Vector Fields

This module develops quadratic vector fields on modules (with symmetric bilinear quadratic part),
their $R$-module structure and canonical correspondence with Mathlib's `QuadraticMap`, the
Kahan–Hirota–Kimura (KHK) symmetric bilinear discretization operator, linear and affine
equivariance of Kahan steps, explicit birational forward and backward time-step inversion,
Fréchet differentiability and the closed-form Jacobian of the KHK map over complete nontrivially
normed fields, and a coupled two-dimensional birational step instantiation.

## Main declarations

- `QuadraticVectorField`, `QuadraticVectorField.toQuadraticMap`,
  `QuadraticVectorField.ofQuadraticMap`, `QuadraticVectorField.eval`,
  `QuadraticVectorField.jacobian`, `QuadraticVectorField.mapLinearEquiv`,
  `QuadraticVectorField.affineTransform`
- `QuadraticVectorField.kahanRHS`, `QuadraticVectorField.polarize`,
  `QuadraticVectorField.IsKahanStep`, `QuadraticVectorField.kahanOp`,
  `QuadraticVectorField.jacobianMatrix`, `QuadraticVectorField.kahanMatrix`,
  `QuadraticVectorField.kahanMap`, `QuadraticVectorField.kahanMapJacobian`
- `QuadraticVectorField.kahanMap_neg_kahanMap`, `QuadraticVectorField.hasFDerivAt_eval`,
  `QuadraticVectorField.hasFDerivAt_kahanMap`, `QuadraticVectorField.twoDimKahanField`,
  `QuadraticVectorField.kahanMap_neg_kahanMap_twoDimKahanField`

## References

* Süleyman Yıldız, Murat Uzunca, Bülent Karasözen, *Intrusive and non-intrusive reduced order
  modeling of the rotating thermal shallow water equation*, arXiv:2104.00213 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section Basic

/-- A quadratic vector field on an $R$-module $V$, consisting of a constant vector $c \in V$, an
$R$-linear map $L : V \to_R V$, and a symmetric $R$-bilinear map $Q : V \times V \to V$,
representing the polynomial map $f(x) = c + L(x) + Q(x, x)$. -/
@[ext]
structure QuadraticVectorField (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  /-- The constant term $f(0)$ of the quadratic vector field. -/
  const : V
  /-- The linear part $Df(0)$ of the quadratic vector field. -/
  lin : V →ₗ[R] V
  /-- The symmetric bilinear part of the quadratic vector field. -/
  quad : V →ₗ[R] V →ₗ[R] V
  /-- Symmetry of the bilinear part: $Q(u, v) = Q(v, u)$ for all $u, v \in V$. -/
  quad_symm : ∀ u v : V, quad u v = quad v u

namespace QuadraticVectorField

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The zero quadratic vector field on $V$, with zero constant, linear, and bilinear parts. -/
instance : Zero (QuadraticVectorField R V) := ⟨⟨0, 0, 0, fun _ _ ↦ rfl⟩⟩

/-- `QuadraticVectorField R V` is inhabited by the zero quadratic vector field. -/
instance : Inhabited (QuadraticVectorField R V) := ⟨0⟩

/-- The constant term of the zero quadratic vector field is $0$. -/
@[simp, grind =] lemma zero_const : (0 : QuadraticVectorField R V).const = 0 := rfl

/-- The linear part of the zero quadratic vector field is $0$. -/
@[simp, grind =] lemma zero_lin : (0 : QuadraticVectorField R V).lin = 0 := rfl

/-- The symmetric bilinear part of the zero quadratic vector field is $0$. -/
@[simp, grind =] lemma zero_quad : (0 : QuadraticVectorField R V).quad = 0 := rfl

/-- Pointwise addition of quadratic vector fields on $V$. -/
instance : Add (QuadraticVectorField R V) :=
  ⟨fun f g ↦ ⟨f.const + g.const, f.lin + g.lin, f.quad + g.quad, fun u v ↦ by
    simp only [LinearMap.add_apply, f.quad_symm u v, g.quad_symm u v]⟩⟩

/-- The constant term of a sum of quadratic vector fields is the sum of their constant terms. -/
@[simp, grind =] lemma add_const (f g : QuadraticVectorField R V) :
    (f + g).const = f.const + g.const := rfl

/-- The linear part of a sum of quadratic vector fields is the sum of their linear parts. -/
@[simp, grind =] lemma add_lin (f g : QuadraticVectorField R V) :
    (f + g).lin = f.lin + g.lin := rfl

/-- The bilinear part of a sum of quadratic vector fields is the sum of their bilinear parts. -/
@[simp, grind =] lemma add_quad (f g : QuadraticVectorField R V) :
    (f + g).quad = f.quad + g.quad := rfl

/-- Pointwise negation of a quadratic vector field on $V$. -/
instance : Neg (QuadraticVectorField R V) :=
  ⟨fun f ↦ ⟨-f.const, -f.lin, -f.quad, fun u v ↦ by
    simp only [LinearMap.neg_apply, f.quad_symm u v]⟩⟩

/-- The constant term of the negation of a quadratic vector field is the negated constant term. -/
@[simp, grind =] lemma neg_const (f : QuadraticVectorField R V) : (-f).const = -f.const := rfl

/-- The linear part of the negation of a quadratic vector field is the negated linear part. -/
@[simp, grind =] lemma neg_lin (f : QuadraticVectorField R V) : (-f).lin = -f.lin := rfl

/-- The bilinear part of the negation of a quadratic vector field is the negated bilinear part. -/
@[simp, grind =] lemma neg_quad (f : QuadraticVectorField R V) : (-f).quad = -f.quad := rfl

/-- Pointwise subtraction of quadratic vector fields on $V$. -/
instance : Sub (QuadraticVectorField R V) :=
  ⟨fun f g ↦ ⟨f.const - g.const, f.lin - g.lin, f.quad - g.quad, fun u v ↦ by
    simp only [LinearMap.sub_apply, f.quad_symm u v, g.quad_symm u v]⟩⟩

/-- The constant term of a difference of quadratic vector fields is the difference of constant
terms. -/
@[simp, grind =] lemma sub_const (f g : QuadraticVectorField R V) :
    (f - g).const = f.const - g.const := rfl

/-- The linear part of a difference of quadratic vector fields is the difference of linear
parts. -/
@[simp, grind =] lemma sub_lin (f g : QuadraticVectorField R V) :
    (f - g).lin = f.lin - g.lin := rfl

/-- The bilinear part of a difference of quadratic vector fields is the difference of bilinear
parts. -/
@[simp, grind =] lemma sub_quad (f g : QuadraticVectorField R V) :
    (f - g).quad = f.quad - g.quad := rfl

/-- Scalar multiplication of a quadratic vector field on $V$ by $c \in R$. -/
instance : SMul R (QuadraticVectorField R V) :=
  ⟨fun c f ↦ ⟨c • f.const, c • f.lin, c • f.quad, fun u v ↦ by
    simp only [LinearMap.smul_apply, f.quad_symm u v]⟩⟩

/-- The constant term of a scalar multiple of a quadratic vector field scales by $c$. -/
@[simp, grind =] lemma smul_const (c : R) (f : QuadraticVectorField R V) :
    (c • f).const = c • f.const := rfl

/-- The linear part of a scalar multiple of a quadratic vector field scales by $c$. -/
@[simp, grind =] lemma smul_lin (c : R) (f : QuadraticVectorField R V) :
    (c • f).lin = c • f.lin := rfl

/-- The bilinear part of a scalar multiple of a quadratic vector field scales by $c$. -/
@[simp, grind =] lemma smul_quad (c : R) (f : QuadraticVectorField R V) :
    (c • f).quad = c • f.quad := rfl

/-- Quadratic vector fields on an $R$-module $V$ form an additive commutative group. -/
instance : AddCommGroup (QuadraticVectorField R V) where
  add_assoc f g h := by ext <;> simp [add_assoc]
  zero_add f := by ext <;> simp
  add_zero f := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext <;> simp
  sub_eq_add_neg f g := by ext <;> simp [sub_eq_add_neg]
  add_comm f g := by ext <;> simp [add_comm]

/-- Quadratic vector fields on an $R$-module $V$ form an $R$-module. -/
instance : Module R (QuadraticVectorField R V) where
  one_smul f := by ext <;> simp
  mul_smul a b f := by ext <;> simp [mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a f g := by ext <;> simp [smul_add]
  add_smul a b f := by ext <;> simp [add_smul]
  zero_smul f := by ext <;> simp

/-- Non-vacuity witness: there exists a quadratic vector field over $\mathbb{Z}$ on a nontrivial
module whose symmetric bilinear part is nonzero. -/
lemma exists_quad_ne_zero :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℤ V) (_ : Nontrivial V)
      (f : QuadraticVectorField ℤ V), f.quad ≠ 0 := by
  refine ⟨ℤ, inferInstance, inferInstance, inferInstance,
    { const := 1, lin := LinearMap.id, quad := LinearMap.mul ℤ ℤ, quad_symm := mul_comm }, ?_⟩
  intro h
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h (1 : ℤ)) (1 : ℤ)
  norm_num at h1

/-- The homogeneous quadratic map $q_f : V \to V$, $x \mapsto Q(x, x)$, associated with the
symmetric bilinear part of a quadratic vector field $f$. -/
def toQuadraticMap (f : QuadraticVectorField R V) : QuadraticMap R V V :=
  LinearMap.BilinMap.toQuadraticMap f.quad

/-- Definitional unfolding of `QuadraticVectorField.toQuadraticMap`. -/
lemma toQuadraticMap_def (f : QuadraticVectorField R V) :
    f.toQuadraticMap = LinearMap.BilinMap.toQuadraticMap f.quad := rfl

/-- Pointwise evaluation of `QuadraticVectorField.toQuadraticMap`. -/
@[simp, grind =] lemma toQuadraticMap_apply (f : QuadraticVectorField R V) (x : V) :
    f.toQuadraticMap x = f.quad x x := rfl

/-- The homogeneous quadratic map of the zero quadratic vector field is zero. -/
@[simp, grind =] lemma toQuadraticMap_zero :
    (0 : QuadraticVectorField R V).toQuadraticMap = 0 := rfl

/-- `QuadraticVectorField.toQuadraticMap` respects addition. -/
@[simp, grind =] lemma toQuadraticMap_add (f g : QuadraticVectorField R V) :
    (f + g).toQuadraticMap = f.toQuadraticMap + g.toQuadraticMap := rfl

/-- `QuadraticVectorField.toQuadraticMap` respects negation. -/
@[simp, grind =] lemma toQuadraticMap_neg (f : QuadraticVectorField R V) :
    (-f).toQuadraticMap = -f.toQuadraticMap := rfl

/-- `QuadraticVectorField.toQuadraticMap` respects subtraction. -/
@[simp, grind =] lemma toQuadraticMap_sub (f g : QuadraticVectorField R V) :
    (f - g).toQuadraticMap = f.toQuadraticMap - g.toQuadraticMap := rfl

/-- `QuadraticVectorField.toQuadraticMap` respects scalar multiplication by $R$. -/
@[simp, grind =] lemma toQuadraticMap_smul (c : R) (f : QuadraticVectorField R V) :
    (c • f).toQuadraticMap = c • f.toQuadraticMap := rfl

/-- Constructs a `QuadraticVectorField R V` from a constant vector $c \in V$, an $R$-linear map
$L : V \to_R V$, and a homogeneous `QuadraticMap R V V` when multiplication by $2$ is invertible
in $\mathrm{End}_R(V)$, via the polarized symmetric bilinear map
$\frac{1}{2}(Q(u + v) - Q(u) - Q(v))$. -/
@[simps]
def ofQuadraticMap [Invertible (2 : Module.End R V)] (c : V) (L : V →ₗ[R] V)
    (Q : QuadraticMap R V V) : QuadraticVectorField R V where
  const := c
  lin := L
  quad := QuadraticMap.associatedHom R Q
  quad_symm := QuadraticMap.associated_isSymm R Q

/-- Definitional unfolding of `QuadraticVectorField.ofQuadraticMap`. -/
lemma ofQuadraticMap_def [Invertible (2 : Module.End R V)] (c : V) (L : V →ₗ[R] V)
    (Q : QuadraticMap R V V) :
    ofQuadraticMap c L Q =
      { const := c
        lin := L
        quad := QuadraticMap.associatedHom R Q
        quad_symm := QuadraticMap.associated_isSymm R Q } := rfl

/-- Recovering the homogeneous quadratic map from `QuadraticVectorField.ofQuadraticMap` yields the
original `QuadraticMap`. -/
@[simp, grind =]
lemma toQuadraticMap_ofQuadraticMap [Invertible (2 : Module.End R V)] (c : V) (L : V →ₗ[R] V)
    (Q : QuadraticMap R V V) :
    (ofQuadraticMap c L Q).toQuadraticMap = Q :=
  QuadraticMap.toQuadraticMap_associated R Q

/-- Rebuilding a quadratic vector field from its constant, linear, and homogeneous quadratic parts
via `QuadraticVectorField.ofQuadraticMap` recovers $f$ when multiplication by $2$ is invertible in
$\mathrm{End}_R(V)$. -/
@[simp, grind =] lemma ofQuadraticMap_toQuadraticMap [Invertible (2 : Module.End R V)]
    (f : QuadraticVectorField R V) :
    ofQuadraticMap f.const f.lin f.toQuadraticMap = f :=
  QuadraticVectorField.ext rfl rfl (QuadraticMap.associated_left_inverse R f.quad_symm)

/-- Evaluates a quadratic vector field $f$ at a point $x \in V$:
$f(x) = \mathrm{const} + \mathrm{lin}(x) + \mathrm{quad}(x, x)$. -/
def eval (f : QuadraticVectorField R V) (x : V) : V :=
  f.const + f.lin x + f.quad x x

/-- Definitional unfolding of `QuadraticVectorField.eval`. -/
lemma eval_def (f : QuadraticVectorField R V) (x : V) :
    f.eval x = f.const + f.lin x + f.quad x x := rfl

/-- Evaluating a quadratic vector field at $0$ yields its constant term. -/
@[simp, grind =] lemma eval_zero (f : QuadraticVectorField R V) : f.eval 0 = f.const := by
  simp [eval_def]

/-- Evaluating the zero quadratic vector field at any point yields $0$. -/
@[simp, grind =] lemma zero_eval (x : V) : (0 : QuadraticVectorField R V).eval x = 0 := by
  simp [eval_def]

/-- Evaluation of quadratic vector fields is additive in the vector field. -/
@[simp, grind =] lemma add_eval (f g : QuadraticVectorField R V) (x : V) :
    (f + g).eval x = f.eval x + g.eval x := by
  simp only [eval_def, add_const, add_lin, add_quad, LinearMap.add_apply]; abel

/-- Evaluation of quadratic vector fields respects negation of the vector field. -/
@[simp, grind =] lemma neg_eval (f : QuadraticVectorField R V) (x : V) :
    (-f).eval x = -f.eval x := by
  simp only [eval_def, neg_const, neg_lin, neg_quad, LinearMap.neg_apply]; abel

/-- Evaluation of quadratic vector fields respects subtraction of vector fields. -/
@[simp, grind =] lemma sub_eval (f g : QuadraticVectorField R V) (x : V) :
    (f - g).eval x = f.eval x - g.eval x := by
  simp only [eval_def, sub_const, sub_lin, sub_quad, LinearMap.sub_apply]; abel

/-- Evaluation of quadratic vector fields respects scalar multiplication by $R$. -/
@[simp, grind =] lemma smul_eval (c : R) (f : QuadraticVectorField R V) (x : V) :
    (c • f).eval x = c • f.eval x := by
  simp [eval_def, smul_add]

/-- Evaluating `QuadraticVectorField.ofQuadraticMap` at $x \in V$ gives $c + L(x) + Q(x)$. -/
@[simp, grind =] lemma ofQuadraticMap_eval [Invertible (2 : Module.End R V)] (c : V) (L : V →ₗ[R] V)
    (Q : QuadraticMap R V V) (x : V) :
    (ofQuadraticMap c L Q).eval x = c + L x + Q x := by
  simp [eval_def, QuadraticMap.associated_eq_self_apply]

/-- The Jacobian linear map $f'(x) : V \to_R V$ of a quadratic vector field $f$ at $x \in V$,
given by $f'(x)(v) = \mathrm{lin}(v) + 2\,\mathrm{quad}(x, v)$. -/
def jacobian (f : QuadraticVectorField R V) (x : V) : V →ₗ[R] V :=
  f.lin + (2 : R) • f.quad x

/-- Definitional unfolding of `QuadraticVectorField.jacobian`. -/
lemma jacobian_def (f : QuadraticVectorField R V) (x : V) :
    f.jacobian x = f.lin + (2 : R) • f.quad x := rfl

/-- Pointwise evaluation of `QuadraticVectorField.jacobian`. -/
@[simp, grind =] lemma jacobian_apply (f : QuadraticVectorField R V) (x v : V) :
    f.jacobian x v = f.lin v + (2 : R) • f.quad x v := rfl

/-- The Jacobian linear map of $f$ at $0$ equals its linear part. -/
@[simp, grind =] lemma jacobian_zero (f : QuadraticVectorField R V) : f.jacobian 0 = f.lin := by
  ext v; simp

/-- The Jacobian linear map of the zero quadratic vector field is zero at every point. -/
@[simp, grind =] lemma zero_jacobian (x : V) : (0 : QuadraticVectorField R V).jacobian x = 0 := by
  ext v; simp

/-- `QuadraticVectorField.jacobian` is additive in the vector field. -/
@[simp, grind =] lemma add_jacobian (f g : QuadraticVectorField R V) (x : V) :
    (f + g).jacobian x = f.jacobian x + g.jacobian x := by
  ext v; simp only [jacobian_apply, add_lin, add_quad, LinearMap.add_apply, smul_add]; abel

/-- `QuadraticVectorField.jacobian` respects negation of the vector field. -/
@[simp, grind =] lemma neg_jacobian (f : QuadraticVectorField R V) (x : V) :
    (-f).jacobian x = -f.jacobian x := by
  ext v; simp only [jacobian_apply, neg_lin, neg_quad, LinearMap.neg_apply, smul_neg]; abel

/-- `QuadraticVectorField.jacobian` respects subtraction of vector fields. -/
@[simp, grind =] lemma sub_jacobian (f g : QuadraticVectorField R V) (x : V) :
    (f - g).jacobian x = f.jacobian x - g.jacobian x := by
  ext v; simp only [jacobian_apply, sub_lin, sub_quad, LinearMap.sub_apply, smul_sub]; abel

/-- `QuadraticVectorField.jacobian` respects scalar multiplication by $R$. -/
@[simp, grind =] lemma smul_jacobian (c : R) (f : QuadraticVectorField R V) (x : V) :
    (c • f).jacobian x = c • f.jacobian x := by
  ext v; simp [smul_add, smul_comm (2 : R) c]

/-- Exact second-order Taylor expansion of a quadratic vector field:
$f(x + v) = f(x) + f'(x)(v) + \mathrm{quad}(v, v)$. -/
lemma eval_add (f : QuadraticVectorField R V) (x v : V) :
    f.eval (x + v) = f.eval x + f.jacobian x v + f.quad v v := by
  simp only [eval_def, jacobian_apply, map_add, LinearMap.add_apply, f.quad_symm v x, two_smul]
  abel
end QuadraticVectorField
end Basic

section AffinePushforward
namespace QuadraticVectorField

variable {R V W U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- Pushforward of a quadratic vector field along an $R$-linear equivalence $A : V \simeq_R W$,
representing the linear coordinate change $y = A(x)$. -/
@[simps]
def mapLinearEquiv (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) :
    QuadraticVectorField R W where
  const := A f.const
  lin := A.toLinearMap.comp (f.lin.comp A.symm.toLinearMap)
  quad := (f.quad.compl₁₂ A.symm.toLinearMap A.symm.toLinearMap).compr₂ A.toLinearMap
  quad_symm u v := by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      f.quad_symm (A.symm u) (A.symm v)]

/-- Definitional unfolding of `QuadraticVectorField.mapLinearEquiv`. -/
lemma mapLinearEquiv_def (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) :
    f.mapLinearEquiv A =
      { const := A f.const
        lin := A.toLinearMap.comp (f.lin.comp A.symm.toLinearMap)
        quad := (f.quad.compl₁₂ A.symm.toLinearMap A.symm.toLinearMap).compr₂ A.toLinearMap
        quad_symm := (f.mapLinearEquiv A).quad_symm } := rfl

/-- Pushing forward a quadratic vector field along the identity linear equivalence leaves it
unchanged. -/
@[simp, grind =] lemma mapLinearEquiv_refl (f : QuadraticVectorField R V) :
    f.mapLinearEquiv (LinearEquiv.refl R V) = f := by ext <;> rfl

/-- Functoriality of `QuadraticVectorField.mapLinearEquiv` under composition of linear
equivalences. -/
lemma mapLinearEquiv_trans (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) (B : W ≃ₗ[R] U) :
    f.mapLinearEquiv (A.trans B) = (f.mapLinearEquiv A).mapLinearEquiv B := by ext <;> rfl

/-- Evaluating the linear pushforward of $f$ along $A$ at $y \in W$ gives $A(f(A^{-1}(y)))$. -/
@[simp, grind =] lemma mapLinearEquiv_eval (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) (y : W) :
    (f.mapLinearEquiv A).eval y = A (f.eval (A.symm y)) := by simp [eval_def]

/-- Pushforward of a quadratic vector field $f$ on $V$ under an invertible affine coordinate
transformation $x \mapsto A(x) + b$, where $A : V \simeq_R W$ is an $R$-linear equivalence and
$b \in W$ is a translation vector. -/
@[simps]
def affineTransform (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) (b : W) :
    QuadraticVectorField R W where
  const := A (f.eval (-A.symm b))
  lin := A.toLinearMap.comp ((f.jacobian (-A.symm b)).comp A.symm.toLinearMap)
  quad := (f.quad.compl₁₂ A.symm.toLinearMap A.symm.toLinearMap).compr₂ A.toLinearMap
  quad_symm u v := by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      f.quad_symm (A.symm u) (A.symm v)]

/-- Definitional unfolding of `QuadraticVectorField.affineTransform`. -/
lemma affineTransform_def (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) (b : W) :
    f.affineTransform A b =
      { const := A (f.eval (-A.symm b))
        lin := A.toLinearMap.comp ((f.jacobian (-A.symm b)).comp A.symm.toLinearMap)
        quad := (f.quad.compl₁₂ A.symm.toLinearMap A.symm.toLinearMap).compr₂ A.toLinearMap
        quad_symm := (f.affineTransform A b).quad_symm } := rfl

/-- With zero translation $b = 0$, `QuadraticVectorField.affineTransform` reduces to
`QuadraticVectorField.mapLinearEquiv`. -/
@[simp, grind =] lemma affineTransform_zero (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) :
    f.affineTransform A 0 = f.mapLinearEquiv A := by ext <;> simp

/-- Evaluating the affine pushforward of $f$ under $x \mapsto A(x) + b$ at $y \in W$ gives
$A(f(A^{-1}(y - b)))$. -/
@[simp, grind =]
lemma affineTransform_eval (f : QuadraticVectorField R V) (A : V ≃ₗ[R] W) (b y : W) :
    (f.affineTransform A b).eval y = A (f.eval (A.symm (y - b))) := by
  have hy : A.symm (y - b) = -A.symm b + A.symm y := by rw [map_sub, sub_eq_neg_add]
  rw [hy, f.eval_add]
  simp [eval_def]
end QuadraticVectorField
end AffinePushforward

section KahanStep
namespace QuadraticVectorField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The right-hand side of the Kahan–Hirota–Kimura discretization equation
$(2 : K) \cdot f((2 : K)^{-1}(x' + x)) - (2 : K)^{-1}(f(x') + f(x))$
for a quadratic vector field $f$ on a module $V$ over a field $K$. -/
def kahanRHS (f : QuadraticVectorField K V) (x x' : V) : V :=
  (2 : K) • f.eval ((2 : K)⁻¹ • (x' + x)) - (2 : K)⁻¹ • (f.eval x' + f.eval x)

/-- Definitional unfolding of `QuadraticVectorField.kahanRHS`. -/
lemma kahanRHS_def (f : QuadraticVectorField K V) (x x' : V) :
    f.kahanRHS x x' =
      (2 : K) • f.eval ((2 : K)⁻¹ • (x' + x)) - (2 : K)⁻¹ • (f.eval x' + f.eval x) := rfl

/-- The KHK right-hand side of the zero quadratic vector field vanishes identically. -/
@[simp, grind =]
lemma zero_kahanRHS (x x' : V) : (0 : QuadraticVectorField K V).kahanRHS x x' = 0 := by
  simp [kahanRHS_def]

/-- The KHK right-hand side `QuadraticVectorField.kahanRHS` is symmetric in $x$ and $x'$. -/
lemma kahanRHS_comm (f : QuadraticVectorField K V) (x x' : V) :
    f.kahanRHS x x' = f.kahanRHS x' x := by
  simp only [kahanRHS_def, add_comm x' x, add_comm (f.eval x') (f.eval x)]

/-- The polarized form of a quadratic vector field $f(x) = \mathrm{const} + \mathrm{lin}(x) +
\mathrm{quad}(x, x)$ over a field $K$, defined by
$\mathrm{polarize}(f, x, x') = \mathrm{const} + (2 : K)^{-1}\,\mathrm{lin}(x' + x) +
\mathrm{quad}(x, x')$. -/
def polarize (f : QuadraticVectorField K V) (x x' : V) : V :=
  f.const + (2 : K)⁻¹ • f.lin (x' + x) + f.quad x x'

/-- Definitional unfolding of `QuadraticVectorField.polarize`. -/
lemma polarize_def (f : QuadraticVectorField K V) (x x' : V) :
    f.polarize x x' = f.const + (2 : K)⁻¹ • f.lin (x' + x) + f.quad x x' := rfl

/-- The polarized form of the zero quadratic vector field vanishes identically. -/
@[simp, grind =]
lemma zero_polarize (x x' : V) : (0 : QuadraticVectorField K V).polarize x x' = 0 := by
  simp [polarize_def]

/-- The polarized form `QuadraticVectorField.polarize` is symmetric in $x$ and $x'$. -/
lemma polarize_comm (f : QuadraticVectorField K V) (x x' : V) :
    f.polarize x x' = f.polarize x' x := by
  simp only [polarize_def, add_comm x' x, f.quad_symm x x']

/-- Polarization identity: for any quadratic vector field $f$ over a field $K$ with $2 \ne 0$,
$2 f\left(\frac{x' + x}{2}\right) - \frac{f(x') + f(x)}{2} =
\mathrm{const} + \frac{1}{2}\,\mathrm{lin}(x' + x) + \mathrm{quad}(x, x')$. -/
lemma kahanRHS_eq_polarize (f : QuadraticVectorField K V) (h2 : (2 : K) ≠ 0) (x x' : V) :
    f.kahanRHS x x' = f.polarize x x' := by
  apply (smul_right_injective V h2).eq_iff.mp
  simp only [kahanRHS_def, polarize_def, eval_def, map_smul, map_add, LinearMap.smul_apply,
    LinearMap.add_apply, smul_sub, smul_add, smul_inv_smul₀ h2, f.quad_symm x' x, two_smul]
  abel

/-- Jacobian identity for the polarized vector field: when $2 \ne 0$ in $K$,
$\mathrm{polarize}(f, x, x') = f(x) + \frac{1}{2} f'(x)(x' - x)$. -/
lemma polarize_eq_eval_add_jacobian (f : QuadraticVectorField K V) (h2 : (2 : K) ≠ 0) (x x' : V) :
    f.polarize x x' = f.eval x + (2 : K)⁻¹ • f.jacobian x (x' - x) := by
  apply (smul_right_injective V h2).eq_iff.mp
  simp only [polarize_def, eval_def, jacobian_apply, map_add, map_sub, smul_add, smul_sub,
    smul_smul, mul_inv_cancel₀ h2, one_smul, two_smul]
  abel

/-- Jacobian identity for the KHK right-hand side: when $2 \ne 0$ in $K$,
$2 f\left(\frac{x' + x}{2}\right) - \frac{f(x') + f(x)}{2} =
f(x) + \frac{1}{2} f'(x)(x' - x)$. -/
lemma kahanRHS_eq_eval_add_jacobian (f : QuadraticVectorField K V) (h2 : (2 : K) ≠ 0) (x x' : V) :
    f.kahanRHS x x' = f.eval x + (2 : K)⁻¹ • f.jacobian x (x' - x) := by
  rw [f.kahanRHS_eq_polarize h2, f.polarize_eq_eval_add_jacobian h2]

/-- The implicit Kahan–Hirota–Kimura (KHK) step relation for a quadratic vector field $f$ with
time step $h \in K$: $x' - x = h \cdot \mathrm{kahanRHS}(f, x, x')$. -/
def IsKahanStep (f : QuadraticVectorField K V) (h : K) (x x' : V) : Prop :=
  x' - x = h • f.kahanRHS x x'

/-- Definitional equality unfolding `QuadraticVectorField.IsKahanStep`. -/
lemma isKahanStep_def (f : QuadraticVectorField K V) (h : K) (x x' : V) :
    f.IsKahanStep h x x' = (x' - x = h • f.kahanRHS x x') := rfl

/-- Definitional unfolding of `QuadraticVectorField.IsKahanStep`. -/
@[grind =] lemma isKahanStep_iff (f : QuadraticVectorField K V) (h : K) (x x' : V) :
    f.IsKahanStep h x x' ↔ x' - x = h • f.kahanRHS x x' := Iff.rfl

/-- Divided-difference characterization of `QuadraticVectorField.IsKahanStep`: for a nonzero step
size $h \ne 0$, $(x, x')$ is a KHK step for $(f, h)$ if and only if
$h^{-1}(x' - x) = \mathrm{kahanRHS}(f, x, x')$. -/
lemma isKahanStep_iff_inv_smul (f : QuadraticVectorField K V) {h : K} (hh : h ≠ 0) (x x' : V) :
    f.IsKahanStep h x x' ↔ h⁻¹ • (x' - x) = f.kahanRHS x x' := by
  rw [isKahanStep_iff, ← (smul_right_injective V (inv_ne_zero hh)).eq_iff, smul_smul,
    inv_mul_cancel₀ hh, one_smul]

/-- Non-vacuity witness: there exists a quadratic vector field on a nontrivial $\mathbb{Q}$-vector
space with distinct points $x \ne x'$ satisfying `QuadraticVectorField.IsKahanStep`. -/
lemma exists_isKahanStep :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (f : QuadraticVectorField ℚ V) (h : ℚ) (x x' : V) (_ : x ≠ x'),
      f.IsKahanStep h x x' := by
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance,
    { const := 1, lin := 0, quad := LinearMap.mul ℚ ℚ, quad_symm := mul_comm },
    2, 0, 2, by norm_num, ?_⟩
  rw [isKahanStep_iff, kahanRHS_def, eval_def, eval_def, eval_def]
  norm_num

/-- Non-tautology witness: there exists a quadratic vector field on a nontrivial
$\mathbb{Q}$-vector space with points failing `QuadraticVectorField.IsKahanStep`. -/
lemma exists_not_isKahanStep :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (f : QuadraticVectorField ℚ V) (h : ℚ) (x x' : V),
      ¬ f.IsKahanStep h x x' := by
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance,
    { const := 1, lin := 0, quad := LinearMap.mul ℚ ℚ, quad_symm := mul_comm },
    1, 0, 2, ?_⟩
  rw [isKahanStep_iff, kahanRHS_def, eval_def, eval_def, eval_def]
  norm_num

/-- Characterization of `QuadraticVectorField.IsKahanStep` in terms of the polarized vector field
when $2 \ne 0$. -/
lemma isKahanStep_iff_polarize (f : QuadraticVectorField K V) (h2 : (2 : K) ≠ 0) (h : K)
    (x x' : V) :
    f.IsKahanStep h x x' ↔ x' - x = h • f.polarize x x' := by
  rw [isKahanStep_iff, f.kahanRHS_eq_polarize h2]

/-- Time-reversal symmetry of the KHK discretization: if $(x, x')$ is a KHK step with step size
$h$, then $(x', x)$ is a KHK step with step size $-h$. -/
lemma isKahanStep_symm (f : QuadraticVectorField K V) {h : K} {x x' : V}
    (H : f.IsKahanStep h x x') : f.IsKahanStep (-h) x' x := by
  rw [isKahanStep_iff] at H ⊢
  rw [← neg_sub x' x, H, neg_smul, f.kahanRHS_comm]

/-- The KHK discretization relation is invariant under $(x, x', h) \leftrightarrow (x', x, -h)$. -/
lemma isKahanStep_neg_iff (f : QuadraticVectorField K V) (h : K) (x x' : V) :
    f.IsKahanStep (-h) x' x ↔ f.IsKahanStep h x x' :=
  ⟨fun H ↦ by simpa using f.isKahanStep_symm H, f.isKahanStep_symm⟩

/-- The linear operator $I - (h / 2) f'(x) : V \to_K V$ appearing in the explicit form of the
KHK discretization. -/
def kahanOp (f : QuadraticVectorField K V) (h : K) (x : V) : V →ₗ[K] V :=
  LinearMap.id - (h / 2) • f.jacobian x

/-- Definitional unfolding of `QuadraticVectorField.kahanOp`. -/
lemma kahanOp_def (f : QuadraticVectorField K V) (h : K) (x : V) :
    f.kahanOp h x = LinearMap.id - (h / 2) • f.jacobian x := rfl

/-- Pointwise evaluation of `QuadraticVectorField.kahanOp`. -/
@[simp, grind =] lemma kahanOp_apply (f : QuadraticVectorField K V) (h : K) (x v : V) :
    f.kahanOp h x v = v - (h / 2) • f.jacobian x v := rfl

/-- At step size $h = 0$, `QuadraticVectorField.kahanOp` is the identity linear map on $V$. -/
@[simp, grind =] lemma kahanOp_zero_left (f : QuadraticVectorField K V) (x : V) :
    f.kahanOp 0 x = LinearMap.id := by ext v; simp

/-- Equivalence between the implicit KHK relation and the linear system
$\left(I - \frac{h}{2} f'(x)\right)(x' - x) = h f(x)$ when $2 \ne 0$. -/
lemma isKahanStep_iff_kahanOp_sub_eq (f : QuadraticVectorField K V) (h2 : (2 : K) ≠ 0) (h : K)
    (x x' : V) :
    f.IsKahanStep h x x' ↔ f.kahanOp h x (x' - x) = h • f.eval x := by
  rw [isKahanStep_iff, f.kahanRHS_eq_eval_add_jacobian h2, smul_add, smul_smul,
    ← div_eq_mul_inv, kahanOp_apply, ← sub_eq_iff_eq_add]
end QuadraticVectorField
end KahanStep

section KahanEquivariance
namespace QuadraticVectorField

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Linear covariance of `QuadraticVectorField.kahanRHS` under a linear equivalence
$A : V \simeq_K W$. -/
lemma mapLinearEquiv_kahanRHS (f : QuadraticVectorField K V) (A : V ≃ₗ[K] W) (x x' : V) :
    (f.mapLinearEquiv A).kahanRHS (A x) (A x') = A (f.kahanRHS x x') := by
  simp [kahanRHS_def, ← map_add, ← map_smul]

/-- Linear covariance of the KHK step relation under a linear equivalence $A : V \simeq_K W$. -/
lemma isKahanStep_mapLinearEquiv_iff (f : QuadraticVectorField K V) (A : V ≃ₗ[K] W) (h : K)
    (x x' : V) :
    (f.mapLinearEquiv A).IsKahanStep h (A x) (A x') ↔ f.IsKahanStep h x x' := by
  rw [isKahanStep_iff, isKahanStep_iff, f.mapLinearEquiv_kahanRHS, ← map_sub, ← map_smul,
    A.injective.eq_iff]

/-- An invertible affine coordinate transformation $x \mapsto A(x) + b$ intertwines
`QuadraticVectorField.kahanRHS` when $2 \ne 0$ in $K$. -/
lemma affineTransform_kahanRHS (f : QuadraticVectorField K V) (A : V ≃ₗ[K] W) (b : W)
    (h2 : (2 : K) ≠ 0) (x x' : V) :
    (f.affineTransform A b).kahanRHS (A x + b) (A x' + b) = A (f.kahanRHS x x') := by
  have h_add : (A x' + b) + (A x + b) = A x' + A x + (2 : K) • b := by rw [two_smul]; abel
  have hmid : (2 : K)⁻¹ • ((A x' + b) + (A x + b)) = A ((2 : K)⁻¹ • (x' + x)) + b := by
    rw [map_smul, map_add, h_add, smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul]
  simp [kahanRHS_def, hmid]

/-- **Affine covariance of the KHK discretization**: for any invertible affine transformation
$x \mapsto A(x) + b$ (with $2 \ne 0$ in $K$), $(A x + b, A x' + b)$ is a KHK step for the
transformed vector field $(A, b)_* f$ (`QuadraticVectorField.affineTransform`) if and only if
$(x, x')$ is a KHK step for $f$. -/
lemma isKahanStep_affineTransform_iff (f : QuadraticVectorField K V) (A : V ≃ₗ[K] W) (b : W)
    (h2 : (2 : K) ≠ 0) (h : K) (x x' : V) :
    (f.affineTransform A b).IsKahanStep h (A x + b) (A x' + b) ↔ f.IsKahanStep h x x' := by
  rw [isKahanStep_iff, isKahanStep_iff, f.affineTransform_kahanRHS A b h2,
    add_sub_add_right_eq_sub, ← map_sub, ← map_smul, A.injective.eq_iff]
end QuadraticVectorField
end KahanEquivariance

section KahanMap
namespace QuadraticVectorField

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The Jacobian matrix $f'(x) \in M_{\iota, \iota}(K)$ of a quadratic vector field on
$\iota \to K$. -/
def jacobianMatrix (f : QuadraticVectorField K (ι → K)) (x : ι → K) : Matrix ι ι K :=
  LinearMap.toMatrix' (f.jacobian x)

/-- Definitional unfolding of `QuadraticVectorField.jacobianMatrix`. -/
lemma jacobianMatrix_def (f : QuadraticVectorField K (ι → K)) (x : ι → K) :
    f.jacobianMatrix x = LinearMap.toMatrix' (f.jacobian x) := rfl

/-- Left multiplication by `QuadraticVectorField.jacobianMatrix` agrees with
`QuadraticVectorField.jacobian`. -/
@[simp, grind =] lemma mulVec_jacobianMatrix (f : QuadraticVectorField K (ι → K)) (x v : ι → K) :
    (f.jacobianMatrix x).mulVec v = f.jacobian x v := by simp [jacobianMatrix_def]

/-- The Jacobian matrix of the zero quadratic vector field vanishes at every point. -/
@[simp, grind =] lemma zero_jacobianMatrix (x : ι → K) :
    (0 : QuadraticVectorField K (ι → K)).jacobianMatrix x = 0 := by simp [jacobianMatrix_def]

/-- The matrix $M_f(h, x) = I - (h / 2) f'(x) \in M_{\iota, \iota}(K)$ representing the Kahan
linear operator on $\iota \to K$. -/
def kahanMatrix (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) : Matrix ι ι K :=
  1 - (h / 2) • f.jacobianMatrix x

/-- Definitional unfolding of `QuadraticVectorField.kahanMatrix`. -/
lemma kahanMatrix_def (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) :
    f.kahanMatrix h x = 1 - (h / 2) • f.jacobianMatrix x := rfl

/-- Left multiplication by `QuadraticVectorField.kahanMatrix` agrees with
`QuadraticVectorField.kahanOp`. -/
@[simp, grind =]
lemma mulVec_kahanMatrix (f : QuadraticVectorField K (ι → K)) (h : K) (x v : ι → K) :
    (f.kahanMatrix h x).mulVec v = f.kahanOp h x v := by
  simp [kahanMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- At step size $h = 0$, the Kahan matrix is the identity matrix. -/
@[simp, grind =] lemma kahanMatrix_zero (f : QuadraticVectorField K (ι → K)) (x : ι → K) :
    f.kahanMatrix 0 x = 1 := by simp [kahanMatrix_def]

/-- The Kahan matrix of the zero quadratic vector field is the identity matrix. -/
@[simp, grind =] lemma zero_kahanMatrix (h : K) (x : ι → K) :
    (0 : QuadraticVectorField K (ι → K)).kahanMatrix h x = 1 := by simp [kahanMatrix_def]

/-- The explicit Kahan–Hirota–Kimura (KHK) map on $\iota \to K$:
$\Phi_f(h, x) = x + h \cdot M_f(h, x)^{-1} f(x)$, where $M_f(h, x)^{-1}$ is the nonsingular matrix
inverse when $\det M_f(h, x)$ is a unit. -/
noncomputable def kahanMap (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) : ι → K :=
  x + h • (f.kahanMatrix h x)⁻¹.mulVec (f.eval x)

/-- Definitional unfolding of `QuadraticVectorField.kahanMap`. -/
lemma kahanMap_def (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) :
    f.kahanMap h x = x + h • (f.kahanMatrix h x)⁻¹.mulVec (f.eval x) := rfl

/-- The displacement $\Phi_f(h, x) - x$ of `QuadraticVectorField.kahanMap`. -/
@[simp, grind =] lemma kahanMap_sub_self (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) :
    f.kahanMap h x - x = h • (f.kahanMatrix h x)⁻¹.mulVec (f.eval x) :=
  add_sub_cancel_left x _

/-- At step size $h = 0$, `QuadraticVectorField.kahanMap` is the identity on $\iota \to K$. -/
@[simp, grind =] lemma kahanMap_zero (f : QuadraticVectorField K (ι → K)) (x : ι → K) :
    f.kahanMap 0 x = x := by simp [kahanMap_def]

/-- The Kahan map of the zero quadratic vector field is the identity on $\iota \to K$. -/
@[simp, grind =] lemma zero_kahanMap (h : K) (x : ι → K) :
    (0 : QuadraticVectorField K (ι → K)).kahanMap h x = x := by simp [kahanMap_def]

/-- When $\det M_f(h, x)$ is a unit, applying $I - (h / 2) f'(x)$ to $\Phi_f(h, x) - x$ yields
$h f(x)$. -/
lemma kahanOp_kahanMap_sub_self (f : QuadraticVectorField K (ι → K)) (h : K) {x : ι → K}
    (hdet : IsUnit (f.kahanMatrix h x).det) :
    f.kahanOp h x (f.kahanMap h x - x) = h • f.eval x := by
  rw [← mulVec_kahanMatrix, kahanMap_sub_self, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- When $2 \ne 0$ and $\det M_f(h, x)$ is a unit, $(x, \Phi_f(h, x))$ satisfies the implicit KHK
step relation. -/
lemma isKahanStep_kahanMap (f : QuadraticVectorField K (ι → K)) (h2 : (2 : K) ≠ 0) {h : K}
    {x : ι → K} (hdet : IsUnit (f.kahanMatrix h x).det) :
    f.IsKahanStep h x (f.kahanMap h x) := by
  rw [f.isKahanStep_iff_kahanOp_sub_eq h2]
  exact f.kahanOp_kahanMap_sub_self h hdet

/-- Equivalence of the implicit KHK step relation and the explicit KHK map: when $2 \ne 0$ and
$\det M_f(h, x)$ is a unit, $(x, x')$ is a KHK step if and only if $x' = \Phi_f(h, x)$. -/
theorem isKahanStep_iff_eq_kahanMap (f : QuadraticVectorField K (ι → K)) (h2 : (2 : K) ≠ 0)
    {h : K} {x : ι → K} (hdet : IsUnit (f.kahanMatrix h x).det) (x' : ι → K) :
    f.IsKahanStep h x x' ↔ x' = f.kahanMap h x := by
  have hinj := Matrix.mulVec_injective_of_isUnit
    ((f.kahanMatrix h x).isUnit_iff_isUnit_det.mpr hdet)
  rw [f.isKahanStep_iff_kahanOp_sub_eq h2, ← f.kahanOp_kahanMap_sub_self h hdet,
    ← mulVec_kahanMatrix, ← mulVec_kahanMatrix, hinj.eq_iff, sub_left_inj]

/-- If $(x, x')$ is a KHK step with $2 \ne 0$ and $\det M_f(-h, x')$ is a unit, then
$\Phi_f(-h, x') = x$. -/
lemma kahanMap_neg_eq_of_isKahanStep (f : QuadraticVectorField K (ι → K)) (h2 : (2 : K) ≠ 0)
    {h : K} {x x' : ι → K} (H : f.IsKahanStep h x x')
    (hdet' : IsUnit (f.kahanMatrix (-h) x').det) :
    f.kahanMap (-h) x' = x :=
  ((f.isKahanStep_iff_eq_kahanMap h2 hdet' x).mp (f.isKahanStep_symm H)).symm

/-- **Birational inversion of the KHK map** ($\Phi_f(-h, \Phi_f(h, x)) = x$): when $2 \ne 0$ and
both $\det M_f(h, x)$ and $\det M_f(-h, \Phi_f(h, x))$ are units, applying $\Phi_f(-h, \cdot)$ to
$\Phi_f(h, x)$ recovers $x$. -/
theorem kahanMap_neg_kahanMap (f : QuadraticVectorField K (ι → K)) (h2 : (2 : K) ≠ 0) {h : K}
    {x : ι → K} (hdet : IsUnit (f.kahanMatrix h x).det)
    (hdet' : IsUnit (f.kahanMatrix (-h) (f.kahanMap h x)).det) :
    f.kahanMap (-h) (f.kahanMap h x) = x :=
  f.kahanMap_neg_eq_of_isKahanStep h2 (f.isKahanStep_kahanMap h2 hdet) hdet'

/-- Symmetric birational inversion equivalence: when $2 \ne 0$ and both $\det M_f(h, x)$ and
$\det M_f(-h, x')$ are units, $\Phi_f(h, x) = x'$ if and only if $\Phi_f(-h, x') = x$. -/
theorem kahanMap_eq_iff_kahanMap_neg_eq (f : QuadraticVectorField K (ι → K)) (h2 : (2 : K) ≠ 0)
    {h : K} {x x' : ι → K} (hdet : IsUnit (f.kahanMatrix h x).det)
    (hdet' : IsUnit (f.kahanMatrix (-h) x').det) :
    f.kahanMap h x = x' ↔ f.kahanMap (-h) x' = x := by
  rw [eq_comm, ← f.isKahanStep_iff_eq_kahanMap h2 hdet,
    eq_comm (a := f.kahanMap (-h) x'),
    ← f.isKahanStep_iff_eq_kahanMap h2 hdet', isKahanStep_neg_iff]

/-- The matrix $J_{\Phi_f}(h, x) = M_f(h, x)^{-1}\, M_f(-h, \Phi_f(h, x)) \in M_{\iota, \iota}(K)$
representing the Jacobian of a nonsingular KHK step $(h, x)$. -/
noncomputable def kahanMapJacobian (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) :
    Matrix ι ι K :=
  (f.kahanMatrix h x)⁻¹ * f.kahanMatrix (-h) (f.kahanMap h x)

/-- Definitional unfolding of `QuadraticVectorField.kahanMapJacobian`. -/
lemma kahanMapJacobian_def (f : QuadraticVectorField K (ι → K)) (h : K) (x : ι → K) :
    f.kahanMapJacobian h x = (f.kahanMatrix h x)⁻¹ * f.kahanMatrix (-h) (f.kahanMap h x) := rfl

/-- At step size $h = 0$, the Kahan map Jacobian matrix is the identity matrix. -/
@[simp, grind =] lemma kahanMapJacobian_zero (f : QuadraticVectorField K (ι → K)) (x : ι → K) :
    f.kahanMapJacobian 0 x = 1 := by simp [kahanMapJacobian_def]

/-- Multiplying $J_{\Phi_f}(h, x)$ on the left by $M_f(h, x)$ yields $M_f(-h, \Phi_f(h, x))$
whenever $\det M_f(h, x)$ is a unit. -/
lemma kahanMatrix_mul_kahanMapJacobian (f : QuadraticVectorField K (ι → K)) (h : K) {x : ι → K}
    (hdet : IsUnit (f.kahanMatrix h x).det) :
    f.kahanMatrix h x * f.kahanMapJacobian h x = f.kahanMatrix (-h) (f.kahanMap h x) := by
  rw [kahanMapJacobian_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Determinant factorization for `QuadraticVectorField.kahanMapJacobian`: when $\det M_f(h, x)$ is
a unit, $\det M_f(h, x) \cdot \det J_{\Phi_f}(h, x) = \det M_f(-h, \Phi_f(h, x))$. -/
lemma det_kahanMatrix_mul_det_kahanMapJacobian (f : QuadraticVectorField K (ι → K)) (h : K)
    {x : ι → K} (hdet : IsUnit (f.kahanMatrix h x).det) :
    (f.kahanMatrix h x).det * (f.kahanMapJacobian h x).det =
      (f.kahanMatrix (-h) (f.kahanMap h x)).det := by
  rw [← Matrix.det_mul, f.kahanMatrix_mul_kahanMapJacobian h hdet]
end QuadraticVectorField
end KahanMap

section TwoDimExample
namespace QuadraticVectorField

/-- Concrete coupled two-dimensional quadratic vector field $f_0(x_0, x_1) = (2 x_0 x_1, x_1^2)$ on
$\mathrm{Fin}\, 2 \to \mathbb{Q}$ with symmetric bilinear form
$Q_0(u, v) = (u_0 v_1 + u_1 v_0, u_1 v_1)$. -/
def twoDimKahanField : QuadraticVectorField ℚ (Fin 2 → ℚ) where
  const := 0
  lin := 0
  quad := LinearMap.mk₂ ℚ (fun u v ↦ ![u 0 * v 1 + u 1 * v 0, u 1 * v 1])
    (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)
  quad_symm u v := by ext i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `QuadraticVectorField.twoDimKahanField`. -/
lemma twoDimKahanField_def :
    twoDimKahanField =
      { const := 0
        lin := 0
        quad := twoDimKahanField.quad
        quad_symm := twoDimKahanField.quad_symm } := rfl

/-- The constant term of `QuadraticVectorField.twoDimKahanField` is $0$. -/
@[simp, grind =] lemma twoDimKahanField_const : twoDimKahanField.const = 0 := rfl

/-- The linear part of `QuadraticVectorField.twoDimKahanField` is $0$. -/
@[simp, grind =] lemma twoDimKahanField_lin : twoDimKahanField.lin = 0 := rfl

/-- Explicit formula for the symmetric bilinear part of `QuadraticVectorField.twoDimKahanField`. -/
@[grind =] lemma twoDimKahanField_quad_apply (u v : Fin 2 → ℚ) :
    twoDimKahanField.quad u v = ![u 0 * v 1 + u 1 * v 0, u 1 * v 1] := rfl

/-- Explicit evaluation formula for `QuadraticVectorField.twoDimKahanField`. -/
@[grind =] lemma twoDimKahanField_eval (x : Fin 2 → ℚ) :
    twoDimKahanField.eval x = ![x 0 * x 1 + x 1 * x 0, x 1 * x 1] := by
  simp [eval_def, twoDimKahanField_quad_apply]

/-- At step size $h = 2$ and state $x = (1, 1)$, the forward Kahan matrix $M_{f_0}(2, (1, 1))$ of
`QuadraticVectorField.twoDimKahanField` has determinant $1$. -/
theorem det_kahanMatrix_twoDimKahanField :
    (twoDimKahanField.kahanMatrix 2 ![1, 1]).det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [kahanMatrix_def, jacobianMatrix_def, LinearMap.toMatrix'_apply,
    twoDimKahanField_quad_apply]

/-- At step size $h = 2$ and state $x = (1, 1)$, the forward Kahan matrix $M_{f_0}(2, (1, 1))$ of
`QuadraticVectorField.twoDimKahanField` has a unit determinant in $\mathbb{Q}$. -/
theorem isUnit_det_kahanMatrix_twoDimKahanField :
    IsUnit (twoDimKahanField.kahanMatrix 2 ![1, 1]).det := by
  rw [det_kahanMatrix_twoDimKahanField]; exact isUnit_one

/-- Explicit evaluation of the forward Kahan map $\Phi_{f_0}(2, (1, 1)) = (1, -1)$ for the coupled
two-dimensional quadratic vector field `QuadraticVectorField.twoDimKahanField`. -/
theorem kahanMap_twoDimKahanField_eq :
    twoDimKahanField.kahanMap 2 ![1, 1] = ![1, -1] := by
  symm
  rw [← twoDimKahanField.isKahanStep_iff_eq_kahanMap (by norm_num)
    isUnit_det_kahanMatrix_twoDimKahanField,
    twoDimKahanField.isKahanStep_iff_polarize (by norm_num)]
  ext i; fin_cases i <;> norm_num [polarize_def, twoDimKahanField_quad_apply]

/-- Non-stationary step witness on $\mathrm{Fin}\, 2 \to \mathbb{Q}$: the forward Kahan step from
$(1, 1)$ at $h = 2$ moves to $(1, -1) \ne (1, 1)$. -/
theorem kahanMap_twoDimKahanField_ne_self :
    twoDimKahanField.kahanMap 2 ![1, 1] ≠ ![1, 1] := by
  rw [kahanMap_twoDimKahanField_eq]
  intro h
  have h1 := congr_fun h 1
  norm_num at h1

/-- At the stepped state $\Phi_{f_0}(2, (1, 1)) = (1, -1)$ and reversed step $-2$, the backward
Kahan matrix $M_{f_0}(-2, \Phi_{f_0}(2, (1, 1)))$ of `QuadraticVectorField.twoDimKahanField` has
determinant $1$. -/
theorem det_kahanMatrix_neg_twoDimKahanField :
    (twoDimKahanField.kahanMatrix (-2) (twoDimKahanField.kahanMap 2 ![1, 1])).det = 1 := by
  rw [kahanMap_twoDimKahanField_eq, Matrix.det_fin_two]
  norm_num [kahanMatrix_def, jacobianMatrix_def, LinearMap.toMatrix'_apply,
    twoDimKahanField_quad_apply]

/-- At the stepped state $\Phi_{f_0}(2, (1, 1)) = (1, -1)$ and reversed step $-2$, the backward
Kahan matrix $M_{f_0}(-2, \Phi_{f_0}(2, (1, 1)))$ of `QuadraticVectorField.twoDimKahanField` has
a unit determinant in $\mathbb{Q}$. -/
theorem isUnit_det_kahanMatrix_neg_twoDimKahanField :
    IsUnit (twoDimKahanField.kahanMatrix (-2) (twoDimKahanField.kahanMap 2 ![1, 1])).det := by
  rw [det_kahanMatrix_neg_twoDimKahanField]; exact isUnit_one

/-- Non-vacuous two-dimensional birational round-trip witness on $\mathrm{Fin}\, 2 \to \mathbb{Q}$:
applying $\Phi_{f_0}(-2, \cdot)$ to $\Phi_{f_0}(2, (1, 1)) = (1, -1)$ recovers $(1, 1)$. -/
theorem kahanMap_neg_kahanMap_twoDimKahanField :
    twoDimKahanField.kahanMap (-2) (twoDimKahanField.kahanMap 2 ![1, 1]) = ![1, 1] :=
  twoDimKahanField.kahanMap_neg_kahanMap (by norm_num)
    isUnit_det_kahanMatrix_twoDimKahanField isUnit_det_kahanMatrix_neg_twoDimKahanField
end QuadraticVectorField
end TwoDimExample

section SpaceFDeriv
namespace QuadraticVectorField

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Continuous bilinear map on a finite-dimensional normed space $V$ over $\mathbb{k}$ associated
with the symmetric bilinear part of a quadratic vector field $f$ on $V$. -/
noncomputable def quadCLM (f : QuadraticVectorField 𝕜 V) : V →L[𝕜] V →L[𝕜] V :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp f.quad).toContinuousLinearMap

/-- Definitional unfolding of `QuadraticVectorField.quadCLM`. -/
lemma quadCLM_def (f : QuadraticVectorField 𝕜 V) :
    f.quadCLM = (LinearMap.toContinuousLinearMap.toLinearMap.comp f.quad).toContinuousLinearMap :=
  rfl

/-- Applying `QuadraticVectorField.quadCLM` to $u, v \in V$ agrees with `f.quad u v`. -/
@[simp, grind =] lemma quadCLM_apply (f : QuadraticVectorField 𝕜 V) (u v : V) :
    f.quadCLM u v = f.quad u v := rfl

/-- Symmetry of the continuous bilinear map `QuadraticVectorField.quadCLM`. -/
lemma quadCLM_symm (f : QuadraticVectorField 𝕜 V) (u v : V) :
    f.quadCLM u v = f.quadCLM v u :=
  f.quad_symm u v

/-- Chain rule for composing the bilinear part of a quadratic vector field $f$ on $V$ with two
Fréchet-differentiable maps $g_1, g_2 : E \to V$. -/
lemma hasFDerivAt_quad_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : QuadraticVectorField 𝕜 V) {g₁ g₂ : E → V} {g₁' g₂' : E →L[𝕜] V} {x : E}
    (hg₁ : HasFDerivAt g₁ g₁' x) (hg₂ : HasFDerivAt g₂ g₂' x) :
    HasFDerivAt (fun y ↦ f.quad (g₁ y) (g₂ y))
      (f.quadCLM.precompR E (g₁ x) g₂' + f.quadCLM.precompL E g₁' (g₂ x)) x :=
  f.quadCLM.hasFDerivAt_of_bilinear hg₁ hg₂

/-- Fréchet derivative of $y \mapsto \mathcal{P}_f(g_1(y), g_2(y))$ for a quadratic vector field
$f$ on $V$ and maps $g_1, g_2 : E \to V$ with Fréchet derivatives $g_1', g_2'$ at $x$ (when
$2 \ne 0$ in $\mathbb{k}$): the derivative equals
$\frac{1}{2}\bigl(f'(g_1(x)) \circ g_2' + f'(g_2(x)) \circ g_1'\bigr)$. -/
lemma hasFDerivAt_polarize_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NeZero (2 : 𝕜)] (f : QuadraticVectorField 𝕜 V)
    {g₁ g₂ : E → V} {g₁' g₂' : E →L[𝕜] V} {x : E}
    (hg₁ : HasFDerivAt g₁ g₁' x) (hg₂ : HasFDerivAt g₂ g₂' x) :
    HasFDerivAt (fun y ↦ f.polarize (g₁ y) (g₂ y))
      ((2 : 𝕜)⁻¹ • ((f.jacobian (g₁ x)).toContinuousLinearMap.comp g₂' +
        (f.jacobian (g₂ x)).toContinuousLinearMap.comp g₁')) x := by
  have hlin : HasFDerivAt (fun y ↦ (2 : 𝕜)⁻¹ • f.lin (g₂ y + g₁ y))
      ((2 : 𝕜)⁻¹ • (f.lin.toContinuousLinearMap.comp (g₂' + g₁'))) x :=
    (f.lin.toContinuousLinearMap.hasFDerivAt.comp x (hg₂.add hg₁)).const_smul (2 : 𝕜)⁻¹
  have hquad := f.hasFDerivAt_quad_comp hg₁ hg₂
  have hpol : (fun y ↦ f.polarize (g₁ y) (g₂ y)) =
      fun y ↦ f.const + (2 : 𝕜)⁻¹ • f.lin (g₂ y + g₁ y) + f.quad (g₁ y) (g₂ y) := rfl
  rw [hpol]
  refine (((hasFDerivAt_const f.const x).add hlin).add hquad).congr_fderiv ?_
  ext u
  apply (smul_right_injective V (two_ne_zero (α := 𝕜))).eq_iff.mp
  simp [f.quad_symm (g₁' u) (g₂ x), smul_add, smul_inv_smul₀ (two_ne_zero (α := 𝕜)), two_smul]
  abel

/-- On a finite-dimensional normed space $V$ over a complete nontrivially normed field
$\mathbb{k}$, a quadratic vector field $f$ has Fréchet derivative at $x$ given by the continuous
linear map induced by its Jacobian linear map $f'(x)$. -/
theorem hasFDerivAt_eval (f : QuadraticVectorField 𝕜 V) (x : V) :
    HasFDerivAt f.eval (f.jacobian x).toContinuousLinearMap x := by
  have hlin : HasFDerivAt f.lin f.lin.toContinuousLinearMap x :=
    f.lin.toContinuousLinearMap.hasFDerivAt
  have hquad := f.hasFDerivAt_quad_comp (hasFDerivAt_id x) (hasFDerivAt_id x)
  have heval : f.eval = fun y ↦ f.const + f.lin y + f.quad y y := rfl
  rw [heval]
  refine (((hasFDerivAt_const f.const x).add hlin).add hquad).congr_fderiv ?_
  ext v
  simp [f.quad_symm v x, two_smul]
end QuadraticVectorField
end SpaceFDeriv

section MapFDeriv

open scoped Matrix.Norms.Operator

namespace QuadraticVectorField

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι] [DecidableEq ι]

/-- Each matrix entry $y \mapsto M_f(h, y)_{i, j}$ of the Kahan matrix on $\iota \to \mathbb{k}$ is
Fréchet differentiable everywhere. -/
lemma differentiable_kahanMatrix_apply (f : QuadraticVectorField 𝕜 (ι → 𝕜)) (h : 𝕜) (i j : ι) :
    Differentiable 𝕜 (fun y ↦ f.kahanMatrix h y i j) := by
  let L : (ι → 𝕜) →L[𝕜] 𝕜 :=
    ((LinearMap.proj i).comp (f.quad.flip (Pi.single j 1))).toContinuousLinearMap
  have h_eq : (fun y ↦ f.kahanMatrix h y i j) =
      fun y ↦ (1 : Matrix ι ι 𝕜) i j - (h / 2) * (f.lin (Pi.single j 1) i + 2 * L y) := by
    ext y
    simp [L, kahanMatrix_def, jacobianMatrix_def, LinearMap.toMatrix'_apply]
  rw [h_eq]
  intro y
  exact (differentiableAt_const _).sub
    (((differentiableAt_const _).add (L.differentiableAt.const_mul 2)).const_mul (h / 2))

/-- Whenever $\det M_f(h, x)$ is a unit, the explicit Kahan map $y \mapsto \Phi_f(h, y)$ on
$\iota \to \mathbb{k}$ is Fréchet differentiable at $x$. -/
lemma differentiableAt_kahanMap (f : QuadraticVectorField 𝕜 (ι → 𝕜)) (h : 𝕜) {x : ι → 𝕜}
    (hdet : IsUnit (f.kahanMatrix h x).det) :
    DifferentiableAt 𝕜 (f.kahanMap h) x := by
  have hM : DifferentiableAt 𝕜 (f.kahanMatrix h) x :=
    differentiableAt_pi.mpr fun r ↦ differentiableAt_pi.mpr fun c ↦
      f.differentiable_kahanMatrix_apply h r c x
  have hdet_diff : DifferentiableAt 𝕜 (fun y ↦ (f.kahanMatrix h y).det) x :=
    Matrix.differentiable_det.differentiableAt.comp x hM
  have hadj : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ (f.kahanMatrix h y).adjugate i j) x :=
    Matrix.differentiableAt_adjugate_apply (f.kahanMatrix h) x fun r c ↦
      f.differentiable_kahanMatrix_apply h r c x
  have hinv : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ (f.kahanMatrix h y)⁻¹ i j) x := by
    intro i j
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hdet_diff.fun_inv hdet.ne_zero).fun_mul (hadj i j)
  have heval : DifferentiableAt 𝕜 f.eval x := (f.hasFDerivAt_eval x).differentiableAt
  rw [differentiableAt_pi]
  intro i
  simp only [kahanMap_def, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_apply_eq_sum, smul_eq_mul]
  refine (differentiableAt_apply i x).fun_add (DifferentiableAt.const_mul ?_ h)
  exact DifferentiableAt.fun_sum fun j _ ↦ (hinv i j).fun_mul (differentiableAt_pi.mp heval j)

/-- **Fréchet derivative of the Kahan–Hirota–Kimura map**: for a quadratic vector field $f$ on
$\iota \to \mathbb{k}$ (with $2 \ne 0$ in $\mathbb{k}$) and any $(h, x)$ at which $\det M_f(h, x)$
is a unit, the explicit Kahan map $y \mapsto \Phi_f(h, y)$ has Fréchet derivative at $x$ given by
the closed-form Jacobian matrix
$M_f(h, x)^{-1}\, M_f(-h, \Phi_f(h, x))$ (`QuadraticVectorField.kahanMapJacobian`). -/
theorem hasFDerivAt_kahanMap [NeZero (2 : 𝕜)] (f : QuadraticVectorField 𝕜 (ι → 𝕜)) (h : 𝕜)
    {x : ι → 𝕜} (hdet : IsUnit (f.kahanMatrix h x).det) :
    HasFDerivAt (f.kahanMap h)
      (Matrix.toLin' (f.kahanMapJacobian h x)).toContinuousLinearMap x := by
  have hΦ : HasFDerivAt (f.kahanMap h) (fderiv 𝕜 (f.kahanMap h) x) x :=
    (f.differentiableAt_kahanMap h hdet).hasFDerivAt
  have hdet_cont : Continuous (fun y ↦ (f.kahanMatrix h y).det) :=
    Matrix.differentiable_det.continuous.comp <|
      continuous_pi fun r ↦ continuous_pi fun c ↦
        (f.differentiable_kahanMatrix_apply h r c).continuous
  have hev : (fun y ↦ f.kahanMap h y - y) =ᶠ[nhds x]
      fun y ↦ h • f.polarize y (f.kahanMap h y) := by
    filter_upwards [hdet_cont.tendsto x (isOpen_compl_singleton.mem_nhds hdet.ne_zero)] with y hy
    exact (f.isKahanStep_iff_polarize two_ne_zero h y (f.kahanMap h y)).mp
      (f.isKahanStep_kahanMap two_ne_zero (Ne.isUnit hy))
  have hlhs : HasFDerivAt (fun y ↦ f.kahanMap h y - y)
      (fderiv 𝕜 (f.kahanMap h) x - ContinuousLinearMap.id 𝕜 (ι → 𝕜)) x :=
    hΦ.sub (hasFDerivAt_id x)
  have hrhs : HasFDerivAt (fun y ↦ f.kahanMap h y - y)
      (h • ((2 : 𝕜)⁻¹ • ((f.jacobian x).toContinuousLinearMap.comp (fderiv 𝕜 (f.kahanMap h) x) +
        (f.jacobian (f.kahanMap h x)).toContinuousLinearMap.comp
          (ContinuousLinearMap.id 𝕜 (ι → 𝕜))))) x :=
    ((f.hasFDerivAt_polarize_comp (hasFDerivAt_id x) hΦ).const_smul h).congr_of_eventuallyEq hev
  have heq := hlhs.unique hrhs
  refine hΦ.congr_fderiv ?_
  ext u i
  have hu := congr_arg (fun L : (ι → 𝕜) →L[𝕜] (ι → 𝕜) ↦ L u) heq
  have hmul : (f.kahanMatrix h x).mulVec (fderiv 𝕜 (f.kahanMap h) x u) =
      (f.kahanMatrix (-h) (f.kahanMap h x)).mulVec u := by
    ext k
    have hk := congr_fun hu k
    simp only [mulVec_kahanMatrix, kahanOp_apply, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv] at hk ⊢
    rw [sub_eq_iff_eq_add.mp hk]
    ring
  have hsol := congr_arg (f.kahanMatrix h x)⁻¹.mulVec hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, ← kahanMapJacobian_def] at hsol
  simpa using congr_fun hsol i
end QuadraticVectorField
end MapFDeriv
