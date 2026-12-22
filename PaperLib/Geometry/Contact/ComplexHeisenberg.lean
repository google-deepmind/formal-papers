/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The Complex Heisenberg Group as a Left-Invariant Riemannian Manifold

The **complex Heisenberg group** `TauCeti.ComplexHeisenberg` is the six-dimensional real analytic
Lie group modeled on `EuclideanSpace ℝ (Fin 6)` with real coordinates `(x₁, y₁, x₂, y₂, x₃, y₃)`
corresponding to complex coordinates `z_k = x_k + i y_k` (`k = 1, 2, 3`) and group isomorphism
`toHeisenberg : ComplexHeisenberg ≃* TauCeti.HeisenbergGroup ℂ` sending
`(z₁, z₂, z₃) ↦ ⟨z₂, z₁, z₃⟩` (the matrix `[[1, z₂, z₃], [0, 1, z₁], [0, 0, 1]]`).

Its canonical left-invariant Riemannian metric is `g = ∑ k : Fin 6, ω_k ⊗ ω_k`, where the
left-invariant dual coframe is `ω₀ = (1/2) dx₁`, `ω₁ = (1/2) dy₁`, `ω₂ = (1/2) dx₂`,
`ω₃ = (1/2) dy₂`, `ω₄ = (1/2)(dx₃ - x₂ dx₁ + y₂ dy₁)`, and `ω₅ = (1/2)(dy₃ - y₂ dx₁ - x₂ dy₁)`,
so `2(ω₄ + i ω₅) = dz₃ - z₂ dz₁` is the canonical left-invariant holomorphic contact `1`-form.
The dual left-invariant orthonormal frame `{e₁, e₁*, e₂, e₂*, e₃, e₃*}` satisfies
`[e₁, e₂] = -2 e₃`, `[e₁, e₂*] = -2 e₃*`, `[e₁*, e₂] = -2 e₃*`, `[e₁*, e₂*] = 2 e₃`, with all
other brackets zero. From Koszul's formula we compute the Levi-Civita connection, the Riemann
curvature tensor, the Ricci tensor (`-4` on `{e₁, e₁*, e₂, e₂*}`, `+4` on `{e₃, e₃*}`), scalar
curvature `-8`, and frame sectional curvatures (`-3`, `1`, and `0`).

## Main declarations

* `TauCeti.ComplexHeisenberg`, `toEuc`, `toEucDiffeomorph`, `toHeisenberg`: real analytic Lie group
  structure and isomorphism with `TauCeti.HeisenbergGroup ℂ`.
* `TauCeti.ComplexHeisenberg.coframe`, `riemannianMetric`, `toIsom`: left-invariant coframe,
  Riemannian metric, and isometric left-translation action.
* `TauCeti.ComplexHeisenberg.leftInvariant`, `frame`, `e1`, `e1s`, `e2`, `e2s`, `e3`, `e3s`,
  `frameOrthonormalBasis`: left-invariant vector fields and global orthonormal frame.
* `TauCeti.ComplexHeisenberg.mlieBracket_leftInvariant`, `mlieBracket_frame`,
  `leviCivitaConnection_leftInvariant`, `leviCivitaConnection_frame`: exact Lie brackets and
  Levi-Civita covariant derivatives.
* `TauCeti.ComplexHeisenberg.curvatureTensor_leftInvariant`, `curvatureTensor_frame`,
  `ricciTensor_eq`, `ricciTensor_frame`, `scalarCurvature_eq`, `sectionalCurvature_frame`: exact
  Riemann, Ricci, scalar, and sectional curvatures.
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- The six-dimensional real analytic complex Heisenberg group, modeled on
`EuclideanSpace ℝ (Fin 6)` with real coordinates `(x₁, y₁, x₂, y₂, x₃, y₃)` corresponding to
`z_k = x_k + i y_k` (`k = 1, 2, 3`) and carrying the canonical left-invariant Riemannian metric. -/
def ComplexHeisenberg : Type := EuclideanSpace ℝ (Fin 6)

namespace ComplexHeisenberg

local notation "E6" => EuclideanSpace ℝ (Fin 6)
local notation "I6" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))

/-- Global coordinate equivalence `(x₁, y₁, x₂, y₂, x₃, y₃)` with `EuclideanSpace ℝ (Fin 6)`. -/
def toEuc : ComplexHeisenberg ≃ EuclideanSpace ℝ (Fin 6) := Equiv.refl _

/-- Topology of `ComplexHeisenberg`, inherited from `EuclideanSpace ℝ (Fin 6)`. -/
instance : TopologicalSpace ComplexHeisenberg := inferInstanceAs (TopologicalSpace E6)

/-- `ComplexHeisenberg` is Hausdorff. -/
instance : T2Space ComplexHeisenberg := inferInstanceAs (T2Space E6)

/-- `ComplexHeisenberg` is contractible, with the topology of `EuclideanSpace ℝ (Fin 6)`. -/
instance : ContractibleSpace ComplexHeisenberg := inferInstanceAs (ContractibleSpace E6)

/-- `ComplexHeisenberg` is nontrivial. -/
instance : Nontrivial ComplexHeisenberg := inferInstanceAs (Nontrivial E6)

/-- Global Euclidean chart on `ComplexHeisenberg`. -/
instance : ChartedSpace E6 ComplexHeisenberg := inferInstanceAs (ChartedSpace E6 E6)

/-- Real analytic manifold structure on `ComplexHeisenberg`. -/
instance : IsManifold I6 ω ComplexHeisenberg := inferInstanceAs (IsManifold I6 ω E6)

/-- Construct a point of `ComplexHeisenberg` from real coordinates `(x₁, y₁, x₂, y₂, x₃, y₃)`. -/
def mk (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ComplexHeisenberg :=
  toEuc.symm (WithLp.toLp 2 ![x₁, y₁, x₂, y₂, x₃, y₃])

/-- The real coordinate `x₁ = Re z₁`. -/
def x1 (p : ComplexHeisenberg) : ℝ := toEuc p 0

/-- The real coordinate `y₁ = Im z₁`. -/
def y1 (p : ComplexHeisenberg) : ℝ := toEuc p 1

/-- The real coordinate `x₂ = Re z₂`. -/
def x2 (p : ComplexHeisenberg) : ℝ := toEuc p 2

/-- The real coordinate `y₂ = Im z₂`. -/
def y2 (p : ComplexHeisenberg) : ℝ := toEuc p 3

/-- The real coordinate `x₃ = Re z₃`. -/
def x3 (p : ComplexHeisenberg) : ℝ := toEuc p 4

/-- The real coordinate `y₃ = Im z₃`. -/
def y3 (p : ComplexHeisenberg) : ℝ := toEuc p 5

/-- The complex coordinate `z₁ = x₁ + i y₁`. -/
def z1 (p : ComplexHeisenberg) : ℂ := ⟨p.x1, p.y1⟩

/-- The complex coordinate `z₂ = x₂ + i y₂`. -/
def z2 (p : ComplexHeisenberg) : ℂ := ⟨p.x2, p.y2⟩

/-- The complex coordinate `z₃ = x₃ + i y₃`. -/
def z3 (p : ComplexHeisenberg) : ℂ := ⟨p.x3, p.y3⟩

@[simp] theorem x1_mk (a b c d e f : ℝ) : (mk a b c d e f).x1 = a := (rfl)

@[simp] theorem y1_mk (a b c d e f : ℝ) : (mk a b c d e f).y1 = b := (rfl)

@[simp] theorem x2_mk (a b c d e f : ℝ) : (mk a b c d e f).x2 = c := (rfl)

@[simp] theorem y2_mk (a b c d e f : ℝ) : (mk a b c d e f).y2 = d := (rfl)

@[simp] theorem x3_mk (a b c d e f : ℝ) : (mk a b c d e f).x3 = e := (rfl)

@[simp] theorem y3_mk (a b c d e f : ℝ) : (mk a b c d e f).y3 = f := (rfl)

@[simp] theorem x1_toEuc_symm (r : E6) : (toEuc.symm r).x1 = r 0 := (rfl)

@[simp] theorem y1_toEuc_symm (r : E6) : (toEuc.symm r).y1 = r 1 := (rfl)

@[simp] theorem x2_toEuc_symm (r : E6) : (toEuc.symm r).x2 = r 2 := (rfl)

@[simp] theorem y2_toEuc_symm (r : E6) : (toEuc.symm r).y2 = r 3 := (rfl)

@[simp] theorem x3_toEuc_symm (r : E6) : (toEuc.symm r).x3 = r 4 := (rfl)

@[simp] theorem y3_toEuc_symm (r : E6) : (toEuc.symm r).y3 = r 5 := (rfl)

@[simp] theorem toEuc_apply_zero (p : ComplexHeisenberg) : toEuc p 0 = p.x1 := (rfl)

@[simp] theorem toEuc_apply_one (p : ComplexHeisenberg) : toEuc p 1 = p.y1 := (rfl)

@[simp] theorem toEuc_apply_two (p : ComplexHeisenberg) : toEuc p 2 = p.x2 := (rfl)

@[simp] theorem toEuc_apply_three (p : ComplexHeisenberg) : toEuc p 3 = p.y2 := (rfl)

@[simp] theorem toEuc_apply_four (p : ComplexHeisenberg) : toEuc p 4 = p.x3 := (rfl)

@[simp] theorem toEuc_apply_five (p : ComplexHeisenberg) : toEuc p 5 = p.y3 := (rfl)

@[simp] theorem z1_re (p : ComplexHeisenberg) : p.z1.re = p.x1 := (rfl)

@[simp] theorem z1_im (p : ComplexHeisenberg) : p.z1.im = p.y1 := (rfl)

@[simp] theorem z2_re (p : ComplexHeisenberg) : p.z2.re = p.x2 := (rfl)

@[simp] theorem z2_im (p : ComplexHeisenberg) : p.z2.im = p.y2 := (rfl)

@[simp] theorem z3_re (p : ComplexHeisenberg) : p.z3.re = p.x3 := (rfl)

@[simp] theorem z3_im (p : ComplexHeisenberg) : p.z3.im = p.y3 := (rfl)

/-- A point of `ComplexHeisenberg` is determined by its six real coordinates. -/
@[ext]
theorem ext {p q : ComplexHeisenberg} (hx1 : p.x1 = q.x1) (hy1 : p.y1 = q.y1)
    (hx2 : p.x2 = q.x2) (hy2 : p.y2 = q.y2) (hx3 : p.x3 = q.x3) (hy3 : p.y3 = q.y3) : p = q := by
  apply toEuc.injective; ext i; fin_cases i <;> assumption

@[simp] theorem mk_coords (p : ComplexHeisenberg) : mk p.x1 p.y1 p.x2 p.y2 p.x3 p.y3 = p := by
  ext <;> rfl

/-- The global coordinate diffeomorphism of `ComplexHeisenberg` with `EuclideanSpace ℝ (Fin 6)`. -/
def toEucDiffeomorph : ComplexHeisenberg ≃ₘ⟮I6, I6⟯ E6 where
  toEquiv := toEuc
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toEucDiffeomorph : ⇑toEucDiffeomorph = toEuc := (rfl)

@[simp] theorem coe_toEucDiffeomorph_symm : ⇑toEucDiffeomorph.symm = toEuc.symm := (rfl)

/-! ### Group and Lie-group structure -/

/-- Multiplication in `ComplexHeisenberg`, corresponding to `3 × 3` unipotent matrix product. -/
instance : Mul ComplexHeisenberg :=
  ⟨fun p q ↦ mk (p.x1 + q.x1) (p.y1 + q.y1) (p.x2 + q.x2) (p.y2 + q.y2)
    (p.x3 + q.x3 + p.x2 * q.x1 - p.y2 * q.y1) (p.y3 + q.y3 + p.x2 * q.y1 + p.y2 * q.x1)⟩

/-- Identity element `0` in real coordinates. -/
instance : One ComplexHeisenberg := ⟨mk 0 0 0 0 0 0⟩

/-- Group inverse in `ComplexHeisenberg`. -/
instance : Inv ComplexHeisenberg :=
  ⟨fun p ↦ mk (-p.x1) (-p.y1) (-p.x2) (-p.y2)
    (-p.x3 + p.x2 * p.x1 - p.y2 * p.y1) (-p.y3 + p.x2 * p.y1 + p.y2 * p.x1)⟩

@[simp] theorem x1_mul (p q : ComplexHeisenberg) : (p * q).x1 = p.x1 + q.x1 := (rfl)

@[simp] theorem y1_mul (p q : ComplexHeisenberg) : (p * q).y1 = p.y1 + q.y1 := (rfl)

@[simp] theorem x2_mul (p q : ComplexHeisenberg) : (p * q).x2 = p.x2 + q.x2 := (rfl)

@[simp] theorem y2_mul (p q : ComplexHeisenberg) : (p * q).y2 = p.y2 + q.y2 := (rfl)

@[simp] theorem x3_mul (p q : ComplexHeisenberg) :
    (p * q).x3 = p.x3 + q.x3 + p.x2 * q.x1 - p.y2 * q.y1 := (rfl)

@[simp] theorem y3_mul (p q : ComplexHeisenberg) :
    (p * q).y3 = p.y3 + q.y3 + p.x2 * q.y1 + p.y2 * q.x1 := (rfl)

@[simp] theorem x1_one : (1 : ComplexHeisenberg).x1 = 0 := (rfl)

@[simp] theorem y1_one : (1 : ComplexHeisenberg).y1 = 0 := (rfl)

@[simp] theorem x2_one : (1 : ComplexHeisenberg).x2 = 0 := (rfl)

@[simp] theorem y2_one : (1 : ComplexHeisenberg).y2 = 0 := (rfl)

@[simp] theorem x3_one : (1 : ComplexHeisenberg).x3 = 0 := (rfl)

@[simp] theorem y3_one : (1 : ComplexHeisenberg).y3 = 0 := (rfl)

@[simp] theorem x1_inv (p : ComplexHeisenberg) : p⁻¹.x1 = -p.x1 := (rfl)

@[simp] theorem y1_inv (p : ComplexHeisenberg) : p⁻¹.y1 = -p.y1 := (rfl)

@[simp] theorem x2_inv (p : ComplexHeisenberg) : p⁻¹.x2 = -p.x2 := (rfl)

@[simp] theorem y2_inv (p : ComplexHeisenberg) : p⁻¹.y2 = -p.y2 := (rfl)

@[simp] theorem x3_inv (p : ComplexHeisenberg) :
    p⁻¹.x3 = -p.x3 + p.x2 * p.x1 - p.y2 * p.y1 := (rfl)

@[simp] theorem y3_inv (p : ComplexHeisenberg) :
    p⁻¹.y3 = -p.y3 + p.x2 * p.y1 + p.y2 * p.x1 := (rfl)

/-- `ComplexHeisenberg` is a group, isomorphic to `TauCeti.HeisenbergGroup ℂ`. -/
instance instGroup : Group ComplexHeisenberg where
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp <;> ring

/-- The canonical group isomorphism `ComplexHeisenberg ≃* TauCeti.HeisenbergGroup ℂ`, sending
`(z₁, z₂, z₃)` to `⟨z₂, z₁, z₃⟩` (matching `[[1, z₂, z₃], [0, 1, z₁], [0, 0, 1]]`). -/
def toHeisenberg : ComplexHeisenberg ≃* HeisenbergGroup ℂ where
  toFun p := ⟨p.z2, p.z1, p.z3⟩
  invFun h := mk h.y.re h.y.im h.x.re h.x.im h.z.re h.z.im
  left_inv p := by ext <;> rfl
  right_inv h := by ext <;> rfl
  map_mul' p q := by
    apply HeisenbergGroup.ext
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp <;> ring

@[simp] theorem toHeisenberg_x (p : ComplexHeisenberg) : (toHeisenberg p).x = p.z2 := (rfl)

@[simp] theorem toHeisenberg_y (p : ComplexHeisenberg) : (toHeisenberg p).y = p.z1 := (rfl)

@[simp] theorem toHeisenberg_z (p : ComplexHeisenberg) : (toHeisenberg p).z = p.z3 := (rfl)

@[simp] theorem toHeisenberg_symm_x1 (h : HeisenbergGroup ℂ) :
    (toHeisenberg.symm h).x1 = h.y.re := (rfl)

@[simp] theorem toHeisenberg_symm_y1 (h : HeisenbergGroup ℂ) :
    (toHeisenberg.symm h).y1 = h.y.im := (rfl)

@[simp] theorem toHeisenberg_symm_x2 (h : HeisenbergGroup ℂ) :
    (toHeisenberg.symm h).x2 = h.x.re := (rfl)

@[simp] theorem toHeisenberg_symm_y2 (h : HeisenbergGroup ℂ) :
    (toHeisenberg.symm h).y2 = h.x.im := (rfl)

@[simp] theorem toHeisenberg_symm_x3 (h : HeisenbergGroup ℂ) :
    (toHeisenberg.symm h).x3 = h.z.re := (rfl)

@[simp] theorem toHeisenberg_symm_y3 (h : HeisenbergGroup ℂ) :
    (toHeisenberg.symm h).y3 = h.z.im := (rfl)

private abbrev proj (i : Fin 6) : E6 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem inv_eq_euc :
    (fun p : ComplexHeisenberg ↦ p⁻¹) =
      toEuc.symm ∘ (fun r : E6 ↦
        -r + (proj 2 r * proj 0 r - proj 3 r * proj 1 r) • EuclideanSpace.single 4 1 +
          (proj 2 r * proj 1 r + proj 3 r * proj 0 r) • EuclideanSpace.single 5 1) ∘ toEuc := by
  funext p; ext <;> simp [proj] <;> ring

private theorem mul_eq_euc :
    (fun pq : ComplexHeisenberg × ComplexHeisenberg ↦ pq.1 * pq.2) =
      toEuc.symm ∘ (fun rs : E6 × E6 ↦
        rs.1 + rs.2 +
          (proj 2 rs.1 * proj 0 rs.2 - proj 3 rs.1 * proj 1 rs.2) • EuclideanSpace.single 4 1 +
          (proj 2 rs.1 * proj 1 rs.2 + proj 3 rs.1 * proj 0 rs.2) • EuclideanSpace.single 5 1) ∘
        Prod.map toEuc toEuc := by
  funext ⟨p, q⟩; ext <;> simp [proj] <;> ring

/-- `ComplexHeisenberg` is a real analytic Lie group. -/
instance instLieGroup : LieGroup I6 ω ComplexHeisenberg where
  contMDiff_inv := by
    rw [inv_eq_euc]
    have h : ContDiff ℝ ω (fun r : E6 ↦
        -r + (proj 2 r * proj 0 r - proj 3 r * proj 1 r) • EuclideanSpace.single 4 1 +
          (proj 2 r * proj 1 r + proj 3 r * proj 0 r) • EuclideanSpace.single 5 1) := by fun_prop
    exact h.contMDiff
  contMDiff_mul := by
    rw [mul_eq_euc]
    have h : ContDiff ℝ ω (fun rs : E6 × E6 ↦
        rs.1 + rs.2 +
          (proj 2 rs.1 * proj 0 rs.2 - proj 3 rs.1 * proj 1 rs.2) • EuclideanSpace.single 4 1 +
          (proj 2 rs.1 * proj 1 rs.2 + proj 3 rs.1 * proj 0 rs.2) • EuclideanSpace.single 5 1) := by
      fun_prop
    exact h.contMDiff.comp ((contMDiff_fst (I := I6)).prodMk_space contMDiff_snd)

/-! ### Left-invariant coframe and Riemannian metric -/

private def coframeModel (k : Fin 6) (r : E6) : E6 →L[ℝ] ℝ :=
  match k with
  | 0 => (1 / 2 : ℝ) • proj 0
  | 1 => (1 / 2 : ℝ) • proj 1
  | 2 => (1 / 2 : ℝ) • proj 2
  | 3 => (1 / 2 : ℝ) • proj 3
  | 4 => (1 / 2 : ℝ) • (proj 4 - r 2 • proj 0 + r 3 • proj 1)
  | 5 => (1 / 2 : ℝ) • (proj 5 - r 3 • proj 0 - r 2 • proj 1)

/-- The `k`-th left-invariant coframe `1`-form `ω_k` on `ComplexHeisenberg`:
`ω₀ = (1/2) dx₁`, `ω₁ = (1/2) dy₁`, `ω₂ = (1/2) dx₂`, `ω₃ = (1/2) dy₂`,
`ω₄ = (1/2)(dx₃ - x₂ dx₁ + y₂ dy₁)`, and `ω₅ = (1/2)(dy₃ - y₂ dx₁ - x₂ dy₁)`. -/
def coframe (k : Fin 6) (p : ComplexHeisenberg) : TangentSpace I6 p →L[ℝ] ℝ :=
  (coframeModel k (toEuc p)).comp (tangentSpaceCastModel I6 p).toContinuousLinearMap

@[simp] theorem coframe_zero_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe 0 p v = (1 / 2 : ℝ) * tangentSpaceCastModel I6 p v 0 := by
  simp [coframe, coframeModel, proj]

@[simp] theorem coframe_one_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe 1 p v = (1 / 2 : ℝ) * tangentSpaceCastModel I6 p v 1 := by
  simp [coframe, coframeModel, proj]

@[simp] theorem coframe_two_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe 2 p v = (1 / 2 : ℝ) * tangentSpaceCastModel I6 p v 2 := by
  simp [coframe, coframeModel, proj]

@[simp] theorem coframe_three_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe 3 p v = (1 / 2 : ℝ) * tangentSpaceCastModel I6 p v 3 := by
  simp [coframe, coframeModel, proj]

@[simp] theorem coframe_four_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe 4 p v = (1 / 2 : ℝ) * (tangentSpaceCastModel I6 p v 4 -
      p.x2 * tangentSpaceCastModel I6 p v 0 + p.y2 * tangentSpaceCastModel I6 p v 1) := by
  simp [coframe, coframeModel, proj]; ring

@[simp] theorem coframe_five_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe 5 p v = (1 / 2 : ℝ) * (tangentSpaceCastModel I6 p v 5 -
      p.y2 * tangentSpaceCastModel I6 p v 0 - p.x2 * tangentSpaceCastModel I6 p v 1) := by
  simp [coframe, coframeModel, proj]

private def form (r : E6) : E6 →L[ℝ] E6 →L[ℝ] ℝ :=
  ∑ k : Fin 6, (coframeModel k r).smulRight (coframeModel k r)

private theorem form_apply (r v w : E6) :
    form r v w =
      (1 / 4 : ℝ) * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
        (v 4 - r 2 * v 0 + r 3 * v 1) * (w 4 - r 2 * w 0 + r 3 * w 1) +
        (v 5 - r 3 * v 0 - r 2 * v 1) * (w 5 - r 3 * w 0 - r 2 * w 1)) := by
  simp only [form, Fin.sum_univ_six, ContinuousLinearMap.smulRight_apply, coframeModel, proj,
    smul_apply, add_apply, sub_apply, PiLp.proj_apply, smul_eq_mul]
  ring

private theorem contDiff_coframeModel (k : Fin 6) : ContDiff ℝ ω (coframeModel k) := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ ω (fun r : E6 ↦
      (1 / 2 : ℝ) • (proj 4 - proj 2 r • proj 0 + proj 3 r • proj 1))
    exact (((contDiff_const (c := proj 4)).sub
      ((proj 2).contDiff.smul (contDiff_const (c := proj 0)))).add
      ((proj 3).contDiff.smul (contDiff_const (c := proj 1)))).const_smul (1 / 2 : ℝ)
  · change ContDiff ℝ ω (fun r : E6 ↦
      (1 / 2 : ℝ) • (proj 5 - proj 3 r • proj 0 - proj 2 r • proj 1))
    exact (((contDiff_const (c := proj 5)).sub
      ((proj 3).contDiff.smul (contDiff_const (c := proj 0)))).sub
      ((proj 2).contDiff.smul (contDiff_const (c := proj 1)))).const_smul (1 / 2 : ℝ)

private theorem contDiff_form : ContDiff ℝ ω form :=
  ContDiff.sum fun k _ ↦ (contDiff_coframeModel k).smulRight (contDiff_coframeModel k)

private theorem isCoercive_form (r : E6) : IsCoercive (form r) := by
  refine ⟨(8 + 8 * (r 2 ^ 2 + r 3 ^ 2))⁻¹, by positivity, fun v ↦ ?_⟩
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), form_apply]
  have hnorm : ‖v‖ * ‖v‖ =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 := by
    rw [← sq, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  set θ₄ := v 4 - r 2 * v 0 + r 3 * v 1
  set θ₅ := v 5 - r 3 * v 0 - r 2 * v 1
  have h4 : v 4 ^ 2 ≤ 2 * θ₄ ^ 2 + 2 * (r 2 * v 0 - r 3 * v 1) ^ 2 := by
    nlinarith [sq_nonneg (θ₄ - (r 2 * v 0 - r 3 * v 1))]
  have h5 : v 5 ^ 2 ≤ 2 * θ₅ ^ 2 + 2 * (r 3 * v 0 + r 2 * v 1) ^ 2 := by
    nlinarith [sq_nonneg (θ₅ - (r 3 * v 0 + r 2 * v 1))]
  have hr : 0 ≤ (r 2 ^ 2 + r 3 ^ 2) * (v 2 ^ 2 + v 3 ^ 2 + θ₄ ^ 2 + θ₅ ^ 2) := by positivity
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg θ₄, sq_nonneg θ₅]

/-- The real analytic left-invariant Riemannian metric `∑ k : Fin 6, ω_k ⊗ ω_k` on
`ComplexHeisenberg`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric I6 ω E6 (fun p : ComplexHeisenberg ↦ TangentSpace I6 p) :=
  coerciveRiemannianMetric form contDiff_form
    (fun r v w ↦ by rw [form_apply, form_apply]; ring) isCoercive_form

/-- `ComplexHeisenberg` carries the left-invariant Riemannian metric `∑ k, ω_k ⊗ ω_k`. -/
instance : RiemannianBundle (fun p : ComplexHeisenberg ↦ TangentSpace I6 p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The left-invariant Riemannian metric of `ComplexHeisenberg` is real analytic. -/
instance : IsContMDiffRiemannianBundle I6 ω E6
    (fun p : ComplexHeisenberg ↦ TangentSpace I6 p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The left-invariant Riemannian metric of `ComplexHeisenberg` is continuous. -/
instance : IsContinuousRiemannianBundle E6
    (fun p : ComplexHeisenberg ↦ TangentSpace I6 p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- Explicit coordinate formula for the Riemannian inner product of two tangent vectors at `p`. -/
theorem inner_def (p : ComplexHeisenberg) (v w : TangentSpace I6 p) :
    let V := tangentSpaceCastModel I6 p v
    let W := tangentSpaceCastModel I6 p w
    inner ℝ v w =
      (1 / 4 : ℝ) * (V 0 * W 0 + V 1 * W 1 + V 2 * W 2 + V 3 * W 3 +
        (V 4 - p.x2 * V 0 + p.y2 * V 1) * (W 4 - p.x2 * W 0 + p.y2 * W 1) +
        (V 5 - p.y2 * V 0 - p.x2 * V 1) * (W 5 - p.y2 * W 0 - p.x2 * W 1)) :=
  (coerciveRiemannianMetric_inner _ _ _ _ (toEuc p) v w).trans (form_apply _ _ _)

/-- The Riemannian metric is the sum of squares of the six left-invariant coframe `1`-forms. -/
theorem inner_eq_sum_coframe (p : ComplexHeisenberg) (v w : TangentSpace I6 p) :
    inner ℝ v w = ∑ k : Fin 6, coframe k p v * coframe k p w := by
  rw [inner_def]
  simp only [Fin.sum_univ_six, coframe_zero_apply, coframe_one_apply, coframe_two_apply,
    coframe_three_apply, coframe_four_apply, coframe_five_apply]
  ring

/-- The coordinate metric matrix entries `g_p(∂_i, ∂_j)` at `p : ComplexHeisenberg`. In particular,
the off-diagonal entries are `g(∂_{x₁}, ∂_{x₃}) = -x₂/4`, `g(∂_{x₁}, ∂_{y₃}) = -y₂/4`,
`g(∂_{y₁}, ∂_{x₃}) = y₂/4`, and `g(∂_{y₁}, ∂_{y₃}) = -x₂/4`. -/
theorem inner_coordBasis (p : ComplexHeisenberg) (i j : Fin 6) :
    inner ℝ ((tangentSpaceCastModel I6 p).symm (EuclideanSpace.single i 1))
        ((tangentSpaceCastModel I6 p).symm (EuclideanSpace.single j 1)) =
      (1 / 4 : ℝ) *
        match i, j with
        | 0, 0 => 1 + p.x2 ^ 2 + p.y2 ^ 2
        | 1, 1 => 1 + p.x2 ^ 2 + p.y2 ^ 2
        | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 1
        | 0, 4 | 4, 0 | 1, 5 | 5, 1 => -p.x2
        | 0, 5 | 5, 0 => -p.y2
        | 1, 4 | 4, 1 => p.y2
        | _, _ => 0 := by
  rw [inner_def]; simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ### Left multiplication is a Riemannian isometry -/

private def linearPart (p : ComplexHeisenberg) : E6 →L[ℝ] E6 :=
  ContinuousLinearMap.id ℝ E6 +
    (p.x2 • proj 0 - p.y2 • proj 1).smulRight (EuclideanSpace.single 4 1) +
    (p.y2 • proj 0 + p.x2 • proj 1).smulRight (EuclideanSpace.single 5 1)

private theorem linearPart_apply_zero (p : ComplexHeisenberg) (v : E6) :
    linearPart p v 0 = v 0 := by simp [linearPart]

private theorem linearPart_apply_one (p : ComplexHeisenberg) (v : E6) :
    linearPart p v 1 = v 1 := by simp [linearPart]

private theorem linearPart_apply_two (p : ComplexHeisenberg) (v : E6) :
    linearPart p v 2 = v 2 := by simp [linearPart]

private theorem linearPart_apply_three (p : ComplexHeisenberg) (v : E6) :
    linearPart p v 3 = v 3 := by simp [linearPart]

private theorem linearPart_apply_four (p : ComplexHeisenberg) (v : E6) :
    linearPart p v 4 = v 4 + p.x2 * v 0 - p.y2 * v 1 := by simp [linearPart, proj]; ring

private theorem linearPart_apply_five (p : ComplexHeisenberg) (v : E6) :
    linearPart p v 5 = v 5 + p.y2 * v 0 + p.x2 * v 1 := by simp [linearPart, proj]; ring

private theorem mul_left_eq (p : ComplexHeisenberg) :
    (p * ·) = toEuc.symm ∘ (fun r : E6 ↦ linearPart p r + toEuc p) ∘ toEuc := by
  funext q
  ext <;> simp [linearPart_apply_zero, linearPart_apply_one, linearPart_apply_two,
    linearPart_apply_three, linearPart_apply_four, linearPart_apply_five] <;> ring

private theorem contMDiff_mul_left {n : ℕ∞ω} (p : ComplexHeisenberg) :
    ContMDiff I6 I6 n (p * ·) := by
  rw [mul_left_eq]; exact ((linearPart p).contDiff.add contDiff_const).contMDiff

private theorem hasMFDerivAt_mul_left (p q : ComplexHeisenberg) :
    HasMFDerivAt I6 I6 (p * ·) q (linearPart p) := by
  rw [mul_left_eq]; exact ((linearPart p).hasFDerivAt.add_const (toEuc p)).hasMFDerivAt

private theorem tangentSpaceCastModel_mfderiv_mul_left (p q : ComplexHeisenberg)
    (v : TangentSpace I6 q) :
    tangentSpaceCastModel I6 (p * q) (mfderiv I6 I6 (p * ·) q v) =
      linearPart p (tangentSpaceCastModel I6 q v) :=
  congrArg (fun L : TangentSpace I6 q →L[ℝ] TangentSpace I6 (p * q) ↦
    tangentSpaceCastModel I6 (p * q) (L v)) (hasMFDerivAt_mul_left p q).mfderiv

private theorem inner_mfderiv_mul_left (p q : ComplexHeisenberg) (v w : TangentSpace I6 q) :
    inner ℝ (mfderiv I6 I6 (p * ·) q v) (mfderiv I6 I6 (p * ·) q w) = inner ℝ v w := by
  rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_mul_left,
    tangentSpaceCastModel_mfderiv_mul_left]
  simp only [linearPart_apply_zero, linearPart_apply_one, linearPart_apply_two,
    linearPart_apply_three, linearPart_apply_four, linearPart_apply_five, x2_mul, y2_mul]
  ring

private def mulLeft (p : ComplexHeisenberg) : Isom I6 ComplexHeisenberg where
  toFun := (p * ·)
  invFun := (p⁻¹ * ·)
  left_inv q := inv_mul_cancel_left p q
  right_inv q := mul_inv_cancel_left p q
  contMDiff_toFun := contMDiff_mul_left p
  contMDiff_invFun := contMDiff_mul_left p⁻¹
  inner_mfderiv' q v w := by
    change inner ℝ (mfderiv I6 I6 (p * ·) q v) (mfderiv I6 I6 (p * ·) q w) = inner ℝ v w
    exact inner_mfderiv_mul_left p q v w

private theorem mulLeft_apply (p q : ComplexHeisenberg) : mulLeft p q = p * q := (rfl)

/-- Left multiplication as a group homomorphism from `ComplexHeisenberg` into its Riemannian
isometry group: the metric is left-invariant. -/
def toIsom : ComplexHeisenberg →* Isom I6 ComplexHeisenberg where
  toFun := mulLeft
  map_one' := RiemannianIsometry.ext fun q ↦ by
    rw [mulLeft_apply, RiemannianIsometry.one_apply, one_mul]
  map_mul' p p' := RiemannianIsometry.ext fun q ↦ by
    rw [RiemannianIsometry.mul_apply, mulLeft_apply, mulLeft_apply, mulLeft_apply, mul_assoc]

@[simp] theorem toIsom_apply (p q : ComplexHeisenberg) : toIsom p q = p * q := (rfl)

/-- Distinct elements of `ComplexHeisenberg` act by distinct Riemannian isometries. -/
theorem toIsom_injective : Function.Injective toIsom := fun p p' h ↦ by
  simpa using DFunLike.congr_fun h 1

/-- `ComplexHeisenberg` is a homogeneous Riemannian manifold. -/
instance isPretransitive_isom :
    MulAction.IsPretransitive (Isom I6 ComplexHeisenberg) ComplexHeisenberg :=
  .of_smul_eq toIsom fun {_ _} ↦ by rw [RiemannianIsometry.smul_def, toIsom_apply, smul_eq_mul]

/-! ### Left-invariant vector fields and the global orthonormal frame -/

/-- The left-invariant vector field on `ComplexHeisenberg` whose value at the identity is `a`,
defined as `mulInvariantVectorField` evaluated on `a : EuclideanSpace ℝ (Fin 6)`. -/
def leftInvariant (a : E6) (p : ComplexHeisenberg) : TangentSpace I6 p :=
  mulInvariantVectorField (I := I6) (G := ComplexHeisenberg) a p

/-- `leftInvariant a` is Mathlib's `mulInvariantVectorField` of `a`. -/
theorem leftInvariant_eq_mulInvariantVectorField (a : E6) (p : ComplexHeisenberg) :
    leftInvariant a p = mulInvariantVectorField (I := I6) (G := ComplexHeisenberg) a p := (rfl)

private theorem tangentSpaceCastModel_leftInvariant_eq (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) = linearPart p a :=
  tangentSpaceCastModel_mfderiv_mul_left p 1 a

/-- The left-invariant vector field `leftInvariant a` at `p`, read in `EuclideanSpace ℝ (Fin 6)`,
is `(a₀, a₁, a₂, a₃, a₄ + x₂ a₀ - y₂ a₁, a₅ + y₂ a₀ + x₂ a₁)`. -/
theorem tangentSpaceCastModel_leftInvariant (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) =
      WithLp.toLp 2 ![a 0, a 1, a 2, a 3, a 4 + p.x2 * a 0 - p.y2 * a 1,
        a 5 + p.y2 * a 0 + p.x2 * a 1] := by
  rw [tangentSpaceCastModel_leftInvariant_eq]
  ext i; fin_cases i
  · exact linearPart_apply_zero p a
  · exact linearPart_apply_one p a
  · exact linearPart_apply_two p a
  · exact linearPart_apply_three p a
  · exact linearPart_apply_four p a
  · exact linearPart_apply_five p a

@[simp] theorem tangentSpaceCastModel_leftInvariant_zero (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) 0 = a 0 := by
  rw [tangentSpaceCastModel_leftInvariant_eq, linearPart_apply_zero]

@[simp] theorem tangentSpaceCastModel_leftInvariant_one (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) 1 = a 1 := by
  rw [tangentSpaceCastModel_leftInvariant_eq, linearPart_apply_one]

@[simp] theorem tangentSpaceCastModel_leftInvariant_two (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) 2 = a 2 := by
  rw [tangentSpaceCastModel_leftInvariant_eq, linearPart_apply_two]

@[simp] theorem tangentSpaceCastModel_leftInvariant_three (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) 3 = a 3 := by
  rw [tangentSpaceCastModel_leftInvariant_eq, linearPart_apply_three]

@[simp] theorem tangentSpaceCastModel_leftInvariant_four (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) 4 = a 4 + p.x2 * a 0 - p.y2 * a 1 := by
  rw [tangentSpaceCastModel_leftInvariant_eq, linearPart_apply_four]

@[simp] theorem tangentSpaceCastModel_leftInvariant_five (a : E6) (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (leftInvariant a p) 5 = a 5 + p.y2 * a 0 + p.x2 * a 1 := by
  rw [tangentSpaceCastModel_leftInvariant_eq, linearPart_apply_five]

@[simp] theorem leftInvariant_zero (p : ComplexHeisenberg) : leftInvariant 0 p = 0 := by
  apply (tangentSpaceCastModel I6 p).injective
  rw [tangentSpaceCastModel_leftInvariant_eq, map_zero, map_zero]

@[simp] theorem leftInvariant_neg (a : E6) (p : ComplexHeisenberg) :
    leftInvariant (-a) p = -(leftInvariant a p) := by
  apply (tangentSpaceCastModel I6 p).injective
  rw [tangentSpaceCastModel_leftInvariant_eq, map_neg, map_neg,
    tangentSpaceCastModel_leftInvariant_eq]

@[simp] theorem leftInvariant_smul (c : ℝ) (a : E6) (p : ComplexHeisenberg) :
    leftInvariant (c • a) p = c • leftInvariant a p := by
  apply (tangentSpaceCastModel I6 p).injective
  rw [tangentSpaceCastModel_leftInvariant_eq, map_smul, map_smul,
    tangentSpaceCastModel_leftInvariant_eq]

/-- The inner product of two left-invariant vector fields is constant on `ComplexHeisenberg` and
equals `(1/4) ∑ k, a k * b k`. -/
@[simp]
theorem inner_leftInvariant (a b : E6) (p : ComplexHeisenberg) :
    inner ℝ (leftInvariant a p) (leftInvariant b p) = (1 / 4 : ℝ) * ∑ k : Fin 6, a k * b k := by
  rw [inner_def]
  simp only [tangentSpaceCastModel_leftInvariant_zero,
    tangentSpaceCastModel_leftInvariant_one, tangentSpaceCastModel_leftInvariant_two,
    tangentSpaceCastModel_leftInvariant_three, tangentSpaceCastModel_leftInvariant_four,
    tangentSpaceCastModel_leftInvariant_five, Fin.sum_univ_six]
  ring

/-- Left-invariant vector fields on `ComplexHeisenberg` are smooth. -/
theorem contMDiff_leftInvariant (a : E6) :
    ContMDiff I6 ((I6).prod I6) ∞
      (fun p : ComplexHeisenberg ↦
        (⟨p, leftInvariant a p⟩ : TangentBundle I6 ComplexHeisenberg)) := by
  have heq : leftInvariant a = fun p : ComplexHeisenberg ↦
      (tangentSpaceCastModel I6 p).symm (linearPart p a) := by
    funext p; rw [ContinuousLinearEquiv.eq_symm_apply, tangentSpaceCastModel_leftInvariant_eq]
  rw [heq]
  have hlin : (fun r : E6 ↦ linearPart (toEuc.symm r) a) =
      fun r : E6 ↦ a + (proj 2 r * a 0 - proj 3 r * a 1) • EuclideanSpace.single 4 1 +
        (proj 3 r * a 0 + proj 2 r * a 1) • EuclideanSpace.single 5 1 := by
    funext r; ext i; fin_cases i <;>
      simp [linearPart_apply_zero, linearPart_apply_one, linearPart_apply_two,
        linearPart_apply_three, linearPart_apply_four, linearPart_apply_five, proj] <;> ring
  refine (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := fun r : E6 ↦ linearPart (toEuc.symm r) a)).2 ?_
  rw [hlin]; fun_prop

/-- Every tangent vector at `p` is the value at `p` of a unique left-invariant vector field,
namely `leftInvariant (2 • ω(v))`. -/
theorem leftInvariant_of_coframe (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    leftInvariant (WithLp.toLp 2 fun k : Fin 6 ↦ 2 * coframe k p v) p = v := by
  apply (tangentSpaceCastModel I6 p).injective; ext i; fin_cases i <;>
    simp [tangentSpaceCastModel_leftInvariant_zero, tangentSpaceCastModel_leftInvariant_one,
      tangentSpaceCastModel_leftInvariant_two, tangentSpaceCastModel_leftInvariant_three,
      tangentSpaceCastModel_leftInvariant_four, tangentSpaceCastModel_leftInvariant_five] <;> ring

/-- The `k`-th vector field of the canonical global left-invariant orthonormal frame
`{e₁, e₁*, e₂, e₂*, e₃, e₃*}` on `ComplexHeisenberg`. -/
def frame (k : Fin 6) (p : ComplexHeisenberg) : TangentSpace I6 p :=
  leftInvariant ((2 : ℝ) • EuclideanSpace.single k 1) p

/-- The frame vector field `e₁ = 2(∂/∂x₁ + x₂ ∂/∂x₃ + y₂ ∂/∂y₃)`. -/
def e1 (p : ComplexHeisenberg) : TangentSpace I6 p := frame 0 p

/-- The frame vector field `e₁* = 2(∂/∂y₁ - y₂ ∂/∂x₃ + x₂ ∂/∂y₃)`. -/
def e1s (p : ComplexHeisenberg) : TangentSpace I6 p := frame 1 p

/-- The frame vector field `e₂ = 2 ∂/∂x₂`. -/
def e2 (p : ComplexHeisenberg) : TangentSpace I6 p := frame 2 p

/-- The frame vector field `e₂* = 2 ∂/∂y₂`. -/
def e2s (p : ComplexHeisenberg) : TangentSpace I6 p := frame 3 p

/-- The frame vector field `e₃ = 2 ∂/∂x₃`. -/
def e3 (p : ComplexHeisenberg) : TangentSpace I6 p := frame 4 p

/-- The frame vector field `e₃* = 2 ∂/∂y₃`. -/
def e3s (p : ComplexHeisenberg) : TangentSpace I6 p := frame 5 p

/-- The zeroth frame field is `e₁`. -/
theorem frame_zero_eq_e1 : frame 0 = e1 := (rfl)

/-- The first frame field is `e₁*`. -/
theorem frame_one_eq_e1s : frame 1 = e1s := (rfl)

/-- The second frame field is `e₂`. -/
theorem frame_two_eq_e2 : frame 2 = e2 := (rfl)

/-- The third frame field is `e₂*`. -/
theorem frame_three_eq_e2s : frame 3 = e2s := (rfl)

/-- The fourth frame field is `e₃`. -/
theorem frame_four_eq_e3 : frame 4 = e3 := (rfl)

/-- The fifth frame field is `e₃*`. -/
theorem frame_five_eq_e3s : frame 5 = e3s := (rfl)

/-- Explicit coordinate expression `e₁(p) = (2, 0, 0, 0, 2 x₂, 2 y₂)`. -/
theorem tangentSpaceCastModel_e1 (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (e1 p) = WithLp.toLp 2 ![2, 0, 0, 0, 2 * p.x2, 2 * p.y2] := by
  ext i; fin_cases i <;> simp [e1, frame]

/-- Explicit coordinate expression `e₁*(p) = (0, 2, 0, 0, -2 y₂, 2 x₂)`. -/
theorem tangentSpaceCastModel_e1s (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (e1s p) = WithLp.toLp 2 ![0, 2, 0, 0, -2 * p.y2, 2 * p.x2] := by
  ext i; fin_cases i <;> simp [e1s, frame]

/-- Explicit coordinate expression `e₂(p) = (0, 0, 2, 0, 0, 0)`. -/
theorem tangentSpaceCastModel_e2 (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (e2 p) = WithLp.toLp 2 ![0, 0, 2, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [e2, frame]

/-- Explicit coordinate expression `e₂*(p) = (0, 0, 0, 2, 0, 0)`. -/
theorem tangentSpaceCastModel_e2s (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (e2s p) = WithLp.toLp 2 ![0, 0, 0, 2, 0, 0] := by
  ext i; fin_cases i <;> simp [e2s, frame]

/-- Explicit coordinate expression `e₃(p) = (0, 0, 0, 0, 2, 0)`. -/
theorem tangentSpaceCastModel_e3 (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (e3 p) = WithLp.toLp 2 ![0, 0, 0, 0, 2, 0] := by
  ext i; fin_cases i <;> simp [e3, frame]

/-- Explicit coordinate expression `e₃*(p) = (0, 0, 0, 0, 0, 2)`. -/
theorem tangentSpaceCastModel_e3s (p : ComplexHeisenberg) :
    tangentSpaceCastModel I6 p (e3s p) = WithLp.toLp 2 ![0, 0, 0, 0, 0, 2] := by
  ext i; fin_cases i <;> simp [e3s, frame]

/-- The coframe `ω_i` is dual to the frame `frame j`. -/
@[simp] theorem coframe_frame (i j : Fin 6) (p : ComplexHeisenberg) :
    coframe i p (frame j p) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [frame]

/-- The frame `{e₁, e₁*, e₂, e₂*, e₃, e₃*}` is orthonormal at every point. -/
@[simp] theorem inner_frame (i j : Fin 6) (p : ComplexHeisenberg) :
    inner ℝ (frame i p) (frame j p) = if i = j then 1 else 0 := by
  rw [inner_eq_sum_coframe]; simp only [coframe_frame]; fin_cases i <;> fin_cases j <;> simp

private theorem inner_frame_leftInvariant (k : Fin 6) (v : E6) (p : ComplexHeisenberg) :
    inner ℝ (frame k p) (leftInvariant v p) = (1 / 2 : ℝ) * v k := by
  rw [frame, inner_leftInvariant]; fin_cases k <;> simp <;> ring

/-- The frame `frame · p` is orthonormal in `TangentSpace I6 p`. -/
theorem orthonormal_frame (p : ComplexHeisenberg) :
    Orthonormal ℝ (fun k : Fin 6 ↦ frame k p) :=
  orthonormal_iff_ite.mpr fun i j ↦ inner_frame i j p

/-- Every frame vector field is smooth. -/
theorem contMDiff_frame (k : Fin 6) :
    ContMDiff I6 ((I6).prod I6) ∞
      (fun p : ComplexHeisenberg ↦ (⟨p, frame k p⟩ : TangentBundle I6 ComplexHeisenberg)) :=
  contMDiff_leftInvariant _

/-- The global left-invariant orthonormal frame as an `OrthonormalBasis` of `TangentSpace I6 p`. -/
def frameOrthonormalBasis (p : ComplexHeisenberg) :
    OrthonormalBasis (Fin 6) ℝ (TangentSpace I6 p) :=
  OrthonormalBasis.mk (orthonormal_frame p) (by
    intro v _
    have hv : v = ∑ k : Fin 6, coframe k p v • frame k p := by
      apply (tangentSpaceCastModel I6 p).injective; ext i
      simp only [Fin.sum_univ_six, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [frame] <;> ring
    rw [hv]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp] theorem frameOrthonormalBasis_apply (p : ComplexHeisenberg) (k : Fin 6) :
    frameOrthonormalBasis p k = frame k p := by simp [frameOrthonormalBasis]

@[simp] theorem frameOrthonormalBasis_repr_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p)
    (k : Fin 6) : (frameOrthonormalBasis p).repr v k = coframe k p v := by
  rw [OrthonormalBasis.repr_apply_apply, frameOrthonormalBasis_apply, inner_eq_sum_coframe]
  simp [coframe_frame]

/-! ### Lie brackets of left-invariant vector fields -/

/-- The Lie algebra bracket of `ComplexHeisenberg` in the model space `EuclideanSpace ℝ (Fin 6)`. -/
def bracketCoeff (a b : E6) : E6 :=
  WithLp.toLp 2 ![0, 0, 0, 0,
    a 2 * b 0 - a 0 * b 2 + a 1 * b 3 - a 3 * b 1,
    a 3 * b 0 - a 0 * b 3 + a 2 * b 1 - a 1 * b 2]

@[simp] theorem bracketCoeff_zero (a b : E6) : bracketCoeff a b 0 = 0 := (rfl)

@[simp] theorem bracketCoeff_one (a b : E6) : bracketCoeff a b 1 = 0 := (rfl)

@[simp] theorem bracketCoeff_two (a b : E6) : bracketCoeff a b 2 = 0 := (rfl)

@[simp] theorem bracketCoeff_three (a b : E6) : bracketCoeff a b 3 = 0 := (rfl)

@[simp] theorem bracketCoeff_four (a b : E6) :
    bracketCoeff a b 4 = a 2 * b 0 - a 0 * b 2 + a 1 * b 3 - a 3 * b 1 := (rfl)

@[simp] theorem bracketCoeff_five (a b : E6) :
    bracketCoeff a b 5 = a 3 * b 0 - a 0 * b 3 + a 2 * b 1 - a 1 * b 2 := (rfl)

private def dX (a : E6) : E6 →L[ℝ] E6 :=
  (a 0 • proj 2 - a 1 • proj 3).smulRight (EuclideanSpace.single 4 1) +
    (a 0 • proj 3 + a 1 • proj 2).smulRight (EuclideanSpace.single 5 1)

private theorem hasFDerivAt_X (a : E6) (p : ComplexHeisenberg) :
    HasFDerivAt
      (fun r : E6 ↦ tangentSpaceCastModel I6 (toEuc.symm r) (leftInvariant a (toEuc.symm r)))
      (dX a) (toEuc p) := by
  have heq : (fun r : E6 ↦
        tangentSpaceCastModel I6 (toEuc.symm r) (leftInvariant a (toEuc.symm r))) =
      fun r : E6 ↦ a + dX a r := by
    funext r; ext i; fin_cases i <;> simp [dX, proj] <;> ring
  rw [heq]; exact (dX a).hasFDerivAt.const_add a

/-- **Lie bracket of left-invariant vector fields** on `ComplexHeisenberg`:
`[leftInvariant a, leftInvariant b] = leftInvariant (bracketCoeff a b)`. -/
theorem mlieBracket_leftInvariant (a b : E6) (p : ComplexHeisenberg) :
    mlieBracket I6 (leftInvariant a) (leftInvariant b) p =
      leftInvariant (bracketCoeff a b) p := by
  let Xa : ∀ y : E6, TangentSpace I6 y := leftInvariant a
  let Xb : ∀ y : E6, TangentSpace I6 y := leftInvariant b
  have hbr : tangentSpaceCastModel I6 p
        (mlieBracket I6 (leftInvariant a) (leftInvariant b) p) =
      fderiv ℝ
          (fun r : E6 ↦ tangentSpaceCastModel I6 (toEuc.symm r) (leftInvariant b (toEuc.symm r)))
          (toEuc p) (tangentSpaceCastModel I6 p (leftInvariant a p)) -
        fderiv ℝ
          (fun r : E6 ↦ tangentSpaceCastModel I6 (toEuc.symm r) (leftInvariant a (toEuc.symm r)))
          (toEuc p) (tangentSpaceCastModel I6 p (leftInvariant b p)) := by
    change VectorField.mlieBracket I6 Xa Xb (toEuc p) = _
    rw [VectorField.mlieBracket_eq_lieBracket]; rfl
  apply (tangentSpaceCastModel I6 p).injective
  rw [hbr, (hasFDerivAt_X b p).fderiv, (hasFDerivAt_X a p).fderiv]
  ext i; fin_cases i <;> simp [dX, proj] <;> ring

/-- Complete Lie bracket table for the global orthonormal frame `{e₁, e₁*, e₂, e₂*, e₃, e₃*}`. -/
theorem mlieBracket_frame (i j : Fin 6) (p : ComplexHeisenberg) :
    mlieBracket I6 (frame i) (frame j) p =
      match i, j with
      | 0, 2 | 3, 1 => (-2 : ℝ) • e3 p
      | 2, 0 | 1, 3 => (2 : ℝ) • e3 p
      | 0, 3 | 1, 2 => (-2 : ℝ) • e3s p
      | 3, 0 | 2, 1 => (2 : ℝ) • e3s p
      | _, _ => 0 := by
  change mlieBracket I6 (leftInvariant ((2 : ℝ) • EuclideanSpace.single i 1))
    (leftInvariant ((2 : ℝ) • EuclideanSpace.single j 1)) p = _
  rw [mlieBracket_leftInvariant]
  fin_cases i <;> fin_cases j <;>
    simp only [e3, e3s, frame, ← leftInvariant_smul, ← leftInvariant_zero] <;>
    congr 1 <;> (ext k; fin_cases k <;> simp)

@[simp] theorem mlieBracket_e1_e2 (p : ComplexHeisenberg) :
    mlieBracket I6 e1 e2 p = (-2 : ℝ) • e3 p := mlieBracket_frame 0 2 p

@[simp] theorem mlieBracket_e1_e2s (p : ComplexHeisenberg) :
    mlieBracket I6 e1 e2s p = (-2 : ℝ) • e3s p := mlieBracket_frame 0 3 p

@[simp] theorem mlieBracket_e1s_e2 (p : ComplexHeisenberg) :
    mlieBracket I6 e1s e2 p = (-2 : ℝ) • e3s p := mlieBracket_frame 1 2 p

@[simp] theorem mlieBracket_e1s_e2s (p : ComplexHeisenberg) :
    mlieBracket I6 e1s e2s p = (2 : ℝ) • e3 p := mlieBracket_frame 1 3 p

@[simp] theorem mlieBracket_e1_e1s (p : ComplexHeisenberg) :
    mlieBracket I6 e1 e1s p = 0 := mlieBracket_frame 0 1 p

@[simp] theorem mlieBracket_e2_e2s (p : ComplexHeisenberg) :
    mlieBracket I6 e2 e2s p = 0 := mlieBracket_frame 2 3 p

@[simp] theorem mlieBracket_e3_e3s (p : ComplexHeisenberg) :
    mlieBracket I6 e3 e3s p = 0 := mlieBracket_frame 4 5 p

/-! ### The Levi-Civita connection -/

local notation "∇" => leviCivitaConnection I6 ComplexHeisenberg

/-- The Levi-Civita connection coefficients on left-invariant vector fields of `ComplexHeisenberg`,
derived from Koszul's formula. -/
def connCoeff (a b : E6) : E6 :=
  WithLp.toLp 2 ![
    -(a 2 * b 4 + b 2 * a 4 + a 3 * b 5 + b 3 * a 5) / 2,
    (a 3 * b 4 + b 3 * a 4 - a 2 * b 5 - b 2 * a 5) / 2,
    (a 0 * b 4 + b 0 * a 4 + a 1 * b 5 + b 1 * a 5) / 2,
    (-a 1 * b 4 - b 1 * a 4 + a 0 * b 5 + b 0 * a 5) / 2,
    (a 2 * b 0 - a 0 * b 2 + a 1 * b 3 - a 3 * b 1) / 2,
    (a 3 * b 0 - a 0 * b 3 + a 2 * b 1 - a 1 * b 2) / 2]

@[simp] theorem connCoeff_zero (a b : E6) :
    connCoeff a b 0 = -(a 2 * b 4 + b 2 * a 4 + a 3 * b 5 + b 3 * a 5) / 2 := (rfl)

@[simp] theorem connCoeff_one (a b : E6) :
    connCoeff a b 1 = (a 3 * b 4 + b 3 * a 4 - a 2 * b 5 - b 2 * a 5) / 2 := (rfl)

@[simp] theorem connCoeff_two (a b : E6) :
    connCoeff a b 2 = (a 0 * b 4 + b 0 * a 4 + a 1 * b 5 + b 1 * a 5) / 2 := (rfl)

@[simp] theorem connCoeff_three (a b : E6) :
    connCoeff a b 3 = (-a 1 * b 4 - b 1 * a 4 + a 0 * b 5 + b 0 * a 5) / 2 := (rfl)

@[simp] theorem connCoeff_four (a b : E6) :
    connCoeff a b 4 = (a 2 * b 0 - a 0 * b 2 + a 1 * b 3 - a 3 * b 1) / 2 := (rfl)

@[simp] theorem connCoeff_five (a b : E6) :
    connCoeff a b 5 = (a 3 * b 0 - a 0 * b 3 + a 2 * b 1 - a 1 * b 2) / 2 := (rfl)

private theorem mvfderiv_const_zero (c : ℝ) (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    mvfderiv I6 (fun _ : ComplexHeisenberg ↦ c) p v = 0 := by
  change mvfderiv I6 (fun _ : E6 ↦ c) (toEuc p) v = 0
  rw [mvfderiv_eq_fderiv, fderiv_const_apply]
  exact zero_apply _

/-- **The Levi-Civita connection on left-invariant vector fields** of `ComplexHeisenberg`:
`∇_{leftInvariant a} (leftInvariant b) = leftInvariant (connCoeff a b)`. -/
theorem leviCivitaConnection_leftInvariant (a b : E6) (p : ComplexHeisenberg) :
    ∇ (leftInvariant b) p (leftInvariant a p) = leftInvariant (connCoeff a b) p := by
  have hinner : ∀ c : E6, inner ℝ (∇ (leftInvariant b) p (leftInvariant a p))
        (leftInvariant c p) =
      inner ℝ (leftInvariant (connCoeff a b) p) (leftInvariant c p) := by
    intro c
    have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul (I := I6)
      (M := ComplexHeisenberg) (x := p)
      ((contMDiff_leftInvariant a).mdifferentiable (by simp) p)
      ((contMDiff_leftInvariant b).mdifferentiable (by simp) p)
      ((contMDiff_leftInvariant c).mdifferentiable (by simp) p)
    rw [TauCeti.Manifold.koszul_apply] at hk
    have hconst (u v : E6) :
        (fun q : ComplexHeisenberg ↦ inner ℝ (leftInvariant u q) (leftInvariant v q)) =
          fun _ ↦ (1 / 4 : ℝ) * ∑ k : Fin 6, u k * v k :=
      funext (inner_leftInvariant u v)
    rw [hconst b c, hconst c a, hconst a b, mvfderiv_const_zero, mvfderiv_const_zero,
      mvfderiv_const_zero, mlieBracket_leftInvariant, mlieBracket_leftInvariant,
      mlieBracket_leftInvariant, inner_leftInvariant, inner_leftInvariant,
      inner_leftInvariant] at hk
    rw [inner_leftInvariant]
    simp only [Fin.sum_univ_six, bracketCoeff_zero, bracketCoeff_one, bracketCoeff_two,
      bracketCoeff_three, bracketCoeff_four, bracketCoeff_five, connCoeff_zero, connCoeff_one,
      connCoeff_two, connCoeff_three, connCoeff_four, connCoeff_five] at hk ⊢
    linarith
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  set w := ∇ (leftInvariant b) p (leftInvariant a p) - leftInvariant (connCoeff a b) p
  have hw := hinner (WithLp.toLp 2 fun k : Fin 6 ↦ 2 * coframe k p w)
  rw [leftInvariant_of_coframe] at hw
  rw [inner_sub_left, hw, sub_self]

/-- Complete Levi-Civita covariant derivative table `∇_{frame i} (frame j)` on the global
orthonormal frame `{e₁, e₁*, e₂, e₂*, e₃, e₃*}`. -/
theorem leviCivitaConnection_frame (i j : Fin 6) (p : ComplexHeisenberg) :
    ∇ (frame j) p (frame i p) =
      match i, j with
      | 2, 4 | 4, 2 | 3, 5 | 5, 3 => -e1 p
      | 3, 4 | 4, 3 => e1s p
      | 2, 5 | 5, 2 => -e1s p
      | 0, 4 | 4, 0 | 1, 5 | 5, 1 => e2 p
      | 0, 5 | 5, 0 => e2s p
      | 1, 4 | 4, 1 => -e2s p
      | 0, 2 | 3, 1 => -e3 p
      | 2, 0 | 1, 3 => e3 p
      | 0, 3 | 1, 2 => -e3s p
      | 3, 0 | 2, 1 => e3s p
      | _, _ => 0 := by
  change ∇ (leftInvariant ((2 : ℝ) • EuclideanSpace.single j 1)) p
    (leftInvariant ((2 : ℝ) • EuclideanSpace.single i 1) p) = _
  rw [leviCivitaConnection_leftInvariant]
  fin_cases i <;> fin_cases j <;>
    simp only [e1, e1s, e2, e2s, e3, e3s, frame, ← leftInvariant_neg, ← leftInvariant_zero] <;>
    congr 1 <;> (ext k; fin_cases k <;> first | (simp; done) | (dsimp [connCoeff]; norm_num))

@[simp] theorem leviCivitaConnection_e2_e3 (p : ComplexHeisenberg) :
    ∇ e3 p (e2 p) = -e1 p := leviCivitaConnection_frame 2 4 p

@[simp] theorem leviCivitaConnection_e2s_e3s (p : ComplexHeisenberg) :
    ∇ e3s p (e2s p) = -e1 p := leviCivitaConnection_frame 3 5 p

@[simp] theorem leviCivitaConnection_e2s_e3 (p : ComplexHeisenberg) :
    ∇ e3 p (e2s p) = e1s p := leviCivitaConnection_frame 3 4 p

@[simp] theorem leviCivitaConnection_e2_e3s (p : ComplexHeisenberg) :
    ∇ e3s p (e2 p) = -e1s p := leviCivitaConnection_frame 2 5 p

@[simp] theorem leviCivitaConnection_e1_e3 (p : ComplexHeisenberg) :
    ∇ e3 p (e1 p) = e2 p := leviCivitaConnection_frame 0 4 p

@[simp] theorem leviCivitaConnection_e1s_e3s (p : ComplexHeisenberg) :
    ∇ e3s p (e1s p) = e2 p := leviCivitaConnection_frame 1 5 p

@[simp] theorem leviCivitaConnection_e1_e3s (p : ComplexHeisenberg) :
    ∇ e3s p (e1 p) = e2s p := leviCivitaConnection_frame 0 5 p

@[simp] theorem leviCivitaConnection_e1s_e3 (p : ComplexHeisenberg) :
    ∇ e3 p (e1s p) = -e2s p := leviCivitaConnection_frame 1 4 p

@[simp] theorem leviCivitaConnection_e1_e2 (p : ComplexHeisenberg) :
    ∇ e2 p (e1 p) = -e3 p := leviCivitaConnection_frame 0 2 p

@[simp] theorem leviCivitaConnection_e1s_e2s (p : ComplexHeisenberg) :
    ∇ e2s p (e1s p) = e3 p := leviCivitaConnection_frame 1 3 p

@[simp] theorem leviCivitaConnection_e1_e2s (p : ComplexHeisenberg) :
    ∇ e2s p (e1 p) = -e3s p := leviCivitaConnection_frame 0 3 p

@[simp] theorem leviCivitaConnection_e1s_e2 (p : ComplexHeisenberg) :
    ∇ e2 p (e1s p) = -e3s p := leviCivitaConnection_frame 1 2 p

/-! ### Riemann, Ricci, scalar, and sectional curvature -/

/-- The curvature tensor coefficients on left-invariant vector fields of `ComplexHeisenberg`:
`R(leftInvariant a, leftInvariant b)(leftInvariant c) = leftInvariant (curvCoeff a b c)` with the
convention `R(u, v) w = ∇_u ∇_v w - ∇_v ∇_u w - ∇_[u, v] w`. -/
def curvCoeff (a b c : E6) : E6 :=
  connCoeff a (connCoeff b c) - connCoeff b (connCoeff a c) - connCoeff (bracketCoeff a b) c

theorem curvCoeff_def (a b c : E6) :
    curvCoeff a b c = connCoeff a (connCoeff b c) - connCoeff b (connCoeff a c) -
      connCoeff (bracketCoeff a b) c := by rfl

/-- **The Riemann curvature tensor on left-invariant vector fields** of `ComplexHeisenberg`. -/
theorem curvatureTensor_leftInvariant (p : ComplexHeisenberg) (a b c : E6) :
    ∇.curvatureTensor p (leftInvariant a p) (leftInvariant b p) (leftInvariant c p) =
      leftInvariant (curvCoeff a b c) p := by
  have hconn (u v : E6) : (fun q ↦ ∇ (leftInvariant v) q (leftInvariant u q)) =
      leftInvariant (connCoeff u v) :=
    funext (leviCivitaConnection_leftInvariant u v)
  have hbr (u v : E6) : mlieBracket I6 (leftInvariant u) (leftInvariant v) =
      leftInvariant (bracketCoeff u v) :=
    funext (mlieBracket_leftInvariant u v)
  rw [∇.curvatureTensor_apply p (contMDiff_leftInvariant a)
    (contMDiff_leftInvariant b) (contMDiff_leftInvariant c),
    ∇.curvatureOperator_apply, hconn, hconn, hbr,
    leviCivitaConnection_leftInvariant, leviCivitaConnection_leftInvariant,
    leviCivitaConnection_leftInvariant]
  apply (tangentSpaceCastModel I6 p).injective
  simp only [map_sub, tangentSpaceCastModel_leftInvariant_eq, curvCoeff]

/-- The Riemann curvature tensor evaluated on the global orthonormal frame `{e₁, e₁*, e₂, e₂*,
e₃, e₃*}`. -/
theorem curvatureTensor_frame (p : ComplexHeisenberg) (i j k : Fin 6) :
    ∇.curvatureTensor p (frame i p) (frame j p) (frame k p) =
      leftInvariant (curvCoeff ((2 : ℝ) • EuclideanSpace.single i 1)
        ((2 : ℝ) • EuclideanSpace.single j 1)
        ((2 : ℝ) • EuclideanSpace.single k 1)) p :=
  curvatureTensor_leftInvariant p _ _ _

/-- **The Ricci tensor on left-invariant vector fields**:
`Ric(leftInvariant a, leftInvariant b) = -(a₀ b₀ + a₁ b₁ + a₂ b₂ + a₃ b₃) + (a₄ b₄ + a₅ b₅)`. -/
theorem ricciTensor_leftInvariant (p : ComplexHeisenberg) (a b : E6) :
    ∇.ricciTensor p (leftInvariant a p) (leftInvariant b p) =
      -(a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) + (a 4 * b 4 + a 5 * b 5) := by
  rw [∇.ricciTensor_eq_sum_inner p (frameOrthonormalBasis p)]
  simp only [Fin.sum_univ_six, frameOrthonormalBasis_apply]
  have hterm (k : Fin 6) : inner ℝ (frame k p)
      (∇.curvatureTensor p (frame k p) (leftInvariant a p) (leftInvariant b p)) =
      (1 / 2 : ℝ) * curvCoeff ((2 : ℝ) • EuclideanSpace.single k 1) a b k := by
    rw [frame, curvatureTensor_leftInvariant]; exact inner_frame_leftInvariant k _ p
  simp only [hterm, curvCoeff, PiLp.sub_apply]
  simp only [connCoeff_zero, connCoeff_one, connCoeff_two, connCoeff_three, connCoeff_four,
    connCoeff_five, bracketCoeff_zero, bracketCoeff_one, bracketCoeff_two, bracketCoeff_three,
    bracketCoeff_four, bracketCoeff_five]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one,
    mul_zero]; ring

/-- **The Ricci tensor of `ComplexHeisenberg`** in terms of the left-invariant coframe:
`Ric = -4(ω₀² + ω₁² + ω₂² + ω₃²) + 4(ω₄² + ω₅²)`. -/
theorem ricciTensor_eq (p : ComplexHeisenberg) (u v : TangentSpace I6 p) :
    ∇.ricciTensor p u v =
      -4 * (coframe 0 p u * coframe 0 p v + coframe 1 p u * coframe 1 p v +
          coframe 2 p u * coframe 2 p v + coframe 3 p u * coframe 3 p v) +
        4 * (coframe 4 p u * coframe 4 p v + coframe 5 p u * coframe 5 p v) := by
  conv_lhs => rw [← leftInvariant_of_coframe p u, ← leftInvariant_of_coframe p v]
  rw [ricciTensor_leftInvariant]; ring

/-- **The Ricci tensor on the orthonormal frame**: horizontal directions `{e₁, e₁*, e₂, e₂*}` have
Ricci eigenvalue `-4`, vertical directions `{e₃, e₃*}` have eigenvalue `+4`, and off-diagonal
entries vanish. -/
theorem ricciTensor_frame (p : ComplexHeisenberg) (i j : Fin 6) :
    ∇.ricciTensor p (frame i p) (frame j p) =
      if i = j then (if i.val < 4 then (-4 : ℝ) else 4) else 0 := by
  rw [ricciTensor_eq]; fin_cases i <;> fin_cases j <;> simp

/-- **The scalar curvature of `ComplexHeisenberg` is constantly `-8`.** -/
@[simp] theorem scalarCurvature_eq (p : ComplexHeisenberg) : ∇.scalarCurvature p = -8 := by
  rw [∇.scalarCurvature_eq_sum p (frameOrthonormalBasis p)]
  simp only [Fin.sum_univ_six, frameOrthonormalBasis_apply, ricciTensor_frame]; norm_num

/-- **Exact sectional curvatures of all frame `2`-planes** on `ComplexHeisenberg`:
`K(e₁, e₁*) = K(e₂, e₂*) = K(e₃, e₃*) = 0`, `K(e₁/e₁*, e₂/e₂*) = -3`, and
`K(e₁/e₁*/e₂/e₂*, e₃/e₃*) = 1`. -/
theorem sectionalCurvature_frame (p : ComplexHeisenberg) (i j : Fin 6) (hij : i ≠ j) :
    ∇.sectionalCurvature
        (isLeviCivitaConnection_leviCivitaConnection (I := I6)
          (M := ComplexHeisenberg)).isMetricCompatible
        p (frame i p) (frame j p) =
      if i.val / 2 = j.val / 2 then (0 : ℝ) else if i.val < 4 ∧ j.val < 4 then -3 else 1 := by
  have horth : Orthonormal ℝ ![frame i p, frame j p] := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;> dsimp <;> rw [inner_frame] <;> simp [hij, hij.symm]
  rw [∇.sectionalCurvature_eq_of_orthonormal _ p _ _ horth, curvatureTensor_frame,
    real_inner_comm, inner_frame_leftInvariant]
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (dsimp [curvCoeff, connCoeff, bracketCoeff]; norm_num)

end ComplexHeisenberg

end TauCeti
