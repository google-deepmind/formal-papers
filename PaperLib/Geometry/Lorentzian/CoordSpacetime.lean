module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinate Pseudo-Riemannian Spacetimes and Koszul Calculus on Open Domains of $\mathbb{R}^n$

This module develops reusable coordinate-chart infrastructure for pseudo-Riemannian and Lorentzian
spacetimes defined on open subsets `U : Opens (EuclideanSpace ℝ (Fin n))` of $\mathbb{R}^n$ (in
particular $n = 4$ with coordinates $(x^0, x^1, x^2, x^3)$). All results hold under standard Lean
axioms.

## Main declarations

* `Lorentzian.tangentCoordEquiv`, `Lorentzian.contMDiff_tangentSection_of_contDiffOn`,
  `Lorentzian.mkCoordVecField`, `Lorentzian.coordVec`: canonical tangent-space identification
  $T_x U \simeq \mathbb{R}^n$, smooth coordinate vector field builder, and coordinate basis vector
  fields $\partial / \partial x^i$.
* `Lorentzian.hasFDerivAt_of_coord_hasDerivAt`, `Lorentzian.mvfderiv_coord_eq_sum_partial`,
  `Lorentzian.mlieBracket_coord_component`, `Lorentzian.mlieBracket_coordVec`: coordinate
  directional derivatives, component expansion of the manifold Lie bracket $[X, Y]$, and vanishing
  $[\partial_i, \partial_j] = 0$.
* `Lorentzian.coordBilin`, `Lorentzian.coordTangentBilin`, `Lorentzian.mkCoordMetric`: smooth
  nondegenerate metric builder from a smooth symmetric invertible matrix field $M : \mathbb{R}^n
  \to \mathrm{Mat}_{n \times n}(\mathbb{R})$.
* `Lorentzian.coordVolumeForm`, `Lorentzian.coordOrientation`: canonical coordinate top-form
  $dx^0 \wedge \dots \wedge dx^{n-1}$ and induced orientation on `U`.
* `Lorentzian.two_apply_leviCivitaConnection_eq`,
  `Lorentzian.leviCivitaConnection_self_eq_zero_of_coordVec`: Koszul formula for the Levi-Civita
  connection on `U` and coordinate-basis geodesic criterion $\nabla_l l = 0$.

## References

* Govind Menon, Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic
  Fields*, arXiv:2603.14046 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Tangent Identification and Smooth Coordinate Vector Fields -/

section CoordVectorFields

variable {n : ℕ}

/-- Canonical continuous linear equivalence identifying the tangent space at `x : U` of an open
subset `U : Opens (EuclideanSpace ℝ (Fin n))` with `EuclideanSpace ℝ (Fin n)`. -/
def tangentCoordEquiv (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).trans
    (NormedSpace.fromTangentSpace x.val)

/-- Explicit composite definition of `tangentCoordEquiv`. -/
theorem tangentCoordEquiv_def (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U) :
    tangentCoordEquiv U x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).trans
        (NormedSpace.fromTangentSpace x.val) := by
  rfl

/-- Right-inverse identity for `tangentCoordEquiv U x`. -/
theorem tangentCoordEquiv_apply_symm (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U)
    (v : EuclideanSpace ℝ (Fin n)) :
    tangentCoordEquiv U x ((tangentCoordEquiv U x).symm v) = v :=
  (tangentCoordEquiv U x).apply_symm_apply v

/-- Left-inverse identity for `tangentCoordEquiv U x`. -/
theorem tangentCoordEquiv_symm_apply_self (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (tangentCoordEquiv U x).symm (tangentCoordEquiv U x v) = v :=
  (tangentCoordEquiv U x).symm_apply_apply v

private theorem symmL_open_eq_tangentCoordEquiv_symm
    (U : Opens (EuclideanSpace ℝ (Fin n))) (x₀ : U) :
    ∀ᶠ y : U in 𝓝 x₀, ∀ w : EuclideanSpace ℝ (Fin n),
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : U → Type _) x₀).symmL ℝ y w =
        (tangentCoordEquiv U y).symm w := by
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀] with y hsymm w
  have h1 := hsymm w
  rw [TangentBundle.symmL_model_space] at h1
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) y).injective
  refine h1.trans ?_
  dsimp only [tangentCoordEquiv]
  rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Any map `v : ℝⁿ → ℝⁿ` that is smooth on `U` lifts via `(tangentCoordEquiv U x).symm` to a
smooth section of the tangent bundle of `U`. -/
theorem contMDiff_tangentSection_of_contDiffOn
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hv : ContDiffOn ℝ ∞ v U) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞
      (T% (fun x : U ↦ (tangentCoordEquiv U x).symm (v x.val))) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  let e := trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : U → Type _) x₀
  have hev : (fun y : U ↦
      (e ⟨y, (tangentCoordEquiv U y).symm (v y.val)⟩).2) =ᶠ[𝓝 x₀]
      fun y : U ↦ v y.val := by
    filter_upwards [
      e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt'
          (F := EuclideanSpace ℝ (Fin n))
          (E := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀),
      symmL_open_eq_tangentCoordEquiv_symm U x₀] with y hy hsymm
    rw [← hsymm (v y.val), e.symmL_apply (R := ℝ) hy, e.apply_mk_symm hy]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hv_at : ContDiffAt ℝ ∞ v x₀.val := hv.contDiffAt (U.isOpen.mem_nhds x₀.property)
  exact hv_at.contMDiffAt.comp x₀
    (contMDiff_subtypeVal (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))).contMDiffAt

/-- Smooth vector field on `U : Opens (EuclideanSpace ℝ (Fin n))` with coordinate components
`v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ`. -/
def mkCoordVecField (U : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)); EuclideanSpace ℝ (Fin n),
      fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x⟯ :=
  ⟨fun x ↦ (tangentCoordEquiv U x).symm
      (∑ i : Fin n, v i x.val • EuclideanSpace.single i (1 : ℝ)),
    contMDiff_tangentSection_of_contDiffOn U
      (fun y ↦ ∑ i : Fin n, v i y • EuclideanSpace.single i (1 : ℝ))
      (ContDiffOn.sum fun i _ ↦ (hv i).smul contDiffOn_const)⟩

/-- Coordinate representation of `mkCoordVecField` in `EuclideanSpace ℝ (Fin n)`. -/
theorem tangentCoordEquiv_mkCoordVecField (U : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U) (x : U) :
    tangentCoordEquiv U x (mkCoordVecField U v hv x) =
      ∑ i : Fin n, v i x.val • EuclideanSpace.single i (1 : ℝ) := by
  exact tangentCoordEquiv_apply_symm U x _

@[simp]
theorem mkCoordVecField_apply (U : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U) (x : U) (j : Fin n) :
    tangentCoordEquiv U x (mkCoordVecField U v hv x) j = v j x.val := by
  rw [tangentCoordEquiv_mkCoordVecField]
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]

/-- The `i`-th coordinate basis vector field $\partial / \partial x^i$ on `U`. -/
def coordVec (U : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)); EuclideanSpace ℝ (Fin n),
      fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x⟯ :=
  mkCoordVecField U (fun j _ ↦ if j = i then 1 else 0)
    (fun _ ↦ contDiffOn_const)

@[simp]
theorem coordVec_apply (U : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) (x : U) :
    tangentCoordEquiv U x (coordVec U i x) j = if j = i then 1 else 0 :=
  mkCoordVecField_apply U _ _ x j

/-- Under `tangentCoordEquiv U x`, `coordVec U i x` corresponds to the `i`-th standard basis
vector `EuclideanSpace.single i 1`. -/
theorem coordVec_eq_single (U : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : U) :
    tangentCoordEquiv U x (coordVec U i x) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [coordVec_apply, PiLp.single_apply, eq_comm]

end CoordVectorFields

/-! ### 2. Partial Derivatives and Lie Brackets in Coordinates -/

section CoordCalculus

variable {n : ℕ}

private theorem euclideanSpace_eq_sum (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]

/-- Reconstruct the Fréchet derivative of `F : EuclideanSpace ℝ (Fin n) → ℝ` at `x` from its `n`
1-variable partial derivatives along the coordinate axes. -/
theorem hasFDerivAt_of_coord_hasDerivAt {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ F x)
    {df : Fin n → ℝ}
    (hpart : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single i (1 : ℝ))) (df i) 0) :
    HasFDerivAt F
      (∑ i : Fin n, df i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  set L := fderiv ℝ F x
  have hL : HasFDerivAt F L x := hdiff.hasFDerivAt
  have hLi : ∀ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) = df i := by
    intro i
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 :=
      ((hasDerivAt_const (0 : ℝ) x).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))).congr_deriv
        (by simp)
    have hx0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single i (1 : ℝ)))
        (L (EuclideanSpace.single i (1 : ℝ))) 0 :=
      (hx0 ▸ hL).comp_hasDerivAt (0 : ℝ) hline
    exact hcomp.unique (hpart i)
  have hLeq : L =
      ∑ i : Fin n, df i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    ext v
    conv_lhs => rw [euclideanSpace_eq_sum v]
    simp only [map_sum, map_smul, hLi, sum_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, mul_comm]
  exact hLeq ▸ hL

/-- Directional derivative of a function `f : U → ℝ` along a tangent vector `v` in terms of the
coordinate partial derivatives of an ambient extension `F : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem mvfderiv_coord_eq_sum_partial (U : Opens (EuclideanSpace ℝ (Fin n)))
    {f : U → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hfF : ∀ x : U, f x = F x.val)
    {x : U} (hF : DifferentiableAt ℝ F x.val) {df : Fin n → ℝ}
    (hpart : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ F (x.val + t • EuclideanSpace.single i (1 : ℝ))) (df i) 0)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x v =
      ∑ i : Fin n, tangentCoordEquiv U x v i * df i := by
  have hf_eq : f = F ∘ Subtype.val := funext hfF
  have hd : HasFDerivAt F
      (∑ i : Fin n, df i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x.val :=
    hasFDerivAt_of_coord_hasDerivAt hF hpart
  have hmf : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) F x.val
      (∑ i : Fin n, df i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    hd.hasMFDerivAt
  have hsub : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Subtype.val : U → EuclideanSpace ℝ (Fin n)) x
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).toContinuousLinearMap := by
    rw [← mfderiv_subtype_val]
    exact (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [hf_eq, _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    (hmf.comp x hsub).mfderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace_apply]
  change (∑ i : Fin n, df i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (tangentCoordEquiv U x v) = _
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, mul_comm]

/-- Coordinate component formula for the manifold Lie bracket `[X, Y]` on `U`:
$[X, Y]^j(x) = \sum_{i=0}^{n-1} (X^i(x) \, \partial_i Y^j(x) - Y^i(x) \, \partial_i X^j(x))$. -/
theorem mlieBracket_coord_component (U : Opens (EuclideanSpace ℝ (Fin n)))
    (X Y : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)); EuclideanSpace ℝ (Fin n),
      fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x⟯)
    {x : U}
    {X₀ Y₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX₀ : ∀ y : U, tangentCoordEquiv U y (X y) = X₀ y.val)
    (hY₀ : ∀ y : U, tangentCoordEquiv U y (Y y) = Y₀ y.val)
    (hXdiff : ∀ j, DifferentiableAt ℝ (fun p ↦ X₀ p j) x.val)
    (hYdiff : ∀ j, DifferentiableAt ℝ (fun p ↦ Y₀ p j) x.val)
    {dX dY : Fin n → Fin n → ℝ}
    (hdX : ∀ j i, HasDerivAt
      (fun t : ℝ ↦ X₀ (x.val + t • EuclideanSpace.single i (1 : ℝ)) j) (dX j i) 0)
    (hdY : ∀ j i, HasDerivAt
      (fun t : ℝ ↦ Y₀ (x.val + t • EuclideanSpace.single i (1 : ℝ)) j) (dY j i) 0)
    (j : Fin n) :
    tangentCoordEquiv U x
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Y x) j =
      ∑ i : Fin n, (X₀ x.val i * dY j i - Y₀ x.val i * dX j i) := by
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (minSmoothness ℝ 2) U :=
    IsManifold.of_le le_top
  let coordj : U → ℝ := fun y ↦ y.val j
  have hcoordj_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ coordj :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contMDiff.comp
      contMDiff_subtypeVal
  have hcoordj_mvf : ∀ (y : U)
      (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) coordj y w =
        tangentCoordEquiv U y w j := by
    intro y w
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.proj j ∘ Subtype.val) y w = _
    have hp : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) → ℝ) y.val
        (EuclideanSpace.proj j) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    have hsub : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (Subtype.val : U → EuclideanSpace ℝ (Fin n)) y
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) y).toContinuousLinearMap := by
      rw [← mfderiv_subtype_val]
      exact (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt
    rw [_root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, (hp.comp y hsub).mfderiv,
      NormedSpace.fromTangentSpace_apply]
    rfl
  rw [← hcoordj_mvf x]
  rw [mvfderiv_mlieBracket (hcoordj_sm x) (by simp)
    ((X.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)]
  have hY_eq : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) coordj y (Y y)) =
      fun y : U ↦ Y₀ y.val j := funext fun y ↦
    (hcoordj_mvf y (Y y)).trans (congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) (hY₀ y))
  have hX_eq : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) coordj y (X y)) =
      fun y : U ↦ X₀ y.val j := funext fun y ↦
    (hcoordj_mvf y (X y)).trans (congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) (hX₀ y))
  rw [hY_eq, hX_eq]
  rw [mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) (hYdiff j) (hdY j) (X x),
    mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) (hXdiff j) (hdX j) (Y x),
    hX₀ x, hY₀ x, ← Finset.sum_sub_distrib]

/-- Coordinate basis vector fields `coordVec U i` and `coordVec U j` commute:
$[\partial_i, \partial_j] = 0$. -/
@[simp]
theorem mlieBracket_coordVec (U : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) (x : U) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (coordVec U i) (coordVec U j) x = 0 := by
  apply (tangentCoordEquiv U x).injective
  ext k
  have hc : ∀ (a : Fin n) (y : U),
      tangentCoordEquiv U y (coordVec U a y) = EuclideanSpace.single a (1 : ℝ) :=
    fun a y ↦ coordVec_eq_single U a y
  have hbr := mlieBracket_coord_component U (coordVec U i) (coordVec U j) (x := x)
    (hc i) (hc j) (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _)
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _) k
  simpa [PiLp.zero_apply] using hbr

end CoordCalculus

/-! ### 3. Coordinate Pseudo-Riemannian Metrics, Orientation, and Koszul Connection -/

section CoordMetric

variable {n : ℕ}

/-- Continuous bilinear form on `EuclideanSpace ℝ (Fin n)` represented by an `n × n` real matrix
`A`. -/
def coordBilin (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j • ((EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j))

@[simp]
theorem coordBilin_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    coordBilin A v w = ∑ i : Fin n, ∑ j : Fin n, A i j * v i * w j := by
  simp only [coordBilin, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul, mul_assoc]

private theorem isSymm_coordBilin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (coordBilin A).toBilinForm.IsSymm := by
  constructor
  intro v w
  simp only [ContinuousLinearMap.toBilinForm_apply, coordBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A i j = A j i := (congrFun (congrFun hA i) j).symm
  rw [hij]
  ring

private theorem nondegenerate_coordBilin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    (coordBilin A).toBilinForm.Nondegenerate := by
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (PiLp.basisFun 2 ℝ (Fin n))).mpr ?_
  have hmat : LinearMap.BilinForm.toMatrix (PiLp.basisFun 2 ℝ (Fin n))
      (coordBilin A).toBilinForm = A := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, coordBilin_apply, PiLp.basisFun_apply,
      PiLp.single_apply]
  rwa [hmat]

/-- Continuous bilinear form on the ambient tangent space at `y : EuclideanSpace ℝ (Fin n)`
induced by an `n × n` real matrix `A`. -/
def coordTangentBilin (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ]
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace y).symm.arrowCongr
    ((NormedSpace.fromTangentSpace y).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (coordBilin A)

@[simp]
theorem coordTangentBilin_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :
    coordTangentBilin A y v w =
      coordBilin A (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) := by
  rfl

private theorem restrictOpenTangentSpaceBilinear_coordTangentBilin
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    restrictOpenTangentSpaceBilinear (fun y ↦ coordTangentBilin (M y) y) U x v w =
      coordBilin (M x.val) (tangentCoordEquiv U x v) (tangentCoordEquiv U x w) := by
  rw [restrictOpenTangentSpaceBilinear_apply, coordTangentBilin_apply]
  rfl

/-- Construct a smooth nondegenerate metric `ContMDiffNondegenerateMetric` on an open coordinate
domain `U : Opens (EuclideanSpace ℝ (Fin n))` from a smooth symmetric invertible `n × n` matrix
field `M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ`. -/
def mkCoordMetric (U : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ M y i j) U)
    (hsymm : ∀ y ∈ U, (M y).IsSymm)
    (hnond : ∀ y ∈ U, (M y).det ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := U) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (fun y ↦ coordTangentBilin (M y) y) U,
      by
        intro x₀
        refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
        rw [contMDiffAt_section_iff]
        let e₀ := trivializationAt (EuclideanSpace ℝ (Fin n))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) → Type _) x₀.val
        have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin n))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
              (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ]
                Bundle.Trivial (EuclideanSpace ℝ (Fin n)) ℝ y)
              x₀.val y x₀.val y (coordTangentBilin (M y) y)) =
            fun y ↦ coordBilin (M y) := by
          funext y
          ext v w
          rw [← tangentBilinFormInCoordinates_def,
            tangentBilinFormInCoordinates_apply x₀.val (by simp)]
          have hv : e₀.symm y v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v := by
            have hyb : y ∈ e₀.baseSet := by simp [e₀]
            rw [← e₀.symmL_apply (R := ℝ) hyb, TangentBundle.symmL_model_space]
            rfl
          have hw : e₀.symm y w = (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w := by
            have hyb : y ∈ e₀.baseSet := by simp [e₀]
            rw [← e₀.symmL_apply (R := ℝ) hyb, TangentBundle.symmL_model_space]
            rfl
          rw [hv, hw, coordTangentBilin_apply,
            (NormedSpace.fromTangentSpace y).apply_symm_apply,
            (NormedSpace.fromTangentSpace y).apply_symm_apply]
        simp only [hom_trivializationAt_apply, heq]
        have hM_sm : ContDiffAt ℝ ∞ (fun y ↦ coordBilin (M y)) x₀.val := by
          refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
          exact ((hM i j).contDiffAt (U.isOpen.mem_nhds x₀.property)).smul contDiffAt_const
        exact hM_sm.contMDiffAt⟩
  symm x := by
    constructor
    intro v w
    change restrictOpenTangentSpaceBilinear (fun y ↦ coordTangentBilin (M y) y) U x v w =
      restrictOpenTangentSpaceBilinear (fun y ↦ coordTangentBilin (M y) y) U x w v
    rw [restrictOpenTangentSpaceBilinear_coordTangentBilin,
      restrictOpenTangentSpaceBilinear_coordTangentBilin]
    exact (isSymm_coordBilin (hsymm x.val x.property)).eq _ _
  nondegenerate x := by
    have hsep : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x,
        (∀ w, restrictOpenTangentSpaceBilinear (fun y ↦ coordTangentBilin (M y) y) U x v w = 0) →
        v = 0 := by
      intro v hv
      apply (tangentCoordEquiv U x).injective
      rw [map_zero]
      refine (nondegenerate_coordBilin (hnond x.val x.property)).1
        (tangentCoordEquiv U x v) fun w ↦ ?_
      have hvw := hv ((tangentCoordEquiv U x).symm w)
      rwa [restrictOpenTangentSpaceBilinear_coordTangentBilin,
        tangentCoordEquiv_apply_symm] at hvw
    refine ⟨hsep, fun w hw ↦ hsep w fun v ↦ ?_⟩
    have hvw := hw v
    change restrictOpenTangentSpaceBilinear (fun y ↦ coordTangentBilin (M y) y) U x v w = 0 at hvw
    rw [restrictOpenTangentSpaceBilinear_coordTangentBilin] at hvw ⊢
    exact ((isSymm_coordBilin (hsymm x.val x.property)).eq _ _).trans hvw

@[simp]
theorem mkCoordMetric_apply (U : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ M y i j) U)
    (hsymm : ∀ y ∈ U, (M y).IsSymm)
    (hnond : ∀ y ∈ U, (M y).det ≠ 0)
    (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    mkCoordMetric U M hM hsymm hnond x v w =
      ∑ i : Fin n, ∑ j : Fin n,
        M x.val i j * (tangentCoordEquiv U x v i) * (tangentCoordEquiv U x w j) := by
  rw [← coordBilin_apply (M x.val), ← restrictOpenTangentSpaceBilinear_coordTangentBilin M U x v w]
  rfl

/-- Standard coordinate top-degree form $dx^0 \wedge \dots \wedge dx^{n-1}$ on `U`. -/
def coordVolumeForm (U : Opens (EuclideanSpace ℝ (Fin n))) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U ℝ n :=
  let detN : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
    (PiLp.basisFun 2 ℝ (Fin n)).det.toContinuousAlternatingMap
  ⟨fun x ↦ detN.compContinuousLinearMap (tangentCoordEquiv U x).toContinuousLinearMap,
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr <| by
      intro x₀ v
      let e := trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : U → Type _) x₀
      have hev : (fun y : U ↦
          detN (fun i ↦ tangentCoordEquiv U y (e.symmL ℝ y (v i)))) =ᶠ[𝓝 x₀]
          fun _ ↦ detN v := by
        filter_upwards [symmL_open_eq_tangentCoordEquiv_symm U x₀] with y hsymm
        congr 1
        ext i
        rw [hsymm (v i), tangentCoordEquiv_apply_symm]
      exact contMDiffAt_const.congr_of_eventuallyEq hev).mem_smoothBundleForms⟩

/-- Evaluation of `coordVolumeForm U` on an `n`-tuple of tangent vectors as the determinant of
their coordinate components. -/
theorem coordVolumeForm_apply_eq (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U)
    (v : Fin n → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (coordVolumeForm U).val x v =
      (PiLp.basisFun 2 ℝ (Fin n)).det (fun i ↦ tangentCoordEquiv U x (v i)) := by
  dsimp only [coordVolumeForm]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    AlternatingMap.coe_toContinuousAlternatingMap]
  rfl

/-- On the coordinate basis `(coordVec U 0, ..., coordVec U (n-1))`, `coordVolumeForm U` evaluates
to `1`. -/
@[simp]
theorem coordVolumeForm_apply_coordVec (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U) :
    (coordVolumeForm U).val x (fun i ↦ coordVec U i x) = 1 := by
  rw [coordVolumeForm_apply_eq]
  have hb : (fun i : Fin n ↦ tangentCoordEquiv U x (coordVec U i x)) =
      PiLp.basisFun 2 ℝ (Fin n) := by
    ext i j
    simp [coordVec_apply, PiLp.basisFun_apply, eq_comm]
  rw [hb]
  exact (PiLp.basisFun 2 ℝ (Fin n)).det_self

/-- The coordinate volume form `coordVolumeForm U` is everywhere nonzero on `U`. -/
theorem coordVolumeForm_ne_zero (U : Opens (EuclideanSpace ℝ (Fin n))) (x : U) :
    (coordVolumeForm U).val x ≠ 0 := by
  intro h0
  have h1 := coordVolumeForm_apply_coordVec U x
  rw [h0] at h1
  simp at h1

/-- Canonical coordinate orientation of `U : Opens (EuclideanSpace ℝ (Fin n))`. -/
def coordOrientation (U : Opens (EuclideanSpace ℝ (Fin n))) :
    Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U (Fin n) :=
  Orientation.ofTopForm (by simp) (coordVolumeForm U).val
    ((coordVolumeForm U).isSmoothForm.of_le (by simp)) (coordVolumeForm_ne_zero U)

/-- Unfolded definition of `coordOrientation U` in terms of `coordVolumeForm U`. -/
theorem coordOrientation_def (U : Opens (EuclideanSpace ℝ (Fin n))) :
    coordOrientation U =
      Orientation.ofTopForm (by simp) (coordVolumeForm U).val
        ((coordVolumeForm U).isSmoothForm.of_le (by simp)) (coordVolumeForm_ne_zero U) := by
  rfl

/-- Koszul formula for the Levi-Civita connection of a smooth metric `g` on `U` evaluated on
smooth vector fields `X, Y, Z`:
$2 g(\nabla_X Y, Z) = X(g(Y, Z)) + Y(g(X, Z)) - Z(g(X, Y)) - g(X, [Y, Z]) - g(Y, [X, Z]) +
g(Z, [X, Y])$. -/
theorem two_apply_leviCivitaConnection_eq (U : Opens (EuclideanSpace ℝ (Fin n)))
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := U))
    (X Y Z : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)); EuclideanSpace ℝ (Fin n),
      fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x⟯)
    (x : U) :
    2 * g x (g.leviCivitaConnection Y x (X x)) (Z x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y ↦ g y (Y y) (Z y)) x (X x) +
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y ↦ g y (X y) (Z y)) x (Y x) -
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y ↦ g y (X y) (Y y)) x (Z x) -
        g x (X x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Y Z x) -
        g x (Y x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Z x) +
        g x (Z x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Y x) := by
  have hZX : (fun y : U ↦ g y (Z y) (X y)) = fun y : U ↦ g y (X y) (Z y) :=
    funext fun y ↦ g.apply_comm y (Z y) (X y)
  rw [g.two_apply_leviCivitaConnection_eq_koszul
    ((X.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Z.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) (x := x),
    g.koszul_apply, hZX]
  have hc1 : g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Y x) (Z x) =
      g x (Z x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Y x) := g.apply_comm x _ _
  have hc2 : g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Z x) (Y x) =
      g x (Y x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X Z x) := g.apply_comm x _ _
  have hc3 : g x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Y Z x) (X x) =
      g x (X x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Y Z x) := g.apply_comm x _ _
  linarith

/-- Vanishing criterion for $\nabla_l l = 0$ via the Koszul inner product against the `n`
coordinate basis vector fields `coordVec U i`. -/
theorem leviCivitaConnection_self_eq_zero_of_coordVec
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := U))
    (l : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)); EuclideanSpace ℝ (Fin n),
      fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x⟯)
    (x : U)
    (hcoord : ∀ i : Fin n,
      2 * g x (g.leviCivitaConnection l x (l x)) (coordVec U i x) = 0) :
    g.leviCivitaConnection l x (l x) = 0 := by
  refine (g.nondegenerate x).2 _ fun u ↦ ?_
  have hu : u = ∑ i : Fin n, tangentCoordEquiv U x u i • coordVec U i x := by
    apply (tangentCoordEquiv U x).injective
    ext j
    simp [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, coordVec_apply]
  rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : g x (g.leviCivitaConnection l x (l x)) (coordVec U i x) = 0 := by
    linarith [hcoord i]
  rw [g.apply_comm x (coordVec U i x), hi, mul_zero]

end CoordMetric

end Lorentzian
