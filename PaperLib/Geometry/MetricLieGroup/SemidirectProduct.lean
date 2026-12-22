/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Geometry.Lie.Exponential.OneParameter
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

import TauCeti.Geometry.Lie.Functor

/-!
# Three-dimensional semidirect-product metric Lie groups `ℝ² ⋊_A ℝ`

Given a real `2 × 2` matrix `A`, the semidirect product `ℝ² ⋊_A ℝ` is the simply connected
three-dimensional real-analytic Lie group obtained by specializing the canonical solvable
semidirect product `TauCeti.SemidirectProdR` to `EuclideanSpace ℝ (Fin 2)` and the linear operator
`TauCeti.SemidirectR2R.Aop A`, equipped with the global `EuclideanSpace ℝ (Fin 3)` chart and
multiplication `(v, t) * (w, s) = (v + exp(t A) w, t + s)`. Equipping `ℝ² ⋊_A ℝ` with the
left-invariant Riemannian metric extending the standard Euclidean inner product on
`T₁(ℝ² ⋊_A ℝ) ≅ ℝ³` yields a complete, homogeneous, simply connected three-dimensional metric Lie
group. Every three-dimensional non-unimodular Lie group (as well as the unimodular solvable groups
`ℝ³`, `E(2)̃`, `Sol`, and Heisenberg) arises from this construction.

## Main declarations

* `TauCeti.SemidirectR2R`: the simply connected real-analytic Lie group `ℝ² ⋊_A ℝ`, factored onto
  `TauCeti.SemidirectProdR (TauCeti.SemidirectR2R.Aop A)`, with `EuclideanSpace ℝ (Fin 3)`
  coordinates `x`, `y`, `z`, `horiz`, `vert`, constructors `mk` and `mkHorizVert`, global
  diffeomorphism `toVecDiffeomorph`, and real-analytic Lie group isomorphism `toSemidirectProdR`.
* `TauCeti.SemidirectR2R.Aop`, `TauCeti.SemidirectR2R.expOp`: the continuous linear operator on
  `EuclideanSpace ℝ (Fin 2)` induced by `A` and its real-analytic one-parameter group
  `t ↦ exp (t • Aop A)`.
* `TauCeti.SemidirectR2R.instGroup`, `TauCeti.SemidirectR2R.instLieGroup`: the group and
  real-analytic Lie group structures on `SemidirectR2R A`.
* `TauCeti.SemidirectR2R.riemannianMetric`, `TauCeti.SemidirectR2R.mulLeftIsom`,
  `TauCeti.SemidirectR2R.isPretransitive_isom`,
  `TauCeti.SemidirectR2R.completeSpace_ofRiemannianMetric`: the canonical left-invariant
  Riemannian metric, transitivity of its isometry group, and metric completeness.
* `TauCeti.SemidirectR2R.stdBasis`: the canonical orthonormal basis `(E₁, E₂, E₃)` of
  `T₁(SemidirectR2R A)`.
* `TauCeti.SemidirectR2R.tangentSpaceCastModel_mulInvariantVectorField`,
  `TauCeti.SemidirectR2R.bracket_apply`, `TauCeti.SemidirectR2R.bracket_e0_e1`,
  `TauCeti.SemidirectR2R.bracket_e2_e0`, `TauCeti.SemidirectR2R.bracket_e1_e2`: explicit
  left-invariant vector fields and Lie bracket formulas.
* `TauCeti.SemidirectR2R.conj_eq`, `TauCeti.SemidirectR2R.tangentAd_apply`,
  `TauCeti.SemidirectR2R.tangentAd_horiz_e2`, `TauCeti.SemidirectR2R.tangentAd_eigen_horiz`:
  explicit conjugation and adjoint representation formulas.
* `TauCeti.SemidirectR2R.orthAutIsom`, `TauCeti.SemidirectR2R.horizNegIsom`,
  `TauCeti.SemidirectR2R.horizNegIsom_not_mem_range_mulLeftIsom`,
  `TauCeti.SemidirectR2R.range_mulLeftIsom_ne_top`, `TauCeti.SemidirectR2R.diagFlipXIsom`,
  `TauCeti.SemidirectR2R.diagFlipYIsom`: explicit isometric automorphisms fixing `1`, showing that
  left translations never exhaust `Isom(SemidirectR2R A)` for any `2 × 2` matrix `A`.

## References

* David Moya, *Vertically invariant minimal surfaces in unimodular semidirect products*,
  arXiv:2307.14716 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- Continuous linear operator on `ℝ²` induced by a `2 × 2` real matrix `A`. -/
def SemidirectR2R.Aop (A : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  A.toEuclideanLin.toContinuousLinearMap

/-- The three-dimensional semidirect-product Lie group `ℝ² ⋊_A ℝ` associated to a real `2 × 2`
matrix `A`, defined as a type synonym for `SemidirectProdR (SemidirectR2R.Aop A)` so that it
inherits the canonical semidirect-product group structure while carrying its `EuclideanSpace ℝ
(Fin 3)` chart and left-invariant Riemannian bundle instances. -/
def SemidirectR2R (A : Matrix (Fin 2) (Fin 2) ℝ) : Type :=
  SemidirectProdR (SemidirectR2R.Aop A)

namespace SemidirectR2R

attribute [local instance] TauCeti.normedAlgebraRatOfReal

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "J2R" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)

/-! ### Coordinates and model-space decompositions -/

section Coordinates

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- Horizontal projection `ℝ³ →L[ℝ] ℝ²` onto the first two coordinates. -/
def horizCLM : E3 →L[ℝ] E2 :=
  (LinearMap.mk
    (AddHom.mk (fun v : E3 ↦ WithLp.toLp 2 fun i : Fin 2 ↦ v i.castSucc) (fun _ _ ↦ rfl))
    (fun _ _ ↦ rfl)).toContinuousLinearMap

/-- Vertical projection `ℝ³ →L[ℝ] ℝ` onto the third coordinate. -/
def vertCLM : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

/-- Horizontal embedding `ℝ² →L[ℝ] ℝ³` sending `(x, y)` to `(x, y, 0)`. -/
def horizEmbedCLM : E2 →L[ℝ] E3 :=
  (LinearMap.mk
    (AddHom.mk (fun v : E2 ↦ WithLp.toLp 2 ![v 0, v 1, 0])
      (fun _ _ ↦ by ext i; fin_cases i <;> simp))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

/-- Vertical embedding `ℝ →L[ℝ] ℝ³` sending `z` to `(0, 0, z)`. -/
def vertEmbedCLM : ℝ →L[ℝ] E3 :=
  (LinearMap.mk
    (AddHom.mk (fun z : ℝ ↦ WithLp.toLp 2 ![0, 0, z])
      (fun _ _ ↦ by ext i; fin_cases i <;> simp))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

@[simp] theorem horizCLM_apply (v : E3) (i : Fin 2) : horizCLM v i = v i.castSucc := (rfl)

@[simp] theorem vertCLM_apply (v : E3) : vertCLM v = v 2 := (rfl)

@[simp] theorem horizEmbedCLM_apply_zero (v : E2) : horizEmbedCLM v 0 = v 0 := (rfl)

@[simp] theorem horizEmbedCLM_apply_one (v : E2) : horizEmbedCLM v 1 = v 1 := (rfl)

@[simp] theorem horizEmbedCLM_apply_two (v : E2) : horizEmbedCLM v 2 = 0 := (rfl)

@[simp] theorem vertEmbedCLM_apply_zero (z : ℝ) : vertEmbedCLM z 0 = 0 := (rfl)

@[simp] theorem vertEmbedCLM_apply_one (z : ℝ) : vertEmbedCLM z 1 = 0 := (rfl)

@[simp] theorem vertEmbedCLM_apply_two (z : ℝ) : vertEmbedCLM z 2 = z := (rfl)

theorem vertCLM_horizEmbedCLM (v : E2) : vertCLM (horizEmbedCLM v) = 0 := (rfl)

theorem vertCLM_vertEmbedCLM (z : ℝ) : vertCLM (vertEmbedCLM z) = z := (rfl)

@[simp] theorem horizCLM_horizEmbedCLM (v : E2) : horizCLM (horizEmbedCLM v) = v := by
  ext i; fin_cases i <;> rfl

@[simp] theorem horizCLM_vertEmbedCLM (z : ℝ) : horizCLM (vertEmbedCLM z) = 0 := by
  ext i; fin_cases i <;> rfl

/-- Every vector in `ℝ³` splits canonically into its horizontal and vertical parts. -/
theorem horizEmbedCLM_add_vertEmbedCLM (v : E3) :
    horizEmbedCLM (horizCLM v) + vertEmbedCLM (vertCLM v) = v := by
  ext i; fin_cases i <;> simp

/-- The Euclidean inner product on `ℝ³` splits orthogonally into horizontal and vertical parts. -/
theorem inner_eq_horiz_add_vert (v w : E3) :
    inner ℝ v w = inner ℝ (horizCLM v) (horizCLM w) + vertCLM v * vertCLM w := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, mul_comm, add_assoc]

private def prodToE3 : (E2 × ℝ) ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (horizEmbedCLM.comp (ContinuousLinearMap.fst ℝ E2 ℝ) +
      vertEmbedCLM.comp (ContinuousLinearMap.snd ℝ E2 ℝ))
    (horizCLM.prod vertCLM)
    (ContinuousLinearMap.ext fun v ↦ horizEmbedCLM_add_vertEmbedCLM v)
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp))

private theorem prodToE3_apply (x : E2 × ℝ) :
    prodToE3 x = horizEmbedCLM x.1 + vertEmbedCLM x.2 := (rfl)

private theorem prodToE3_symm_apply (v : E3) :
    prodToE3.symm v = (horizCLM v, vertCLM v) := (rfl)

/-- Topology inherited from `SemidirectProdR (Aop A)`. -/
instance : TopologicalSpace (SemidirectR2R A) :=
  inferInstanceAs (TopologicalSpace (SemidirectProdR (Aop A)))

/-- `SemidirectR2R A` is Hausdorff. -/
instance : T2Space (SemidirectR2R A) :=
  inferInstanceAs (T2Space (SemidirectProdR (Aop A)))

/-- `SemidirectR2R A` is contractible, being homeomorphic to `ℝ² × ℝ`. -/
instance : ContractibleSpace (SemidirectR2R A) :=
  inferInstanceAs (ContractibleSpace (SemidirectProdR (Aop A)))

/-- `SemidirectR2R A` is simply connected, as a contractible space. -/
instance : SimplyConnectedSpace (SemidirectR2R A) :=
  inferInstanceAs (SimplyConnectedSpace (SemidirectProdR (Aop A)))

/-- `SemidirectR2R A` is nontrivial. -/
instance : Nontrivial (SemidirectR2R A) :=
  inferInstanceAs (Nontrivial (SemidirectProdR (Aop A)))

private def toVecHomeomorph (A : Matrix (Fin 2) (Fin 2) ℝ) : SemidirectR2R A ≃ₜ E3 :=
  (SemidirectProdR.toProdDiffeomorph (Aop A)).toHomeomorph.trans prodToE3.toHomeomorph

/-- Global coordinate equivalence `SemidirectR2R A ≃ EuclideanSpace ℝ (Fin 3)`. -/
def toVec (A : Matrix (Fin 2) (Fin 2) ℝ) : SemidirectR2R A ≃ E3 :=
  (toVecHomeomorph A).toEquiv

private theorem toVec_apply_eq (p : SemidirectR2R A) :
    toVec A p = prodToE3 (SemidirectProdR.toProd (Aop A) p) := by
  change prodToE3 ((SemidirectProdR.toProdDiffeomorph (Aop A)) p) = _
  rw [SemidirectProdR.coe_toProdDiffeomorph]

private theorem toVec_symm_apply_eq (v : E3) :
    (toVec A).symm v = (SemidirectProdR.toProd (Aop A)).symm (prodToE3.symm v) := by
  change (SemidirectProdR.toProdDiffeomorph (Aop A)).symm (prodToE3.symm v) = _
  rw [SemidirectProdR.coe_toProdDiffeomorph_symm]

/-- Global chart of `SemidirectR2R A` modelled on `EuclideanSpace ℝ (Fin 3)`. -/
instance : ChartedSpace E3 (SemidirectR2R A) :=
  let e : OpenPartialHomeomorph (SemidirectR2R A) E3 :=
    { toPartialEquiv := (toVec A).toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := by exact (toVecHomeomorph A).continuous.continuousOn
      continuousOn_invFun := by exact (toVecHomeomorph A).symm.continuous.continuousOn }
  { atlas := {e}
    chartAt := fun _ ↦ e
    mem_chart_source := fun _ ↦ Set.mem_univ _
    chart_mem_atlas := fun _ ↦ Set.mem_singleton _ }

/-- `SemidirectR2R A` is a real-analytic (and hence `C^∞`) manifold modelled on `ℝ³`. -/
instance : IsManifold J3 ω (SemidirectR2R A) where
  compatible := by
    rintro e₁ e₂ h₁ h₂
    rw [show atlas E3 (SemidirectR2R A) = {chartAt E3 ((toVec A).symm 0)} from rfl,
      Set.mem_singleton_iff] at h₁ h₂
    subst h₁; subst h₂
    exact (contDiffGroupoid ω J3).mem_of_eqOnSource (contDiffGroupoid ω J3).id_mem
      ⟨by ext x; simp [chartAt], fun x _ ↦ by simp [chartAt]⟩

/-- Construct a point of `SemidirectR2R A` from coordinates `(x, y, z)`. -/
def mk (x y z : ℝ) : SemidirectR2R A :=
  SemidirectProdR.mk (A := Aop A) (WithLp.toLp 2 ![x, y]) z

/-- Construct a point of `SemidirectR2R A` from horizontal `v ∈ ℝ²` and vertical `t ∈ ℝ`. -/
def mkHorizVert (v : E2) (t : ℝ) : SemidirectR2R A :=
  SemidirectProdR.mk (A := Aop A) v t

/-- Horizontal component `(p.x, p.y) ∈ ℝ²` of a point of `SemidirectR2R A`. -/
def horiz (p : SemidirectR2R A) : E2 := SemidirectProdR.horiz (A := Aop A) p

/-- Vertical component `p.z ∈ ℝ` of a point of `SemidirectR2R A`. -/
def vert (p : SemidirectR2R A) : ℝ := SemidirectProdR.vert (A := Aop A) p

/-- First coordinate of a point of `SemidirectR2R A`. -/
def x (p : SemidirectR2R A) : ℝ := p.horiz 0

/-- Second coordinate of a point of `SemidirectR2R A`. -/
def y (p : SemidirectR2R A) : ℝ := p.horiz 1

/-- Third coordinate of a point of `SemidirectR2R A`. -/
def z (p : SemidirectR2R A) : ℝ := p.vert

/-- The vertical projection `vert` coincides with the third coordinate `z`. -/
theorem vert_eq_z (p : SemidirectR2R A) : p.vert = p.z := (rfl)

@[simp] theorem horiz_mk (a b c : ℝ) : (mk (A := A) a b c).horiz = WithLp.toLp 2 ![a, b] :=
  SemidirectProdR.horiz_mk _ _

@[simp] theorem x_mk (a b c : ℝ) : (mk (A := A) a b c).x = a := by
  change (mk (A := A) a b c).horiz 0 = a; rw [horiz_mk]; rfl

@[simp] theorem y_mk (a b c : ℝ) : (mk (A := A) a b c).y = b := by
  change (mk (A := A) a b c).horiz 1 = b; rw [horiz_mk]; rfl

@[simp] theorem vert_mk (a b c : ℝ) : (mk (A := A) a b c).vert = c :=
  SemidirectProdR.vert_mk _ _

@[simp] theorem z_mk (a b c : ℝ) : (mk (A := A) a b c).z = c := vert_mk a b c

@[simp] theorem horiz_apply_zero (p : SemidirectR2R A) : p.horiz 0 = p.x := (rfl)

@[simp] theorem horiz_apply_one (p : SemidirectR2R A) : p.horiz 1 = p.y := (rfl)

@[simp] theorem toVec_mk (a b c : ℝ) : toVec A (mk (A := A) a b c) = WithLp.toLp 2 ![a, b, c] := by
  rw [toVec_apply_eq, mk, SemidirectProdR.toProd_mk, prodToE3_apply]
  ext i; fin_cases i <;> simp

@[simp] theorem toVec_mkHorizVert (v : E2) (t : ℝ) :
    toVec A (mkHorizVert (A := A) v t) = horizEmbedCLM v + vertEmbedCLM t := by
  rw [toVec_apply_eq, mkHorizVert, SemidirectProdR.toProd_mk, prodToE3_apply]

@[simp] theorem horiz_mkHorizVert (v : E2) (t : ℝ) : (mkHorizVert (A := A) v t).horiz = v :=
  SemidirectProdR.horiz_mk v t

@[simp] theorem vert_mkHorizVert (v : E2) (t : ℝ) : (mkHorizVert (A := A) v t).vert = t :=
  SemidirectProdR.vert_mk v t

@[simp] theorem z_mkHorizVert (v : E2) (t : ℝ) : (mkHorizVert (A := A) v t).z = t :=
  vert_mkHorizVert (A := A) v t

/-- Two points of `SemidirectR2R A` are equal iff their horizontal and vertical parts coincide. -/
theorem ext_horiz_vert {p q : SemidirectR2R A} (hh : p.horiz = q.horiz) (hv : p.vert = q.vert) :
    p = q :=
  SemidirectProdR.ext hh hv

/-- Two points of `SemidirectR2R A` are equal iff their three coordinates coincide. -/
@[ext]
theorem ext {p q : SemidirectR2R A} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  apply ext_horiz_vert _ hz
  ext i; fin_cases i
  · exact hx
  · exact hy

@[simp] theorem mk_x_y_z (p : SemidirectR2R A) : mk p.x p.y p.z = p := by ext <;> simp

@[simp] theorem mkHorizVert_horiz_vert (p : SemidirectR2R A) : mkHorizVert p.horiz p.vert = p :=
  SemidirectProdR.mk_horiz_vert p

private theorem horizCLM_toVec (p : SemidirectR2R A) : horizCLM (toVec A p) = p.horiz := by
  rw [toVec_apply_eq, prodToE3_apply, map_add, horizCLM_horizEmbedCLM, horizCLM_vertEmbedCLM,
    add_zero]
  exact (SemidirectProdR.horiz_def (A := Aop A) p).symm

private theorem vertCLM_toVec (p : SemidirectR2R A) : vertCLM (toVec A p) = p.vert := by
  rw [toVec_apply_eq, prodToE3_apply, map_add, vertCLM_horizEmbedCLM, vertCLM_vertEmbedCLM,
    zero_add]
  exact (SemidirectProdR.vert_def (A := Aop A) p).symm

private theorem extChartAt_eq_toVec (p q : SemidirectR2R A) :
    extChartAt J3 p q = toVec A q := (rfl)

private theorem extChartAt_symm_eq_toVec_symm (p : SemidirectR2R A) (v : E3) :
    (extChartAt J3 p).symm v = (toVec A).symm v := (rfl)

private theorem contMDiff_toVec (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContMDiff J3 J3 ω (toVec A) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(toVecHomeomorph A).continuous.continuousAt, ?_⟩
  have hfun : extChartAt J3 (toVec A p) ∘ toVec A ∘ (extChartAt J3 p).symm = id := by
    funext v
    simp only [Function.comp_apply, extChartAt_symm_eq_toVec_symm, id_eq]
    exact (toVec A).apply_symm_apply v
  rw [hfun]
  exact contDiffWithinAt_id

private theorem contMDiff_toVec_symm (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContMDiff J3 J3 ω (toVec A).symm := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(toVecHomeomorph A).symm.continuous.continuousAt, ?_⟩
  have hfun : extChartAt J3 ((toVec A).symm x) ∘ (toVec A).symm ∘ (extChartAt J3 x).symm = id := by
    funext v
    simp only [Function.comp_apply, extChartAt_eq_toVec, id_eq]
    exact (toVec A).apply_symm_apply v
  rw [hfun]
  exact contDiffWithinAt_id

private theorem hasMFDerivAt_toVec (p : SemidirectR2R A) :
    HasMFDerivAt J3 J3 (toVec A) p (tangentSpaceCastModel J3 p : TangentSpace J3 p →L[ℝ] E3) := by
  refine ⟨(toVecHomeomorph A).continuous.continuousAt, ?_⟩
  have hfun : writtenInExtChartAt J3 J3 p (toVec A) = id := by
    funext v
    change (extChartAt J3 (toVec A p)) (toVec A ((extChartAt J3 p).symm v)) = v
    rw [extChartAt_symm_eq_toVec_symm]
    exact (toVec A).apply_symm_apply v
  rw [hfun]
  convert (hasFDerivAt_id (extChartAt J3 p p)).hasFDerivWithinAt using 1
  ext v; rfl

private theorem hasMFDerivAt_toVec_symm (x : E3) :
    HasMFDerivAt J3 J3 (toVec A).symm x
      ((tangentSpaceCastModel J3 ((toVec A).symm x)).symm :
        E3 →L[ℝ] TangentSpace J3 ((toVec A).symm x)) := by
  refine ⟨(toVecHomeomorph A).symm.continuous.continuousAt, ?_⟩
  have hfun : writtenInExtChartAt J3 J3 x (toVec A).symm = id := by
    funext v
    change (extChartAt J3 ((toVec A).symm x)) ((toVec A).symm ((extChartAt J3 x).symm v)) = v
    rw [extChartAt_eq_toVec]
    exact (toVec A).apply_symm_apply v
  rw [hfun]
  convert (hasFDerivAt_id (extChartAt J3 x x)).hasFDerivWithinAt using 1
  ext v; rfl

/-- Global coordinate diffeomorphism `SemidirectR2R A ≃ₘ EuclideanSpace ℝ (Fin 3)`. -/
def toVecDiffeomorph (A : Matrix (Fin 2) (Fin 2) ℝ) : SemidirectR2R A ≃ₘ⟮J3, J3⟯ E3 where
  toEquiv := toVec A
  contMDiff_toFun := (contMDiff_toVec A).of_le (by simp)
  contMDiff_invFun := (contMDiff_toVec_symm A).of_le (by simp)

@[simp] theorem coe_toVecDiffeomorph : ⇑(toVecDiffeomorph A) = toVec A := (rfl)

@[simp] theorem coe_toVecDiffeomorph_symm : ⇑(toVecDiffeomorph A).symm = (toVec A).symm := (rfl)

@[simp] theorem mfderiv_toVecDiffeomorph (p : SemidirectR2R A) (v : TangentSpace J3 p) :
    mfderiv J3 J3 (toVecDiffeomorph A) p v = tangentSpaceCastModel J3 p v := by
  change mfderiv J3 J3 (toVec A) p v = tangentSpaceCastModel J3 p v
  rw [(hasMFDerivAt_toVec p).mfderiv]
  rfl

@[simp] theorem tangentSpaceCastModel_mfderiv_toVecDiffeomorph_symm (x : E3) (v : E3) :
    tangentSpaceCastModel J3 ((toVecDiffeomorph A).symm x)
      (mfderiv J3 J3 (toVecDiffeomorph A).symm x v) = v := by
  change tangentSpaceCastModel J3 ((toVec A).symm x) (mfderiv J3 J3 (toVec A).symm x v) = v
  rw [(hasMFDerivAt_toVec_symm x).mfderiv]
  rfl

/-- Canonical real-analytic diffeomorphism identifying `SemidirectR2R A` with
`SemidirectProdR (Aop A)`. -/
def toSemidirectProdR (A : Matrix (Fin 2) (Fin 2) ℝ) :
    SemidirectR2R A ≃ₘ^ω⟮J3, J2R⟯ SemidirectProdR (Aop A) where
  toEquiv := Equiv.refl _
  contMDiff_toFun := by
    let f : SemidirectR2R A → SemidirectProdR (Aop A) := fun p ↦ p
    have h : f = (SemidirectProdR.toProd (Aop A)).symm ∘ prodToE3.symm ∘ toVec A := by
      funext p
      simp only [f, Function.comp_apply, toVec_apply_eq, ContinuousLinearEquiv.symm_apply_apply]
      exact ((SemidirectProdR.toProd (Aop A)).symm_apply_apply p).symm
    change ContMDiff J3 J2R ω f
    rw [h]
    exact (SemidirectProdR.contMDiff_toProd_symm (Aop A)).comp
      (prodToE3.symm.contDiff.contMDiff.comp (contMDiff_toVec A))
  contMDiff_invFun := by
    let g : SemidirectProdR (Aop A) → SemidirectR2R A := fun p ↦ p
    have h : g = (toVec A).symm ∘ prodToE3 ∘ SemidirectProdR.toProd (Aop A) := by
      funext p
      simp only [g, Function.comp_apply, toVec_symm_apply_eq,
        ContinuousLinearEquiv.symm_apply_apply]
      exact ((SemidirectProdR.toProd (Aop A)).symm_apply_apply p).symm
    change ContMDiff J2R J3 ω g
    rw [h]
    exact (contMDiff_toVec_symm A).comp
      (prodToE3.contDiff.contMDiff.comp (SemidirectProdR.contMDiff_toProd (Aop A)))

@[simp] theorem horiz_toSemidirectProdR (p : SemidirectR2R A) :
    (toSemidirectProdR A p).horiz = p.horiz := (rfl)

@[simp] theorem vert_toSemidirectProdR (p : SemidirectR2R A) :
    (toSemidirectProdR A p).vert = p.vert := (rfl)

@[simp] theorem horiz_toSemidirectProdR_symm (p : SemidirectProdR (Aop A)) :
    ((toSemidirectProdR A).symm p).horiz = p.horiz := (rfl)

@[simp] theorem vert_toSemidirectProdR_symm (p : SemidirectProdR (Aop A)) :
    ((toSemidirectProdR A).symm p).vert = p.vert := (rfl)

private theorem tangentSpaceCastModel_mfderiv_congr
    {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    {f g : M → M'} (h : f = g) (p : M) (v : TangentSpace I p) :
    tangentSpaceCastModel I' (f p) (mfderiv I I' f p v) =
      tangentSpaceCastModel I' (g p) (mfderiv I I' g p v) := by
  subst h; rfl

/-- Differential of `toSemidirectProdR A` in model coordinates: `v ↦ (horizCLM v, vertCLM v)`. -/
theorem tangentSpaceCastModel_mfderiv_toSemidirectProdR (p : SemidirectR2R A)
    (v : TangentSpace J3 p) :
    tangentSpaceCastModel J2R (toSemidirectProdR A p)
        (mfderiv J3 J2R (toSemidirectProdR A) p v) =
      (horizCLM (tangentSpaceCastModel J3 p v), vertCLM (tangentSpaceCastModel J3 p v)) := by
  have hfun : ⇑(toSemidirectProdR A) =
      (SemidirectProdR.toProdDiffeomorph (Aop A)).symm ∘
        (prodToE3.symm ∘ toVecDiffeomorph A) := by
    funext q
    simp only [Function.comp_apply, coe_toVecDiffeomorph,
      SemidirectProdR.coe_toProdDiffeomorph_symm, toVec_apply_eq,
      ContinuousLinearEquiv.symm_apply_apply]
    exact ((SemidirectProdR.toProd (Aop A)).symm_apply_apply q).symm
  have h1 : MDifferentiableAt J3 J3 (toVecDiffeomorph A) p :=
    (toVecDiffeomorph A).contMDiff.mdifferentiable (by simp) p
  have h2 : MDifferentiableAt J3 J2R prodToE3.symm (toVecDiffeomorph A p) :=
    prodToE3.symm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have h3 : MDifferentiableAt J2R J2R (SemidirectProdR.toProdDiffeomorph (Aop A)).symm
      (prodToE3.symm (toVecDiffeomorph A p)) :=
    (SemidirectProdR.toProdDiffeomorph (Aop A)).symm.contMDiff.mdifferentiable (by simp) _
  rw [tangentSpaceCastModel_mfderiv_congr hfun p v,
    mfderiv_comp_apply p h3 (h2.comp p h1) v, mfderiv_comp_apply p h2 h1 v]
  dsimp only [Function.comp_apply]
  have hmid := SemidirectProdR.tangentSpaceCastModel_mfderiv_toProdDiffeomorph_symm (A := Aop A)
    (prodToE3.symm (toVecDiffeomorph A p))
    (mfderiv J3 J2R prodToE3.symm (toVecDiffeomorph A p) (mfderiv J3 J3 (toVecDiffeomorph A) p v))
  rw [hmid, mfderiv_toVecDiffeomorph, prodToE3.symm.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl

/-- Differential of `(toSemidirectProdR A).symm` in model coordinates:
`(u, τ) ↦ horizEmbedCLM u + vertEmbedCLM τ`. -/
theorem tangentSpaceCastModel_mfderiv_toSemidirectProdR_symm (p : SemidirectProdR (Aop A))
    (v : TangentSpace J2R p) :
    tangentSpaceCastModel J3 ((toSemidirectProdR A).symm p)
        (mfderiv J2R J3 (toSemidirectProdR A).symm p v) =
      horizEmbedCLM (tangentSpaceCastModel J2R p v).1 +
        vertEmbedCLM (tangentSpaceCastModel J2R p v).2 := by
  have hfun : ⇑(toSemidirectProdR A).symm =
      (toVecDiffeomorph A).symm ∘ (prodToE3 ∘ SemidirectProdR.toProdDiffeomorph (Aop A)) := by
    funext q
    simp only [Function.comp_apply, coe_toVecDiffeomorph_symm,
      SemidirectProdR.coe_toProdDiffeomorph, toVec_symm_apply_eq,
      ContinuousLinearEquiv.symm_apply_apply]
    exact ((SemidirectProdR.toProd (Aop A)).symm_apply_apply q).symm
  have h1 : MDifferentiableAt J2R J2R (SemidirectProdR.toProdDiffeomorph (Aop A)) p :=
    (SemidirectProdR.toProdDiffeomorph (Aop A)).contMDiff.mdifferentiable (by simp) p
  have h2 : MDifferentiableAt J2R J3 prodToE3 (SemidirectProdR.toProdDiffeomorph (Aop A) p) :=
    prodToE3.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have h3 : MDifferentiableAt J3 J3 (toVecDiffeomorph A).symm
      (prodToE3 (SemidirectProdR.toProdDiffeomorph (Aop A) p)) :=
    (toVecDiffeomorph A).symm.contMDiff.mdifferentiable (by simp) _
  rw [tangentSpaceCastModel_mfderiv_congr hfun p v,
    mfderiv_comp_apply p h3 (h2.comp p h1) v, mfderiv_comp_apply p h2 h1 v]
  dsimp only [Function.comp_apply]
  have hmid := tangentSpaceCastModel_mfderiv_toVecDiffeomorph_symm (A := A)
    (prodToE3 (SemidirectProdR.toProdDiffeomorph (Aop A) p))
    (mfderiv J2R J3 prodToE3 (SemidirectProdR.toProdDiffeomorph (Aop A) p)
      (mfderiv J2R J2R (SemidirectProdR.toProdDiffeomorph (Aop A)) p v))
  rw [hmid, SemidirectProdR.mfderiv_toProdDiffeomorph, prodToE3.hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

end Coordinates

/-! ### The linear operator `Aop` and one-parameter group `expOp` -/

section Exponential

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- Matrix-vector entrywise formula for `Aop A`. -/
theorem Aop_apply (u : E2) (i : Fin 2) : Aop A u i = ∑ j : Fin 2, A i j * u j := by
  simp [Aop, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

@[simp] theorem Aop_apply_zero (u : E2) : Aop A u 0 = A 0 0 * u 0 + A 0 1 * u 1 := by
  rw [Aop_apply, Fin.sum_univ_two]

@[simp] theorem Aop_apply_one (u : E2) : Aop A u 1 = A 1 0 * u 0 + A 1 1 * u 1 := by
  rw [Aop_apply, Fin.sum_univ_two]

/-- Real-analytic one-parameter group `t ↦ exp (t • Aop A)` on `ℝ²`. -/
def expOp (t : ℝ) : E2 →L[ℝ] E2 := SemidirectProdR.expOp (Aop A) t

@[simp] theorem expOp_zero : expOp A 0 = 1 := SemidirectProdR.expOp_zero (Aop A)

/-- Group homomorphism law `exp((s + t) A) = exp(s A) ∘ exp(t A)`. -/
theorem expOp_add (s t : ℝ) : expOp A (s + t) = expOp A s * expOp A t :=
  SemidirectProdR.expOp_add (Aop A) s t

@[simp] theorem expOp_neg_mul (t : ℝ) : expOp A (-t) * expOp A t = 1 :=
  SemidirectProdR.expOp_neg_mul (Aop A) t

@[simp] theorem expOp_mul_neg (t : ℝ) : expOp A t * expOp A (-t) = 1 :=
  SemidirectProdR.expOp_mul_neg (Aop A) t

@[simp] theorem expOp_neg_apply (t : ℝ) (u : E2) : expOp A (-t) (expOp A t u) = u :=
  SemidirectProdR.expOp_neg_apply (Aop A) t u

@[simp] theorem expOp_apply_neg (t : ℝ) (u : E2) : expOp A t (expOp A (-t) u) = u :=
  SemidirectProdR.expOp_apply_neg (Aop A) t u

/-- The operator exponential curve `t ↦ expOp A t` is real-analytic. -/
theorem contDiff_expOp : ContDiff ℝ ω (expOp A) := SemidirectProdR.contDiff_expOp (Aop A)

/-- The derivative of `t ↦ expOp A t` at `t` is `expOp A t * Aop A`. -/
theorem hasDerivAt_expOp (t : ℝ) : HasDerivAt (expOp A) (expOp A t * Aop A) t :=
  SemidirectProdR.hasDerivAt_expOp (Aop A) t

/-- At `t = 0`, the derivative of `t ↦ expOp A t` is `Aop A`. -/
theorem hasDerivAt_expOp_zero : HasDerivAt (expOp A) (Aop A) 0 :=
  SemidirectProdR.hasDerivAt_expOp_zero (Aop A)

/-- For any `u ∈ ℝ²`, the derivative of `t ↦ expOp A t u` at `t` is `expOp A t (Aop A u)`. -/
theorem hasDerivAt_expOp_apply (u : E2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expOp A s u) (expOp A t (Aop A u)) t :=
  SemidirectProdR.hasDerivAt_expOp_apply (Aop A) u t

/-- If `u` is an eigenvector of `Aop A` with eigenvalue `c`, then `expOp A t u = exp (t * c) • u`
for every `t : ℝ`. -/
theorem expOp_apply_of_eigen {A : Matrix (Fin 2) (Fin 2) ℝ} {u : E2} {c : ℝ}
    (hu : Aop A u = c • u) (t : ℝ) : expOp A t u = Real.exp (t * c) • u :=
  SemidirectProdR.expOp_apply_of_eigen hu t

/-- If a continuous linear equivalence `Q` on `ℝ²` intertwines `Aop A` with `ε • Aop A`, then `Q`
intertwines `expOp A t` with `expOp A (ε * t)` for all `t : ℝ`. -/
theorem expOp_intertwine (Q : E2 ≃L[ℝ] E2) (ε : ℝ) (hQ : ∀ u, Q (Aop A u) = ε • Aop A (Q u))
    (t : ℝ) (u : E2) : Q (expOp A t u) = expOp A (ε * t) (Q u) :=
  SemidirectProdR.expOp_intertwine (Aop A) Q ε hQ t u

end Exponential

/-! ### Group and real-analytic Lie group structure -/

section GroupStructure

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- Semidirect-product multiplication `(v, t) * (w, s) = (v + exp(t A) w, t + s)`. -/
instance : Mul (SemidirectR2R A) := inferInstanceAs (Mul (SemidirectProdR (Aop A)))

/-- Identity element `(0, 0, 0)` of `SemidirectR2R A`. -/
instance : One (SemidirectR2R A) := inferInstanceAs (One (SemidirectProdR (Aop A)))

/-- Inversion `(v, t)⁻¹ = (-exp(-t A) v, -t)` in `SemidirectR2R A`. -/
instance : Inv (SemidirectR2R A) := inferInstanceAs (Inv (SemidirectProdR (Aop A)))

@[simp] theorem horiz_mul (p q : SemidirectR2R A) :
    (p * q).horiz = p.horiz + expOp A p.vert q.horiz :=
  SemidirectProdR.horiz_mul p q

@[simp] theorem vert_mul (p q : SemidirectR2R A) : (p * q).vert = p.vert + q.vert :=
  SemidirectProdR.vert_mul p q

@[simp] theorem z_mul (p q : SemidirectR2R A) : (p * q).z = p.z + q.z := vert_mul p q

@[simp] theorem toVec_one : toVec A (1 : SemidirectR2R A) = 0 := by
  rw [toVec_apply_eq]
  change prodToE3 (SemidirectProdR.toProd (Aop A) (1 : SemidirectProdR (Aop A))) = 0
  rw [SemidirectProdR.toProd_one, map_zero]

@[simp] theorem horiz_one : (1 : SemidirectR2R A).horiz = 0 := SemidirectProdR.horiz_one

@[simp] theorem vert_one : (1 : SemidirectR2R A).vert = 0 := SemidirectProdR.vert_one

@[simp] theorem x_one : (1 : SemidirectR2R A).x = 0 := by
  change (1 : SemidirectR2R A).horiz 0 = 0; rw [horiz_one]; rfl

@[simp] theorem y_one : (1 : SemidirectR2R A).y = 0 := by
  change (1 : SemidirectR2R A).horiz 1 = 0; rw [horiz_one]; rfl

@[simp] theorem z_one : (1 : SemidirectR2R A).z = 0 := SemidirectProdR.vert_one

@[simp] theorem horiz_inv (p : SemidirectR2R A) : p⁻¹.horiz = -(expOp A (-p.vert) p.horiz) :=
  SemidirectProdR.horiz_inv p

@[simp] theorem vert_inv (p : SemidirectR2R A) : p⁻¹.vert = -p.vert :=
  SemidirectProdR.vert_inv p

@[simp] theorem z_inv (p : SemidirectR2R A) : p⁻¹.z = -p.z := vert_inv p

/-- `SemidirectR2R A` is a group under the semidirect-product law. -/
instance instGroup : Group (SemidirectR2R A) := inferInstanceAs (Group (SemidirectProdR (Aop A)))

@[simp] theorem toSemidirectProdR_one : toSemidirectProdR A (1 : SemidirectR2R A) = 1 := (rfl)

@[simp] theorem toSemidirectProdR_mul (p q : SemidirectR2R A) :
    toSemidirectProdR A (p * q) = toSemidirectProdR A p * toSemidirectProdR A q := (rfl)

@[simp] theorem toSemidirectProdR_inv (p : SemidirectR2R A) :
    toSemidirectProdR A p⁻¹ = (toSemidirectProdR A p)⁻¹ := (rfl)

/-- `SemidirectR2R A` is a real-analytic (and hence `C^∞`) Lie group modelled on `ℝ³`, obtained by
transporting `SemidirectProdR.instLieGroup` along `toSemidirectProdR`. -/
instance instLieGroup : LieGroup J3 ω (SemidirectR2R A) where
  contMDiff_mul := by
    let f := toSemidirectProdR A
    have hmul : (fun pq : SemidirectR2R A × SemidirectR2R A ↦ pq.1 * pq.2) =
        f.symm ∘ (fun pq : SemidirectProdR (Aop A) × SemidirectProdR (Aop A) ↦ pq.1 * pq.2) ∘
          Prod.map f f := rfl
    rw [hmul]
    exact f.symm.contMDiff.comp
      ((contMDiff_mul (I := J2R) (n := ω) (G := SemidirectProdR (Aop A))).comp
        (f.contMDiff.prodMap f.contMDiff))
  contMDiff_inv := by
    let f := toSemidirectProdR A
    have hinv : (fun p : SemidirectR2R A ↦ p⁻¹) =
        f.symm ∘ (fun p : SemidirectProdR (Aop A) ↦ p⁻¹) ∘ f := rfl
    rw [hinv]
    exact f.symm.contMDiff.comp
      ((contMDiff_inv (I := J2R) (n := ω) (G := SemidirectProdR (Aop A))).comp f.contMDiff)

private def toSemidirectProdRMorphism (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContMDiffMonoidMorphism J3 J2R ∞ (SemidirectR2R A) (SemidirectProdR (Aop A)) where
  toFun := toSemidirectProdR A
  map_one' := rfl
  map_mul' _ _ := rfl
  contMDiff_toFun := (toSemidirectProdR A).contMDiff.of_le (by simp)

end GroupStructure

/-! ### Left multiplication differential and left-invariant vector fields -/

section LeftInvariantFields

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- The linear part `(u, τ) ↦ (exp(t A) u, τ)` of left multiplication at height `t`. -/
def mulLeftLinearPart (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : E3 →L[ℝ] E3 :=
  horizEmbedCLM.comp ((expOp A t).comp horizCLM) + vertEmbedCLM.comp vertCLM

@[simp] theorem mulLeftLinearPart_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (v : E3) :
    mulLeftLinearPart A t v =
      horizEmbedCLM (expOp A t (horizCLM v)) + vertEmbedCLM (vertCLM v) := (rfl)

theorem horizCLM_mulLeftLinearPart (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (v : E3) :
    horizCLM (mulLeftLinearPart A t v) = expOp A t (horizCLM v) := by simp [mulLeftLinearPart]

theorem vertCLM_mulLeftLinearPart (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (v : E3) :
    vertCLM (mulLeftLinearPart A t v) = vertCLM v := by simp [mulLeftLinearPart]

/-- Differential of left multiplication by `p` at `q`, read in model coordinates `ℝ³`. -/
theorem tangentSpaceCastModel_mfderiv_mul_left (p q : SemidirectR2R A) (v : TangentSpace J3 q) :
    tangentSpaceCastModel J3 (p * q) (mfderiv J3 J3 (p * ·) q v) =
      horizEmbedCLM (expOp A p.vert (horizCLM (tangentSpaceCastModel J3 q v))) +
        vertEmbedCLM (vertCLM (tangentSpaceCastModel J3 q v)) := by
  let f := toSemidirectProdR A
  have hfun : (p * · : SemidirectR2R A → SemidirectR2R A) = f.symm ∘ ((f p * ·) ∘ f) := rfl
  have h1 : MDifferentiableAt J3 J2R f q := f.contMDiff.mdifferentiable (by simp) q
  have h2 : MDifferentiableAt J2R J2R (f p * ·) (f q) :=
    (SemidirectProdR.hasMFDerivAt_mul_left (f p) (f q)).mdifferentiableAt
  have h3 : MDifferentiableAt J2R J3 f.symm (f p * f q) :=
    f.symm.contMDiff.mdifferentiable (by simp) _
  have hcomp : tangentSpaceCastModel J3 (p * q) (mfderiv J3 J3 (p * ·) q v) =
      tangentSpaceCastModel J3 (f.symm (f p * f q))
        (mfderiv J2R J3 f.symm (f p * f q)
          (mfderiv J2R J2R (f p * ·) (f q) (mfderiv J3 J2R f q v))) := by
    have hstep : ∀ g : SemidirectR2R A → SemidirectR2R A,
        g = f.symm ∘ ((f p * ·) ∘ f) →
        tangentSpaceCastModel J3 (g q) (mfderiv J3 J3 g q v) =
          tangentSpaceCastModel J3 (f.symm (f p * f q))
            (mfderiv J2R J3 f.symm (f p * f q)
              (mfderiv J2R J2R (f p * ·) (f q) (mfderiv J3 J2R f q v))) := by
      rintro _ rfl
      rw [mfderiv_comp_apply (g := f.symm) (f := (f p * ·) ∘ f) q h3 (h2.comp q h1) v,
        mfderiv_comp_apply (g := (f p * ·)) (f := f) q h2 h1 v]
      rfl
    exact hstep (p * ·) hfun
  rw [hcomp]
  have hsymm := tangentSpaceCastModel_mfderiv_toSemidirectProdR_symm (A := A) (f p * f q)
    (mfderiv J2R J2R (f p * ·) (f q) (mfderiv J3 J2R f q v))
  rw [SemidirectProdR.mfderiv_mul_left_apply (f p) (f q),
    tangentSpaceCastModel_mfderiv_toSemidirectProdR q] at hsymm
  exact hsymm

@[simp] theorem horizCLM_mfderiv_mul_left (p q : SemidirectR2R A) (v : TangentSpace J3 q) :
    horizCLM (tangentSpaceCastModel J3 (p * q) (mfderiv J3 J3 (p * ·) q v)) =
      expOp A p.vert (horizCLM (tangentSpaceCastModel J3 q v)) := by
  rw [tangentSpaceCastModel_mfderiv_mul_left]; simp

theorem vertCLM_mfderiv_mul_left (p q : SemidirectR2R A) (v : TangentSpace J3 q) :
    vertCLM (tangentSpaceCastModel J3 (p * q) (mfderiv J3 J3 (p * ·) q v)) =
      vertCLM (tangentSpaceCastModel J3 q v) := by
  rw [tangentSpaceCastModel_mfderiv_mul_left]; simp

/-- The left-invariant vector field generated by `v ∈ T₁(SemidirectR2R A)` evaluates at `p`, in
model coordinates, to `(exp(p.vert • A) v_horiz, v_vert)`. -/
theorem tangentSpaceCastModel_mulInvariantVectorField
    (v : GroupLieAlgebra J3 (SemidirectR2R A)) (p : SemidirectR2R A) :
    tangentSpaceCastModel J3 p (mulInvariantVectorField v p) =
      horizEmbedCLM (expOp A p.vert (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v))) +
        vertEmbedCLM (vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) :=
  tangentSpaceCastModel_mfderiv_mul_left p 1 v

@[simp] theorem horizCLM_mulInvariantVectorField
    (v : GroupLieAlgebra J3 (SemidirectR2R A)) (p : SemidirectR2R A) :
    horizCLM (tangentSpaceCastModel J3 p (mulInvariantVectorField v p)) =
      expOp A p.vert (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) := by
  rw [tangentSpaceCastModel_mulInvariantVectorField]; simp

theorem vertCLM_mulInvariantVectorField
    (v : GroupLieAlgebra J3 (SemidirectR2R A)) (p : SemidirectR2R A) :
    vertCLM (tangentSpaceCastModel J3 p (mulInvariantVectorField v p)) =
      vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) := by
  rw [tangentSpaceCastModel_mulInvariantVectorField]; simp

end LeftInvariantFields

/-! ### Canonical left-invariant Riemannian metric, completeness, and orthonormal basis -/

section Metric

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

private theorem omega_add_one_le : (ω : ℕ∞ω) + 1 ≤ ω := by simp

/-- The standard Euclidean inner product bilinear form on `T₁(SemidirectR2R A) ≅ ℝ³`. -/
def stdInnerForm :
    TangentSpace J3 (1 : SemidirectR2R A) →L[ℝ] TangentSpace J3 (1 : SemidirectR2R A) →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel J3 (1 : SemidirectR2R A)
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (innerSL ℝ)

@[simp] theorem stdInnerForm_apply (v w : TangentSpace J3 (1 : SemidirectR2R A)) :
    stdInnerForm A v w =
      inner ℝ (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)
        (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w) := by
  simp only [stdInnerForm, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm]; rfl

private theorem stdInnerForm_symm (v w : TangentSpace J3 (1 : SemidirectR2R A)) :
    stdInnerForm A v w = stdInnerForm A w v := by simp [real_inner_comm]

private theorem stdInnerForm_pos (v : TangentSpace J3 (1 : SemidirectR2R A)) (hv : v ≠ 0) :
    0 < stdInnerForm A v v := by
  rw [stdInnerForm_apply]; exact real_inner_self_pos.2 (by simpa using hv)

/-- Canonical real-analytic left-invariant Riemannian metric on `SemidirectR2R A`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric J3 ω E3 (fun p : SemidirectR2R A ↦ TangentSpace J3 p) :=
  TauCeti.leftInvariantMetric omega_add_one_le
    (stdInnerForm A) (stdInnerForm_symm A) (stdInnerForm_pos A)

/-- `SemidirectR2R A` carries its canonical left-invariant Riemannian bundle structure. -/
instance instRiemannianBundle :
    RiemannianBundle (fun p : SemidirectR2R A ↦ TangentSpace J3 p) :=
  ⟨(riemannianMetric A).toRiemannianMetric⟩

/-- The canonical left-invariant Riemannian metric on `SemidirectR2R A` is real-analytic. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle J3 ω E3 (fun p : SemidirectR2R A ↦ TangentSpace J3 p) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric A)

/-- The canonical left-invariant Riemannian metric on `SemidirectR2R A` is continuous. -/
instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E3 (fun p : SemidirectR2R A ↦ TangentSpace J3 p) :=
  Bundle.instIsContinuousRiemannianBundle (riemannianMetric A).toContinuousRiemannianMetric

/-- Left-invariant vector fields on `SemidirectR2R A` have constant inner products. -/
theorem inner_mulInvariantVectorField (p : SemidirectR2R A)
    (a c : TangentSpace J3 (1 : SemidirectR2R A)) :
    inner ℝ (mulInvariantVectorField a p) (mulInvariantVectorField c p) = inner ℝ a c :=
  TauCeti.inner_mulInvariantVectorField_leftInvariantMetric omega_add_one_le
    (stdInnerForm A) (stdInnerForm_symm A) (stdInnerForm_pos A) p a c

/-- At the identity, the Riemannian inner product is the standard Euclidean inner product. -/
@[simp] theorem inner_one_apply (v w : TangentSpace J3 (1 : SemidirectR2R A)) :
    inner ℝ v w =
      inner ℝ (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v))
          (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w)) +
        vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) *
          vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w) := by
  change (riemannianMetric A).inner 1 v w = _
  rw [riemannianMetric, TauCeti.leftInvariantMetric_inner_one, stdInnerForm_apply]
  exact inner_eq_horiz_add_vert _ _

/-- Explicit left-invariant Riemannian inner product at any point `p`. -/
theorem inner_apply (p : SemidirectR2R A) (v w : TangentSpace J3 p) :
    inner ℝ v w =
      inner ℝ (expOp A (-p.vert) (horizCLM (tangentSpaceCastModel J3 p v)))
          (expOp A (-p.vert) (horizCLM (tangentSpaceCastModel J3 p w))) +
        vertCLM (tangentSpaceCastModel J3 p v) * vertCLM (tangentSpaceCastModel J3 p w) := by
  let a : TangentSpace J3 (1 : SemidirectR2R A) :=
    (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).symm
      (mulLeftLinearPart A (-p.vert) (tangentSpaceCastModel J3 p v))
  let c : TangentSpace J3 (1 : SemidirectR2R A) :=
    (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).symm
      (mulLeftLinearPart A (-p.vert) (tangentSpaceCastModel J3 p w))
  have ha : mulInvariantVectorField a p = v := by
    apply (tangentSpaceCastModel J3 p).injective; rw [tangentSpaceCastModel_mulInvariantVectorField]
    simp only [a, ContinuousLinearEquiv.apply_symm_apply, horizCLM_mulLeftLinearPart,
      vertCLM_mulLeftLinearPart, expOp_apply_neg]
    exact horizEmbedCLM_add_vertEmbedCLM _
  have hc : mulInvariantVectorField c p = w := by
    apply (tangentSpaceCastModel J3 p).injective; rw [tangentSpaceCastModel_mulInvariantVectorField]
    simp only [c, ContinuousLinearEquiv.apply_symm_apply, horizCLM_mulLeftLinearPart,
      vertCLM_mulLeftLinearPart, expOp_apply_neg]
    exact horizEmbedCLM_add_vertEmbedCLM _
  calc
    inner ℝ v w = inner ℝ (mulInvariantVectorField a p) (mulInvariantVectorField c p) := by
      rw [ha, hc]
    _ = inner ℝ a c := inner_mulInvariantVectorField A p a c
    _ = _ := by
      rw [inner_one_apply]
      simp only [a, c, ContinuousLinearEquiv.apply_symm_apply, horizCLM_mulLeftLinearPart,
        vertCLM_mulLeftLinearPart]

/-- Left multiplication on `SemidirectR2R A`, as a group homomorphism into its isometry group. -/
def mulLeftIsom : SemidirectR2R A →* Isom J3 (SemidirectR2R A) :=
  TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)

@[simp] theorem mulLeftIsom_apply (g p : SemidirectR2R A) : mulLeftIsom A g p = g * p :=
  TauCeti.mulLeftIsom_apply (inner_mulInvariantVectorField A) g p

/-- Distinct elements of `SemidirectR2R A` act by distinct isometries. -/
theorem mulLeftIsom_injective : Function.Injective (mulLeftIsom A) := fun _ _ h ↦ by
  simpa using DFunLike.congr_fun h 1

/-- The isometry group of `SemidirectR2R A` acts transitively: `SemidirectR2R A` is homogeneous. -/
instance isPretransitive_isom :
    MulAction.IsPretransitive (Isom J3 (SemidirectR2R A)) (SemidirectR2R A) :=
  TauCeti.isPretransitive_isom_of_inner_mulInvariantVectorField (inner_mulInvariantVectorField A)

/-- `SemidirectR2R A` is complete for the Riemannian distance induced by its left-invariant
metric. -/
theorem completeSpace_ofRiemannianMetric :
    let _ : EMetricSpace (SemidirectR2R A) :=
      have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R A)
      EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R A)
    CompleteSpace (SemidirectR2R A) :=
  TauCeti.completeSpace_ofRiemannianMetric_of_inner_mulInvariantVectorField
    (inner_mulInvariantVectorField A)

/-- Linear isometric identification of `T₁(SemidirectR2R A)` with `EuclideanSpace ℝ (Fin 3)`. -/
def tangentOneIso : TangentSpace J3 (1 : SemidirectR2R A) ≃ₗᵢ[ℝ] E3 where
  toLinearEquiv := (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).toLinearEquiv
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_one_apply,
      inner_eq_horiz_add_vert]; rfl

@[simp] theorem tangentOneIso_apply (v : TangentSpace J3 (1 : SemidirectR2R A)) :
    tangentOneIso A v = tangentSpaceCastModel J3 (1 : SemidirectR2R A) v := (rfl)

/-- Canonical orthonormal basis `(E₁, E₂, E₃)` of `T₁(SemidirectR2R A)`. -/
def stdBasis : OrthonormalBasis (Fin 3) ℝ (TangentSpace J3 (1 : SemidirectR2R A)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map (tangentOneIso A).symm

/-- Embed a horizontal vector `u ∈ ℝ²` into the tangent Lie algebra `T₁(SemidirectR2R A)`. -/
def horizLie (u : E2) : GroupLieAlgebra J3 (SemidirectR2R A) :=
  (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).symm (horizEmbedCLM u)

@[simp] theorem tangentSpaceCastModel_stdBasis (i : Fin 3) :
    tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A i) =
      EuclideanSpace.single i (1 : ℝ) := by
  change (tangentOneIso A) ((tangentOneIso A).symm (EuclideanSpace.basisFun (Fin 3) ℝ i)) = _
  rw [LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.basisFun_apply]

@[simp] theorem tangentSpaceCastModel_horizLie (u : E2) :
    tangentSpaceCastModel J3 (1 : SemidirectR2R A) (horizLie A u) = horizEmbedCLM u := by
  simp [horizLie]

theorem horizCLM_stdBasis_zero :
    horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 0)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [tangentSpaceCastModel_stdBasis]; ext i; fin_cases i <;> simp

theorem horizCLM_stdBasis_one :
    horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 1)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [tangentSpaceCastModel_stdBasis]; ext i; fin_cases i <;> simp

theorem horizCLM_stdBasis_two :
    horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 2)) = 0 := by
  rw [tangentSpaceCastModel_stdBasis]; ext i; fin_cases i <;> simp

theorem vertCLM_stdBasis_zero :
    vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 0)) = 0 := by
  rw [tangentSpaceCastModel_stdBasis]; simp

theorem vertCLM_stdBasis_one :
    vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 1)) = 0 := by
  rw [tangentSpaceCastModel_stdBasis]; simp

theorem vertCLM_stdBasis_two :
    vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 2)) = 1 := by
  rw [tangentSpaceCastModel_stdBasis]; simp

/-- Horizontal embedding of any `u ∈ ℝ²` expanded in the canonical basis `(E₁, E₂)`. -/
theorem horizLie_eq_stdBasis (u : E2) : horizLie A u = u 0 • stdBasis A 0 + u 1 • stdBasis A 1 := by
  apply (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).injective
  rw [tangentSpaceCastModel_horizLie, map_add, map_smul, map_smul,
    tangentSpaceCastModel_stdBasis, tangentSpaceCastModel_stdBasis]
  ext i; fin_cases i <;> simp

end Metric

/-! ### Explicit Lie bracket on `GroupLieAlgebra` -/

section LieBracket

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- Explicit formula for the Lie bracket on the Lie algebra of `SemidirectR2R A`:
`⁅(u₁, τ₁), (u₂, τ₂)⁆ = (τ₁ • A u₂ - τ₂ • A u₁, 0)`. -/
theorem bracket_apply (v w : GroupLieAlgebra J3 (SemidirectR2R A)) :
    ⁅v, w⁆ =
      horizLie A
        (vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) •
            Aop A (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w)) -
          vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w) •
            Aop A (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v))) := by
  let φ := toSemidirectProdRMorphism A
  have hlie := congrArg (SemidirectProdR.ofProd (Aop A)).symm (φ.groupLieAlgebraMap_lie v w)
  have hmap : ∀ u : GroupLieAlgebra J3 (SemidirectR2R A),
      (SemidirectProdR.ofProd (Aop A)).symm (φ.toMonoidHom.groupLieAlgebraMap J3 J2R u) =
        (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) u),
          vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) u)) := fun u ↦ by
    rw [MonoidHom.groupLieAlgebraMap_apply, SemidirectProdR.ofProd_symm_eq]
    exact tangentSpaceCastModel_mfderiv_toSemidirectProdR (1 : SemidirectR2R A) u
  rw [SemidirectProdR.ofProd_symm_bracket, hmap ⁅v, w⁆, hmap v, hmap w] at hlie
  apply (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).injective
  rw [tangentSpaceCastModel_horizLie, ← horizEmbedCLM_add_vertEmbedCLM
    (tangentSpaceCastModel J3 (1 : SemidirectR2R A) ⁅v, w⁆)]
  rw [(Prod.mk.inj hlie).1, (Prod.mk.inj hlie).2, map_zero, add_zero]

@[simp] theorem horizCLM_bracket (v w : GroupLieAlgebra J3 (SemidirectR2R A)) :
    horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) ⁅v, w⁆) =
      vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) •
          Aop A (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w)) -
        vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) w) •
          Aop A (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) := by
  rw [bracket_apply]; simp

theorem vertCLM_bracket (v w : GroupLieAlgebra J3 (SemidirectR2R A)) :
    vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) ⁅v, w⁆) = 0 := by
  rw [bracket_apply]; simp

/-- The horizontal basis vectors `E₁` and `E₂` commute: `⁅E₁, E₂⁆ = 0`. -/
theorem bracket_e0_e1 (A : Matrix (Fin 2) (Fin 2) ℝ) : ⁅stdBasis A 0, stdBasis A 1⁆ = 0 := by
  rw [bracket_apply]; apply (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).injective; simp

/-- `⁅E₃, E₁⁆ = A₀₀ E₁ + A₁₀ E₂`. -/
theorem bracket_e2_e0 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⁅stdBasis A 2, stdBasis A 0⁆ = A 0 0 • stdBasis A 0 + A 1 0 • stdBasis A 1 := by
  rw [bracket_apply]
  simp only [vertCLM_stdBasis_two, vertCLM_stdBasis_zero, one_smul, zero_smul, sub_zero]
  rw [horizLie_eq_stdBasis]; simp

/-- `⁅E₃, E₂⁆ = A₀₁ E₁ + A₁₁ E₂`. -/
theorem bracket_e2_e1 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⁅stdBasis A 2, stdBasis A 1⁆ = A 0 1 • stdBasis A 0 + A 1 1 • stdBasis A 1 := by
  rw [bracket_apply]
  simp only [vertCLM_stdBasis_two, vertCLM_stdBasis_one, one_smul, zero_smul, sub_zero]
  rw [horizLie_eq_stdBasis]; simp

/-- `⁅E₂, E₃⁆ = -A₀₁ E₁ - A₁₁ E₂`. -/
theorem bracket_e1_e2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⁅stdBasis A 1, stdBasis A 2⁆ = -(A 0 1) • stdBasis A 0 - A 1 1 • stdBasis A 1 := by
  rw [← lie_skew, bracket_e2_e1, neg_add, ← neg_smul, ← sub_eq_add_neg]

end LieBracket

/-! ### Explicit conjugation and adjoint representation -/

section AdjointAction

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- Explicit conjugation formula in `SemidirectR2R A`:
`(v, t) * (w, s) * (v, t)⁻¹ = (v + exp(t A) w - exp(s A) v, s)`. -/
theorem conj_eq (p q : SemidirectR2R A) :
    p * q * p⁻¹ =
      mkHorizVert (p.horiz + expOp A p.vert q.horiz - expOp A q.vert p.horiz) q.vert :=
  SemidirectProdR.conj_eq p q

/-- Explicit formula for `Ad_p` on `T₁(SemidirectR2R A)` in model coordinates:
`Ad_{(v, t)} (u, τ) = (exp(t A) u - τ • A v, τ)`. -/
theorem tangentSpaceCastModel_adjointContinuousLinearMap (p : SemidirectR2R A)
    (v : GroupLieAlgebra J3 (SemidirectR2R A)) :
    tangentSpaceCastModel J3 (1 : SemidirectR2R A)
        (TauCeti.Lie.adjointContinuousLinearMap (I := J3) p v) =
      horizEmbedCLM
          (expOp A p.vert (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) -
            vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) • Aop A p.horiz) +
        vertEmbedCLM (vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) := by
  let φ := (toSemidirectProdRMorphism A).toMonoidHom
  have hAd := congrArg (tangentSpaceCastModel J2R (1 : SemidirectProdR (Aop A)))
    (φ.groupLieAlgebraMap_adjointContinuousLinearMap (J := J3) (I := J2R) p v)
  have hmap : ∀ u : GroupLieAlgebra J3 (SemidirectR2R A),
      tangentSpaceCastModel J2R (1 : SemidirectProdR (Aop A)) (φ.groupLieAlgebraMap J3 J2R u) =
        (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) u),
          vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) u)) := fun u ↦ by
    rw [MonoidHom.groupLieAlgebraMap_apply]
    exact tangentSpaceCastModel_mfderiv_toSemidirectProdR (1 : SemidirectR2R A) u
  rw [SemidirectProdR.tangentSpaceCastModel_adjointContinuousLinearMap, hmap, hmap] at hAd
  rw [← horizEmbedCLM_add_vertEmbedCLM
    (tangentSpaceCastModel J3 (1 : SemidirectR2R A)
      (TauCeti.Lie.adjointContinuousLinearMap (I := J3) p v))]
  rw [(Prod.mk.inj hAd).1, (Prod.mk.inj hAd).2]
  rfl

/-- Explicit formula for `tangentAd p` in model coordinates. -/
theorem tangentAd_apply (p : SemidirectR2R A) (v : GroupLieAlgebra J3 (SemidirectR2R A)) :
    tangentSpaceCastModel J3 (1 : SemidirectR2R A) (TauCeti.Lie.tangentAd (I := J3) p v) =
      horizEmbedCLM
          (expOp A p.vert (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) -
            vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) • Aop A p.horiz) +
        vertEmbedCLM (vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) := by
  rw [TauCeti.Lie.tangentAd_apply]; exact tangentSpaceCastModel_adjointContinuousLinearMap p v

theorem horizCLM_tangentAd (p : SemidirectR2R A)
    (v : GroupLieAlgebra J3 (SemidirectR2R A)) :
    horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A)
        (TauCeti.Lie.tangentAd (I := J3) p v)) =
      expOp A p.vert (horizCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v)) -
        vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) • Aop A p.horiz := by
  rw [tangentAd_apply]; simp

theorem vertCLM_tangentAd (p : SemidirectR2R A)
    (v : GroupLieAlgebra J3 (SemidirectR2R A)) :
    vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A)
        (TauCeti.Lie.tangentAd (I := J3) p v)) =
      vertCLM (tangentSpaceCastModel J3 (1 : SemidirectR2R A) v) := by
  rw [tangentAd_apply]; simp

/-- For a horizontal element `g = (v, 0)`, `Ad_g E₃ = E₃ - (A v, 0)`. -/
theorem tangentAd_horiz_e2 (A : Matrix (Fin 2) (Fin 2) ℝ) (v : E2) :
    TauCeti.Lie.tangentAd (I := J3) (mkHorizVert (A := A) v 0) (stdBasis A 2) =
      stdBasis A 2 - horizLie A (Aop A v) := by
  apply (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).injective
  rw [map_sub (tangentSpaceCastModel J3 (1 : SemidirectR2R A)), tangentSpaceCastModel_horizLie,
    tangentAd_apply]
  simp only [horiz_mkHorizVert, vert_mkHorizVert, horizCLM_stdBasis_two, vertCLM_stdBasis_two,
    map_zero, one_smul, zero_sub, map_neg]
  have he2 : vertEmbedCLM (1 : ℝ) =
      tangentSpaceCastModel J3 (1 : SemidirectR2R A) (stdBasis A 2) := by
    rw [tangentSpaceCastModel_stdBasis]; ext i; fin_cases i <;> simp
  rw [he2]; abel

/-- Coordinate form of `tangentAd_horiz_e2` for `g = mk v₀ v₁ 0`. -/
theorem tangentAd_mk_zero_e2 (A : Matrix (Fin 2) (Fin 2) ℝ) (v₀ v₁ : ℝ) :
    TauCeti.Lie.tangentAd (I := J3) (mk (A := A) v₀ v₁ 0) (stdBasis A 2) =
      stdBasis A 2 - horizLie A (Aop A (WithLp.toLp 2 ![v₀, v₁])) := by
  have hmk : mk (A := A) v₀ v₁ 0 = mkHorizVert (WithLp.toLp 2 ![v₀, v₁]) 0 := by
    apply ext_horiz_vert <;> simp
  rw [hmk]; exact tangentAd_horiz_e2 A (WithLp.toLp 2 ![v₀, v₁])

/-- Horizontal elements act trivially by `Ad` on the horizontal subalgebra `ℝ² × {0}`. -/
theorem tangentAd_horiz_apply_horiz (A : Matrix (Fin 2) (Fin 2) ℝ) (v u : E2) :
    TauCeti.Lie.tangentAd (I := J3) (mkHorizVert (A := A) v 0) (horizLie A u) = horizLie A u := by
  apply (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).injective; rw [tangentAd_apply]; simp

/-- Eigenvector invariance under the full adjoint action: if `A u = c • u`, then every element
`g ∈ SemidirectR2R A` scales `(u, 0)` by `exp (g.vert * c)`. -/
theorem tangentAd_eigen_horiz {A : Matrix (Fin 2) (Fin 2) ℝ} {u : E2} {c : ℝ}
    (hu : Aop A u = c • u) (g : SemidirectR2R A) :
    TauCeti.Lie.tangentAd (I := J3) g (horizLie A u) = Real.exp (g.vert * c) • horizLie A u := by
  apply (tangentSpaceCastModel J3 (1 : SemidirectR2R A)).injective
  rw [tangentAd_apply, map_smul, tangentSpaceCastModel_horizLie]
  simp [expOp_apply_of_eigen hu]

end AdjointAction

/-! ### Explicit isometric automorphisms and non-triviality of `Isom(G)₁` -/

section IsometricAutomorphisms

private def orthAutCLM (Q : E2 ≃ₗᵢ[ℝ] E2) (ε : ℝ) : E3 →L[ℝ] E3 :=
  horizEmbedCLM.comp (Q.toContinuousLinearMap.comp horizCLM) + vertEmbedCLM.comp (ε • vertCLM)

private theorem orthAutCLM_apply (Q : E2 ≃ₗᵢ[ℝ] E2) (ε : ℝ) (v : E3) :
    orthAutCLM Q ε v = horizEmbedCLM (Q (horizCLM v)) + vertEmbedCLM (ε * vertCLM v) := by
  change horizEmbedCLM (Q (horizCLM v)) + vertEmbedCLM (ε • vertCLM v) = _; rw [smul_eq_mul]

private theorem orthAutFun_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : E2 ≃ₗᵢ[ℝ] E2) (ε : ℝ) :
    (fun p : SemidirectR2R A ↦ mkHorizVert (A := A) (Q p.horiz) (ε * p.vert)) =
      (toVec A).symm ∘ orthAutCLM Q ε ∘ toVec A := by
  funext p; apply (toVec A).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply, toVec_mkHorizVert,
    orthAutCLM_apply, horizCLM_toVec, vertCLM_toVec]

section OrthAut

variable (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : E2 ≃ₗᵢ[ℝ] E2) (ε : ℝ)
  (hε : ε = 1 ∨ ε = -1) (hQ : ∀ u, Q (Aop A u) = ε • Aop A (Q u))

/-- An orthogonal operator `Q` on `ℝ²` and a sign `ε ∈ {1, -1}` satisfying
`∀ u, Q (A u) = ε • A (Q u)` induce a smooth Riemannian isometry `(v, t) ↦ (Q v, ε * t)` of
`SemidirectR2R A`, which is moreover a group automorphism fixing `1`. -/
def orthAutIsom : Isom J3 (SemidirectR2R A) where
  toFun p := mkHorizVert (Q p.horiz) (ε * p.vert)
  invFun p := mkHorizVert (Q.symm p.horiz) (ε * p.vert)
  left_inv p := by
    apply ext_horiz_vert
    · simp
    · simp only [vert_mkHorizVert, ← mul_assoc]; rcases hε with rfl | rfl <;> simp
  right_inv p := by
    apply ext_horiz_vert
    · simp
    · simp only [vert_mkHorizVert, ← mul_assoc]; rcases hε with rfl | rfl <;> simp
  contMDiff_toFun := by
    change ContMDiff J3 J3 ∞ (fun p : SemidirectR2R A ↦ mkHorizVert (Q p.horiz) (ε * p.vert))
    rw [orthAutFun_eq]
    exact ((contMDiff_toVec_symm A).of_le (by simp)).comp
      ((orthAutCLM Q ε).contDiff.contMDiff.comp ((contMDiff_toVec A).of_le (by simp)))
  contMDiff_invFun := by
    change ContMDiff J3 J3 ∞ (fun p : SemidirectR2R A ↦ mkHorizVert (Q.symm p.horiz) (ε * p.vert))
    rw [orthAutFun_eq]
    exact ((contMDiff_toVec_symm A).of_le (by simp)).comp
      ((orthAutCLM Q.symm ε).contDiff.contMDiff.comp ((contMDiff_toVec A).of_le (by simp)))
  inner_mfderiv' p v w := by
    let Φf : SemidirectR2R A → SemidirectR2R A := fun q ↦ mkHorizVert (Q q.horiz) (ε * q.vert)
    have hderiv : ∀ u : TangentSpace J3 p,
        tangentSpaceCastModel J3 (Φf p) (mfderiv J3 J3 Φf p u) =
          orthAutCLM Q ε (tangentSpaceCastModel J3 p u) := fun u ↦ by
      have hfun : Φf = (toVecDiffeomorph A).symm ∘ (orthAutCLM Q ε ∘ toVecDiffeomorph A) :=
        orthAutFun_eq A Q ε
      have h1 : MDifferentiableAt J3 J3 (toVecDiffeomorph A) p :=
        (toVecDiffeomorph A).contMDiff.mdifferentiable (by simp) p
      have h2 : MDifferentiableAt J3 J3 (orthAutCLM Q ε) (toVecDiffeomorph A p) :=
        (orthAutCLM Q ε).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      have h3 : MDifferentiableAt J3 J3 (toVecDiffeomorph A).symm
          (orthAutCLM Q ε (toVecDiffeomorph A p)) :=
        (toVecDiffeomorph A).symm.contMDiff.mdifferentiable (by simp) _
      have hstep : ∀ g : SemidirectR2R A → SemidirectR2R A,
          g = (toVecDiffeomorph A).symm ∘ (orthAutCLM Q ε ∘ toVecDiffeomorph A) →
          tangentSpaceCastModel J3 (g p) (mfderiv J3 J3 g p u) =
            orthAutCLM Q ε (tangentSpaceCastModel J3 p u) := by
        rintro _ rfl
        rw [mfderiv_comp_apply p h3 (h2.comp p h1) u, mfderiv_comp_apply p h2 h1 u]
        dsimp only [Function.comp_apply]
        have hmid := tangentSpaceCastModel_mfderiv_toVecDiffeomorph_symm (A := A)
          (orthAutCLM Q ε (toVecDiffeomorph A p))
          (mfderiv J3 J3 (orthAutCLM Q ε) (toVecDiffeomorph A p)
            (mfderiv J3 J3 (toVecDiffeomorph A) p u))
        rw [hmid, mfderiv_toVecDiffeomorph, (orthAutCLM Q ε).hasFDerivAt.hasMFDerivAt.mfderiv]
        rfl
      exact hstep Φf hfun
    change inner ℝ (mfderiv J3 J3 Φf p v) (mfderiv J3 J3 Φf p w) = inner ℝ v w
    rw [inner_apply, inner_apply, hderiv v, hderiv w]
    have hhoriz : ∀ u : E3,
        expOp A (-(Φf p).vert) (horizCLM (orthAutCLM Q ε u)) =
          Q (expOp A (-p.vert) (horizCLM u)) := fun u ↦ by
      simp only [Φf, vert_mkHorizVert, orthAutCLM_apply, map_add, horizCLM_horizEmbedCLM,
        horizCLM_vertEmbedCLM, add_zero]
      rw [show -(ε * p.vert) = ε * (-p.vert) by ring]
      exact (expOp_intertwine A Q.toContinuousLinearEquiv ε hQ (-p.vert) (horizCLM u)).symm
    rw [hhoriz, hhoriz, Q.inner_map_map]
    simp only [orthAutCLM_apply, map_add, vertCLM_horizEmbedCLM, vertCLM_vertEmbedCLM, zero_add]
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
    linear_combination
      vertCLM (tangentSpaceCastModel J3 p v) * vertCLM (tangentSpaceCastModel J3 p w) * hε2

@[simp] theorem horiz_orthAutIsom (p : SemidirectR2R A) :
    (orthAutIsom A Q ε hε hQ p).horiz = Q p.horiz := by
  change (mkHorizVert (A := A) (Q p.horiz) (ε * p.vert)).horiz = Q p.horiz; simp

@[simp] theorem vert_orthAutIsom (p : SemidirectR2R A) :
    (orthAutIsom A Q ε hε hQ p).vert = ε * p.vert := by
  change (mkHorizVert (A := A) (Q p.horiz) (ε * p.vert)).vert = ε * p.vert; simp

@[simp] theorem orthAutIsom_one : orthAutIsom A Q ε hε hQ 1 = 1 := by
  apply ext_horiz_vert <;> simp

/-- Every `orthAutIsom` is a group automorphism of `SemidirectR2R A`. -/
theorem orthAutIsom_mul (p q : SemidirectR2R A) :
    orthAutIsom A Q ε hε hQ (p * q) =
      orthAutIsom A Q ε hε hQ p * orthAutIsom A Q ε hε hQ q := by
  apply ext_horiz_vert
  · simp only [horiz_orthAutIsom, horiz_mul, vert_orthAutIsom, map_add]
    have h : Q (expOp A p.vert q.horiz) = expOp A (ε * p.vert) (Q q.horiz) :=
      expOp_intertwine A Q.toContinuousLinearEquiv ε hQ p.vert q.horiz
    rw [h]
  · simp only [vert_orthAutIsom, vert_mul]; ring

end OrthAut

/-- Any non-identity isometry fixing `1` lies outside the range of left translations
`TauCeti.mulLeftIsom`. -/
theorem not_mem_range_mulLeftIsom_of_fix_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    {Φ : Isom J3 (SemidirectR2R A)} (h1 : Φ 1 = 1) (hne : Φ ≠ 1) :
    Φ ∉ (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range := by
  rintro ⟨g, hg⟩
  have hg1 : g = 1 := by simpa [h1] using DFunLike.congr_fun hg 1
  subst hg1; exact hne (by simpa using hg.symm)

private def negEquiv2 : E2 ≃ₗᵢ[ℝ] E2 where
  toLinearEquiv := LinearEquiv.neg ℝ
  norm_map' := norm_neg

private theorem negEquiv2_intertwine (A : Matrix (Fin 2) (Fin 2) ℝ) (u : E2) :
    negEquiv2 (Aop A u) = (1 : ℝ) • Aop A (negEquiv2 u) := by
  change -(Aop A u) = (1 : ℝ) • Aop A (-u); simp

section HorizNeg

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- Horizontal inversion `(x, y, z) ↦ (-x, -y, z)`: an isometric group automorphism of
`SemidirectR2R A` fixing `1`, valid for every `2 × 2` real matrix `A`. -/
def horizNegIsom : Isom J3 (SemidirectR2R A) :=
  orthAutIsom A negEquiv2 1 (Or.inl rfl) (negEquiv2_intertwine A)

@[simp] theorem horiz_horizNegIsom (p : SemidirectR2R A) : (horizNegIsom A p).horiz = -p.horiz :=
  horiz_orthAutIsom A negEquiv2 1 (Or.inl rfl) (negEquiv2_intertwine A) p

@[simp] theorem vert_horizNegIsom (p : SemidirectR2R A) : (horizNegIsom A p).vert = p.vert := by
  rw [horizNegIsom, vert_orthAutIsom, one_mul]

@[simp] theorem x_horizNegIsom (p : SemidirectR2R A) : (horizNegIsom A p).x = -p.x :=
  congrArg (fun u : E2 ↦ u 0) (horiz_horizNegIsom A p)

@[simp] theorem y_horizNegIsom (p : SemidirectR2R A) : (horizNegIsom A p).y = -p.y :=
  congrArg (fun u : E2 ↦ u 1) (horiz_horizNegIsom A p)

@[simp] theorem z_horizNegIsom (p : SemidirectR2R A) : (horizNegIsom A p).z = p.z :=
  vert_horizNegIsom A p

/-- Horizontal inversion acts on coordinates by `(x, y, z) ↦ (-x, -y, z)`. -/
theorem horizNegIsom_apply (p : SemidirectR2R A) : horizNegIsom A p = mk (-p.x) (-p.y) p.z := by
  ext <;> simp

@[simp] theorem horizNegIsom_one : horizNegIsom A 1 = 1 :=
  orthAutIsom_one A negEquiv2 1 (Or.inl rfl) (negEquiv2_intertwine A)

/-- Horizontal inversion is a group automorphism of `SemidirectR2R A`. -/
theorem horizNegIsom_mul (p q : SemidirectR2R A) :
    horizNegIsom A (p * q) = horizNegIsom A p * horizNegIsom A q :=
  orthAutIsom_mul A negEquiv2 1 (Or.inl rfl) (negEquiv2_intertwine A) p q

/-- Horizontal inversion is a nontrivial isometry of `SemidirectR2R A`. -/
theorem horizNegIsom_ne_one : horizNegIsom A ≠ 1 := by
  intro h
  have hx := congrArg SemidirectR2R.x (DFunLike.congr_fun h (mk (A := A) 1 0 0))
  simp only [x_horizNegIsom, x_mk, RiemannianIsometry.one_apply] at hx; norm_num at hx

/-- For every `2 × 2` real matrix `A`, horizontal inversion is not a left translation. -/
theorem horizNegIsom_not_mem_range_mulLeftIsom :
    horizNegIsom A ∉ (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range :=
  not_mem_range_mulLeftIsom_of_fix_one (horizNegIsom_one A) (horizNegIsom_ne_one A)

/-- For every `2 × 2` real matrix `A`, left translations are a proper subgroup of
`Isom(SemidirectR2R A)`: the stabilizer at `1` always contains `horizNegIsom A`. -/
theorem range_mulLeftIsom_ne_top :
    (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range ≠ ⊤ := fun htop ↦
  horizNegIsom_not_mem_range_mulLeftIsom A (by rw [htop]; trivial)

end HorizNeg

private def signFlipEquiv2 (s₀ s₁ : ℝ) (hs₀ : s₀ * s₀ = 1) (hs₁ : s₁ * s₁ = 1) :
    E2 ≃ₗᵢ[ℝ] E2 where
  toLinearEquiv :=
    { toFun := fun u ↦ WithLp.toLp 2 ![s₀ * u 0, s₁ * u 1]
      invFun := fun u ↦ WithLp.toLp 2 ![s₀ * u 0, s₁ * u 1]
      left_inv := fun u ↦ by ext i; fin_cases i <;> simp [← mul_assoc, hs₀, hs₁]
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp [← mul_assoc, hs₀, hs₁]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (s₀ * u 0) ^ 2 + (s₁ * u 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2
    linear_combination u 0 ^ 2 * hs₀ + u 1 ^ 2 * hs₁

private theorem signFlipEquiv2_intertwine (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (s₀ s₁ : ℝ) (hs₀ : s₀ * s₀ = 1) (hs₁ : s₁ * s₁ = 1)
    (u : E2) :
    signFlipEquiv2 s₀ s₁ hs₀ hs₁ (Aop A u) =
      (1 : ℝ) • Aop A (signFlipEquiv2 s₀ s₁ hs₀ hs₁ u) := by
  ext i; fin_cases i
  · change s₀ * Aop A u 0 = (1 : ℝ) • Aop A (signFlipEquiv2 s₀ s₁ hs₀ hs₁ u) 0
    simp [signFlipEquiv2, h01, mul_left_comm]
  · change s₁ * Aop A u 1 = (1 : ℝ) • Aop A (signFlipEquiv2 s₀ s₁ hs₀ hs₁ u) 1
    simp [signFlipEquiv2, h10, mul_left_comm]

section DiagFlip

variable (A : Matrix (Fin 2) (Fin 2) ℝ) (h01 : A 0 1 = 0) (h10 : A 1 0 = 0)

/-- When `A` is diagonal (`A 0 1 = 0`, `A 1 0 = 0`), the reflection `(x, y, z) ↦ (-x, y, z)` is an
isometric group automorphism of `SemidirectR2R A` fixing `1`. -/
def diagFlipXIsom : Isom J3 (SemidirectR2R A) :=
  orthAutIsom A (signFlipEquiv2 (-1) 1 (by norm_num) (by norm_num)) 1 (Or.inl rfl)
    (signFlipEquiv2_intertwine A h01 h10 (-1) 1 (by norm_num) (by norm_num))

/-- When `A` is diagonal (`A 0 1 = 0`, `A 1 0 = 0`), the reflection `(x, y, z) ↦ (x, -y, z)` is an
isometric group automorphism of `SemidirectR2R A` fixing `1`. -/
def diagFlipYIsom : Isom J3 (SemidirectR2R A) :=
  orthAutIsom A (signFlipEquiv2 1 (-1) (by norm_num) (by norm_num)) 1 (Or.inl rfl)
    (signFlipEquiv2_intertwine A h01 h10 1 (-1) (by norm_num) (by norm_num))

@[simp] theorem x_diagFlipXIsom (p : SemidirectR2R A) : (diagFlipXIsom A h01 h10 p).x = -p.x := by
  rw [← horiz_apply_zero, diagFlipXIsom, horiz_orthAutIsom]; simp [signFlipEquiv2]

@[simp] theorem y_diagFlipXIsom (p : SemidirectR2R A) : (diagFlipXIsom A h01 h10 p).y = p.y := by
  rw [← horiz_apply_one, diagFlipXIsom, horiz_orthAutIsom]; simp [signFlipEquiv2]

@[simp] theorem z_diagFlipXIsom (p : SemidirectR2R A) : (diagFlipXIsom A h01 h10 p).z = p.z := by
  rw [← vert_eq_z, diagFlipXIsom, vert_orthAutIsom, one_mul, vert_eq_z]

@[simp] theorem x_diagFlipYIsom (p : SemidirectR2R A) : (diagFlipYIsom A h01 h10 p).x = p.x := by
  rw [← horiz_apply_zero, diagFlipYIsom, horiz_orthAutIsom]; simp [signFlipEquiv2]

@[simp] theorem y_diagFlipYIsom (p : SemidirectR2R A) : (diagFlipYIsom A h01 h10 p).y = -p.y := by
  rw [← horiz_apply_one, diagFlipYIsom, horiz_orthAutIsom]; simp [signFlipEquiv2]

@[simp] theorem z_diagFlipYIsom (p : SemidirectR2R A) : (diagFlipYIsom A h01 h10 p).z = p.z := by
  rw [← vert_eq_z, diagFlipYIsom, vert_orthAutIsom, one_mul, vert_eq_z]

/-- The `x`-axis reflection fixes `1`. -/
theorem diagFlipXIsom_one : diagFlipXIsom A h01 h10 1 = 1 := orthAutIsom_one A _ 1 (Or.inl rfl) _

/-- The `y`-axis reflection fixes `1`. -/
theorem diagFlipYIsom_one : diagFlipYIsom A h01 h10 1 = 1 := orthAutIsom_one A _ 1 (Or.inl rfl) _

/-- The `x`-axis reflection is a group automorphism of `SemidirectR2R A`. -/
theorem diagFlipXIsom_mul (p q : SemidirectR2R A) :
    diagFlipXIsom A h01 h10 (p * q) = diagFlipXIsom A h01 h10 p * diagFlipXIsom A h01 h10 q :=
  orthAutIsom_mul A _ 1 (Or.inl rfl) _ p q

/-- The `y`-axis reflection is a group automorphism of `SemidirectR2R A`. -/
theorem diagFlipYIsom_mul (p q : SemidirectR2R A) :
    diagFlipYIsom A h01 h10 (p * q) = diagFlipYIsom A h01 h10 p * diagFlipYIsom A h01 h10 q :=
  orthAutIsom_mul A _ 1 (Or.inl rfl) _ p q

/-- The `x`-axis reflection is nontrivial. -/
theorem diagFlipXIsom_ne_one : diagFlipXIsom A h01 h10 ≠ 1 := by
  intro h
  have hx := congrArg SemidirectR2R.x (DFunLike.congr_fun h (mk (A := A) 1 0 0))
  simp only [x_diagFlipXIsom, x_mk, RiemannianIsometry.one_apply] at hx; norm_num at hx

/-- The `y`-axis reflection is nontrivial. -/
theorem diagFlipYIsom_ne_one : diagFlipYIsom A h01 h10 ≠ 1 := by
  intro h
  have hy := congrArg SemidirectR2R.y (DFunLike.congr_fun h (mk (A := A) 0 1 0))
  simp only [y_diagFlipYIsom, y_mk, RiemannianIsometry.one_apply] at hy; norm_num at hy

/-- For diagonal `A`, `diagFlipXIsom` does not lie in the range of left translations. -/
theorem diagFlipXIsom_not_mem_range_mulLeftIsom :
    diagFlipXIsom A h01 h10 ∉ (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range :=
  not_mem_range_mulLeftIsom_of_fix_one
    (diagFlipXIsom_one A h01 h10) (diagFlipXIsom_ne_one A h01 h10)

/-- For diagonal `A`, `diagFlipYIsom` does not lie in the range of left translations. -/
theorem diagFlipYIsom_not_mem_range_mulLeftIsom :
    diagFlipYIsom A h01 h10 ∉ (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range :=
  not_mem_range_mulLeftIsom_of_fix_one
    (diagFlipYIsom_one A h01 h10) (diagFlipYIsom_ne_one A h01 h10)

/-- The product of the two coordinate reflections equals horizontal inversion. -/
theorem diagFlipXIsom_mul_diagFlipYIsom :
    diagFlipXIsom A h01 h10 * diagFlipYIsom A h01 h10 = horizNegIsom A := by ext p <;> simp

end DiagFlip

end IsometricAutomorphisms

/-! ### Concrete model witnesses -/

section Witnesses

/-- For `A = 0`, `SemidirectR2R 0` is abelian: the Lie bracket vanishes identically. -/
theorem bracket_zero_matrix (v w : GroupLieAlgebra J3 (SemidirectR2R 0)) : ⁅v, w⁆ = 0 := by
  rw [bracket_apply]
  have hA : Aop (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext u i; fin_cases i <;> simp
  apply (tangentSpaceCastModel J3 (1 : SemidirectR2R 0)).injective; simp [hA]

private theorem solMatrix_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    Matrix.trace A = 0 ∧
      ⁅stdBasis A 2, stdBasis A 0⁆ = stdBasis A 0 ∧
      ⁅stdBasis A 1, stdBasis A 2⁆ = stdBasis A 1 := by
  dsimp only
  refine ⟨by simp [Matrix.trace, Fin.sum_univ_two], ?_, ?_⟩
  · rw [bracket_e2_e0]; simp
  · rw [bracket_e1_e2]; simp

private theorem nonUnimodularDiagonal_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    Matrix.trace A = 3 ∧
      ⁅stdBasis A 2, stdBasis A 0⁆ = (2 : ℝ) • stdBasis A 0 ∧
      ⁅stdBasis A 1, stdBasis A 2⁆ = -stdBasis A 1 ∧
      (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range ≠ ⊤ := by
  dsimp only
  refine ⟨by simp [Matrix.trace, Fin.sum_univ_two]; norm_num, ?_, ?_, range_mulLeftIsom_ne_top _⟩
  · rw [bracket_e2_e0]; simp
  · rw [bracket_e1_e2]; simp

private theorem nonDiagonalShear_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
    A 0 1 = 1 ∧
      ⁅stdBasis A 1, stdBasis A 2⁆ = -stdBasis A 0 ∧
      (TauCeti.mulLeftIsom (inner_mulInvariantVectorField A)).range ≠ ⊤ := by
  dsimp only
  refine ⟨by simp, ?_, range_mulLeftIsom_ne_top _⟩
  rw [bracket_e1_e2]; simp

end Witnesses

end SemidirectR2R

end TauCeti
