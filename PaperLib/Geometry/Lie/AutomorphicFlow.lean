/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SecondKindCoordinates
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Manifold.Instances.GeneralLinearGroup

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Automorphic Flows, Wei--Norman Equations, and Matrix Witnesses

This module develops global automorphic time-reparameterized flows via twisted semidirect
products, the exact product-of-exponentials Wei--Norman linear-ODE bridge, and Banach-algebra
and matrix Lie group specializations on finite-dimensional smooth real Lie groups.

## Main declarations

* `LieGroup.ContMDiffOneParamAut`, `LieGroup.SemidirectGroup`, `LieGroup.automorphicFlow`,
  `LieGroup.contMDiff_automorphicFlow`, `LieGroup.automorphicFlow_zero`,
  `LieGroup.automorphicFlow_cocycle`, `LieGroup.rightLogDeriv_automorphicFlow`,
  `LieGroup.automorphicFlow_inner_eq`: global automorphic flows via semidirect product, cocycle
  identity, non-autonomous ODE, and inner-automorphism reduction.
* `LieGroup.secondKindPrefixProd`, `LieGroup.ad_secondKindPrefixProd_eq_list_prod`,
  `LieGroup.weiNormanMap`, `LieGroup.rightLogDeriv_secondKindExp_comp`,
  `LieGroup.continuous_weiNormanMap`, `LieGroup.weiNormanMapZeroEquiv`,
  `LieGroup.eventually_bijective_weiNormanMap`, `LieGroup.weiNorman_ode_iff`: Wei--Norman operator
  and product-of-exponentials logarithmic derivative equivalence.
* `LieGroup.units_rightLogDeriv_eq`, `LieGroup.units_weiNorman_formula`,
  `LieGroup.existsUnique_units_ode`, `LieGroup.heisenbergUpper3SecondKind`,
  `LieGroup.affGL2AutomorphicFlow`: Banach-algebra units specialization, global linear ODEs on
  `Rˣ`, Heisenberg `U_3(ℝ)` quadrature, and `aff(1) ≤ GL_2(ℝ)` witnesses.

## References

* L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón, *Geometry preserving numerical
  methods for physical systems with finite-dimensional Lie algebras*, arXiv:2308.00820 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle Function Manifold NormedSpace Set TauCeti
open scoped ContDiff LieGroup Manifold NNReal Topology

namespace LieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Twisted Semidirect Products and Global Automorphic Flows -/

section SemidirectDef

/-- Smooth one-parameter group of Lie group automorphisms `(ℝ, +) → Aut(G)`. -/
structure ContMDiffOneParamAut
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] where
  /-- The underlying one-parameter family of group automorphisms. -/
  toFun : ℝ → MulAut G
  /-- Evaluation at time `0` is the identity automorphism. -/
  map_zero' : toFun 0 = 1
  /-- Multiplicativity law `α(s + t) = α(s) * α(t)`. -/
  map_add' : ∀ s t : ℝ, toFun (s + t) = toFun s * toFun t
  /-- Joint smoothness of `(t, g) ↦ α(t)(g)`. -/
  contMDiff_toFun : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × G => toFun p.1 p.2)

instance instCoeFunContMDiffOneParamAut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] :
    CoeFun (ContMDiffOneParamAut I G) (fun _ => ℝ → MulAut G) :=
  ⟨ContMDiffOneParamAut.toFun⟩

@[simp]
theorem ContMDiffOneParamAut.map_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (α : ContMDiffOneParamAut I G) : α 0 = 1 := α.map_zero'

@[simp]
theorem ContMDiffOneParamAut.map_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (α : ContMDiffOneParamAut I G) (s t : ℝ) : α (s + t) = α s * α t := α.map_add' s t

/-- The twisted semidirect product `ℝ ⋊_α G` equipped with
`(t₁, g₁) * (t₂, g₂) = (t₁ + t₂, α t₂ g₁ * g₂)`. -/
@[ext]
structure SemidirectGroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (α : ContMDiffOneParamAut I G) where
  /-- The real time parameter component. -/
  time : ℝ
  /-- The Lie group element component. -/
  elt : G

namespace SemidirectGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (α : ContMDiffOneParamAut I G)

/-- Projection of `SemidirectGroup α` to `ℝ × G`. -/
def toProd {α : ContMDiffOneParamAut I G} (p : SemidirectGroup α) : ℝ × G := (p.time, p.elt)

/-- Defining formula for `SemidirectGroup.toProd`. -/
theorem toProd_def {α : ContMDiffOneParamAut I G} (p : SemidirectGroup α) :
    p.toProd = (p.time, p.elt) := rfl

/-- Evaluation rule for `SemidirectGroup.toProd`. -/
@[simp, grind =]
theorem toProd_apply {α : ContMDiffOneParamAut I G} (t : ℝ) (g : G) :
    (⟨t, g⟩ : SemidirectGroup α).toProd = (t, g) := rfl

instance instGroup : Group (SemidirectGroup α) where
  mul p q := ⟨p.time + q.time, α q.time p.elt * q.elt⟩
  one := ⟨0, 1⟩
  inv p := ⟨-p.time, α (-p.time) p.elt⁻¹⟩
  mul_assoc a b c := by
    apply SemidirectGroup.ext
    · exact add_assoc _ _ _
    · change α c.time (α b.time a.elt * b.elt) * c.elt =
        α (b.time + c.time) a.elt * (α c.time b.elt * c.elt)
      rw [map_mul, ← mul_assoc, ← MulAut.mul_apply, ← α.map_add, add_comm c.time b.time]
  one_mul a := by
    apply SemidirectGroup.ext
    · exact zero_add _
    · change α a.time 1 * a.elt = a.elt
      simp
  mul_one a := by
    apply SemidirectGroup.ext
    · exact add_zero _
    · change α 0 a.elt * 1 = a.elt
      simp
  inv_mul_cancel a := by
    apply SemidirectGroup.ext
    · exact neg_add_cancel _
    · change α a.time (α (-a.time) a.elt⁻¹) * a.elt = 1
      rw [← MulAut.mul_apply, ← α.map_add, add_neg_cancel, ContMDiffOneParamAut.map_zero,
        MulAut.one_apply, inv_mul_cancel]

@[simp] theorem time_one : (1 : SemidirectGroup α).time = 0 := rfl

@[simp] theorem elt_one : (1 : SemidirectGroup α).elt = 1 := rfl

@[simp] theorem time_mul (p q : SemidirectGroup α) : (p * q).time = p.time + q.time := rfl

@[simp] theorem elt_mul (p q : SemidirectGroup α) :
    (p * q).elt = α q.time p.elt * q.elt := rfl

/-- Equivalence `SemidirectGroup α ≃ ℝ × G`. -/
def equivProd : SemidirectGroup α ≃ ℝ × G where
  toFun := toProd
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Defining formula for `SemidirectGroup.equivProd`. -/
theorem equivProd_def (p : SemidirectGroup α) : equivProd α p = (p.time, p.elt) := rfl

/-- Evaluation rule for `SemidirectGroup.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (t : ℝ) (g : G) : equivProd α ⟨t, g⟩ = (t, g) := rfl

instance instTopologicalSpace : TopologicalSpace (SemidirectGroup α) :=
  TopologicalSpace.induced (equivProd α) inferInstance

/-- Homeomorphism `SemidirectGroup α ≃ₜ ℝ × G`. -/
def homeomorphProd : SemidirectGroup α ≃ₜ ℝ × G :=
  { equivProd α with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

/-- Defining formula for `SemidirectGroup.homeomorphProd`. -/
theorem homeomorphProd_def (p : SemidirectGroup α) : homeomorphProd α p = (p.time, p.elt) := rfl

/-- Evaluation rule for `SemidirectGroup.homeomorphProd`. -/
@[simp, grind =]
theorem homeomorphProd_apply (t : ℝ) (g : G) : homeomorphProd α ⟨t, g⟩ = (t, g) := rfl

instance instT2Space [T2Space G] : T2Space (SemidirectGroup α) :=
  (homeomorphProd α).isEmbedding.t2Space

instance instChartedSpace : ChartedSpace (ModelProd ℝ H) (SemidirectGroup α) where
  atlas := (fun c : OpenPartialHomeomorph (ℝ × G) (ModelProd ℝ H) =>
    (homeomorphProd α).toOpenPartialHomeomorph.trans c) '' atlas (ModelProd ℝ H) (ℝ × G)
  chartAt p := (homeomorphProd α).toOpenPartialHomeomorph.trans
    (chartAt (ModelProd ℝ H) ((homeomorphProd α) p))
  mem_chart_source p := by simp [mem_chart_source]
  chart_mem_atlas p := ⟨_, chart_mem_atlas (ModelProd ℝ H) _, rfl⟩

theorem contMDiff_homeomorphProd {n : ℕ∞ω} :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n (homeomorphProd α) := fun p => by
  rw [contMDiffAt_iff]
  refine ⟨(homeomorphProd α).continuous.continuousAt, ?_⟩
  have hid : (fun y : ℝ × E => extChartAt (𝓘(ℝ, ℝ).prod I) (homeomorphProd α p)
      ((homeomorphProd α) ((extChartAt (𝓘(ℝ, ℝ).prod I) p).symm y))) =ᶠ[
        𝓝[range (𝓘(ℝ, ℝ).prod I)] (extChartAt (𝓘(ℝ, ℝ).prod I) p p)] id := by
    have hmem : (extChartAt (𝓘(ℝ, ℝ).prod I) (homeomorphProd α p)).target ∈
        𝓝[range (𝓘(ℝ, ℝ).prod I)] (extChartAt (𝓘(ℝ, ℝ).prod I) p p) :=
      extChartAt_target_mem_nhdsWithin (homeomorphProd α p)
    filter_upwards [hmem] with y hy
    exact (extChartAt (𝓘(ℝ, ℝ).prod I) (homeomorphProd α p)).right_inv hy
  have hp : extChartAt (𝓘(ℝ, ℝ).prod I) p p ∈ range (𝓘(ℝ, ℝ).prod I) := ⟨chartAt _ p p, rfl⟩
  exact contDiffWithinAt_id.congr_of_eventuallyEq hid (hid.eq_of_nhdsWithin hp)

theorem contMDiff_homeomorphProd_symm {n : ℕ∞ω} :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n (homeomorphProd α).symm := fun p => by
  rw [contMDiffAt_iff]
  refine ⟨(homeomorphProd α).symm.continuous.continuousAt, ?_⟩
  have hid : (fun y : ℝ × E => extChartAt (𝓘(ℝ, ℝ).prod I) ((homeomorphProd α).symm p)
      ((homeomorphProd α).symm ((extChartAt (𝓘(ℝ, ℝ).prod I) p).symm y))) =ᶠ[
        𝓝[range (𝓘(ℝ, ℝ).prod I)] (extChartAt (𝓘(ℝ, ℝ).prod I) p p)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin p] with y hy
    exact (extChartAt (𝓘(ℝ, ℝ).prod I) p).right_inv hy
  have hp : extChartAt (𝓘(ℝ, ℝ).prod I) p p ∈ range (𝓘(ℝ, ℝ).prod I) := ⟨chartAt _ p p, rfl⟩
  exact contDiffWithinAt_id.congr_of_eventuallyEq hid (hid.eq_of_nhdsWithin hp)

instance instIsManifold [IsManifold I ∞ G] :
    IsManifold (𝓘(ℝ, ℝ).prod I) ∞ (SemidirectGroup α) where
  compatible := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine (contDiffGroupoid ∞ (𝓘(ℝ, ℝ).prod I)).mem_of_eqOnSource
      (HasGroupoid.compatible hc₁ hc₂) ⟨?_, ?_⟩
    · ext x
      simp
    · intro x _
      change c₂ ((homeomorphProd α) ((homeomorphProd α).symm (c₁.symm x))) = c₂ (c₁.symm x)
      rw [Homeomorph.apply_symm_apply]

instance instLieGroup [LieGroup I ∞ G] :
    LieGroup (𝓘(ℝ, ℝ).prod I) ∞ (SemidirectGroup α) where
  toIsManifold := inferInstance
  contMDiff_mul := by
    let J := 𝓘(ℝ, ℝ).prod I
    have hp1 : ContMDiff (J.prod J) J ∞ (fun pq : SemidirectGroup α × SemidirectGroup α =>
        homeomorphProd α pq.1) :=
      (contMDiff_homeomorphProd α).comp (contMDiff_fst (I := J) (J := J))
    have hp2 : ContMDiff (J.prod J) J ∞ (fun pq : SemidirectGroup α × SemidirectGroup α =>
        homeomorphProd α pq.2) :=
      (contMDiff_homeomorphProd α).comp (contMDiff_snd (I := J) (J := J))
    exact (contMDiff_homeomorphProd_symm α).comp
      (((contMDiff_fst.comp hp1).add (contMDiff_fst.comp hp2)).prodMk
        ((α.contMDiff_toFun.comp ((contMDiff_fst.comp hp2).prodMk (contMDiff_snd.comp hp1))).mul
          (contMDiff_snd.comp hp2)))
  contMDiff_inv := by
    have hp := contMDiff_homeomorphProd α (n := ∞)
    have ht := (contMDiff_fst.comp hp).neg
    exact (contMDiff_homeomorphProd_symm α).comp
      (ht.prodMk (α.contMDiff_toFun.comp (ht.prodMk (contMDiff_snd.comp hp).inv)))

theorem hasMFDerivAt_homeomorphProd (p : SemidirectGroup α) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (homeomorphProd α) p
      (ContinuousLinearMap.id ℝ (ℝ × E)) := by
  have heq : writtenInExtChartAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) p (homeomorphProd α) =ᶠ[
      𝓝[range (𝓘(ℝ, ℝ).prod I)] (extChartAt (𝓘(ℝ, ℝ).prod I) p p)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (homeomorphProd α p)] with y hy
    exact (extChartAt (𝓘(ℝ, ℝ).prod I) (homeomorphProd α p)).right_inv hy
  refine ⟨(homeomorphProd α).continuous.continuousAt, ?_⟩
  have hp : extChartAt (𝓘(ℝ, ℝ).prod I) p p ∈ range (𝓘(ℝ, ℝ).prod I) := ⟨chartAt _ p p, rfl⟩
  exact ((hasFDerivAt_id (𝕜 := ℝ) (extChartAt (𝓘(ℝ, ℝ).prod I) p p)).hasFDerivWithinAt
    ).congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hp)

end SemidirectGroup

end SemidirectDef

section AutomorphicFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The global automorphic flow `automorphicFlow α v t : G`, defined as the `G`-component of
the one-parameter subgroup `t ↦ exp_{ℝ ⋊_α G}(t • (1, v))`. -/
def automorphicFlow (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) (t : ℝ) : G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let V : GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α) := ((1 : ℝ), (v : E))
  (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) (t • V)).elt

/-- Defining formula for `automorphicFlow`. -/
theorem automorphicFlow_def (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    automorphicFlow (I := I) α v t =
      (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α)
        (t • (((1 : ℝ), (v : E)) :
          GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α)))).elt := rfl

/-- Evaluation rule for `automorphicFlow`. -/
theorem automorphicFlow_apply (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    automorphicFlow (I := I) α v t =
      (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α)
        (t • (((1 : ℝ), (v : E)) :
          GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α)))).elt := rfl

private theorem hasMFDerivAt_semidirectExp_prod (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let V : GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α) := ((1 : ℝ), (v : E))
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I)
      (fun r : ℝ => SemidirectGroup.homeomorphProd α
        (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) (r • V))) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (v : E))) := by
  intro _ V
  have hcurve := hasMFDerivAt_mulInvariantExp_smul_zero
    (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) V
  have hhp : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (SemidirectGroup.homeomorphProd α)
      (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) ((0 : ℝ) • V))
      (ContinuousLinearMap.id ℝ (ℝ × E)) := by
    rw [zero_smul, mulInvariantExp_zero]
    exact SemidirectGroup.hasMFDerivAt_homeomorphProd (I := I) α (1 : SemidirectGroup α)
  exact (HasMFDerivAt.comp 0 hhp hcurve).congr_mfderiv (ContinuousLinearMap.id_comp _)

private theorem automorphicFlow_time_eq (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α)
      (t • (((1 : ℝ), (v : E)) :
        GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α)))).time = t := by
  intro _
  let V : GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α) := ((1 : ℝ), (v : E))
  let s : ℝ → ℝ := fun r =>
    (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) (r • V)).time
  have hs_add : ∀ a b : ℝ, s (a + b) = s a + s b := fun a b => by
    dsimp only [s]; rw [mulInvariantExp_add_smul]; rfl
  have hs_zero : s 0 = 0 := by
    dsimp only [s]
    rw [show (0 : ℝ) • V = 0 from zero_smul _ V, mulInvariantExp_zero]
    rfl
  have hs_deriv0 : HasDerivAt s 1 0 := by
    have hfst := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I)
      (x := SemidirectGroup.homeomorphProd α
        (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) ((0 : ℝ) • V))))
    have hcomp := HasMFDerivAt.comp 0 hfst (hasMFDerivAt_semidirectExp_prod α v)
    have hcomp1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s 0 (1 : ℝ →L[ℝ] ℝ) := by
      refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
      change ((1 : ℝ →L[ℝ] ℝ) r • ((1 : ℝ), (v : E))).1 = (1 : ℝ →L[ℝ] ℝ) r
      simp [one_apply_eq_self]
    exact (hasDerivAt_iff_hasFDerivAt (f := s) (f' := 1) (x := 0)).mpr
      (hcomp1.hasFDerivAt.congr_fderiv (by ext; simp))
  have hs_deriv : ∀ a : ℝ, HasDerivAt s 1 a := fun a => by
    have hd : HasDerivAt (fun r => s (a + r)) 1 0 := by
      rw [show (fun r => s (a + r)) = fun r => s a + s r from funext (hs_add a)]
      simpa using hs_deriv0.const_add (s a)
    convert hd.comp_of_eq a ((hasDerivAt_id' a).sub_const a) (sub_self a).symm using 1
    · funext r; simp
    · exact (mul_one (1 : ℝ)).symm
  have hconst := is_const_of_deriv_eq_zero
    (fun r => ((hs_deriv r).sub (hasDerivAt_id' r)).differentiableAt)
    (fun r => by simp [((hs_deriv r).sub (hasDerivAt_id' r)).deriv]) t 0
  have hst : s t - t = 0 := by simpa [hs_zero] using hconst
  change s t = t
  linarith

/-- Smoothness of `automorphicFlow` in time `t`. -/
theorem contMDiff_automorphicFlow (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (automorphicFlow (I := I) α v) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let V : GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α) := ((1 : ℝ), (v : E))
  exact (contMDiff_snd.comp (SemidirectGroup.contMDiff_homeomorphProd α)).comp
    (contMDiff_mulInvariantExp_smul (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) V)

/-- Initial value `automorphicFlow α v 0 = 1`. -/
@[simp]
theorem automorphicFlow_zero (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) :
    automorphicFlow (I := I) α v 0 = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [automorphicFlow_apply]
  have h0 : (0 : ℝ) • (((1 : ℝ), (v : E)) :
      GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α)) = 0 := zero_smul _ _
  exact (congrArg (fun x =>
      (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) x).elt) h0).trans
    (congrArg SemidirectGroup.elt
      (mulInvariantExp_zero (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α)))

/-- **Automorphic cocycle identity:** `γ(t + s) = α_t(γ(s)) * γ(t)`. -/
theorem automorphicFlow_cocycle (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) (t s : ℝ) :
    automorphicFlow (I := I) α v (t + s) =
      α t (automorphicFlow (I := I) α v s) * automorphicFlow (I := I) α v t := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let V : GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α) := ((1 : ℝ), (v : E))
  have hm := congrArg SemidirectGroup.elt
    (mulInvariantExp_add_smul (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) V s t)
  rw [add_comm s t] at hm
  have htime : (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) (t • V)).time = t :=
    automorphicFlow_time_eq α v t
  rw [SemidirectGroup.elt_mul, htime] at hm
  dsimp only [V] at hm
  rw [automorphicFlow_apply, automorphicFlow_apply, automorphicFlow_apply]
  exact hm

/-- **Automorphic differential equation:** `δ^R(γ)_t = d(α_t)_1(v)`. -/
theorem rightLogDeriv_automorphicFlow (α : ContMDiffOneParamAut I G) [CompleteSpace E]
    (v : GroupLieAlgebra I G) (t : ℝ) :
    rightLogDeriv (I := I) (automorphicFlow (I := I) α v) t = mfderiv I I (α t) 1 v := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let γ := automorphicFlow (I := I) α v
  have hγ0_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    let V : GroupLieAlgebra (𝓘(ℝ, ℝ).prod I) (SemidirectGroup α) := ((1 : ℝ), (v : E))
    have hsnd := hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I)
      (x := SemidirectGroup.homeomorphProd α
        (mulInvariantExp (I := 𝓘(ℝ, ℝ).prod I) (G := SemidirectGroup α) ((0 : ℝ) • V)))
    have hcomp := HasMFDerivAt.comp 0 hsnd (hasMFDerivAt_semidirectExp_prod α v)
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    change ((1 : ℝ →L[ℝ] ℝ) r • ((1 : ℝ), (v : E))).2 = (1 : ℝ →L[ℝ] ℝ) r • (v : E)
    rfl
  have hshift : (fun s => γ (t + s) * (γ t)⁻¹) = fun s => α t (γ s) := funext fun s => by
    change automorphicFlow (I := I) α v (t + s) * (automorphicFlow (I := I) α v t)⁻¹ = _
    rw [automorphicFlow_cocycle, mul_inv_cancel_right]
  have hγ0 : γ 0 = 1 := automorphicFlow_zero (I := I) α v
  have hα_diff : MDifferentiableAt I I (α t) (γ 0) := by
    rw [hγ0]
    exact (α.contMDiff_toFun.comp
      ((contMDiff_const (c := t)).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hR_diff : MDifferentiableAt I I (fun x : G => x * (γ t)⁻¹) (γ (t + 0)) := by
    rw [add_zero]
    exact (contMDiff_mul_right (I := I) (n := ∞) (a := (γ t)⁻¹)).mdifferentiableAt (by simp)
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + 0) := by
    rw [add_zero]; exact (contMDiff_automorphicFlow α v).mdifferentiableAt (by simp)
  have hadd_t : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => t + s) 0 (ContinuousLinearMap.id ℝ ℝ) := by
    refine ((hasDerivAt_id' (0 : ℝ)).const_add t).hasFDerivAt.hasMFDerivAt.congr_mfderiv ?_
    ext; simp
  have hγ_add := HasMFDerivAt.comp 0 hγ_diff.hasMFDerivAt hadd_t
  have hleft : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => α t (γ s)) 0
      ((mfderiv I I (fun x : G => x * (γ t)⁻¹) (γ (t + 0))).comp
        ((mfderiv 𝓘(ℝ, ℝ) I γ (t + 0)).comp (ContinuousLinearMap.id ℝ ℝ))) := by
    rw [← hshift]; exact HasMFDerivAt.comp 0 hR_diff.hasMFDerivAt hγ_add
  have hright := HasMFDerivAt.comp 0 hα_diff.hasMFDerivAt hγ0_deriv
  have heq := hleft.mfderiv.symm.trans hright.mfderiv
  have heq1 := DFunLike.congr_fun heq
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ))
  have hL_eq : ∀ s₀ : ℝ, s₀ = t →
      ((mfderiv I I (fun x : G => x * (γ t)⁻¹) (γ s₀))
        (((mfderiv 𝓘(ℝ, ℝ) I γ s₀).comp (ContinuousLinearMap.id ℝ ℝ))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ))) : E) =
      (rightLogDeriv (I := I) γ t : E) := by
    rintro s₀ rfl
    rw [rightLogDeriv_apply]; rfl
  have hR_eq : ∀ g₀ : G, g₀ = 1 →
      ((mfderiv I I (α t) g₀)
        (((1 : ℝ →L[ℝ] ℝ).smulRight v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ))) : E) =
      (mfderiv I I (α t) 1 v : E) := by
    rintro g₀ rfl
    change (mfderiv I I (α t) 1 (((1 : ℝ →L[ℝ] ℝ) 1) • v) : E) = _
    rw [one_apply_eq_self, one_smul]
  have heqE := congrArg (fun z : TangentSpace I ((α t) (γ 0)) => (z : E)) heq1
  exact (tangentSpaceCastModel I (1 : G)).injective
    ((hL_eq (t + 0) (add_zero t)).symm.trans (heqE.trans (hR_eq (γ 0) hγ0)))

/-- **Reduction for inner automorphisms:** if `α_t(g) = exp(t d) * g * exp(t d)⁻¹`, then
`automorphicFlow α v t = exp(t d) * exp(t (v - d))`. -/
theorem automorphicFlow_inner_eq [CompleteSpace E] (d v : GroupLieAlgebra I G) (t : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let α : ContMDiffOneParamAut I G :=
      { toFun := fun s => MulAut.conj (mulInvariantExp (I := I) (G := G) (s • d))
        map_zero' := by simp
        map_add' := fun s₁ s₂ => by
          ext g; simp [mulInvariantExp_add_smul, MulAut.conj_apply, mul_assoc]
        contMDiff_toFun := by
          have he : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
              (fun p : ℝ × G => mulInvariantExp (I := I) (G := G) (p.1 • d)) :=
            (contMDiff_mulInvariantExp_smul (I := I) (G := G) d).comp contMDiff_fst
          exact (he.mul contMDiff_snd).mul he.inv }
    automorphicFlow (I := I) α v t =
      mulInvariantExp (I := I) (G := G) (t • d) *
        mulInvariantExp (I := I) (G := G) (t • (v - d)) := by
  intro _ α
  let γ := automorphicFlow (I := I) α v
  let β : ℝ → G := fun s =>
    mulInvariantExp (I := I) (G := G) (s • d) *
      mulInvariantExp (I := I) (G := G) (s • (v - d))
  have hγ_mdiff : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := fun s =>
    (contMDiff_automorphicFlow α v).mdifferentiableAt (by simp)
  have hβ_mdiff : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) I β s := fun s =>
    ((contMDiff_mulInvariantExp_smul (I := I) (G := G) d).mul
      (contMDiff_mulInvariantExp_smul (I := I) (G := G) (v - d))).mdifferentiableAt (by simp)
  have hcomm_d : ∀ s : ℝ,
      TauCeti.Lie.adjointContinuousLinearMap (I := I)
        (mulInvariantExp (I := I) (G := G) (s • d)) d = d := fun s => by
    have hfun : (fun r : ℝ =>
        (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
          (mulInvariantExp (I := I) (G := G) (s • d)))
          (mulInvariantExp (I := I) (G := G) (r • d))) =
        fun r : ℝ => mulInvariantExp (I := I) (G := G) (r • d) := funext fun r => by
      simp only [TauCeti.Lie.conjDiffeomorph_apply, ← mulInvariantExp_neg, ← neg_smul,
        ← mulInvariantExp_add_smul]
      rw [show s + r + -s = r by ring]
    have hC : MDifferentiableAt I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
        (mulInvariantExp (I := I) (G := G) (s • d)))
        (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • d)) := by
      rw [show (0 : ℝ) • d = 0 from zero_smul _ d, mulInvariantExp_zero]
      exact (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) _).contMDiff.mdifferentiable (by simp) 1
    have hd1 := HasMFDerivAt.comp 0 hC.hasMFDerivAt
      (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) d)
    have hfun' : (⇑(TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
          (mulInvariantExp (I := I) (G := G) (s • d))) ∘
        fun r : ℝ => mulInvariantExp (I := I) (G := G) (r • d)) =
        fun r : ℝ => mulInvariantExp (I := I) (G := G) (r • d) := hfun
    rw [hfun'] at hd1
    have huniq := hd1.mfderiv.symm.trans
      (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) d).mfderiv
    have h1 := DFunLike.congr_fun huniq
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ))
    have h1E := congrArg
      (fun z : TangentSpace I (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • d)) => (z : E)) h1
    have hv1 : (((1 : ℝ →L[ℝ] ℝ).smulRight d)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ)) : E) =
        (tangentSpaceCastModel I (1 : G) d : E) := by
      change ((1 : ℝ →L[ℝ] ℝ) 1) • (d : E) = (d : E)
      rw [one_apply_eq_self, one_smul]
    have hconj0 : ∀ g₀ : G, g₀ = 1 →
        ((mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
          (mulInvariantExp (I := I) (G := G) (s • d))) g₀)
          (((1 : ℝ →L[ℝ] ℝ).smulRight d)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ))) : E) =
        ((mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
          (mulInvariantExp (I := I) (G := G) (s • d))) 1) d : E) := by
      rintro g₀ rfl
      change (mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
          (mulInvariantExp (I := I) (G := G) (s • d))) 1
          (((1 : ℝ →L[ℝ] ℝ) 1) • d) : E) = _
      rw [one_apply_eq_self, one_smul]
    have hm0 : mulInvariantExp (I := I) (G := G) ((0 : ℝ) • d) = 1 := by
      rw [zero_smul, mulInvariantExp_zero]
    rw [TauCeti.Lie.adjointContinuousLinearMap_apply]
    exact (tangentSpaceCastModel I (1 : G)).injective
      ((hconj0 (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • d)) hm0).symm.trans (h1E.trans hv1))
  have hlog : ∀ s : ℝ, rightLogDeriv (I := I) γ s = rightLogDeriv (I := I) β s := fun s => by
    rw [rightLogDeriv_automorphicFlow]
    have hα_eq : (α s : G → G) =
        TauCeti.Lie.conjDiffeomorph (I := I) (n := 1)
          (mulInvariantExp (I := I) (G := G) (s • d)) := funext fun g => by
      simp [α, TauCeti.Lie.conjDiffeomorph_apply, MulAut.conj_apply]
    rw [hα_eq, ← TauCeti.Lie.adjointContinuousLinearMap_apply]
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I
        (fun r => mulInvariantExp (I := I) (G := G) (r • d)) s :=
      (contMDiff_mulInvariantExp_smul (I := I) (G := G) d).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I
        (fun r => mulInvariantExp (I := I) (G := G) (r • (v - d))) s :=
      (contMDiff_mulInvariantExp_smul (I := I) (G := G) (v - d)).mdifferentiableAt (by simp)
    rw [rightLogDeriv_mul h1 h2, rightLogDeriv_mulInvariantExp d (hasDerivAt_id' s),
      rightLogDeriv_mulInvariantExp (v - d) (hasDerivAt_id' s)]
    simp only [one_smul, map_sub, hcomm_d s, add_sub_cancel]
  have hγ0 : γ 0 = 1 := automorphicFlow_zero (I := I) α v
  have hβ0 : β 0 = 1 := by
    change mulInvariantExp (I := I) (G := G) ((0 : ℝ) • d) *
        mulInvariantExp (I := I) (G := G) ((0 : ℝ) • (v - d)) = 1
    rw [show (0 : ℝ) • d = 0 from zero_smul _ d, show (0 : ℝ) • (v - d) = 0 from zero_smul _ _,
      mulInvariantExp_zero, mul_one]
  exact eq_of_rightLogDeriv_eq (I := I) hγ_mdiff hβ_mdiff hlog (t₀ := 0) (hγ0.trans hβ0.symm) t

end AutomorphicFlow

/-! ### 2. Exact Product-of-Exponentials Logarithmic Derivative and Wei--Norman Bridge -/

section WeiNorman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- The prefix group product `∏_{j < i} lieExp (c j • X j)` for `i : Fin k`. -/
def secondKindPrefixProd {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (c : Fin k → ℝ) (i : Fin k) : G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  (List.ofFn fun j : Fin i.val =>
    lieExp (I := I) (G := G)
      (c ⟨j.val, lt_trans j.isLt i.isLt⟩ • X ⟨j.val, lt_trans j.isLt i.isLt⟩)).prod

/-- Defining formula for `secondKindPrefixProd`. -/
theorem secondKindPrefixProd_def {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (c : Fin k → ℝ) (i : Fin k) :
    secondKindPrefixProd (I := I) (G := G) X c i =
      let _ : T2Space G := I.t2Space_of_lieGroup ∞
      (List.ofFn fun j : Fin i.val =>
        lieExp (I := I) (G := G)
          (c ⟨j.val, lt_trans j.isLt i.isLt⟩ • X ⟨j.val, lt_trans j.isLt i.isLt⟩)).prod := rfl

/-- Evaluation rule for `secondKindPrefixProd`. -/
theorem secondKindPrefixProd_apply {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (c : Fin k → ℝ) (i : Fin k) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindPrefixProd (I := I) (G := G) X c i =
      (List.ofFn fun j : Fin i.val =>
        lieExp (I := I) (G := G)
          (c ⟨j.val, lt_trans j.isLt i.isLt⟩ • X ⟨j.val, lt_trans j.isLt i.isLt⟩)).prod := rfl

@[simp]
theorem secondKindPrefixProd_zero_idx {k : ℕ} (X : Fin (k + 1) → LeftInvariantDerivation I G)
    (c : Fin (k + 1) → ℝ) :
    secondKindPrefixProd (I := I) (G := G) X c 0 = 1 := by simp [secondKindPrefixProd_apply]

theorem secondKindPrefixProd_succ {k : ℕ} (X : Fin (k + 1) → LeftInvariantDerivation I G)
    (c : Fin (k + 1) → ℝ) (i : Fin k) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindPrefixProd (I := I) (G := G) X c i.succ =
      lieExp (I := I) (G := G) (c 0 • X 0) *
        secondKindPrefixProd (I := I) (G := G) (X ∘ Fin.succ) (c ∘ Fin.succ) i := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  simp only [secondKindPrefixProd_apply, Fin.val_succ, List.ofFn_succ, List.prod_cons,
    Function.comp_apply]; rfl

@[simp]
theorem secondKindPrefixProd_zero_coord {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (i : Fin k) :
    secondKindPrefixProd (I := I) (G := G) X 0 i = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [secondKindPrefixProd_apply]
  have hfun : (fun j : Fin i.val =>
      lieExp (I := I) (G := G)
        ((0 : Fin k → ℝ) ⟨j.val, lt_trans j.isLt i.isLt⟩ •
          X ⟨j.val, lt_trans j.isLt i.isLt⟩)) = fun _ => (1 : G) := funext fun _ => by simp
  rw [hfun]; simp

private theorem Ad_list_prod {L : List G} :
    TauCeti.Lie.Ad (I := I) L.prod =
      (L.map (TauCeti.Lie.Ad (I := I))).foldr (fun a b => b.trans a) LieEquiv.refl := by
  induction L with
  | nil => simp; rfl
  | cons g gs ih =>
    simp only [List.prod_cons, List.map_cons, List.foldr_cons, map_mul, ih]
    rfl

/-- Ordered product of adjoint automorphisms `∏_{j < i} Ad_{exp(c_j X_j)}` equals
`Ad_{secondKindPrefixProd X c i}`. -/
theorem ad_secondKindPrefixProd_eq_list_prod {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (c : Fin k → ℝ) (i : Fin k) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    TauCeti.Lie.Ad (I := I) (secondKindPrefixProd (I := I) (G := G) X c i) =
      (List.ofFn fun j : Fin i.val =>
        TauCeti.Lie.Ad (I := I) (lieExp (I := I) (G := G)
          (c ⟨j.val, lt_trans j.isLt i.isLt⟩ • X ⟨j.val, lt_trans j.isLt i.isLt⟩))).foldr
        (fun a b => b.trans a) LieEquiv.refl := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [secondKindPrefixProd_apply, Ad_list_prod, List.map_ofFn]; rfl

/-- The Wei--Norman operator `Ξ_X(c) : (Fin k → ℝ) →L[ℝ] GroupLieAlgebra I G`, sending `v` to
`∑ i, v i • Ad_{P_{X, i}(c)}(X_i)`. -/
def weiNormanMap {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) (c : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] GroupLieAlgebra I G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let eDer := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  ∑ i : Fin k,
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ => ℝ) i).smulRight
      (TauCeti.Lie.adjointContinuousLinearMap (I := I)
        (secondKindPrefixProd (I := I) (G := G) X c i) (eDer (X i))))

/-- Defining formula for `weiNormanMap`. -/
theorem weiNormanMap_def {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (c v : Fin k → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    weiNormanMap (I := I) (G := G) X c v =
      ∑ i : Fin k, v i •
        TauCeti.Lie.adjointContinuousLinearMap (I := I)
          (secondKindPrefixProd (I := I) (G := G) X c i)
          (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint (X i)) := by
  simp [weiNormanMap]; rfl

/-- Evaluation rule for `weiNormanMap`. -/
theorem weiNormanMap_apply {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (c v : Fin k → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    weiNormanMap (I := I) (G := G) X c v =
      ∑ i : Fin k, v i •
        TauCeti.Lie.adjointContinuousLinearMap (I := I)
          (secondKindPrefixProd (I := I) (G := G) X c i)
          (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint (X i)) :=
  weiNormanMap_def X c v

/-- **Exact product-of-exponentials logarithmic derivative (Wei--Norman formula):**
for `g(s) = ∏ i, exp(c i s • X i)`, `δ^R(g)_t = Ξ_X(c(t))(c'(t))`. -/
theorem rightLogDeriv_secondKindExp_comp {k : ℕ}
    (X : Fin k → LeftInvariantDerivation I G) (c : Fin k → ℝ → ℝ) (c' : Fin k → ℝ) (t : ℝ)
    (hc : ∀ i : Fin k, HasDerivAt (c i) (c' i) t) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    rightLogDeriv (I := I) (fun s => secondKindExp (I := I) (G := G) X (fun i => c i s)) t =
      weiNormanMap (I := I) (G := G) X (fun i => c i t) c' := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let eDer := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  induction k with
  | zero =>
    simp only [weiNormanMap_apply, Finset.univ_eq_empty, Finset.sum_empty]
    rw [show (fun s => secondKindExp (I := I) (G := G) X (fun i => c i s)) =
        fun _ => (1 : G) from funext fun _ => secondKindExp_zero_dim X _, rightLogDeriv_const]
  | succ k ih =>
    let u : ℝ → G := fun s => lieExp (I := I) (G := G) (c 0 s • X 0)
    let h : ℝ → G := fun s =>
      secondKindExp (I := I) (G := G) (X ∘ Fin.succ) (fun i => c i.succ s)
    have hsplit : (fun s => secondKindExp (I := I) (G := G) X (fun i => c i s)) =
        fun s => u s * h s := funext fun s => secondKindExp_succ X (fun i => c i s)
    have hu_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I u t :=
      ((contMDiff_lieExp (I := I) (G := G)).mdifferentiableAt (by simp)).comp t
        ((hc 0).differentiableAt.smul_const (X 0)).mdifferentiableAt
    have hh_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I h t :=
      ((contMDiff_secondKindExp (I := I) (G := G) (X ∘ Fin.succ)).mdifferentiableAt
        (by simp)).comp t
        (differentiableAt_pi.mpr fun i : Fin k => (hc i.succ).differentiableAt).mdifferentiableAt
    rw [hsplit, rightLogDeriv_mul hu_diff hh_diff]
    have hu_log : rightLogDeriv (I := I) u t = c' 0 • eDer (X 0) := by
      rw [show u = fun s => mulInvariantExp (I := I) (G := G) (c 0 s • eDer (X 0)) from
        funext fun s => by simp only [u, lieExp_eq_mulInvariantExp, map_smul, eDer]]
      exact rightLogDeriv_mulInvariantExp (I := I) (eDer (X 0)) (hc 0)
    have hh_log := ih (X ∘ Fin.succ) (fun i => c i.succ) (fun i => c' i.succ)
      (fun i => hc i.succ)
    rw [hu_log, hh_log, weiNormanMap_apply, weiNormanMap_apply, Fin.sum_univ_succ]
    simp only [secondKindPrefixProd_zero_idx, TauCeti.Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply, map_sum, map_smul, Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun (i : Fin k) _ => ?_
    congr 1
    rw [secondKindPrefixProd_succ, TauCeti.Lie.adjointContinuousLinearMap_mul,
      ContinuousLinearMap.comp_apply]; rfl

/-- At `c = 0`, the Wei--Norman operator is `v ↦ ∑ i, v i • X i`. -/
@[simp]
theorem weiNormanMap_zero {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (v : Fin k → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    weiNormanMap (I := I) (G := G) X 0 v =
      ∑ i : Fin k, v i •
        leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (X i) := by simp [weiNormanMap_apply]

private theorem continuous_list_prod_ofFn {α : Type*} [TopologicalSpace α]
    [ContinuousMul G] {m : ℕ} (f : Fin m → α → G) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun x => (List.ofFn fun j => f j x).prod) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih (fun j => f j.succ) fun j => hf j.succ)

/-- Continuity of `c ↦ weiNormanMap X c` into bounded linear operators. -/
theorem continuous_weiNormanMap {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) :
    Continuous (weiNormanMap (I := I) (G := G) X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContinuousMul G := ⟨(contMDiff_mul I ∞).continuous⟩
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hprefix : ∀ i : Fin k, Continuous (fun c : Fin k → ℝ =>
      secondKindPrefixProd (I := I) (G := G) X c i) := fun i => by
    simp only [secondKindPrefixProd_apply]
    exact continuous_list_prod_ofFn
      (fun j (c : Fin k → ℝ) => lieExp (I := I) (G := G)
        (c ⟨j.val, lt_trans j.isLt i.isLt⟩ • X ⟨j.val, lt_trans j.isLt i.isLt⟩))
      (fun j => (contMDiff_lieExp (I := I) (G := G)).continuous.comp
        ((continuous_apply (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin k)).smul continuous_const))
  have had : ∀ (Y : LeftInvariantDerivation I G), Continuous (fun g : G =>
      TauCeti.Lie.adjointContinuousLinearMap (I := I) g
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint Y)) := fun Y => by
    have hAd : Continuous (fun g : G => TauCeti.Lie.Ad (I := I) g Y) :=
      (TauCeti.Lie.contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hlin := (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toContinuousLinearEquiv.continuous.comp hAd
    refine hlin.congr fun g => ?_
    change leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (TauCeti.Lie.Ad (I := I) g Y) = _
    rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, TauCeti.Lie.tangentAd_apply]
    congr 1
    exact leftInvariantDerivationLieEquivGroupLieAlgebra_apply _ Y
  let term : Fin k → (Fin k → ℝ) → ((Fin k → ℝ) →L[ℝ] E) := fun i c =>
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ => ℝ) i).smulRight
      (TauCeti.Lie.adjointContinuousLinearMap (I := I)
        (secondKindPrefixProd (I := I) (G := G) X c i)
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (X i))))
  have hterm : ∀ i : Fin k, Continuous (term i) := fun i =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Fin k → ℝ) E
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ => ℝ) i)).continuous.comp
      ((had (X i)).comp (hprefix i))
  change Continuous (fun c => ∑ i ∈ (Finset.univ : Finset (Fin k)), term i c)
  exact Finset.univ.induction_on (by simp [continuous_const]) fun i s his ih => by
    convert (hterm i).add ih using 1
    funext c; simp [Finset.sum_insert his]

/-- For a basis `B`, `weiNormanMap B 0` as a continuous linear equivalence. -/
def weiNormanMapZeroEquiv {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) :
    (Fin k → ℝ) ≃L[ℝ] GroupLieAlgebra I G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  B.equivFun.symm.toContinuousLinearEquiv.trans
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toContinuousLinearEquiv

/-- Defining formula for `weiNormanMapZeroEquiv`. -/
theorem weiNormanMapZeroEquiv_def {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) (v : Fin k → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    weiNormanMapZeroEquiv (I := I) (G := G) B v = weiNormanMap (I := I) (G := G) B 0 v := by
  simp [weiNormanMapZeroEquiv, Module.Basis.equivFun_symm_apply]

/-- Evaluation rule for `weiNormanMapZeroEquiv`. -/
theorem weiNormanMapZeroEquiv_apply {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) (v : Fin k → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    weiNormanMapZeroEquiv (I := I) (G := G) B v = weiNormanMap (I := I) (G := G) B 0 v :=
  weiNormanMapZeroEquiv_def B v

/-- For a basis `B`, `weiNormanMap B c` is invertible for all `c` in a neighborhood of `0`. -/
theorem eventually_bijective_weiNormanMap {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∀ᶠ c : Fin k → ℝ in 𝓝 0, Function.Bijective (weiNormanMap (I := I) (G := G) B c) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e0 : (Fin k → ℝ) ≃L[ℝ] E := weiNormanMapZeroEquiv (I := I) (G := G) B
  let F : (Fin k → ℝ) → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := fun c =>
    (e0.symm.toContinuousLinearMap).comp (weiNormanMap (I := I) (G := G) B c)
  have hF_cont : Continuous F :=
    continuous_const.clm_comp (continuous_weiNormanMap (I := I) (G := G) B)
  have hF0 : F 0 = 1 := by
    ext v i
    change e0.symm (weiNormanMap (I := I) (G := G) B 0 v) i = v i
    rw [← weiNormanMapZeroEquiv_apply]
    exact congrFun (e0.symm_apply_apply v) i
  have hmem : F ⁻¹' {u | IsUnit u} ∈ 𝓝 (0 : Fin k → ℝ) :=
    hF_cont.continuousAt.preimage_mem_nhds
      (Units.isOpen.mem_nhds (by rw [hF0]; exact isUnit_one))
  filter_upwards [hmem] with c ⟨u, hu⟩
  have hbij : Function.Bijective (F c) := by
    rw [← hu]
    refine ⟨fun x y h => ?_, fun y => ⟨(↑u⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) y, ?_⟩⟩
    · have hx : ((↑u⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).comp (u : _ →L[ℝ] _)) x = x := by
        change ((u⁻¹ * u : _ →L[ℝ] _) x) = x; rw [inv_mul_cancel]; rfl
      have hy : ((↑u⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).comp (u : _ →L[ℝ] _)) y = y := by
        change ((u⁻¹ * u : _ →L[ℝ] _) y) = y; rw [inv_mul_cancel]; rfl
      rw [← hx, ← hy]
      exact congrArg (↑u⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) h
    · change ((u * u⁻¹ : _ →L[ℝ] _) y) = y; rw [mul_inv_cancel]; rfl
  exact (Function.Bijective.of_comp_iff' e0.symm.bijective _).mp hbij

/-- **Wei--Norman linear ODE equivalence:** whenever `e : (Fin k → ℝ) ≃L[ℝ] GroupLieAlgebra I G`
equals `weiNormanMap X (fun i => c i t)`, solving `δ^R(g)_t = A` for `g(s) = E_X(c(s))` is
equivalent to solving `c' = e.symm A`. -/
theorem weiNorman_ode_iff {k : ℕ}
    (X : Fin k → LeftInvariantDerivation I G) (c : Fin k → ℝ → ℝ) (c' : Fin k → ℝ) (t : ℝ)
    (hc : ∀ i : Fin k, HasDerivAt (c i) (c' i) t)
    (e : (Fin k → ℝ) ≃L[ℝ] GroupLieAlgebra I G)
    (he : (e : (Fin k → ℝ) →L[ℝ] GroupLieAlgebra I G) =
      weiNormanMap (I := I) (G := G) X (fun i => c i t))
    (A : GroupLieAlgebra I G) :
    rightLogDeriv (I := I) (fun s => secondKindExp (I := I) (G := G) X (fun i => c i s)) t = A ↔
      c' = e.symm A := by
  rw [rightLogDeriv_secondKindExp_comp X c c' t hc, ← he]
  exact e.toEquiv.eq_symm_apply.symm

end WeiNorman

/-! ### 3. Banach-Algebra Units, `GL_n(ℝ)`, `U_3(ℝ)`, and `aff(1)` Witnesses -/

section UnitsAndMatrix

open Matrix
open scoped Matrix.Norms.Operator

private theorem units_mdifferentiableAt {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : ℝ → Rˣ} {t : ℝ}
    (hg : DifferentiableAt ℝ (fun s : ℝ => (g s : R)) t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) g t := by
  rw [mdifferentiableAt_iff]
  refine ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hg.continuousAt, ?_⟩
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) t g = fun s : ℝ => (g s : R) := by
    funext s
    simp only [writtenInExtChartAt, extChartAt_coe, Function.comp_apply,
      modelWithCornersSelf_coe, id_eq, Units.chartAt_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe]
  rw [hw]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact hg.differentiableWithinAt

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- On the units of a finite-dimensional real normed algebra `R`, the right logarithmic derivative
of a differentiable curve `g : ℝ → Rˣ` equals `g'(t) * (g t)⁻¹` in `R`. -/
theorem units_rightLogDeriv_eq {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] {g : ℝ → Rˣ} {g' : R} {t : ℝ}
    (hg : HasDerivAt (fun s : ℝ => (g s : R)) g' t) :
    (show R from rightLogDeriv (I := 𝓘(ℝ, R)) g t) = g' * ((g t)⁻¹ : Rˣ) := by
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have hcomp : HasDerivAt (fun s : ℝ => ((g s * (g t)⁻¹ : Rˣ) : R))
      (g' * ((g t)⁻¹ : Rˣ)) t := by
    simpa only [Units.val_mul] using hg.mul_const ((g t)⁻¹ : Rˣ)
  have hmg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) g t :=
    units_mdifferentiableAt hg.differentiableAt
  have hmR : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, R) (fun x : Rˣ => x * (g t)⁻¹) (g t) :=
    (contMDiff_mul_right (I := 𝓘(ℝ, R)) (n := ∞) (a := (g t)⁻¹)).mdifferentiableAt (by simp)
  have hmVal : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) (g t * (g t)⁻¹) :=
    (Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt (by simp)
  have hm := HasMFDerivAt.comp t hmVal.hasMFDerivAt
    (HasMFDerivAt.comp t hmR.hasMFDerivAt hmg.hasMFDerivAt)
  have hval1 : ∀ v : TangentSpace 𝓘(ℝ, R) (g t * (g t)⁻¹),
      (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) (g t * (g t)⁻¹) v : R) = (v : R) := fun v => by
    have h1 := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
      (I := 𝓘(ℝ, R)) (Units.val : Rˣ → R) (g t * (g t)⁻¹) v
    rw [Units.mvfderiv_val, NormedSpace.fromTangentSpace_apply] at h1
    exact h1.symm
  let v : R := rightLogDeriv (I := 𝓘(ℝ, R)) g t
  have hm_fderiv : HasFDerivAt (fun s : ℝ => ((g s * (g t)⁻¹ : Rˣ) : R))
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) t := by
    have hf := hasMFDerivAt_iff_hasFDerivAt.mp hm
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    have h1 := hval1 ((mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun x : Rˣ => x * (g t)⁻¹) (g t))
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, R) g t) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t).symm r)))
    have h2 : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t).symm r) =
        r • ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t).symm (1 : ℝ)) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    change (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) (g t * (g t)⁻¹)
        ((mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun x : Rˣ => x * (g t)⁻¹) (g t))
          ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, R) g t)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t).symm r))) : R) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) r
    rw [h1]
    conv_lhs => rw [h2, map_smul, map_smul]
    rw [← rightLogDeriv_apply]
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rfl
  have hfeq := hm_fderiv.unique hcomp.hasFDerivAt
  have hv := DFunLike.congr_fun hfeq (1 : ℝ)
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
    ContinuousLinearMap.toSpanSingleton_apply] at hv
  exact hv

/-- **Banach-algebra Wei--Norman product formula** on `Rˣ` (including `GL_n(ℝ)`):
for `g(s) = ∏ i, expUnit (c i s • X i)`,
`g'(t) * (g t)⁻¹ = ∑ i, c' i • ((P i : R) * X i * ((P i)⁻¹ : Rˣ))`. -/
theorem units_weiNorman_formula {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] {k : ℕ} (X : Fin k → R) (c : Fin k → ℝ → ℝ) (c' : Fin k → ℝ)
    (t : ℝ) (hc : ∀ i : Fin k, HasDerivAt (c i) (c' i) t) :
    let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    let g : ℝ → Rˣ := fun s => (List.ofFn fun i : Fin k => TauCeti.expUnit (c i s • X i)).prod
    let P : Fin k → Rˣ := fun i => (List.ofFn fun j : Fin i.val =>
      TauCeti.expUnit (c ⟨j.val, lt_trans j.isLt i.isLt⟩ t •
        X ⟨j.val, lt_trans j.isLt i.isLt⟩)).prod
    HasDerivAt (fun s : ℝ => (g s : R))
      ((∑ i : Fin k, c' i • ((P i : R) * X i * ((P i)⁻¹ : Rˣ))) * (g t : R)) t := by
  intro _ g_spec P_spec
  let eDer := leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, R)) (G := Rˣ)
    BoundarylessManifold.isInteriorPoint
  let XD : Fin k → LeftInvariantDerivation 𝓘(ℝ, R) Rˣ := fun i => eDer.symm (X i)
  have hXD : ∀ j : Fin k, unitsLieAlgebraEquiv (XD j) = X j := fun j => by
    rw [unitsLieAlgebraEquiv_apply]
    exact eDer.apply_symm_apply (X j)
  let g : ℝ → Rˣ := fun s => secondKindExp (I := 𝓘(ℝ, R)) (G := Rˣ) XD (fun i => c i s)
  have hg_eq : g = g_spec := by
    funext s
    simp only [g, g_spec, secondKindExp_apply, lieExp_eq_expUnit]
    congr 1
    exact congrArg List.ofFn (funext fun i => by rw [map_smul, hXD i])
  have hg_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) g t :=
    ((contMDiff_secondKindExp (I := 𝓘(ℝ, R)) (G := Rˣ) XD).mdifferentiableAt (by simp)).comp t
      (differentiableAt_pi.mpr fun i => (hc i).differentiableAt).mdifferentiableAt
  have hg_val_diff : DifferentiableAt ℝ (fun s => (g s : R)) t := by
    have hval := ((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt
      (x := g t) (by simp)).comp t hg_diff
    rwa [mdifferentiableAt_iff_differentiableAt] at hval
  have hlog := rightLogDeriv_secondKindExp_comp (I := 𝓘(ℝ, R)) (G := Rˣ) XD c c' t hc
  have hunit_log := units_rightLogDeriv_eq hg_val_diff.hasDerivAt
  rw [hlog, weiNormanMap_apply] at hunit_log
  have hP_eq : ∀ i : Fin k,
      secondKindPrefixProd (I := 𝓘(ℝ, R)) (G := Rˣ) XD (fun j => c j t) i = P_spec i := fun i => by
    rw [secondKindPrefixProd_apply]
    congr 1
    exact congrArg List.ofFn (funext fun j => by rw [lieExp_eq_expUnit, map_smul, hXD])
  have hsum_eq :
      deriv (fun s => (g s : R)) t * ((g t)⁻¹ : Rˣ) =
        ∑ i : Fin k, c' i • ((P_spec i : R) * X i * ((P_spec i)⁻¹ : Rˣ)) := by
    rw [← hunit_log]
    change ∑ i : Fin k, (c' i •
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, R))
          (secondKindPrefixProd (I := 𝓘(ℝ, R)) (G := Rˣ) XD (fun i => c i t) i)
          (eDer (XD i)) : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) : R) =
      ∑ i : Fin k, c' i • ((P_spec i : R) * X i * ((P_spec i)⁻¹ : Rˣ))
    refine Finset.sum_congr rfl fun i _ => ?_
    have htan := TauCeti.Lie.tangentAd_units (R := R) (P_spec i) (X i)
    have h1 : (eDer (XD i) : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
        ((X i : R) : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :=
      eDer.apply_symm_apply (X i)
    rw [← TauCeti.Lie.tangentAd_apply, hP_eq i, h1]
    exact congrArg (c' i • ·) htan
  have hmul_g := congrArg (· * (g t : R)) hsum_eq
  simp only [mul_assoc, Units.inv_mul, mul_one] at hmul_g
  change HasDerivAt (fun s : ℝ => (g_spec s : R)) _ t
  simp only [mul_assoc]
  rw [← hg_eq, ← hmul_g]
  exact hg_val_diff.hasDerivAt

private theorem hasDerivWithinAt_glue {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {y z : ℝ → R} {f : ℝ → R → R}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t)
    (hz : ∀ t ∈ Icc b c, HasDerivWithinAt z (f t (z t)) (Icc b c) t)
    (heq : y b = z b) :
    ∀ t ∈ Icc a c, HasDerivWithinAt (fun s => if s ≤ b then y s else z s)
      (f t (if t ≤ b then y t else z t)) (Icc a c) t := fun t ht => by
  let w : ℝ → R := fun s => if s ≤ b then y s else z s
  have hwL : EqOn w y (Icc a b) := fun s hs => by simp [w, hs.2]
  have hwR : EqOn w z (Icc b c) := fun s hs => by
    by_cases hsb : s ≤ b
    · have : s = b := le_antisymm hsb hs.1; subst this; simpa [w] using heq
    · simp [w, hsb]
  have hL : ∀ s ∈ Icc a b, HasDerivWithinAt w (f s (w s)) (Icc a b) s := fun s hs => by
    rw [hwL hs]; exact (hy s hs).congr hwL (hwL hs)
  have hR : ∀ s ∈ Icc b c, HasDerivWithinAt w (f s (w s)) (Icc b c) s := fun s hs => by
    rw [hwR hs]; exact (hz s hs).congr hwR (hwR hs)
  by_cases htb : t ≤ b
  · rcases lt_or_eq_of_le htb with hlt | rfl
    · exact (hL t ⟨ht.1, htb⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
          fun s hs => ⟨hs.1.1, hs.2.le⟩)
    · rw [← Icc_union_Icc_eq_Icc hab hbc]
      exact (hL t ⟨hab, le_rfl⟩).union (hR t ⟨le_rfl, hbc⟩)
  · have hbt : b < t := lt_of_not_ge htb
    exact (hR t ⟨hbt.le, ht.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hbt))
        fun s hs => ⟨hs.2.le, hs.1.2⟩)

private theorem linear_ode_Icc_fwd {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] (L : ℝ → R →L[ℝ] R) (hL : Continuous L) (t₀ T : ℝ) (hT : t₀ ≤ T)
    (x₀ : R) :
    ∃ y : ℝ → R, y t₀ = x₀ ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt y (L t (y t)) (Icc t₀ T) t := by
  obtain ⟨t_max, _, hM_max⟩ := isCompact_Icc.exists_isMaxOn (⟨t₀, le_rfl, hT⟩) hL.norm.continuousOn
  let M : ℝ≥0 := ⟨max ‖L t_max‖ 0, le_max_right _ _⟩
  have hM : ∀ t ∈ Icc t₀ T, ‖L t‖ ≤ M := fun t ht => (hM_max ht).trans (le_max_left _ _)
  let C' : ℝ := M + 1
  have hC' : 0 < C' := by positivity
  let δ : ℝ := 1 / (2 * C')
  have hδ : 0 < δ := by positivity
  have hstep : ∀ s₀ ∈ Icc t₀ T, ∀ z₀ : R,
      ∃ z : ℝ → R, z s₀ = z₀ ∧ ∀ t ∈ Icc s₀ (min T (s₀ + δ)),
        HasDerivWithinAt z (L t (z t)) (Icc s₀ (min T (s₀ + δ))) t := fun s₀ hs₀ z₀ => by
    let a : ℝ≥0 := ⟨‖z₀‖ + 1, by positivity⟩
    let Lc : ℝ≥0 := ⟨C' * (2 * ‖z₀‖ + 2), by positivity⟩
    have hpic : IsPicardLindelof (fun t y => L t y) (tmin := s₀) (tmax := min T (s₀ + δ))
        ⟨s₀, ⟨le_rfl, le_min hs₀.2 (by linarith)⟩⟩ z₀ a 0 Lc M :=
      { lipschitzOnWith t ht := (LipschitzWith.of_dist_le_mul fun x y => by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact ((L t).le_opNorm_of_le (le_refl _)).trans (mul_le_mul_of_nonneg_right
            (hM t ⟨hs₀.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩)
            (norm_nonneg _))).lipschitzOnWith
        continuousOn := fun y _ => (hL.clm_apply continuous_const).continuousOn
        norm_le t ht y hy := by
          have hy' : ‖y‖ + 1 ≤ 2 * ‖z₀‖ + 2 := by
            have := norm_le_norm_sub_add y z₀
            have hyz : ‖y - z₀‖ ≤ (a : ℝ) := mem_closedBall_iff_norm.mp hy
            have ha_eq : (a : ℝ) = ‖z₀‖ + 1 := rfl
            linarith
          have hMt := hM t ⟨hs₀.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
          calc ‖L t y‖ ≤ ‖L t‖ * ‖y‖ := (L t).le_opNorm y
            _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right hMt (norm_nonneg _)
            _ ≤ C' * (‖y‖ + 1) := mul_le_mul (by dsimp [C']; linarith) (by linarith)
                (norm_nonneg _) hC'.le
            _ ≤ Lc := mul_le_mul_of_nonneg_left hy' hC'.le
        mul_max_le := by
          have hmax : max (min T (s₀ + δ) - s₀) (s₀ - s₀) ≤ δ := max_le
            (by linarith [min_le_right T (s₀ + δ)]) (by linarith)
          calc (Lc : ℝ) * max (min T (s₀ + δ) - s₀) (s₀ - s₀) ≤ (Lc : ℝ) * δ :=
              mul_le_mul_of_nonneg_left hmax Lc.coe_nonneg
            _ = (a : ℝ) - ((0 : ℝ≥0) : ℝ) := by
              change (C' * (2 * ‖z₀‖ + 2)) * δ = (‖z₀‖ + 1) - 0
              dsimp only [δ]; field_simp; ring }
    exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hfwd : ∀ n : ℕ, ∃ y : ℝ → R, y t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (min T (t₀ + n * (δ / 2))),
        HasDerivWithinAt y (L t (y t)) (Icc t₀ (min T (t₀ + n * (δ / 2)))) t := fun n => by
    induction n with
    | zero =>
      obtain ⟨y, hy0, hyd⟩ := hstep t₀ ⟨le_rfl, hT⟩ x₀
      have hsub : Icc t₀ (min T (t₀ + (0 : ℕ) * (δ / 2))) ⊆ Icc t₀ (min T (t₀ + δ)) :=
        Icc_subset_Icc le_rfl (min_le_min le_rfl (by simp [hδ.le]))
      exact ⟨y, hy0, fun t ht => (hyd t (hsub ht)).mono hsub⟩
    | succ n ih =>
      obtain ⟨y, hy0, hyd⟩ := ih
      let b := min T (t₀ + n * (δ / 2))
      have hb_lo : t₀ ≤ b := le_min hT (le_add_of_nonneg_right (by positivity))
      obtain ⟨z, hz0, hzd⟩ := hstep b ⟨hb_lo, min_le_left _ _⟩ (y b)
      let c := min T (t₀ + (n + 1 : ℕ) * (δ / 2))
      have hbc : b ≤ c := min_le_min le_rfl (by push_cast; linarith)
      have hsub_z : Icc b c ⊆ Icc b (min T (b + δ)) := Icc_subset_Icc le_rfl (by
        rcases min_cases T (t₀ + n * (δ / 2)) with ⟨hbT, _⟩ | ⟨hb_eq, _⟩
        · simp only [b, hbT]; exact le_min (min_le_left _ _) ((min_le_left _ _).trans (by linarith))
        · simp only [b, hb_eq]; exact min_le_min le_rfl (by push_cast; linarith))
      exact ⟨fun t => if t ≤ b then y t else z t, by simp [hb_lo, hy0],
        hasDerivWithinAt_glue hb_lo hbc hyd (fun t ht => (hzd t (hsub_z ht)).mono hsub_z) hz0.symm⟩
  obtain ⟨nf, hnf⟩ := exists_nat_gt ((T - t₀) / (δ / 2))
  obtain ⟨yf, hyf0, hyfd⟩ := hfwd nf
  have hmin : min T (t₀ + nf * (δ / 2)) = T := min_eq_left (by
    have := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hnf; linarith)
  rw [hmin] at hyfd
  exact ⟨yf, hyf0, hyfd⟩

private theorem linear_ode_global {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] (L : ℝ → R →L[ℝ] R) (hL : Continuous L) (x₀ : R) :
    ∃ y : ℝ → R, y 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt y (L t (y t)) t := by
  have hIcc : ∀ T : ℝ, 1 ≤ T → ∃ y : ℝ → R, y 0 = x₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt y (L t (y t)) (Icc (-T) T) t := fun T hT => by
    obtain ⟨yf, hyf0, hyfd⟩ := linear_ode_Icc_fwd L hL 0 T (by linarith) x₀
    obtain ⟨yb, hyb0, hybd⟩ := linear_ode_Icc_fwd (fun s => -L (-s))
      (hL.comp continuous_neg).neg 0 T (by linarith) x₀
    let yb' : ℝ → R := fun t => yb (-t)
    have hyb'd : ∀ t ∈ Icc (-T) 0, HasDerivWithinAt yb' (L t (yb' t)) (Icc (-T) 0) t :=
      fun t ht => by
        have hneg : -t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ((hybd (-t) hneg).scomp t (hasDerivAt_neg t).hasDerivWithinAt
          (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)).congr_deriv ?_
        simp [yb']
    exact ⟨fun t => if t ≤ 0 then yb' t else yf t, by simp [yb', hyb0],
      hasDerivWithinAt_glue (by linarith) (by linarith) hyb'd hyfd (by simp [yb', hyb0, hyf0])⟩
  have huniq : ∀ {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h2 : 1 ≤ T₂) (h12 : T₁ ≤ T₂)
      {y₁ y₂ : ℝ → R}, y₁ 0 = x₀ → y₂ 0 = x₀ →
      (∀ t ∈ Icc (-T₁) T₁, HasDerivWithinAt y₁ (L t (y₁ t)) (Icc (-T₁) T₁) t) →
      (∀ t ∈ Icc (-T₂) T₂, HasDerivWithinAt y₂ (L t (y₂ t)) (Icc (-T₂) T₂) t) →
      EqOn y₁ y₂ (Icc (-T₁) T₁) := fun {T₁ T₂} h1 h2 h12 y₁ y₂ h01 h02 hd1 hd2 => by
    obtain ⟨t_max, _, hM_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, ⟨by linarith, by linarith⟩⟩ : (Icc (-T₁) T₁).Nonempty) hL.norm.continuousOn
    let M : ℝ≥0 := ⟨max ‖L t_max‖ 0, le_max_right _ _⟩
    have hLip : ∀ t ∈ Ioo (-T₁) T₁, LipschitzOnWith M (fun w => L t w) univ := fun t ht =>
      (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (L t).le_opNorm_of_le (le_refl _) |>.trans (mul_le_mul_of_nonneg_right
          ((hM_max ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _))).lipschitzOnWith
    have hsub : Icc (-T₁) T₁ ⊆ Icc (-T₂) T₂ := Icc_subset_Icc (by linarith) h12
    exact ODE_solution_unique_of_mem_Icc hLip ⟨by linarith, by linarith⟩
      (fun t ht => (hd1 t ht).continuousWithinAt)
      (fun t ht => (hd1 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial)
      (fun t ht => ((hd2 t (hsub ht)).mono hsub).continuousWithinAt)
      (fun t ht => (hd2 t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])))
      (fun _ _ => trivial) (h01.trans h02.symm)
  choose Y hY using fun T (hT : 1 ≤ T) => hIcc T hT
  refine ⟨fun t => Y (|t| + 2) (by linarith [abs_nonneg t]) t,
    by simpa using (hY 2 (by norm_num)).1, fun t => ?_⟩
  let T₀ : ℝ := |t| + 2
  have hT₀ : 1 ≤ T₀ := by linarith [abs_nonneg t]
  have hagree : EqOn (fun s => Y (|s| + 2) (by linarith [abs_nonneg s]) s)
      (Y (T₀ + 2) (by linarith)) (Ioo (-T₀) T₀) := fun s hs => by
    let Ts := |s| + 2
    have hTs_le : Ts ≤ T₀ + 2 := by linarith [abs_le.mpr ⟨hs.1.le, hs.2.le⟩]
    exact huniq (by linarith [abs_nonneg s]) (by linarith) hTs_le (hY Ts _).1 (hY (T₀ + 2) _).1
      (hY Ts _).2 (hY (T₀ + 2) _).2 ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have ht_mem : t ∈ Ioo (-T₀) T₀ := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hder : HasDerivAt (Y (T₀ + 2) (by linarith)) (L t (Y (T₀ + 2) (by linarith) t)) t :=
    ((hY (T₀ + 2) _).2 t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
  rw [← hagree ht_mem] at hder
  exact hder.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_mem) hagree)

/-- **Global existence and uniqueness of linear ODEs on `Rˣ`** for any continuous generator
`A : ℝ → R`. -/
theorem existsUnique_units_ode {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (A : ℝ → R) (hA : Continuous A) (g₀ : Rˣ) :
    ∃! g : ℝ → Rˣ, g 0 = g₀ ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => (g s : R)) (A t * (g t : R)) t := by
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let LA : ℝ → R →L[ℝ] R := fun t => ContinuousLinearMap.mul ℝ R (A t)
  let RA : ℝ → R →L[ℝ] R := fun t => (ContinuousLinearMap.mul ℝ R).flip (-A t)
  have hLA : Continuous LA := (ContinuousLinearMap.mul ℝ R).continuous.comp hA
  have hRA : Continuous RA := ((ContinuousLinearMap.mul ℝ R).flip).continuous.comp hA.neg
  obtain ⟨y, hy0, hyd⟩ := linear_ode_global LA hLA (g₀ : R)
  obtain ⟨z, hz0, hzd⟩ := linear_ode_global RA hRA ((g₀⁻¹ : Rˣ) : R)
  have hyd' : ∀ t, HasDerivAt y (A t * y t) t := hyd
  have hzd' : ∀ t, HasDerivAt z (z t * -A t) t := hzd
  have hzy : ∀ t : ℝ, z t * y t = 1 := fun t => by
    have hd : ∀ r : ℝ, HasDerivAt (fun s => z s * y s) 0 r := fun r => by
      convert (hzd' r).mul (hyd' r) using 1; simp [mul_assoc]
    simpa [hz0, hy0] using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
  have hyz : ∀ s : ℝ, y s * z s = 1 := fun s => by
    have hinj : Function.Injective (LinearMap.mulLeft ℝ (y s)) := fun x₁ x₂ h => by
      have h1 : z s * (y s * x₁) = z s * (y s * x₂) := congrArg (z s * ·) h
      simpa [← mul_assoc, hzy s] using h1
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
    have hw' : y s * w = 1 := hw
    have hzw : z s = w := by calc z s = z s * (y s * w) := by rw [hw', mul_one]
      _ = (z s * y s) * w := by rw [mul_assoc]
      _ = w := by simp [hzy s]
    simpa [hzw] using hw'
  have h_uniq_R : ∀ {y₁ y₂ : ℝ → R}, y₁ 0 = y₂ 0 →
      (∀ t : ℝ, HasDerivAt y₁ (A t * y₁ t) t) →
      (∀ t : ℝ, HasDerivAt y₂ (A t * y₂ t) t) → y₁ = y₂ := fun {y₁ y₂} h0 hd1 hd2 => by
    ext t
    let T := |t| + 2
    obtain ⟨t_max, _, hM_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩⟩ : (Icc (-T) T).Nonempty)
      hA.norm.continuousOn
    let M : ℝ≥0 := ⟨max ‖A t_max‖ 0, le_max_right _ _⟩
    have hLip : ∀ s ∈ Ioo (-T) T, LipschitzOnWith M (fun w => A s * w) univ := fun s hs =>
      (LipschitzWith.of_dist_le_mul fun x w => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((hM_max ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _))).lipschitzOnWith
    exact ODE_solution_unique_of_mem_Ioo hLip
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (fun s _ => ⟨hd1 s, trivial⟩) (fun s _ => ⟨hd2 s, trivial⟩) h0
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  let g : ℝ → Rˣ := fun t => ⟨y t, z t, hyz t, hzy t⟩
  refine ⟨g, ⟨Units.ext hy0, hyd'⟩, fun g' ⟨hg'0, hg'd⟩ => ?_⟩
  ext t
  exact congrFun (h_uniq_R (by rw [hg'0, hy0]) hg'd hyd') t

/-- **Witness 1 (Heisenberg upper-unitriangular group `U_3(ℝ) ≤ GL_3(ℝ)`):**
the standard strictly upper-triangular basis `X₀ = E₀₁, X₁ = E₁₂, X₂ = E₀₂` yields global
second-kind coordinates `(c₀, c₁, c₂) ↦ I + c₀ E₀₁ + c₁ E₁₂ + (c₂ + c₀ c₁) E₀₂`. -/
theorem heisenbergUpper3SecondKind (c₀ c₁ c₂ : ℝ) :
    let _ : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := FiniteDimensional.completeSpace ℝ _
    let X₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
    let X₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 2 1
    let X₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 2 1
    (exp (c₀ • X₀) * exp (c₁ • X₁) * exp (c₂ • X₂) : Matrix (Fin 3) (Fin 3) ℝ) =
      1 + c₀ • X₀ + c₁ • X₁ + (c₂ + c₀ * c₁) • X₂ := by
  intro _ X₀ X₁ X₂
  have hsq : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M * M = 0 →
      ∀ c : ℝ, exp (c • M) = 1 + c • M := fun M hM c => by
    have hpow : (c • M) ^ 2 = 0 := by simp [pow_two, hM]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [pow_add, hpow]
  have h00 : X₀ * X₀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₀, Matrix.mul_apply, Matrix.single_apply]
  have h11 : X₁ * X₁ = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₁, Matrix.mul_apply, Matrix.single_apply]
  have h22 : X₂ * X₂ = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₂, Matrix.mul_apply, Matrix.single_apply]
  have h01 : X₀ * X₁ = X₂ := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₀, X₁, X₂, Matrix.mul_apply, Matrix.single_apply]
  have h02 : X₀ * X₂ = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₀, X₂, Matrix.mul_apply, Matrix.single_apply]
  have h12 : X₁ * X₂ = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₁, X₂, Matrix.mul_apply, Matrix.single_apply]
  rw [hsq X₀ h00 c₀, hsq X₁ h11 c₁, hsq X₂ h22 c₂]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    h01, h02, h12, smul_zero, add_zero, add_smul]
  rw [h22, smul_zero, add_zero]
  simp only [smul_add, smul_smul, smul_zero, add_zero]
  module

/-- **Witness 2 (Non-abelian `aff(1) ≤ GL_2(ℝ)` automorphic flow):**
taking `D = E₀₀`, `X = E₀₁` (`[D, X] = X ≠ 0`), and inner automorphism
`α_t(g) = exp(t D) g exp(-t D)`, the global automorphic flow is
`exp((e^t - 1) X) = I + (e^t - 1) X`. -/
theorem affGL2AutomorphicFlow (t : ℝ) :
    let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.completeSpace ℝ _
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    D * X - X * D = X ∧
      (exp (t • D) * exp (t • (X - D)) : Matrix (Fin 2) (Fin 2) ℝ) =
        1 + (Real.exp t - 1) • X := by
  intro _ D X
  have hDD : D * D = D := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Matrix.single_apply]
  have hDX : D * X = X := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, X, Matrix.mul_apply, Matrix.single_apply]
  have hXD : X * D = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, X, Matrix.mul_apply, Matrix.single_apply]
  refine ⟨by rw [hDX, hXD, sub_zero], ?_⟩
  have hidemp : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), M * M = M →
      ∀ s : ℝ, exp (s • M) = 1 + (Real.exp s - 1) • M := fun M hM s => by
    have hpow : ∀ n : ℕ, M ^ (n + 1) = M := fun n => by
      induction n with | zero => simp | succ n ih => rw [pow_succ, ih, hM]
    have hexp : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * s ^ n) (Real.exp s) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact (expSeries_summable' s).hasSum
    have h1 : HasSum (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * s ^ (n + 1)) (Real.exp s - 1) := by
      have h := (hasSum_nat_add_iff' (f := fun n => (n.factorial : ℝ)⁻¹ * s ^ n) 1).mpr hexp
      simpa [sub_eq_add_neg, add_comm] using h
    have hij : ∀ i j : Fin 2, HasSum
        (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (s • M) ^ n) i j)
        ((1 + (Real.exp s - 1) • M) i j) := fun i j => by
      refine (hasSum_nat_add_iff' 1).mp ?_
      have hterm : (fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹ • (s • M) ^ (n + 1)) i j) =
          fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹ * s ^ (n + 1)) * M i j := funext fun n => by
        rw [smul_pow, hpow n, smul_smul]; simp [Matrix.smul_apply, smul_eq_mul]
      rw [hterm]
      simpa [Finset.sum_range_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        sub_eq_add_neg, add_comm] using h1.mul_right (M i j)
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => hij i j).tsum_eq
  have hK : (D - X) * (D - X) = D - X := by
    have hXX : X * X = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Matrix.single_apply]
    simp [mul_sub, sub_mul, hDD, hDX, hXD, hXX]
  have hexpK : exp (t • (X - D)) = 1 + (Real.exp (-t) - 1) • (D - X) := by
    rw [show t • (X - D) = (-t) • (D - X) by rw [neg_smul, ← smul_neg, neg_sub]]
    exact hidemp (D - X) hK (-t)
  rw [hidemp D hDD t, hexpK]
  have h1 : (Real.exp t - 1) * (Real.exp (-t) - 1) = 2 - Real.exp t - Real.exp (-t) := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show (Real.exp t - 1) * (Real.exp (-t) - 1) =
      Real.exp t * Real.exp (-t) - Real.exp t - Real.exp (-t) + 1 by ring]
  simp only [mul_add, add_mul, one_mul, mul_one, mul_sub, smul_mul_assoc, mul_smul_comm,
    hDD, hDX]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  linear_combination (D i j - X i j) * h1

end UnitsAndMatrix

end LieGroup
