module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ManifoldLanczos
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Conformal Rescalings and Torsion-Free Weyl Connections

Smooth conformal differential geometry for pseudo-Riemannian manifolds `(M, g)` equipped with a
`ContMDiffNondegenerateMetric` of arbitrary metric signature, without `[RiemannianBundle]`:

1. **Conformal transition tensor and torsion-free Weyl connections**: constructs
   `g.conformalTransitionTensor η` and `g.weylConnection η = g.leviCivitaConnection - Γ_g(η)`
   satisfying `∇^W_v g = 2 η(v) g`, along with its induced 1-form action, `(1, 3)` curvature
   expansions, and general-dimension and 4D Ricci, skew-Ricci, scalar, and Schouten decompositions.
2. **Conformal rescalings `g = Θ^2 g₀` and curvature transformation laws**: constructs
   `g₀.conformalScale Θ hΘ hΘ_pos`, `AreConformallyRelated` (`conformalSetoid`), and
   `logDerivForm Θ = Θ⁻¹ dΘ`; proves `g₀.IsLeviCivitaConnection` for
   `g.weylConnection (logDerivForm Θ)`; and derives the conformal laws of the Levi-Civita
   connection, Schouten, Weyl, and Cotton tensors.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.conformalTransitionTensor`,
  `conformalTransitionTensor_zero`, `conformalTransitionTensor_add`,
  `conformalTransitionTensor_smul`, `conformalTransitionTensor_rescale`,
  `conformalTransitionTensor_conformalScale`, `weylConnection`,
  `torsion_weylConnection_eq_zero`, `contMDiffCovariantDerivative_weylConnection`,
  `derivBilinearTensor_weylConnection`, `hom_trivial_weylConnection`,
  `leviCivitaConnection_hom_trivial_self`, `curvatureTensor_weylConnection_leviCivita`,
  `curvatureTensor_weylConnection`, `ricciTensor_weylConnection`,
  `ricciTensor_weylConnection_sub_swap`, `scalarCurvature_weylConnection`,
  `schoutenTensor_weylConnection`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.rescale`, `rescale_def`, `rescale_apply`,
  `rescale_one`, `rescale_symm`, `rescale_symm_left`, `rescale_rescale`, `rescale_comm`,
  `rescale_inj`, `rescale_flat`, `rescale_sharp`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.conformalScale`, `sharp_conformalScale`,
  `AreConformallyRelated`, `conformalSetoid`, `logDerivForm`, `hom_trivial_logDerivForm_comm`,
  `isLeviCivitaConnection_weylConnection_logDerivForm`, `leviCivitaConnection_of_conformalScale`,
  `schoutenTensor_conformalScale`, `weylTensor_conformalScale`, `weylEndo_conformalScale`,
  `weylScalar_conformalScale`, `cottonTensor_conformalScale`.

## References

* Alfonso García-Parrado, *The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces*,
  arXiv:2409.17949 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Conformal Transition Tensor and Torsion-Free Weyl Connections -/

section WeylConnectionFirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The symmetric `(1, 2)` **conformal transition tensor** `Γ_g(η)` sending
`(y, v) ↦ η_x(v) y + η_x(y) v - g_x(y, v) η_x^{♯_g}`. -/
def conformalTransitionTensor (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun y v ↦ η x v • y + η x y • v - g x y v • g.sharp x (η x))
      (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; module)
      (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; module)
      (fun _ _ _ ↦ by simp only [map_add]; module)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; module)))

theorem conformalTransitionTensor_def (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.conformalTransitionTensor η x =
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
        (LinearMap.mk₂ ℝ (fun y v ↦ η x v • y + η x y • v - g x y v • g.sharp x (η x))
          (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; module)
          (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; module)
          (fun _ _ _ ↦ by simp only [map_add]; module)
          (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; module))) := by rfl

@[simp, grind =] theorem conformalTransitionTensor_apply (η : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (x : M) (y v : TangentSpace I x) :
    g.conformalTransitionTensor η x y v = η x v • y + η x y • v - g x y v • g.sharp x (η x) := by
  rfl

/-- Symmetry of `g.conformalTransitionTensor η x` in its two tangent arguments. -/
theorem conformalTransitionTensor_comm (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (y v : TangentSpace I x) :
    g.conformalTransitionTensor η x y v = g.conformalTransitionTensor η x v y := by
  rw [conformalTransitionTensor_apply, conformalTransitionTensor_apply, g.apply_comm x y v,
    add_comm (η x v • y)]

/-- Metric pairing of `g.conformalTransitionTensor η x y v` against a third tangent vector `z`. -/
theorem apply_conformalTransitionTensor (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (y v z : TangentSpace I x) :
    g x (g.conformalTransitionTensor η x y v) z =
      η x v * g x y z + η x y * g x v z - g x y v * η x z := by
  simp only [conformalTransitionTensor_apply, map_sub, map_add, map_smul, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, g.apply_sharp_apply,
    ContinuousLinearMap.coe_coe]

/-- Right-slot metric pairing of `g.conformalTransitionTensor η x y v`. -/
theorem apply_conformalTransitionTensor_right (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (z y v : TangentSpace I x) :
    g x z (g.conformalTransitionTensor η x y v) =
      η x v * g x y z + η x y * g x v z - g x y v * η x z := by
  rw [g.apply_comm x z, g.apply_conformalTransitionTensor]

/-- Evaluating `g.conformalTransitionTensor (fun _ ↦ 0)` gives `0`. -/
@[simp]
theorem conformalTransitionTensor_zero (x : M) :
    g.conformalTransitionTensor (fun _ ↦ 0) x = 0 := by ext y v; simp

/-- Additivity of `g.conformalTransitionTensor` in the 1-form `η`. -/
theorem conformalTransitionTensor_add (η₁ η₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.conformalTransitionTensor (η₁ + η₂) x =
      g.conformalTransitionTensor η₁ x + g.conformalTransitionTensor η₂ x := by
  ext y v
  have hsharp : g.sharp x ((η₁ x + η₂ x : TangentSpace I x →L[ℝ] ℝ)) =
      g.sharp x (η₁ x) + g.sharp x (η₂ x) :=
    map_add (g.sharp x) (η₁ x).toLinearMap (η₂ x).toLinearMap
  simp only [conformalTransitionTensor_apply, Pi.add_apply, _root_.add_apply, add_smul]
  rw [hsharp, smul_add]; abel

/-- Scalar homogeneity of `g.conformalTransitionTensor` in the 1-form `η`. -/
theorem conformalTransitionTensor_smul (s : M → ℝ) (η : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    g.conformalTransitionTensor (s • η) x = s x • g.conformalTransitionTensor η x := by
  ext y v
  have hsharp : g.sharp x ((s x • η x : TangentSpace I x →L[ℝ] ℝ)) = s x • g.sharp x (η x) :=
    map_smul (g.sharp x) (s x) (η x).toLinearMap
  have hsη : (s • η) x = s x • η x := rfl
  rw [conformalTransitionTensor_apply, hsη, hsharp]
  simp only [_root_.smul_apply, conformalTransitionTensor_apply, smul_eq_mul, smul_sub, smul_add,
    smul_smul]
  ring_nf

/-- Evaluating `g.conformalTransitionTensor η` on `C^n` vector fields yields a `C^n` vector field
whenever `η` is a `C^n` 1-form (`n ≤ ∞`). -/
theorem contMDiff_conformalTransitionTensor_apply_of_le {n : ℕ∞ω} (hn : n ≤ ∞)
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) x (η x)))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff n (T% Y)) (hZ : CMDiff n (T% Z)) :
    CMDiff n (T% (fun x ↦ g.conformalTransitionTensor η x (Y x) (Z x))) := by
  have hηf {U : Π x : M, TangentSpace I x} (hU : CMDiff n (T% U)) :
      ContMDiff I 𝓘(ℝ) n (fun x ↦ η x (U x)) := fun x ↦ by
    have h := (contMDiffAt_totalSpace_iff.mp ((hη.clm_bundle_apply hU) x)).2
    simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using h
  have hgYZ : ContMDiff I 𝓘(ℝ) n (fun x ↦ g x (Y x) (Z x)) := fun x ↦ by
    have h := (contMDiffAt_totalSpace_iff.mp
      (((g.contMDiff.of_le hn).clm_bundle_apply₂ hY hZ) x)).2
    simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using h
  exact ((((hηf hZ).smul_section hY).add_section ((hηf hY).smul_section hZ)).sub_section
    (hgYZ.smul_section (g.contMDiff_sharp hn hη))).congr fun x ↦ by simp

/-- Evaluating `g.conformalTransitionTensor η` on smooth vector fields produces a smooth vector
field whenever `η` is smooth. -/
theorem contMDiff_conformalTransitionTensor_apply {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun x ↦ g.conformalTransitionTensor η x (Y x) (Z x))) :=
  g.contMDiff_conformalTransitionTensor_apply_of_le le_rfl hη hY hZ

/-- The **torsion-free Weyl connection** `∇^W_v Y = ∇^g_v Y - Γ_g(η)(Y_x, v)` associated to `g`
and a 1-form field `η`. -/
def weylConnection (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  g.leviCivitaConnection.addOneForm (fun x ↦ -g.conformalTransitionTensor η x)

theorem weylConnection_def (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    g.weylConnection η =
      g.leviCivitaConnection.addOneForm (fun x ↦ -g.conformalTransitionTensor η x) := by rfl

@[simp, grind =] theorem weylConnection_apply (η : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g.weylConnection η Y x v =
      g.leviCivitaConnection Y x v - g.conformalTransitionTensor η x (Y x) v :=
  (sub_eq_add_neg _ _).symm

/-- Every Weyl connection `g.weylConnection η` is torsion-free (`torsion = 0`). -/
theorem torsion_weylConnection_eq_zero (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    (g.weylConnection η).torsion = 0 := by
  rw [weylConnection_def, ← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
  refine CovariantDerivative.isTorsionFree_addOneForm
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion) fun x u v ↦ ?_
  simp only [_root_.neg_apply, g.conformalTransitionTensor_comm η x u v]

/-- **Metric Weyl compatibility law**: `(∇^W_v g)_x(u, w) = 2 η_x(v) g_x(u, w)`. -/
theorem derivBilinearTensor_weylConnection (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (u w v : TangentSpace I x) :
    (g.weylConnection η).derivBilinearTensor g x u w v = 2 * η x v * g x u w := by
  rw [(g.weylConnection η).derivBilinearTensor_apply_eq_extend
      (fun _ _ ↦ g.mdifferentiableAt_apply (by simp)),
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w) v,
    weylConnection_apply, weylConnection_apply]
  simp only [extend_apply_self, map_sub, _root_.sub_apply, g.apply_conformalTransitionTensor,
    g.apply_conformalTransitionTensor_right, g.apply_comm x w u, g.apply_comm x v u,
    g.apply_comm x w v]
  ring

/-- Action of `g.weylConnection η` on a differentiable 1-form `α` via `conformalTransitionTensor`.
-/
theorem hom_trivial_weylConnection_eq_add (η : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x) (v u : TangentSpace I x) :
    (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) α x v u =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α x v u +
        α x (g.conformalTransitionTensor η x v u) := by
  rw [(g.weylConnection η).hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα v u,
    g.leviCivitaConnection.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα v u,
    weylConnection_apply, extend_apply_self, map_sub, g.conformalTransitionTensor_comm η x u v]
  ring

/-- Explicit expansion of `(g.weylConnection η).hom (trivial ℝ)` on a 1-form `α` differentiable at
`x`: `(∇^W_v α)_x(u) = (∇^g_v α)_x(u) + η_x(v) α_x(u) + η_x(u) α_x(v) - g_x(v, u) α_x(η_x^{♯_g})`.
-/
theorem hom_trivial_weylConnection (η : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x) (v u : TangentSpace I x) :
    (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) α x v u =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α x v u +
        η x v * α x u + η x u * α x v - g x v u * α x (g.sharp x (η x)) := by
  rw [g.hom_trivial_weylConnection_eq_add η hα v u, conformalTransitionTensor_apply,
    map_sub, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Specialization of the 1-form action to `α = η`:
`(∇^g_v η)_x(u) = (∇^W_v η)_x(u) - 2 η_x(v) η_x(u) + |η|_g^2(x) g_x(v, u)`. -/
theorem leviCivitaConnection_hom_trivial_self {η : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (η y)) x) (v u : TangentSpace I x) :
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x v u =
      (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x v u -
        2 * η x v * η x u + g x (g.sharp x (η x)) (g.sharp x (η x)) * g x v u := by
  have h := g.hom_trivial_weylConnection η hη v u
  have hnorm : g x (g.sharp x (η x)) (g.sharp x (η x)) = η x (g.sharp x (η x)) := by
    simpa only [ContinuousLinearMap.coe_coe] using g.apply_sharp_apply x (η x) (g.sharp x (η x))
  rw [hnorm]; linear_combination -h

/-- The Levi-Civita covariant derivative commutes with `g.sharp` on differentiable 1-forms. -/
theorem leviCivitaConnection_sharp_apply {η : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (η y)) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ g.sharp y (η y)) x u =
      g.sharp x (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u) := by
  have hS : MDiffAt (T% (fun y ↦ g.sharp y (η y))) x := by
    simpa only [g.inverse_apply] using
      ((g.isStrong.contMDiff_inverse x).mdifferentiableAt (by simp)).clm_bundle_apply hη
  refine (g.eq_sharp_iff x _ _).2 fun q ↦ ?_
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hS (mdifferentiableAt_extend I E q) u
  have hpair : (fun y ↦ g y (g.sharp y (η y)) (extend E q y)) = fun y ↦ η y (extend E q y) :=
    funext fun y ↦ g.apply_sharp_apply y (η y) _
  rw [hpair, g.apply_sharp_apply, extend_apply_self, ContinuousLinearMap.coe_coe] at hm
  rw [ContinuousLinearMap.coe_coe,
    g.leviCivitaConnection.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hη u q,
    CovariantDerivative.trivial_apply]
  linarith

private theorem leviCivitaConnection_conformalTransitionTensor
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ g.conformalTransitionTensor η y (Z y) (Y y)) x u -
        g.conformalTransitionTensor η x (g.leviCivitaConnection Z x u) (Y x) -
        g.conformalTransitionTensor η x (Z x) (g.leviCivitaConnection Y x u) =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u (Y x) • Z x +
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u (Z x) • Y x -
        g x (Z x) (Y x) •
          g.sharp x (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u) := by
  let lc := g.leviCivitaConnection
  have hηx := (hη x).mdifferentiableAt (by simp)
  have hYx : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZx : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hSx : MDiffAt (T% (fun y ↦ g.sharp y (η y))) x :=
    ((g.contMDiff_sharp le_rfl hη) x).mdifferentiableAt (by simp)
  have hηf {U : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) :
      MDiffAt (fun y ↦ η y (U y)) x := by
    simpa [mdifferentiableAt_section_iff] using hηx.clm_bundle_apply hU
  have hgZY := g.mdifferentiableAt_apply (by simp) hZx hYx
  have hfield : (fun y ↦ g.conformalTransitionTensor η y (Z y) (Y y)) =
      (fun y ↦ η y (Y y)) • Z + (fun y ↦ η y (Z y)) • Y -
        (fun y ↦ g y (Z y) (Y y)) • fun y ↦ g.sharp y (η y) := by
    funext y; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply']
  have hs1 := (hηf hYx).smul_section hZx; have hs2 := (hηf hZx).smul_section hYx
  rw [hfield, lc.isCovariantDerivativeOnUniv.sub (mdifferentiableAt_add_section hs1 hs2)
      (hgZY.smul_section hSx), lc.isCovariantDerivativeOnUniv.add hs1 hs2,
    _root_.sub_apply, _root_.add_apply,
    lc.isCovariantDerivativeOnUniv.leibniz_apply hZx (hηf hYx) u,
    lc.isCovariantDerivativeOnUniv.leibniz_apply hYx (hηf hZx) u,
    lc.isCovariantDerivativeOnUniv.leibniz_apply hSx hgZY u]
  have hdY := lc.hom_apply (CovariantDerivative.trivial ℝ) hηx hYx u
  have hdZ := lc.hom_apply (CovariantDerivative.trivial ℝ) hηx hZx u
  rw [CovariantDerivative.trivial_apply] at hdY hdZ
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hZx hYx u
  rw [g.leviCivitaConnection_sharp_apply hηx u]; simp only [conformalTransitionTensor_apply, hm]
  have heqY : mvfderiv I (fun y ↦ η y (Y y)) x u =
      lc.hom (CovariantDerivative.trivial ℝ) η x u (Y x) + η x (lc Y x u) := by linarith
  have heqZ : mvfderiv I (fun y ↦ η y (Z y)) x u =
      lc.hom (CovariantDerivative.trivial ℝ) η x u (Z x) + η x (lc Z x u) := by linarith
  rw [heqY, heqZ]; module

private def weylShiftBilin (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x a b - η x a * η x b +
      (1 / 2 : ℝ) * g x (g.sharp x (η x)) (g.sharp x (η x)) * g x a b)
    (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

private lemma weylShiftBilin_apply {η : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (η y)) x) (a b : TangentSpace I x) :
    weylShiftBilin g η x a b =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x a b + η x a * η x b -
        (1 / 2 : ℝ) * g x (g.sharp x (η x)) (g.sharp x (η x)) * g x a b := by
  simp only [weylShiftBilin, LinearMap.mk₂_apply, g.leviCivitaConnection_hom_trivial_self hη]; ring

private lemma metricTrace_weylShiftBilin (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (weylShiftBilin g η x) =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)) +
        (((Module.finrank ℝ E : ℝ) - 2) / 2) * g x (g.sharp x (η x)) (g.sharp x (η x)) := by
  have hdecomp : weylShiftBilin g η x =
      ContinuousLinearMap.toLinearMap₁₂
          ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x) -
        (η x).toLinearMap.smulRight (η x).toLinearMap +
        ((1 / 2 : ℝ) * g x (g.sharp x (η x)) (g.sharp x (η x))) • (g x).toBilinForm := by
    ext a b; simp [weylShiftBilin]
  rw [hdecomp, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, ← g.sharp_eq_metricSharp x]
  have hnorm : (η x).toLinearMap (g.sharp x (η x)) = g x (g.sharp x (η x)) (g.sharp x (η x)) :=
    (g.apply_sharp_apply x (η x) (g.sharp x (η x))).symm
  rw [hnorm]; ring

end WeylConnectionFirstOrder

section WeylConnectionCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- When `η` is a smooth 1-form, `g.conformalTransitionTensor η` is a smooth section of
`Hom(TM, Hom(TM, TM))`. -/
theorem contMDiff_conformalTransitionTensor {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (g.conformalTransitionTensor η x)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Y hY
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Z hZ
  exact g.contMDiff_conformalTransitionTensor_apply hη hY hZ

/-- When `η` is a smooth 1-form, `g.weylConnection η` is a smooth (`C^∞`) connection on `TM`. -/
theorem contMDiffCovariantDerivative_weylConnection {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x))) :
    ContMDiffCovariantDerivative (g.weylConnection η) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    have hσ' : CMDiff ∞ (T% σ) := (contMDiffOn_univ.mp hσ).of_le (by simp)
    have hlc := contMDiffOn_univ.mp
      (ContMDiffCovariantDerivative.contMDiff (cov := g.leviCivitaConnection).contMDiff hσ)
    have hΓ := (g.contMDiff_conformalTransitionTensor hη).clm_bundle_apply hσ'
    refine (hlc.sub_section hΓ).contMDiffOn.congr fun x _ ↦ ?_
    congr 1; ext v; exact g.weylConnection_apply η σ x v

/-- **Curvature tensor of a Weyl connection** in terms of `g.leviCivitaConnection`. -/
theorem curvatureTensor_weylConnection_leviCivita {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (x : M) (w u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    (g.weylConnection η).curvatureTensor x w u z =
      g.leviCivitaConnection.curvatureTensor x w u z -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x w z • u +
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u z • w -
        (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x w u -
          g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u w) • z +
        g x u z • g.sharp x (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x w) -
        g x w z • g.sharp x (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) η x u) -
        (η x w * η x z - g x (g.sharp x (η x)) (g.sharp x (η x)) * g x w z) • u +
        (η x u * η x z - g x (g.sharp x (η x)) (g.sharp x (η x)) * g x u z) • w +
        (η x w * g x u z - η x u * g x w z) • g.sharp x (η x) := by
  intro _; let lc := g.leviCivitaConnection
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  rw [(g.weylConnection η).curvatureTensor_apply x hX hY hZ, lc.curvatureTensor_apply x hX hY hZ]
  have hnegA {V W : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (T% (fun y ↦ (-g.conformalTransitionTensor η y) (V y) (W y))) x :=
    (((g.contMDiff_conformalTransitionTensor_apply hη hV hW).neg_section) x).mdifferentiableAt
      (by simp)
  have hlcZ {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
      MDiffAt (T% (fun y ↦ lc Z y (V y))) x :=
    ((lc.contMDiff_apply hV (by simpa using hZ)) x).mdifferentiableAt (by simp)
  rw [show (g.weylConnection η).curvatureOperator X Y Z x =
        (lc.addOneForm (fun y ↦ -g.conformalTransitionTensor η y)).curvatureOperator X Y Z x by
        rw [weylConnection_def],
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero lc
      g.isLeviCivitaConnection_leviCivitaConnection.torsion _
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      (hlcZ hX) (hlcZ hY) (hnegA hZ hX) (hnegA hZ hY)]
  have hneg1 : (fun y ↦ (-g.conformalTransitionTensor η y) (Z y) (Y y)) =
      -(fun y ↦ g.conformalTransitionTensor η y (Z y) (Y y)) := rfl
  have hneg2 : (fun y ↦ (-g.conformalTransitionTensor η y) (Z y) (X y)) =
      -(fun y ↦ g.conformalTransitionTensor η y (Z y) (X y)) := rfl
  rw [hneg1, hneg2, lc.isCovariantDerivativeOnUniv.neg
      (((g.contMDiff_conformalTransitionTensor_apply hη hZ hY) x).mdifferentiableAt (by simp)),
    lc.isCovariantDerivativeOnUniv.neg
      (((g.contMDiff_conformalTransitionTensor_apply hη hZ hX) x).mdifferentiableAt (by simp))]
  simp only [_root_.neg_apply, map_neg]
  rw [show -lc (fun y ↦ g.conformalTransitionTensor η y (Z y) (Y y)) x (X x) -
        -g.conformalTransitionTensor η x (lc Z x (X x)) (Y x) -
        -g.conformalTransitionTensor η x (Z x) (lc Y x (X x)) =
        -(lc (fun y ↦ g.conformalTransitionTensor η y (Z y) (Y y)) x (X x) -
          g.conformalTransitionTensor η x (lc Z x (X x)) (Y x) -
          g.conformalTransitionTensor η x (Z x) (lc Y x (X x))) by abel,
    show -lc (fun y ↦ g.conformalTransitionTensor η y (Z y) (X y)) x (Y x) -
        -g.conformalTransitionTensor η x (lc Z x (Y x)) (X x) -
        -g.conformalTransitionTensor η x (Z x) (lc X x (Y x)) =
        -(lc (fun y ↦ g.conformalTransitionTensor η y (Z y) (X y)) x (Y x) -
          g.conformalTransitionTensor η x (lc Z x (Y x)) (X x) -
          g.conformalTransitionTensor η x (Z x) (lc X x (Y x))) by abel,
    leviCivitaConnection_conformalTransitionTensor g hη hY hZ x (X x),
    leviCivitaConnection_conformalTransitionTensor g hη hX hZ x (Y x), ← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun q ↦ ?_; rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_add, map_neg, map_smul, _root_.sub_apply, _root_.add_apply,
    _root_.neg_apply, _root_.smul_apply, smul_eq_mul, conformalTransitionTensor_apply,
    g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    g.apply_comm x (Z x) (Y x), g.apply_comm x (Z x) (X x), g.apply_comm x (Y x) (X x)]
  ring

/-- **Curvature tensor of a Weyl connection** expressed directly in terms of
`W := g.weylConnection η` and `(W_a η)_x`. -/
theorem curvatureTensor_weylConnection {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (x : M) (w u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    (g.weylConnection η).curvatureTensor x w u z =
      g.leviCivitaConnection.curvatureTensor x w u z -
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x w z • u +
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z • w -
        ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x w u -
          (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u w) • z +
        g x u z • g.sharp x ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x w) -
        g x w z • g.sharp x ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u) +
        (η x w * η x z - g x (g.sharp x (η x)) (g.sharp x (η x)) * g x w z) • u -
        (η x u * η x z - g x (g.sharp x (η x)) (g.sharp x (η x)) * g x u z) • w -
        (η x w * g x u z - η x u * g x w z) • g.sharp x (η x) := by
  intro _; have hηx := (hη x).mdifferentiableAt (by simp)
  rw [g.curvatureTensor_weylConnection_leviCivita hη x w u z, ← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun q ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    g.leviCivitaConnection_hom_trivial_self hηx, g.apply_comm x u w]
  ring

private lemma riemannTensor_weylConnection_aux {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (x : M) (w u z y : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    g.riemannTensor (g.weylConnection η) x w u z y =
      g.riemannTensor g.leviCivitaConnection x w u z y +
        kulkarniNomizu (weylShiftBilin g η x) (g x).toBilinForm w u z y -
        ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x w u -
          (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u w) * g x z y := by
  intro _
  rw [riemannTensor_apply, riemannTensor_apply, g.curvatureTensor_weylConnection hη x w u z]
  simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, g.apply_sharp_apply, ContinuousLinearMap.coe_coe, kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply, weylShiftBilin, LinearMap.mk₂_apply]
  ring

/-- **General-dimension Ricci decomposition of a Weyl connection** `W := g.weylConnection η`. -/
theorem ricciTensor_weylConnection_general {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (x : M) (u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    g.leviCivitaConnection.ricciTensor x u z =
      (g.weylConnection η).ricciTensor x u z +
        ((Module.finrank ℝ E : ℝ) - 2) * η x u * η x z -
        ((Module.finrank ℝ E : ℝ) - 2) * g x (g.sharp x (η x)) (g.sharp x (η x)) * g x u z -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z +
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x z u -
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)) * g x u z := by
  intro _
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hW := g.ricciTensor_eq_sum_riemannTensor_dualBasis (g.weylConnection η) x b u z
  have hlc := g.ricciTensor_eq_sum_riemannTensor_dualBasis g.leviCivitaConnection x b u z
  have hskew : ∑ i, ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x (d i) u -
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u (d i)) * g x z (b i) =
      (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x z u -
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z := by
    let φ : TangentSpace I x →ₗ[ℝ] ℝ :=
      ((ContinuousLinearMap.toLinearMap₁₂
          ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)).flip u) -
        ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u).toLinearMap
    have hrepr : ∑ i, g x z (b i) • d i = z := by
      have hd_coeff (i) : g x z (b i) = d.repr z i := by
        conv_lhs => rw [← d.sum_repr z]
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
        have happ (j) : g x (d j) (b i) = if i = j then 1 else 0 :=
          LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b j i
        simp only [happ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [hd_coeff]; exact d.sum_repr z
    have hφ : φ (∑ i, g x z (b i) • d i) = φ z := congrArg φ hrepr
    simp only [φ, map_sum, map_smul, LinearMap.sub_apply, LinearMap.flip_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
      mul_comm (g x z _)] at hφ
    exact hφ
  have hsumK := LinearMap.BilinForm.sum_kulkarniNomizu_dualBasis (g x).toBilinForm
    (g.nondegenerate x) (weylShiftBilin g η x) b u z
  simp only [riemannTensor_weylConnection_aux g hη, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← hlc] at hW
  dsimp only [d] at hskew
  rw [hsumK, hskew, metricTrace_weylShiftBilin g η x, TauCeti.finrank_tangentSpace] at hW
  simp only [weylShiftBilin, LinearMap.mk₂_apply, ContinuousLinearMap.toBilinForm_apply] at hW
  linarith

/-- **Four-dimensional Ricci decomposition of a Weyl connection** `W := g.weylConnection η`. -/
theorem ricciTensor_weylConnection {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (hdim : Module.finrank ℝ E = 4) (x : M) (u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    g.leviCivitaConnection.ricciTensor x u z =
      (g.weylConnection η).ricciTensor x u z + 2 * η x u * η x z -
        2 * g x (g.sharp x (η x)) (g.sharp x (η x)) * g x u z -
        3 * (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z +
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x z u -
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)) * g x u z := by
  intro _; have h := g.ricciTensor_weylConnection_general hη x u z
  dsimp only at h; rw [hdim] at h; linear_combination h

/-- **Skew-symmetric part of the Ricci tensor of a Weyl connection** in arbitrary dimension `n`:
`Ric^W(u, z) - Ric^W(z, u) = (dim E) ((W_u η)(z) - (W_z η)(u))`. -/
theorem ricciTensor_weylConnection_sub_swap_general {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (x : M) (u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    (g.weylConnection η).ricciTensor x u z - (g.weylConnection η).ricciTensor x z u =
      (Module.finrank ℝ E : ℝ) *
        ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z -
          (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x z u) := by
  intro _
  have h1 := g.ricciTensor_weylConnection_general hη x u z
  have h2 := g.ricciTensor_weylConnection_general hη x z u
  have hsym := g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u z
  dsimp only at h1 h2; rw [g.apply_comm x z u] at h2
  linear_combination -h1 + h2 + hsym

/-- **Four-dimensional skew-Ricci identity for a Weyl connection**:
`Ric^W(u, z) - Ric^W(z, u) = 4 * ((W_u η)(z) - (W_z η)(u))`. -/
theorem ricciTensor_weylConnection_sub_swap {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (hdim : Module.finrank ℝ E = 4) (x : M) (u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    (g.weylConnection η).ricciTensor x u z - (g.weylConnection η).ricciTensor x z u =
      4 * ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z -
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x z u) := by
  intro _; have h := g.ricciTensor_weylConnection_sub_swap_general hη x u z
  dsimp only at h; rw [hdim] at h; linear_combination h

/-- **General-dimension scalar curvature decomposition of a Weyl connection**. -/
theorem scalarCurvature_weylConnection_general {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (x : M) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    g.scalarCurvature g.leviCivitaConnection x =
      g.scalarCurvature (g.weylConnection η) x -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
          g x (g.sharp x (η x)) (g.sharp x (η x)) -
        2 * ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x)
            (ContinuousLinearMap.toLinearMap₁₂
              ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)) := by
  intro _
  let dW : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    ContinuousLinearMap.toLinearMap₁₂
      ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)
  have hdW_apply (a b : TangentSpace I x) :
      dW a b = (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x a b := rfl
  have hric : g.leviCivitaConnection.ricciTensor x =
      (g.weylConnection η).ricciTensor x +
        ((Module.finrank ℝ E : ℝ) - 2) • ((η x).toLinearMap.smulRight (η x).toLinearMap) -
        (((Module.finrank ℝ E : ℝ) - 2) * g x (g.sharp x (η x)) (g.sharp x (η x))) •
          (g x).toBilinForm -
        ((Module.finrank ℝ E : ℝ) - 1) • dW + dW.flip -
        (g x).toBilinForm.metricTrace (g.nondegenerate x) dW • (g x).toBilinForm := by
    ext u z
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.BilinForm.flip_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.toBilinForm_apply, hdW_apply, smul_eq_mul]
    have h := g.ricciTensor_weylConnection_general hη x u z
    dsimp only at h; rw [h]; dsimp only [dW]; ring
  rw [g.scalarCurvature_def, g.scalarCurvature_def, hric]
  simp only [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smulRight,
    LinearMap.BilinForm.metricTrace_self,
    LinearMap.BilinForm.metricTrace_flip (g.symm x) (g.nondegenerate x) dW,
    TauCeti.finrank_tangentSpace, ← g.sharp_eq_metricSharp x]
  have hnorm : (η x).toLinearMap (g.sharp x (η x)) = g x (g.sharp x (η x)) (g.sharp x (η x)) :=
    (g.apply_sharp_apply x (η x) (g.sharp x (η x))).symm
  rw [hnorm]; dsimp only [dW]; ring

/-- **Four-dimensional scalar curvature decomposition of a Weyl connection**:
`Scal_{g, ∇}(x) = Scal_{g, W}(x) - 6 |η|² - 6 tr_g(W η)`. -/
theorem scalarCurvature_weylConnection {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    g.scalarCurvature g.leviCivitaConnection x =
      g.scalarCurvature (g.weylConnection η) x -
        6 * g x (g.sharp x (η x)) (g.sharp x (η x)) -
        6 * (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)) := by
  intro _; have h := g.scalarCurvature_weylConnection_general hη x
  dsimp only at h; rw [hdim] at h; linear_combination h

/-- **Four-dimensional Schouten tensor decomposition via a Weyl connection**. -/
theorem schoutenTensor_weylConnection {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (hdim : Module.finrank ℝ E = 4) (x : M) (u z : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    g.schoutenTensor g.leviCivitaConnection x u z =
      η x u * η x z -
        (1 / 2 : ℝ) * g x (g.sharp x (η x)) (g.sharp x (η x)) * g x u z +
        (1 / 4 : ℝ) *
          ((g.weylConnection η).ricciTensor x u z + (g.weylConnection η).ricciTensor x z u) -
        (1 / 12 : ℝ) * g.scalarCurvature (g.weylConnection η) x * g x u z -
        (1 / 2 : ℝ) *
          ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u z +
            (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x z u) := by
  intro _
  have hR1 := g.ricciTensor_weylConnection hη hdim x u z
  have hR2 := g.ricciTensor_weylConnection hη hdim x z u
  have hsym := g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u z
  have hS := g.scalarCurvature_weylConnection hη hdim x
  dsimp only at hR1 hR2 hS; rw [g.apply_comm x z u] at hR2
  rw [g.schoutenTensor_apply, TauCeti.finrank_tangentSpace, hdim, hS]
  linear_combination (1 / 4 : ℝ) * hR1 + (1 / 4 : ℝ) * hR2 + (1 / 4 : ℝ) * hsym

end WeylConnectionCurvature

/-! ### 3. Conformal Rescalings $g = \Theta^2 g_0$ and Curvature Transformation Laws -/

section LogDerivForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **logarithmic derivative 1-form** `Υ_x = Θ(x)⁻¹ dΘ_x` of a real-valued function `Θ` on `M`.
-/
def logDerivForm (Θ : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ := (Θ x)⁻¹ • mvfderiv I Θ x

theorem logDerivForm_def (Θ : M → ℝ) (x : M) :
    logDerivForm (I := I) Θ x = (Θ x)⁻¹ • mvfderiv I Θ x := by rfl

@[simp, grind =] theorem logDerivForm_apply (Θ : M → ℝ) (x : M) (v : TangentSpace I x) :
    logDerivForm (I := I) Θ x v = (Θ x)⁻¹ * mvfderiv I Θ x v := by rfl

/-- Where `Θ x ≠ 0` and `Θ` is differentiable at `x`, `logDerivForm Θ x` equals `d(log ∘ Θ)_x`. -/
theorem logDerivForm_eq_mvfderiv_log {Θ : M → ℝ} {x : M} (hΘ : MDiffAt Θ x) (hΘ₀ : Θ x ≠ 0) :
    logDerivForm (I := I) Θ x = mvfderiv I (fun y ↦ Real.log (Θ y)) x := by
  ext v
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I) (φ := Real.log) (g := Θ)
    (Real.hasDerivAt_log hΘ₀).differentiableAt hΘ v
  rw [Function.comp_def, (Real.hasDerivAt_log hΘ₀).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] at hcomp
  exact hcomp.symm

section SmoothLogDeriv
variable [IsManifold I ∞ M]

/-- For any smooth nowhere-vanishing function `Θ`, `logDerivForm Θ` is a smooth section of the
cotangent bundle `Hom(TM, ℝ)`. -/
theorem contMDiff_logDerivForm {Θ : M → ℝ} (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ₀ : ∀ x, Θ x ≠ 0) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (logDerivForm (I := I) Θ x)) :=
  (hΘ.inv₀ hΘ₀).smul_section
    (ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hΘ))

/-- Differentiability at `x` of `logDerivForm Θ` for smooth nowhere-vanishing `Θ`. -/
theorem mdifferentiableAt_logDerivForm {Θ : M → ℝ} (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ₀ : ∀ y, Θ y ≠ 0) (x : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (logDerivForm (I := I) Θ y)) x :=
  ((contMDiff_logDerivForm (I := I) hΘ hΘ₀) x).mdifferentiableAt (by simp)

/-- **Symmetry of `∇(logDerivForm Θ)`** for any torsion-free connection `cov`:
`(∇_u Υ)_x(v) = (∇_v Υ)_x(u)`. -/
theorem hom_trivial_logDerivForm_comm [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (ht : cov.torsion = 0)
    {Θ : M → ℝ} (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ₀ : ∀ y, Θ y ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    cov.hom (CovariantDerivative.trivial ℝ) (logDerivForm (I := I) Θ) x u v =
      cov.hom (CovariantDerivative.trivial ℝ) (logDerivForm (I := I) Θ) x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let φ : M → ℝ := fun y ↦ Real.log (Θ y)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hΘ.log hΘ₀
  have hfun : logDerivForm (I := I) Θ = mvfderiv I φ := funext fun y ↦
    logDerivForm_eq_mvfderiv_log ((hΘ y).mdifferentiableAt (by simp)) (hΘ₀ y)
  have hdφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (mvfderiv I φ y)) x :=
    hfun ▸ mdifferentiableAt_logDerivForm hΘ hΘ₀ x
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hUx : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVx : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  rw [hfun, cov.hom_apply (CovariantDerivative.trivial ℝ) hdφ hVx (U x),
    cov.hom_apply (CovariantDerivative.trivial ℝ) hdφ hUx (V x),
    CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply]
  have hcomm := mvfderiv_mlieBracket (hφ x) (by simp) hUx hVx
  have hbr : mvfderiv I φ x (cov V x (U x)) - mvfderiv I φ x (cov U x (V x)) =
      mvfderiv I φ x (mlieBracket I U V x) := by
    rw [← map_sub, (cov.torsion_eq_zero_iff.mp ht) hUx hVx]
  linarith

end SmoothLogDeriv
end LogDerivForm

section ConformalRescaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The conformally rescaled nondegenerate metric `(x, v, w) ↦ f x * g x v w` for a smooth
nowhere-vanishing conformal factor `f : M → ℝ` of arbitrary sign. -/
@[expose] def rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨fun x ↦ f x • g x, hf.smul_section g.contMDiff⟩
  symm x := (g.symm x).smul (f x)
  nondegenerate x :=
    ⟨fun v hv ↦ (g.nondegenerate x).1 v fun w ↦
      (mul_eq_zero.mp (by simpa using hv w)).resolve_left (hf₀ x),
     fun v hv ↦ (g.nondegenerate x).2 v fun w ↦
      (mul_eq_zero.mp (by simpa using hv w)).resolve_left (hf₀ x)⟩

/-- Pointwise unfolding identity for `rescale` as a continuous bilinear form on `T_x M`. -/
theorem rescale_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (x : M) :
    (g.rescale f hf hf₀) x = f x • g x := by rfl

@[simp, grind =]
theorem rescale_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (x : M) (v w : TangentSpace I x) :
    (g.rescale f hf hf₀) x v w = f x * g x v w := by rfl

@[simp]
theorem rescale_one (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.rescale (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) = g := by
  ext x v w; simp

@[simp]
theorem rescale_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    (g.rescale f hf hf₀).rescale (fun y ↦ (f y)⁻¹) (hf.inv₀ hf₀)
      (fun y ↦ inv_ne_zero (hf₀ y)) = g := by
  ext x v w; simp [inv_mul_cancel_left₀ (hf₀ x)]

@[simp]
theorem rescale_symm_left (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    (g.rescale (fun y ↦ (f y)⁻¹) (hf.inv₀ hf₀) (fun y ↦ inv_ne_zero (hf₀ y))).rescale f hf hf₀ =
      g := by
  ext x v w; simp [mul_inv_cancel_left₀ (hf₀ x)]

/-- Iterated conformal rescaling multiplies the conformal factors. -/
theorem rescale_rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh₀ : ∀ x, h x ≠ 0) :
    (g.rescale f hf hf₀).rescale h hh hh₀ =
      g.rescale (fun y ↦ h y * f y) (hh.mul hf) (fun y ↦ mul_ne_zero (hh₀ y) (hf₀ y)) := by
  ext x v w; simp [mul_assoc]

/-- Conformal rescalings by two smooth nowhere-vanishing factors commute. -/
theorem rescale_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh₀ : ∀ x, h x ≠ 0) :
    (g.rescale f hf hf₀).rescale h hh hh₀ = (g.rescale h hh hh₀).rescale f hf hf₀ := by
  ext x v w; simp; ring

/-- On a nontrivial model space, the conformal factor of a rescaled metric is uniquely
determined. -/
theorem rescale_inj [Nontrivial E] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f h : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f} {hf₀ : ∀ x, f x ≠ 0}
    {hh : ContMDiff I 𝓘(ℝ) ∞ h} {hh₀ : ∀ x, h x ≠ 0} :
    g.rescale f hf hf₀ = g.rescale h hh hh₀ ↔ f = h := by
  refine ⟨fun heq ↦ funext fun x ↦ ?_, fun heq ↦ by subst heq; rfl⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : TangentSpace I x := (tangentSpaceCastModel I x).symm v₀
  have hv : v ≠ 0 := (tangentSpaceCastModel I x).symm.map_ne_zero_iff.mpr hv₀
  have hne : ∃ w : TangentSpace I x, g x v w ≠ 0 := by
    by_contra hall; push Not at hall; exact hv ((g.nondegenerate x).1 v hall)
  obtain ⟨w, hw⟩ := hne
  have hvw := congrArg (fun g' : ContMDiffNondegenerateMetric (I := I) (M := M) ↦ g' x v w) heq
  exact mul_right_cancel₀ hw (by simpa only [rescale_apply] using hvw)

/-- The **conformally rescaled nondegenerate metric** `g = Θ^2 g₀` associated to `g₀` and a smooth
positive conformal factor `Θ : M → (0, ∞)`. -/
def conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  g₀.rescale (fun x ↦ Θ x ^ 2) (hΘ.pow 2) (fun x ↦ pow_ne_zero 2 (hΘ_pos x).ne')

theorem conformalScale_def (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (x : M) (u v : TangentSpace I x) :
    g₀.conformalScale Θ hΘ hΘ_pos x u v = Θ x ^ 2 * g₀ x u v := by rfl

@[simp, grind =] theorem conformalScale_apply (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (x : M) (u v : TangentSpace I x) :
    g₀.conformalScale Θ hΘ hΘ_pos x u v = Θ x ^ 2 * g₀ x u v := by rfl

/-- Rescaling by `1` acts as the identity. -/
@[simp] theorem conformalScale_one (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g₀.conformalScale (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_pos) = g₀ := by ext x u v; simp

/-- Iterated conformal rescaling multiplies the conformal factors. -/
theorem conformalScale_conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ₁ : M → ℝ) (hΘ₁ : ContMDiff I 𝓘(ℝ) ∞ Θ₁) (hΘ₁_pos : ∀ x, 0 < Θ₁ x)
    (Θ₂ : M → ℝ) (hΘ₂ : ContMDiff I 𝓘(ℝ) ∞ Θ₂) (hΘ₂_pos : ∀ x, 0 < Θ₂ x) :
    (g₀.conformalScale Θ₁ hΘ₁ hΘ₁_pos).conformalScale Θ₂ hΘ₂ hΘ₂_pos =
      g₀.conformalScale (fun x ↦ Θ₂ x * Θ₁ x) (hΘ₂.mul hΘ₁)
        (fun x ↦ mul_pos (hΘ₂_pos x) (hΘ₁_pos x)) := by
  ext x u v; simp only [conformalScale_apply]; ring

/-- Rescaling `Θ^2 g₀` by `Θ⁻¹` recovers `g₀`. -/
theorem conformalScale_inv (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) :
    (g₀.conformalScale Θ hΘ hΘ_pos).conformalScale (fun x ↦ (Θ x)⁻¹)
      (hΘ.inv₀ fun x ↦ (hΘ_pos x).ne') (fun x ↦ inv_pos.mpr (hΘ_pos x)) = g₀ := by
  ext x u v
  simp only [conformalScale_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 (hΘ_pos x).ne')]

/-- Two smooth nondegenerate metrics `g, g₀` on `M` **are conformally related** if `g = Θ^2 g₀`
for some smooth positive function `Θ : M → (0, ∞)`. -/
def AreConformallyRelated (g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x),
    g = g₀.conformalScale Θ hΘ hΘ_pos

theorem areConformallyRelated_def (g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AreConformallyRelated g g₀ ↔
      ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x),
        g = g₀.conformalScale Θ hΘ hΘ_pos := Iff.rfl

@[simp, grind =] theorem areConformallyRelated_iff
    (g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AreConformallyRelated g g₀ ↔
      ∃ (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x),
        g = g₀.conformalScale Θ hΘ hΘ_pos := Iff.rfl

/-- Reflexivity of `AreConformallyRelated`. -/
theorem areConformallyRelated_refl (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AreConformallyRelated g g :=
  ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, g.conformalScale_one.symm⟩

/-- Symmetry of `AreConformallyRelated`. -/
theorem AreConformallyRelated.symm {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) : AreConformallyRelated g₀ g := by
  rcases h with ⟨Θ, hΘ, hΘ_pos, rfl⟩
  exact ⟨fun x ↦ (Θ x)⁻¹, hΘ.inv₀ fun x ↦ (hΘ_pos x).ne', fun x ↦ inv_pos.mpr (hΘ_pos x),
    (g₀.conformalScale_inv Θ hΘ hΘ_pos).symm⟩

/-- Transitivity of `AreConformallyRelated`. -/
theorem AreConformallyRelated.trans {g₁ g₂ g₃ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h₁₂ : AreConformallyRelated g₁ g₂) (h₂₃ : AreConformallyRelated g₂ g₃) :
    AreConformallyRelated g₁ g₃ := by
  rcases h₁₂ with ⟨Θ₁, hΘ₁, hΘ₁_pos, rfl⟩; rcases h₂₃ with ⟨Θ₂, hΘ₂, hΘ₂_pos, rfl⟩
  exact ⟨fun x ↦ Θ₁ x * Θ₂ x, hΘ₁.mul hΘ₂, fun x ↦ mul_pos (hΘ₁_pos x) (hΘ₂_pos x),
    g₃.conformalScale_conformalScale Θ₂ hΘ₂ hΘ₂_pos Θ₁ hΘ₁ hΘ₁_pos⟩

/-- `AreConformallyRelated` is reflexive (`Std.Refl`). -/
instance instReflAreConformallyRelated :
    Std.Refl (AreConformallyRelated (I := I) (M := M)) := ⟨areConformallyRelated_refl⟩

/-- `AreConformallyRelated` is symmetric (`Std.Symm`). -/
instance instSymmAreConformallyRelated :
    Std.Symm (AreConformallyRelated (I := I) (M := M)) := ⟨fun _ _ h ↦ h.symm⟩

/-- `AreConformallyRelated` is transitive (`IsTrans`). -/
instance instIsTransAreConformallyRelated :
    IsTrans (ContMDiffNondegenerateMetric (I := I) (M := M))
      (AreConformallyRelated (I := I) (M := M)) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩

/-- `AreConformallyRelated` is an equivalence relation on smooth nondegenerate metrics on `M`. -/
theorem equivalence_areConformallyRelated :
    Equivalence (AreConformallyRelated (I := I) (M := M)) :=
  ⟨areConformallyRelated_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The **conformal equivalence setoid** on `ContMDiffNondegenerateMetric`. -/
@[expose] def conformalSetoid : Setoid (ContMDiffNondegenerateMetric (I := I) (M := M)) :=
  ⟨AreConformallyRelated, equivalence_areConformallyRelated⟩

section FiniteDimConformal
variable [FiniteDimensional ℝ E]

/-- Musical flat under conformal rescaling: `(f g)♭ = f • g♭`. -/
@[simp]
theorem rescale_flat (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (x : M) (v : TangentSpace I x) :
    (g.rescale f hf hf₀).flat x v = f x • g.flat x v := by ext w; simp

/-- Musical sharp under conformal rescaling: `(f g)♯ = f⁻¹ • g♯`. -/
@[simp]
theorem rescale_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (x : M) (α : Module.Dual ℝ (TangentSpace I x)) :
    (g.rescale f hf hf₀).sharp x α = (f x)⁻¹ • g.sharp x α := by
  rw [eq_comm, eq_sharp_iff]; intro w; simp [← mul_assoc, inv_mul_cancel₀ (hf₀ x)]

variable (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Conformal invariance of `conformalTransitionTensor` under arbitrary-sign rescaling `f g₀`. -/
@[simp]
theorem conformalTransitionTensor_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf₀ : ∀ x, f x ≠ 0) (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g₀.rescale f hf hf₀).conformalTransitionTensor η x = g₀.conformalTransitionTensor η x := by
  ext y v
  simp only [conformalTransitionTensor_apply, rescale_apply, rescale_sharp, smul_smul]
  rw [mul_right_comm (f x), mul_inv_cancel₀ (hf₀ x), one_mul]

/-- Musical sharp under conformal rescaling: `(Θ^2 g₀)♯ = (Θ^2)⁻¹ • g₀♯`. -/
@[simp, grind =] theorem sharp_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (x : M) (φ : Module.Dual ℝ (TangentSpace I x)) :
    (g₀.conformalScale Θ hΘ hΘ_pos).sharp x φ = (Θ x ^ 2)⁻¹ • g₀.sharp x φ :=
  g₀.rescale_sharp (fun y ↦ Θ y ^ 2) (hΘ.pow 2) (fun y ↦ pow_ne_zero 2 (hΘ_pos y).ne') x φ

/-- Conformal invariance of `conformalTransitionTensor` under `conformalScale`. -/
@[simp]
theorem conformalTransitionTensor_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g₀.conformalScale Θ hΘ hΘ_pos).conformalTransitionTensor η x =
      g₀.conformalTransitionTensor η x :=
  g₀.conformalTransitionTensor_rescale (fun y ↦ Θ y ^ 2) (hΘ.pow 2)
    (fun y ↦ pow_ne_zero 2 (hΘ_pos y).ne') η x

/-- **Fundamental bridge between conformal rescaling and Weyl connections**: for
`g = g₀.conformalScale Θ hΘ hΘ_pos` and `Υ = logDerivForm Θ`, `g.weylConnection Υ` is a Levi-Civita
connection of `g₀`. -/
theorem isLeviCivitaConnection_weylConnection_logDerivForm (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) :
    g₀.IsLeviCivitaConnection
      ((g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ)) := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  refine ⟨g₀.isMetricCompatible_def.mpr fun x Y Z hY hZ v ↦ ?_, g.torsion_weylConnection_eq_zero Υ⟩
  have hΘx : MDiffAt Θ x := (hΘ x).mdifferentiableAt (by simp)
  have hΘne : Θ x ≠ 0 := (hΘ_pos x).ne'
  have hΘ2ne : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 hΘne
  have hinv_diff : MDiffAt (fun y ↦ (Θ y ^ 2)⁻¹) x :=
    (((hΘ.pow 2).inv₀ fun y ↦ pow_ne_zero 2 (hΘ_pos y).ne') x).mdifferentiableAt (by simp)
  have hd_inv : mvfderiv I (fun y ↦ (Θ y ^ 2)⁻¹) x v = -2 * (Θ x ^ 2)⁻¹ * Υ x v := by
    have hderiv := (hasDerivAt_pow 2 (Θ x)).inv hΘ2ne
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
      (φ := (fun t : ℝ ↦ t ^ 2)⁻¹) (g := Θ) hderiv.differentiableAt hΘx v
    change mvfderiv I (fun y ↦ (Θ y ^ 2)⁻¹) x v = _ at hcomp
    rw [hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hcomp
    have hpow1 : Θ x ^ (2 - 1) = Θ x := pow_one (Θ x)
    rw [hpow1, Nat.cast_ofNat] at hcomp
    rw [hcomp, logDerivForm_apply]; field_simp
  have hg_eq : (fun y ↦ g₀ y (Y y) (Z y)) =
      (fun y ↦ (Θ y ^ 2)⁻¹) * fun y ↦ g y (Y y) (Z y) := by
    funext y; simp [g, inv_mul_cancel_left₀ (pow_ne_zero 2 (hΘ_pos y).ne')]
  have hweyl := g.derivBilinearTensor_weylConnection Υ x (Y x) (Z x) v
  rw [(g.weylConnection Υ).derivBilinearTensor_apply
      (fun _ _ ↦ g.mdifferentiableAt_apply (by simp)) hY hZ v] at hweyl
  rw [hg_eq, mvfderiv_mul hinv_diff (g.mdifferentiableAt_apply (by simp) hY hZ)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hd_inv]
  have hscale (a b : TangentSpace I x) : g₀ x a b = (Θ x ^ 2)⁻¹ * g x a b := by
    simp [g, inv_mul_cancel_left₀ hΘ2ne]
  rw [hscale, hscale]; dsimp only [g, Υ] at hweyl ⊢
  linear_combination (Θ x ^ 2)⁻¹ * hweyl

/-- **Conformal transformation of the Levi-Civita connection**: on every vector field `Y`
differentiable at `x`, `∇^{g₀}_v Y = ∇^g_v Y - Γ_g(Υ)_x(Y_x, v)`. -/
theorem leviCivitaConnection_of_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    g₀.leviCivitaConnection Y x v =
      (g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ) Y x v :=
  g₀.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (g₀.isLeviCivitaConnection_weylConnection_logDerivForm Θ hΘ hΘ_pos) hY v

/-- **Conformal transformation of the induced 1-form connection** for `g = Θ^2 g₀`. -/
theorem hom_trivial_of_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) {α : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x) (v w : TangentSpace I x) :
    g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α x v w =
      (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.hom
          (CovariantDerivative.trivial ℝ) α x v w +
        α x ((g₀.conformalScale Θ hΘ hΘ_pos).conformalTransitionTensor
          (logDerivForm (I := I) Θ) x v w) := by
  rw [g₀.leviCivitaConnection.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα v w,
    g₀.leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos (mdifferentiableAt_extend I E w) v,
    ← ((g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ)).hom_apply_eq_extend
      (CovariantDerivative.trivial ℝ) hα v w,
    (g₀.conformalScale Θ hΘ hΘ_pos).hom_trivial_weylConnection_eq_add _ hα v w]

end FiniteDimConformal
end ConformalRescaling

section ConformalCurvatureLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Equality of `(1, 3)` curvature tensors between `g₀.leviCivitaConnection` and
`(g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm Θ)`. -/
theorem curvatureTensor_of_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (x : M) :
    let _ : ContMDiffCovariantDerivative
        ((g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ)) ∞ :=
      (g₀.conformalScale Θ hΘ hΘ_pos).contMDiffCovariantDerivative_weylConnection
        (contMDiff_logDerivForm hΘ fun y ↦ (hΘ_pos y).ne')
    g₀.leviCivitaConnection.curvatureTensor x =
      ((g₀.conformalScale Θ hΘ hΘ_pos).weylConnection
        (logDerivForm (I := I) Θ)).curvatureTensor x := by
  intro hW_sm
  let W := (g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ)
  let _ : ContMDiffCovariantDerivative W ∞ := hW_sm
  have hLC := g₀.isLeviCivitaConnection_leviCivitaConnection
  have hW := g₀.isLeviCivitaConnection_weylConnection_logDerivForm Θ hΘ hΘ_pos
  ext u v w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [g₀.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    W.curvatureTensor_apply x hX hY hZ, curvatureOperator_apply, curvatureOperator_apply]
  have hYZ : (fun y ↦ g₀.leviCivitaConnection Z y (Y y)) = fun y ↦ W Z y (Y y) :=
    funext fun y ↦ hLC.uniqueness hW ((hZ y).mdifferentiableAt (by simp)) (Y y)
  have hXZ : (fun y ↦ g₀.leviCivitaConnection Z y (X y)) = fun y ↦ W Z y (X y) :=
    funext fun y ↦ hLC.uniqueness hW ((hZ y).mdifferentiableAt (by simp)) (X y)
  rw [hYZ, hXZ,
    hLC.uniqueness hW (((W.contMDiff_apply hY (by simpa using hZ)) x).mdifferentiableAt (by simp))
      (X x),
    hLC.uniqueness hW (((W.contMDiff_apply hX (by simpa using hZ)) x).mdifferentiableAt (by simp))
      (Y x),
    hLC.uniqueness hW ((hZ x).mdifferentiableAt (by simp)) (mlieBracket I X Y x)]

/-- Equality of Ricci tensors between `g₀.leviCivitaConnection` and
`(g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm Θ)`. -/
theorem ricciTensor_of_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (x : M) :
    let _ : ContMDiffCovariantDerivative
        ((g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ)) ∞ :=
      (g₀.conformalScale Θ hΘ hΘ_pos).contMDiffCovariantDerivative_weylConnection
        (contMDiff_logDerivForm hΘ fun y ↦ (hΘ_pos y).ne')
    g₀.leviCivitaConnection.ricciTensor x =
      ((g₀.conformalScale Θ hΘ hΘ_pos).weylConnection (logDerivForm (I := I) Θ)).ricciTensor x := by
  intro _; ext u v
  rw [g₀.leviCivitaConnection.ricciTensor_apply, CovariantDerivative.ricciTensor_apply]
  have hcurv := g₀.curvatureTensor_of_conformalScale Θ hΘ hΘ_pos x
  dsimp only at hcurv; rw [hcurv]

/-- **Conformal transformation law of the Schouten tensor** (`3 ≤ dim E`):
`P_g(u, v) = P_{g₀}(u, v) - Υ(u) Υ(v) + (1 / 2) |Υ|_g^2 g(u, v) - (∇^g_v Υ)(u)`. -/
theorem schoutenTensor_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : 3 ≤ Module.finrank ℝ E) (x : M) (u v : TangentSpace I x) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let Υ := logDerivForm (I := I) Θ
    g.schoutenTensor g.leviCivitaConnection x u v =
      g₀.schoutenTensor g₀.leviCivitaConnection x u v - Υ x u * Υ x v +
        (1 / 2 : ℝ) * g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) * g x u v -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x v u := by
  intro g Υ
  have hΥ := contMDiff_logDerivForm (I := I) hΘ fun y ↦ (hΘ_pos y).ne'
  let W := g.weylConnection Υ
  let _ : ContMDiffCovariantDerivative W ∞ := g.contMDiffCovariantDerivative_weylConnection hΥ
  have hΥx := (hΥ x).mdifferentiableAt (by simp)
  have hsymW := hom_trivial_logDerivForm_comm W (g.torsion_weylConnection_eq_zero Υ) hΘ
    (fun y ↦ (hΘ_pos y).ne') x v u
  have hΘne : Θ x ≠ 0 := (hΘ_pos x).ne'
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 hΘne
  have hRic_eq : g₀.leviCivitaConnection.ricciTensor x = W.ricciTensor x :=
    g₀.ricciTensor_of_conformalScale Θ hΘ hΘ_pos x
  have hscal_rel : g.scalarCurvature W x =
      (Θ x ^ 2)⁻¹ * g₀.scalarCurvature g₀.leviCivitaConnection x := by
    rw [g.scalarCurvature_def, g₀.scalarCurvature_def, hRic_eq]
    exact LinearMap.BilinForm.metricTrace_smul_metric (g₀ x).toBilinForm (g₀.nondegenerate x) hΘ2
      (W.ricciTensor x)
  have hscal_prod : g₀.scalarCurvature g₀.leviCivitaConnection x /
        (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g₀ x u v =
      g.scalarCurvature W x / (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u v := by
    have hg_apply : g x u v = Θ x ^ 2 * g₀ x u v := rfl
    rw [hscal_rel, hg_apply]; field_simp
  have hR := g.ricciTensor_weylConnection_general hΥ x u v
  have hS := g.scalarCurvature_weylConnection_general hΥ x
  dsimp only at hR hS
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  rw [g.schoutenTensor_apply, g₀.schoutenTensor_apply, TauCeti.finrank_tangentSpace, hscal_prod,
    hR, hS, hRic_eq, g.leviCivitaConnection_hom_trivial_self hΥx v u, g.apply_comm x v u]
  dsimp only [W, Υ] at hsymW ⊢; rw [hsymW]; field_simp; ring

/-- **Conformal scaling law of the `(0, 4)` Weyl tensor** (`dim E ≠ 2`):
`W_g = Θ^2 • W_{g₀}` for `g = g₀.conformalScale Θ hΘ hΘ_pos`. -/
theorem weylTensor_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    g.weylTensor g.leviCivitaConnection x =
      (Θ x ^ 2) • g₀.weylTensor g₀.leviCivitaConnection x := by
  intro g
  rcases le_or_gt (Module.finrank ℝ E) 1 with h1 | h3
  · have h1' : Module.finrank ℝ (TangentSpace I x) ≤ 1 := by rwa [TauCeti.finrank_tangentSpace]
    rw [g.weylTensor_eq_zero_of_curvatureTensor_eq_zero _ x
        (g.leviCivitaConnection.curvatureTensor_eq_zero_of_finrank_le_one x h1'),
      g₀.weylTensor_eq_zero_of_curvatureTensor_eq_zero _ x
        (g₀.leviCivitaConnection.curvatureTensor_eq_zero_of_finrank_le_one x h1'), smul_zero]
  · let Υ := logDerivForm (I := I) Θ
    have hΥ := contMDiff_logDerivForm (I := I) hΘ fun y ↦ (hΘ_pos y).ne'
    let W := g.weylConnection Υ
    let _ : ContMDiffCovariantDerivative W ∞ := g.contMDiffCovariantDerivative_weylConnection hΥ
    have hΥx := (hΥ x).mdifferentiableAt (by simp)
    have hsymW (a b : TangentSpace I x) :=
      hom_trivial_logDerivForm_comm W (g.torsion_weylConnection_eq_zero Υ) hΘ
        (fun y ↦ (hΘ_pos y).ne') x a b
    have hsymlc (a b : TangentSpace I x) :=
      hom_trivial_logDerivForm_comm g.leviCivitaConnection
        g.isLeviCivitaConnection_leviCivitaConnection.torsion hΘ (fun y ↦ (hΘ_pos y).ne') x a b
    ext w u z y; simp only [LinearMap.smul_apply, smul_eq_mul, weylTensor_apply]
    have hcurv : g₀.leviCivitaConnection.curvatureTensor x = W.curvatureTensor x :=
      g₀.curvatureTensor_of_conformalScale Θ hΘ hΘ_pos x
    have hRm : Θ x ^ 2 * g₀.riemannTensor g₀.leviCivitaConnection x w u z y =
        g.riemannTensor W x w u z y := by rw [riemannTensor_apply, riemannTensor_apply, hcurv]; rfl
    have hRmW := riemannTensor_weylConnection_aux g hΥ x w u z y
    dsimp only at hRmW
    have hsymW' : (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x w u =
        (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x u w := hsymW w u
    rw [hsymW', sub_self, zero_mul, sub_zero, ← hRm] at hRmW
    have hP (a b : TangentSpace I x) :
        g₀.schoutenTensor g₀.leviCivitaConnection x a b =
          g.schoutenTensor g.leviCivitaConnection x a b + weylShiftBilin g Υ x a b := by
      have hsch := g₀.schoutenTensor_conformalScale Θ hΘ hΘ_pos (by omega) x a b; dsimp only at hsch
      have hslc : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x b a =
          g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x a b := hsymlc b a
      rw [weylShiftBilin_apply g hΥx a b]; rw [hslc] at hsch; linarith
    have hg_apply (a b : TangentSpace I x) : g x a b = Θ x ^ 2 * g₀ x a b := rfl
    have hK : kulkarniNomizu (g₀.schoutenTensor g₀.leviCivitaConnection x)
        (g₀ x).toBilinForm w u z y * Θ x ^ 2 =
        kulkarniNomizu (g.schoutenTensor g.leviCivitaConnection x) (g x).toBilinForm w u z y +
          kulkarniNomizu (weylShiftBilin g Υ x) (g x).toBilinForm w u z y := by
      simp only [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply, hP, hg_apply]; ring
    linarith

/-- Pointwise evaluation of `weylTensor_conformalScale`. -/
theorem weylTensor_conformalScale_apply (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : Module.finrank ℝ E ≠ 2) (x : M) (u v w z : TangentSpace I x) :
    (g₀.conformalScale Θ hΘ hΘ_pos).weylTensor
        (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection x u v w z =
      Θ x ^ 2 * g₀.weylTensor g₀.leviCivitaConnection x u v w z := by
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    congr($(g₀.weylTensor_conformalScale Θ hΘ hΘ_pos hn x) u v w z)

/-- **Conformal invariance of the `(1, 3)` Weyl endomorphism** (`dim E ≠ 2`):
`C_{g₀} = C_{Θ^2 g₀}`. -/
theorem weylEndo_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g₀.weylEndo g₀.leviCivitaConnection x =
      (g₀.conformalScale Θ hΘ hΘ_pos).weylEndo
        (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection x := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos
  ext u v w; rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    g.apply_weylEndo_eq_weylTensor, g₀.conformalScale_apply, g₀.apply_weylEndo_eq_weylTensor,
    g₀.weylTensor_conformalScale_apply Θ hΘ hΘ_pos hn x u v w z, sub_self]

/-- **Conformal scaling law of the quadratic Weyl scalar** (`dim E ≠ 2`):
`W_{g₀} ·_{g₀} W_{g₀} = Θ^4 (W_g ·_g W_g)` for `g = g₀.conformalScale Θ hΘ hΘ_pos`. -/
theorem weylScalar_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g₀.weylScalar x = Θ x ^ 4 * (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos
  have hΘne : Θ x ≠ 0 := (hΘ_pos x).ne'
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 hΘne
  have hg_scalar : g.weylScalar x = ((Θ x ^ 2) ^ 2 / (Θ x ^ 2) ^ 4) * g₀.weylScalar x := by
    rw [weylScalar_def, g₀.weylScalar_def, g₀.weylTensor_conformalScale Θ hΘ hΘ_pos hn x]
    exact LinearMap.BilinForm.weylQuadScalar_smul_metric_smul (g₀ x).toBilinForm
      (g₀.nondegenerate x) hΘ2 (Θ x ^ 2) (g₀.weylTensor g₀.leviCivitaConnection x)
  rw [hg_scalar]; field_simp

private lemma cotton_conformal_algebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g P H : LinearMap.BilinForm ℝ V) (υ : V →ₗ[ℝ] ℝ) (s : V)
    (hg : ∀ u v, g u v = g v u) (hP : ∀ u v, P u v = P v u) (hH : ∀ u v, H u v = H v u)
    (hs : ∀ w, g s w = υ w)
    (x y z dXY dXZ dYZ dZY : V) (mXY mXZ sZY sYZ w : ℝ)
    (hric : sZY - sYZ = -w - kulkarniNomizu P g x s z y) :
    let P₀ (u v : V) : ℝ := P u v + H u v + υ u * υ v - (1 / 2 : ℝ) * g s s * g u v
    let Γ (u v : V) : V := υ v • u + υ u • v - g u v • s
    (mXY + (sZY + H dXZ y + H x dYZ) + ((H z x + υ dXZ) * υ y + υ x * (H z y + υ dYZ)) -
        H z s * g x y - (1 / 2 : ℝ) * g s s * (g dXZ y + g x dYZ) -
        P₀ (dXZ - Γ x z) y - P₀ x (dYZ - Γ y z)) -
      (mXZ + (sYZ + H dXY z + H x dZY) + ((H y x + υ dXY) * υ z + υ x * (H y z + υ dZY)) -
        H y s * g x z - (1 / 2 : ℝ) * g s s * (g dXY z + g x dZY) -
        P₀ (dXY - Γ x y) z - P₀ x (dZY - Γ z y)) =
      (mXY - P dXZ y - P x dYZ) - (mXZ - P dXY z - P x dZY) - w := by
  intro P₀ Γ; dsimp only [P₀, Γ]
  have hws (u : V) : g u s = υ u := by rw [hg, hs]
  rw [kulkarniNomizu_apply, hs z, hs y] at hric
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hs, hws]
  rw [hH z x, hH y x, hH z y, hH s y, hH s z, hP z y, hg z y]
  linear_combination hric

/-- **Conformal transformation law of the Cotton tensor** (`3 ≤ dim E`):
`Cot_{g₀}(a, e, b) = Cot_g(a, e, b) - W_g(a, Υ^{♯_g}, b, e)`. -/
theorem cottonTensor_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : 3 ≤ Module.finrank ℝ E) (x : M) (a e b : TangentSpace I x) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let Υ := logDerivForm (I := I) Θ
    g₀.cottonTensor g₀.leviCivitaConnection x a e b =
      g.cottonTensor g.leviCivitaConnection x a e b -
        g.weylTensor g.leviCivitaConnection x a (g.sharp x (Υ x)) b e := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro g Υ
  let lc := g.leviCivitaConnection; let lct := g₀.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hΥ := contMDiff_logDerivForm (I := I) hΘ fun y ↦ (hΘ_pos y).ne'
  let S : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (Υ y)
  have hS : CMDiff ∞ (T% S) := g.contMDiff_sharp le_rfl hΥ
  have hH_comm (y : M) (u v : TangentSpace I y) : g y (lc S y u) v = g y (lc S y v) u := by
    have heq (w q : TangentSpace I y) :
        g y (lc S y w) q = lc.hom (CovariantDerivative.trivial ℝ) Υ y w q := by
      dsimp only [S, lc]
      rw [g.leviCivitaConnection_sharp_apply ((hΥ y).mdifferentiableAt (by simp)) w,
        g.apply_sharp_apply]; rfl
    rw [heq, heq]
    exact hom_trivial_logDerivForm_comm lc hlc.torsion hΘ (fun z ↦ (hΘ_pos z).ne') y u v
  have hP_law (y : M) (u v : TangentSpace I y) :
      g₀.schoutenTensor lct y u v =
        g.schoutenTensor lc y u v + g y (lc S y u) v + Υ y u * Υ y v -
          (1 / 2 : ℝ) * g y (S y) (S y) * g y u v := by
    have hsch := g₀.schoutenTensor_conformalScale Θ hΘ hΘ_pos hn y u v; dsimp only at hsch
    have heq : lc.hom (CovariantDerivative.trivial ℝ) Υ y v u = g y (lc S y u) v := by
      rw [hH_comm y u v]; dsimp only [S, lc]
      rw [g.leviCivitaConnection_sharp_apply ((hΥ y).mdifferentiableAt (by simp)) v,
        g.apply_sharp_apply]; rfl
    dsimp only [lc] at heq; rw [heq] at hsch; linarith
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ e
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  have hXx : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYx : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZx : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hSx : MDiffAt (T% S) x := (hS x).mdifferentiableAt (by simp)
  have hd_step (W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ g₀.schoutenTensor lct y (X y) (W y)) x v =
        mvfderiv I (fun y ↦ g.schoutenTensor lc y (X y) (W y)) x v +
          (g x (lc.secondCovariantDerivative lc S x v (W x)) (X x) +
            g x (lc S x (lc X x v)) (W x) + g x (lc S x (X x)) (lc W x v)) +
          ((g x (lc S x v) (X x) + Υ x (lc X x v)) * Υ x (W x) +
            Υ x (X x) * (g x (lc S x v) (W x) + Υ x (lc W x v))) -
          g x (lc S x v) (S x) * g x (X x) (W x) -
          (1 / 2 : ℝ) * g x (S x) (S x) * (g x (lc X x v) (W x) + g x (X x) (lc W x v)) := by
    have hWx : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
    have hlcSW : MDiffAt (T% (fun y ↦ lc S y (W y))) x :=
      ((lc.contMDiff_apply hW (by simpa using hS)) x).mdifferentiableAt (by simp)
    have hP_diff := g.mdifferentiableAt_schoutenTensor_apply lc hXx hWx
    have hH_sym_fun : (fun y ↦ g y (lc S y (X y)) (W y)) = fun y ↦ g y (lc S y (W y)) (X y) :=
      funext fun y ↦ hH_comm y (X y) (W y)
    have hH_diff : MDiffAt (fun y ↦ g y (lc S y (X y)) (W y)) x :=
      hH_sym_fun ▸ g.mdifferentiableAt_apply (by simp) hlcSW hXx
    have hΥ_eq {U : Π y : M, TangentSpace I y} : (fun y ↦ Υ y (U y)) = fun y ↦ g y (S y) (U y) :=
      funext fun y ↦ by simpa only [ContinuousLinearMap.coe_coe] using
        (g.apply_sharp_apply y (Υ y) (U y)).symm
    have hΥX_diff : MDiffAt (fun y ↦ Υ y (X y)) x :=
      hΥ_eq ▸ g.mdifferentiableAt_apply (by simp) hSx hXx
    have hΥW_diff : MDiffAt (fun y ↦ Υ y (W y)) x :=
      hΥ_eq ▸ g.mdifferentiableAt_apply (by simp) hSx hWx
    have hSS_diff := g.mdifferentiableAt_apply (by simp) hSx hSx
    have hgXW_diff := g.mdifferentiableAt_apply (by simp) hXx hWx
    have hfun : (fun y ↦ g₀.schoutenTensor lct y (X y) (W y)) =
        ((fun y ↦ g.schoutenTensor lc y (X y) (W y)) + fun y ↦ g y (lc S y (X y)) (W y)) +
          (fun y ↦ Υ y (X y)) * (fun y ↦ Υ y (W y)) -
          ((fun _ ↦ (1 / 2 : ℝ)) * fun y ↦ g y (S y) (S y)) * fun y ↦ g y (X y) (W y) :=
      funext fun y ↦ by simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; exact hP_law y _ _
    rw [hfun,
      mvfderiv_sub ((hP_diff.add hH_diff).add (hΥX_diff.mul hΥW_diff))
        ((mdifferentiableAt_const.mul hSS_diff).mul hgXW_diff),
      mvfderiv_add (hP_diff.add hH_diff) (hΥX_diff.mul hΥW_diff),
      mvfderiv_add hP_diff hH_diff, mvfderiv_mul hΥX_diff hΥW_diff,
      mvfderiv_mul (mdifferentiableAt_const.mul hSS_diff) hgXW_diff,
      mvfderiv_mul mdifferentiableAt_const hSS_diff]
    simp only [mvfderiv_const, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      _root_.zero_apply, smul_eq_mul, Pi.mul_apply]
    have hmH : mvfderiv I (fun y ↦ g y (lc S y (X y)) (W y)) x v =
        g x (lc.secondCovariantDerivative lc S x v (W x)) (X x) +
          g x (lc S x (lc X x v)) (W x) + g x (lc S x (X x)) (lc W x v) := by
      rw [hH_sym_fun, hlc.isMetricCompatible.mvfderiv_eq hlcSW hXx v,
        lc.secondCovariantDerivative_apply lc (by simpa using hS) x hW]
      simp only [map_sub, _root_.sub_apply]; dsimp only [lc] at hH_comm ⊢
      rw [hH_comm x (g.leviCivitaConnection W x v) (X x),
        hH_comm x (W x) (g.leviCivitaConnection X x v)]; ring
    have hmΥX : mvfderiv I (fun y ↦ Υ y (X y)) x v = g x (lc S x v) (X x) + Υ x (lc X x v) := by
      rw [hΥ_eq, hlc.isMetricCompatible.mvfderiv_eq hSx hXx v, g.apply_sharp_apply,
        ContinuousLinearMap.coe_coe]
    have hmΥW : mvfderiv I (fun y ↦ Υ y (W y)) x v = g x (lc S x v) (W x) + Υ x (lc W x v) := by
      rw [hΥ_eq, hlc.isMetricCompatible.mvfderiv_eq hSx hWx v, g.apply_sharp_apply,
        ContinuousLinearMap.coe_coe]
    have hmSS : mvfderiv I (fun y ↦ g y (S y) (S y)) x v = 2 * g x (lc S x v) (S x) := by
      rw [hlc.isMetricCompatible.mvfderiv_eq hSx hSx v, g.apply_comm x (S x)]
      dsimp only [lc]; ring
    rw [hmH, hmΥX, hmΥW, hmSS, hlc.isMetricCompatible.mvfderiv_eq hXx hWx v]; ring
  have hricci_id :
      g x (lc.secondCovariantDerivative lc S x (Z x) (Y x)) (X x) -
        g x (lc.secondCovariantDerivative lc S x (Y x) (Z x)) (X x) =
        -g.weylTensor lc x (X x) (S x) (Z x) (Y x) -
          kulkarniNomizu (g.schoutenTensor lc x) (g x).toBilinForm (X x) (S x) (Z x) (Y x) := by
    have hsub := lc.secondCovariantDerivative_sub_swap_of_isTorsionFree lc
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero lc).2 hlc.torsion)
      (by simpa using hS) x (Z x) (Y x)
    calc g x (lc.secondCovariantDerivative lc S x (Z x) (Y x)) (X x) -
          g x (lc.secondCovariantDerivative lc S x (Y x) (Z x)) (X x)
        = g x (lc.secondCovariantDerivative lc S x (Z x) (Y x) -
            lc.secondCovariantDerivative lc S x (Y x) (Z x)) (X x) := by
          rw [map_sub, _root_.sub_apply]
      _ = g.riemannTensor lc x (Z x) (Y x) (S x) (X x) := by rw [hsub, riemannTensor_apply]
      _ = g.riemannTensor lc x (S x) (X x) (Z x) (Y x) :=
          hlc.isMetricCompatible.riemannTensor_swap_pairs hlc.torsion x (Z x) (Y x) (S x) (X x)
      _ = -g.riemannTensor lc x (X x) (S x) (Z x) (Y x) :=
          g.riemannTensor_antisymm_first lc x (S x) (X x) (Z x) (Y x)
      _ = -g.weylTensor lc x (X x) (S x) (Z x) (Y x) -
            kulkarniNomizu (g.schoutenTensor lc x) (g x).toBilinForm (X x) (S x) (Z x) (Y x) := by
          rw [weylTensor_apply]; ring
  have hlct_eq {U : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (v : TangentSpace I x) :
      lct U x v = lc U x v - g.conformalTransitionTensor Υ x (U x) v := by
    change g₀.leviCivitaConnection U x v = _
    rw [g₀.leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos hU v]
    exact g.weylConnection_apply Υ U x v
  rw [cottonTensor_apply, cottonTensor_apply,
    g₀.derivSchoutenTensor_apply lct hXx hYx (Z x), g₀.derivSchoutenTensor_apply lct hXx hZx (Y x),
    g.derivSchoutenTensor_apply lc hXx hYx (Z x), g.derivSchoutenTensor_apply lc hXx hZx (Y x),
    hd_step Y hY (Z x), hd_step Z hZ (Y x),
    hlct_eq hXx (Z x), hlct_eq hYx (Z x), hlct_eq hXx (Y x), hlct_eq hZx (Y x)]
  simp only [hP_law, conformalTransitionTensor_apply]
  exact cotton_conformal_algebra (g x).toBilinForm (g.schoutenTensor lc x)
    ((g x).toBilinForm.compLeft (lc S x).toLinearMap) (Υ x).toLinearMap (S x)
    (g.apply_comm x) (hlc.isMetricCompatible.schoutenTensor_comm hlc.torsion x) (hH_comm x)
    (fun w ↦ by
      simpa only [S, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe] using
        g.apply_sharp_apply x (Υ x) w)
    (X x) (Y x) (Z x) (lc X x (Y x)) (lc X x (Z x)) (lc Y x (Z x)) (lc Z x (Y x))
    (mvfderiv I (fun y ↦ g.schoutenTensor lc y (X y) (Y y)) x (Z x))
    (mvfderiv I (fun y ↦ g.schoutenTensor lc y (X y) (Z y)) x (Y x))
    (g x (lc.secondCovariantDerivative lc S x (Z x) (Y x)) (X x))
    (g x (lc.secondCovariantDerivative lc S x (Y x) (Z x)) (X x))
    (g.weylTensor lc x (X x) (S x) (Z x) (Y x)) hricci_id

/-- Antisymmetrized `(1 / 2)` index form of the Cotton conformal transformation law (`3 ≤ dim E`).
-/
theorem half_derivSchoutenTensor_sub_conformalScale (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (hn : 3 ≤ Module.finrank ℝ E) (x : M) (a e b : TangentSpace I x) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
    (1 / 2 : ℝ) * (g₀.derivSchoutenTensor g₀.leviCivitaConnection x e a b -
        g₀.derivSchoutenTensor g₀.leviCivitaConnection x b a e) =
      (1 / 2 : ℝ) * (g.derivSchoutenTensor g.leviCivitaConnection x e a b -
          g.derivSchoutenTensor g.leviCivitaConnection x b a e) -
        (1 / 2 : ℝ) * g.weylTensor g.leviCivitaConnection x a (g.sharp x (Υ x)) b e := by
  intro g Υ
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hlct := g₀.isLeviCivitaConnection_leviCivitaConnection
  have hcot := g₀.cottonTensor_conformalScale Θ hΘ hΘ_pos hn x a e b; dsimp only at hcot
  rw [cottonTensor_apply, cottonTensor_apply] at hcot
  rw [show g₀.derivSchoutenTensor g₀.leviCivitaConnection x e a b =
      g₀.derivSchoutenTensor g₀.leviCivitaConnection x a e b by
      rw [hlct.isMetricCompatible.derivSchoutenTensor_comm hlct.torsion x e a],
    show g₀.derivSchoutenTensor g₀.leviCivitaConnection x b a e =
      g₀.derivSchoutenTensor g₀.leviCivitaConnection x a b e by
      rw [hlct.isMetricCompatible.derivSchoutenTensor_comm hlct.torsion x b a],
    show g.derivSchoutenTensor g.leviCivitaConnection x e a b =
      g.derivSchoutenTensor g.leviCivitaConnection x a e b by
      rw [hlc.isMetricCompatible.derivSchoutenTensor_comm hlc.torsion x e a],
    show g.derivSchoutenTensor g.leviCivitaConnection x b a e =
      g.derivSchoutenTensor g.leviCivitaConnection x a b e by
      rw [hlc.isMetricCompatible.derivSchoutenTensor_comm hlc.torsion x b a]]
  dsimp only [g, Υ]; linear_combination (1 / 2 : ℝ) * hcot

end ConformalCurvatureLaws
end TauCeti.Manifold.ContMDiffNondegenerateMetric
