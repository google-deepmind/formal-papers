module

public import PaperLib.Geometry.Complex.Norden.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Bochner-Type Norm Identities on `𝒲₂`- and `𝒲₃`-Manifolds with Norden Metric

Develops the second covariant derivative `∇² J` (`secondCovJ`) and its Ricci identity on almost
complex manifolds with Norden metric `(M, J, g)`, and proves the Bochner-type norm identities
relating `‖∇J‖²` to `τ + τ**` on special complex (`𝒲₂`) manifolds (Teofilova 2007) and
quasi-Kähler (`𝒲₃`) manifolds (Mekerov–Manev 2005).

## Main declarations

- `Manifold.NordenStructure.secondCovJ`: second covariant derivative `∇² J` viewed as a
  trilinear map `u ↦ v ↦ w ↦ (∇²_{u, v} J) w`.
- `Manifold.NordenStructure.secondCovJ_sub_swap`: Ricci identity for `J`,
  `(∇²_{u, v} J - ∇²_{v, u} J) w = R(u, v)(J w) - J(R(u, v) w)`.
- `Manifold.NordenStructure.IsW3.normSqCovDerivJ_eq_neg_two_mul`:
  on any `𝒲₃`-manifold, `‖∇J‖² = -2 * (τ + τ**)`.
- `Manifold.NordenStructure.IsW2.normSqCovDerivJ_eq_two_mul`:
  on any `𝒲₂`-manifold, `‖∇J‖² = 2 * (τ + τ**)`.

## References

* Marta Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden
  metric*, arXiv:1104.5349 (2011) (source licensed under CC-PDDC).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set VectorField
open scoped ContDiff Manifold Matrix Topology

noncomputable section

open TauCeti.Manifold

namespace Manifold.NordenStructure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : NordenStructure I M)

/-! ### 1. Second Covariant Derivative `∇²J`, Ricci Identity, and Symmetries -/

/-- The second covariant derivative `(∇²_{u, v} J) w = ((∇_u (∇J)) v) w` of `S.J` with respect to
the Levi-Civita connection `S.cov`. -/
def secondCovJ (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  LinearMap.mk₂ ℝ
    (fun u v ↦
      ((S.cov.hom S.cov).secondCovariantDerivative S.cov S.J x u v).toLinearMap)
    (fun u₁ u₂ v ↦ by ext w; simp [map_add])
    (fun c u v ↦ by ext w; simp [map_smul])
    (fun u v₁ v₂ ↦ by ext w; simp [map_add])
    (fun c u v ↦ by ext w; simp [map_smul])

theorem secondCovJ_def (x : M) (u v w : TangentSpace I x) :
    S.secondCovJ x u v w =
      ((S.cov.hom S.cov).secondCovariantDerivative S.cov S.J x u v) w := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiff_J_end :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.J y)) :=
  S.toAlmostComplex.toEndomorphism.contMDiff

private lemma contMDiff_covJ :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (S.cov.hom S.cov S.J y)) :=
  CovariantDerivative.contMDiff_hom S.cov S.cov S.contMDiff_J_end

omit [T2Space M] in
private lemma covDerivJ_eq_hom (y : M) (a b : TangentSpace I y) :
    S.covDerivJ y a b = (S.cov.hom S.cov S.J y a) b := by
  rw [S.covDerivJ_def]; rfl

private lemma contMDiff_covDerivJ_apply₂ {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% fun y ↦ S.covDerivJ y (Y y) (Z y)) := by
  simp_rw [S.covDerivJ_eq_hom]
  exact (S.contMDiff_covJ.clm_bundle_apply hY).clm_bundle_apply hZ

private lemma contMDiffOn_covDerivJ_apply₂ {U : Set M} {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiff[U] ∞ (T% fun y ↦ S.covDerivJ y (Y y) (Z y)) := by
  simp_rw [S.covDerivJ_eq_hom]
  exact (S.contMDiff_covJ.contMDiffOn.clm_bundle_apply hY).clm_bundle_apply hZ

/-- Local-vector-field evaluation of `∇²J`: if `Y, Z` are smooth vector fields near `x`, then
`(∇²_{u, Y} J)(Z) = (∇_u(y ↦ (∇_{Y y} J)(Z y)) - (∇_{Y x} J)(∇_u Z) - (∇_{∇_u Y} J)(Z x))`. -/
theorem secondCovJ_apply_of_contMDiffAt (x : M) {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (u : TangentSpace I x) :
    S.secondCovJ x u (Y x) (Z x) =
      S.cov (fun y ↦ S.covDerivJ y (Y y) (Z y)) x u -
        S.covDerivJ x (Y x) (S.cov Z x u) -
        S.covDerivJ x (S.cov Y x u) (Z x) := by
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  have hYloc : ∃ Y' : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% Y') ∧ ∀ᶠ y in 𝓝 x, Y' y = Y y := by
    obtain ⟨ρ, hρ, -⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hx)).mem_iff.mp (hU.mem_nhds hx)
    refine ⟨(ρ : M → ℝ) • Y, ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ hY, ?_⟩
    filter_upwards [ρ.eventuallyEq_one] with y hy; simp [hy]
  have hZloc : ∃ Z' : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% Z') ∧ ∀ᶠ y in 𝓝 x, Z' y = Z y := by
    obtain ⟨ρ, hρ, -⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hx)).mem_iff.mp (hU.mem_nhds hx)
    refine ⟨(ρ : M → ℝ) • Z, ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ hZ, ?_⟩
    filter_upwards [ρ.eventuallyEq_one] with y hy; simp [hy]
  obtain ⟨Y', hY', hYY'⟩ := hYloc
  obtain ⟨Z', hZ', hZZ'⟩ := hZloc
  have hYx : Y' x = Y x := hYY'.self_of_nhds
  have hZx : Z' x = Z x := hZZ'.self_of_nhds
  rw [← hYx, ← hZx, secondCovJ_def]
  have hsec := (S.cov.hom S.cov).secondCovariantDerivative_apply S.cov
    S.contMDiff_J_end x hY' u
  have h2_eval :
      ((S.cov.hom S.cov) (fun y ↦ (S.cov.hom S.cov) S.J y (Y' y)) x u) (Z' x) =
        S.cov (fun y ↦ ((S.cov.hom S.cov) S.J y (Y' y)) (Z' y)) x u -
          ((S.cov.hom S.cov) S.J x (Y' x)) (S.cov Z' x u) := by
    have hYA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
          (S.cov.hom S.cov S.J y (Y' y))) :=
      S.contMDiff_covJ.clm_bundle_apply hY'
    exact CovariantDerivative.hom_apply S.cov S.cov
      (hYA.mdifferentiable (by simp) x) (hZ'.mdifferentiable (by simp) x) u
  rw [hsec, sub_apply, h2_eval]
  have hc1 : S.cov (fun y ↦ S.covDerivJ y (Y' y) (Z' y)) x u =
      S.cov (fun y ↦ S.covDerivJ y (Y y) (Z y)) x u := by
    have hD1 : MDiffAt (T% fun y ↦ S.covDerivJ y (Y' y) (Z' y)) x :=
      (S.contMDiff_covDerivJ_apply₂ hY' hZ').mdifferentiable (by simp) x
    have hD2 : MDiffAt (T% fun y ↦ S.covDerivJ y (Y y) (Z y)) x := by
      have hev : ∀ᶠ y in 𝓝 x,
          S.covDerivJ y (Y y) (Z y) = S.covDerivJ y (Y' y) (Z' y) := by
        filter_upwards [hYY', hZZ'] with y hy hz; rw [hy, hz]
      exact hD1.congr_of_eventuallyEq (hev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)
    have hce := S.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hD1 hD2 Filter.univ_mem
      (by filter_upwards [hYY', hZZ'] with y hy hz; rw [hy, hz])
    exact congrArg (fun L ↦ L u) hce
  have hcZ : S.cov Z' x u = S.cov Z x u :=
    congrArg (fun L ↦ L u) (S.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hZ'.mdifferentiable (by simp) x)
      ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      Filter.univ_mem hZZ')
  have hcY : S.cov Y' x u = S.cov Y x u :=
    congrArg (fun L ↦ L u) (S.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hY'.mdifferentiable (by simp) x)
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      Filter.univ_mem hYY')
  have hcd (y : M) (a b : TangentSpace I y) :
      ((S.cov.hom S.cov S.J y) a) b = S.covDerivJ y a b := by
    rw [covDerivJ_def]; rfl
  simp only [hcd] at hc1 ⊢
  rw [hc1, hcZ, hcY, hYx, hZx]

/-- **Ricci identity for `∇²J`**:
`(∇²_{u, v} J - ∇²_{v, u} J) w = R(u, v)(J w) - J(R(u, v) w)`. -/
theorem secondCovJ_sub_swap (x : M) (u v w : TangentSpace I x) :
    S.secondCovJ x u v w - S.secondCovJ x v u w =
      S.cov.curvatureTensor x u v (S.J x w) - S.J x (S.cov.curvatureTensor x u v w) := by
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  have hric := (S.cov.hom S.cov).secondCovariantDerivative_sub_swap S.cov
    S.contMDiff_J_end x u v
  have htor : S.cov.torsion x u v = 0 := by
    rw [S.isLeviCivitaConnection.torsion]; simp
  rw [htor, map_zero, sub_zero] at hric
  have hw := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L w) hric
  rw [sub_apply] at hw
  have hR := CovariantDerivative.curvatureTensor_hom_apply S.cov S.cov x u v (S.J x) w
  simpa only [secondCovJ_def, ContinuousLinearMap.toLinearMap_sub, Pi.sub_apply] using hw.trans hR

/-- Lowered **Ricci identity for `∇²J`**:
`g((∇²_{u, v} J - ∇²_{v, u} J) w, J z) = R(u, v, w, z) + R(u, v, J w, J z)`. -/
theorem metric_secondCovJ_sub_swap_J (x : M) (u v w z : TangentSpace I x) :
    S.metric x (S.secondCovJ x u v w - S.secondCovJ x v u w) (S.J x z) =
      S.curv x u v w z + S.curv x u v (S.J x w) (S.J x z) := by
  rw [S.secondCovJ_sub_swap, map_sub, sub_apply, S.metric_J_J, S.curv_apply, S.curv_apply,
    S.metric.apply_comm x (S.cov.curvatureTensor x u v (S.J x w)) (S.J x z),
    S.metric.apply_comm x (S.cov.curvatureTensor x u v w) z]; ring

/-- Right-pair symmetry of `g((∇²_{u, v} J) w, z)`. -/
theorem metric_secondCovJ_comm_right (x : M) (u v w z : TangentSpace I x) :
    S.metric x (S.secondCovJ x u v w) z = S.metric x (S.secondCovJ x u v z) w := by
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have h1 := S.secondCovJ_apply_of_contMDiffAt x isOpen_univ (Set.mem_univ x)
    hY.contMDiffOn hW.contMDiffOn u
  have h2 := S.secondCovJ_apply_of_contMDiffAt x isOpen_univ (Set.mem_univ x)
    hY.contMDiffOn hZ.contMDiffOn u
  have hF (y : M) : S.metric y (S.covDerivJ y (Y y) (W y)) (Z y) =
      S.metric y (S.covDerivJ y (Y y) (Z y)) (W y) := by
    simpa only [tensorF_apply_eq] using S.tensorF_comm_right y (Y y) (W y) (Z y)
  have hFWZ : MDiffAt (T% fun y ↦ S.covDerivJ y (Y y) (W y)) x :=
    (S.contMDiff_covDerivJ_apply₂ hY hW).mdifferentiable (by simp) x
  have hFZW : MDiffAt (T% fun y ↦ S.covDerivJ y (Y y) (Z y)) x :=
    (S.contMDiff_covDerivJ_apply₂ hY hZ).mdifferentiable (by simp) x
  have hm1 := S.isMetricCompatible.mvfderiv_eq hFWZ (hZ.mdifferentiable (by simp) x) u
  have hm2 := S.isMetricCompatible.mvfderiv_eq hFZW (hW.mdifferentiable (by simp) x) u
  have hfun : (fun y ↦ S.metric y (S.covDerivJ y (Y y) (W y)) (Z y)) =
      fun y ↦ S.metric y (S.covDerivJ y (Y y) (Z y)) (W y) := funext hF
  rw [hfun] at hm1
  have heq := hm1.symm.trans hm2
  rw [h1, h2]
  simp only [map_sub, sub_apply]
  have hs1 : S.metric x (S.covDerivJ x (Y x) (S.cov W x u)) (Z x) =
      S.metric x (S.covDerivJ x (Y x) (Z x)) (S.cov W x u) := by
    simpa only [tensorF_apply_eq] using S.tensorF_comm_right x (Y x) (S.cov W x u) (Z x)
  have hs2 : S.metric x (S.covDerivJ x (Y x) (S.cov Z x u)) (W x) =
      S.metric x (S.covDerivJ x (Y x) (W x)) (S.cov Z x u) := by
    simpa only [tensorF_apply_eq] using S.tensorF_comm_right x (Y x) (S.cov Z x u) (W x)
  have hs3 : S.metric x (S.covDerivJ x (S.cov Y x u) (W x)) (Z x) =
      S.metric x (S.covDerivJ x (S.cov Y x u) (Z x)) (W x) := by
    simpa only [tensorF_apply_eq] using S.tensorF_comm_right x (S.cov Y x u) (W x) (Z x)
  linarith [heq, hs1, hs2, hs3]

/-- First derivative of the `J`-anticommutation identity for `F`:
`g((∇²_{u, v} J)(J w), z) + g((∇²_{u, v} J) w, J z) +`
`F(v, (∇_u J) w, z) + F(v, w, (∇_u J) z) = 0`. -/
theorem metric_secondCovJ_J_add (x : M) (u v w z : TangentSpace I x) :
    S.metric x (S.secondCovJ x u v (S.J x w)) z + S.metric x (S.secondCovJ x u v w) (S.J x z) +
      S.tensorF x v (S.covDerivJ x u w) z + S.tensorF x v w (S.covDerivJ x u z) = 0 := by
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hJW : CMDiff ∞ (T% fun y ↦ S.J y (W y)) :=
    S.toAlmostComplex.toEndomorphism.contMDiff.clm_bundle_apply hW
  have hJZ : CMDiff ∞ (T% fun y ↦ S.J y (Z y)) :=
    S.toAlmostComplex.toEndomorphism.contMDiff.clm_bundle_apply hZ
  have h1 := S.secondCovJ_apply_of_contMDiffAt x isOpen_univ (Set.mem_univ x)
    hY.contMDiffOn hJW.contMDiffOn u
  have h2 := S.secondCovJ_apply_of_contMDiffAt x isOpen_univ (Set.mem_univ x)
    hY.contMDiffOn hW.contMDiffOn u
  have hFWZ : MDiffAt (T% fun y ↦ S.covDerivJ y (Y y) (W y)) x :=
    (S.contMDiff_covDerivJ_apply₂ hY hW).mdifferentiable (by simp) x
  have hFJW : MDiffAt (T% fun y ↦ S.covDerivJ y (Y y) (S.J y (W y))) x :=
    (S.contMDiff_covDerivJ_apply₂ hY hJW).mdifferentiable (by simp) x
  have hFZ : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
  have hFJZ : MDiffAt (T% fun y ↦ S.J y (Z y)) x := hJZ.mdifferentiable (by simp) x
  have h0 (y : M) : S.metric y (S.covDerivJ y (Y y) (S.J y (W y))) (Z y) +
      S.metric y (S.covDerivJ y (Y y) (W y)) (S.J y (Z y)) = 0 := by
    have ht := S.tensorF_apply_J_left y (Y y) (W y) (Z y)
    simp only [tensorF_apply_eq] at ht; linarith
  have hfun : (fun y ↦ S.metric y (S.covDerivJ y (Y y) (S.J y (W y))) (Z y)) =
      fun y ↦ -S.metric y (S.covDerivJ y (Y y) (W y)) (S.J y (Z y)) :=
    funext fun y ↦ eq_neg_of_add_eq_zero_left (h0 y)
  have hm1 := S.isMetricCompatible.mvfderiv_eq hFJW hFZ u
  have hm2 := S.isMetricCompatible.mvfderiv_eq hFWZ hFJZ u
  have hneg := mvfderiv_fun_neg (I := I)
    (g := fun y ↦ S.metric y (S.covDerivJ y (Y y) (W y)) (S.J y (Z y))) (x := x)
  rw [hfun, hneg, neg_apply, hm2] at hm1
  have hJWd := S.covDerivJ_apply (hW.mdifferentiable (by simp) x) u
  have hJZd := S.covDerivJ_apply hFZ u
  have hsW : S.metric x (S.covDerivJ x (Y x) (S.cov (fun y ↦ S.J y (W y)) x u)) (Z x) =
      S.tensorF x (Y x) (S.covDerivJ x u (W x) + S.J x (S.cov W x u)) (Z x) := by
    rw [← S.tensorF_apply_eq, sub_eq_iff_eq_add.mp hJWd.symm]
  have hsZ : S.metric x (S.covDerivJ x (Y x) (W x)) (S.cov (fun y ↦ S.J y (Z y)) x u) =
      S.tensorF x (Y x) (W x) (S.covDerivJ x u (Z x) + S.J x (S.cov Z x u)) := by
    rw [← S.tensorF_apply_eq, sub_eq_iff_eq_add.mp hJZd.symm]
  have hJ_W : S.tensorF x (Y x) (S.J x (S.cov W x u)) (Z x) =
      -S.tensorF x (Y x) (S.cov W x u) (S.J x (Z x)) :=
    S.tensorF_apply_J_left x (Y x) (S.cov W x u) (Z x)
  have hJ_Z : S.tensorF x (Y x) (W x) (S.J x (S.cov Z x u)) =
      -S.tensorF x (Y x) (S.J x (W x)) (S.cov Z x u) := by
    rw [S.tensorF_comm_right x (Y x) (W x) _, S.tensorF_apply_J_left,
      S.tensorF_comm_right x (Y x) _ (S.cov Z x u)]
  have hcY_sym : S.metric x (S.covDerivJ x (S.cov Y x u) (S.J x (W x))) (Z x) =
      -S.metric x (S.covDerivJ x (S.cov Y x u) (W x)) (S.J x (Z x)) := by
    have ht := S.tensorF_apply_J_left x (S.cov Y x u) (W x) (Z x)
    simp only [tensorF_apply_eq] at ht; exact ht
  have hZ1 : S.metric x (S.covDerivJ x (Y x) (S.J x (W x))) (S.cov Z x u) =
      S.tensorF x (Y x) (S.J x (W x)) (S.cov Z x u) :=
    (S.tensorF_apply_eq _ _ _ _).symm
  have hW2 : S.metric x (S.covDerivJ x (Y x) (S.cov W x u)) (S.J x (Z x)) =
      S.tensorF x (Y x) (S.cov W x u) (S.J x (Z x)) :=
    (S.tensorF_apply_eq _ _ _ _).symm
  rw [h1, h2]
  simp only [map_sub, sub_apply, hsW, hsZ, map_add, LinearMap.add_apply, hJ_W, hJ_Z, hcY_sym, hZ1,
    hW2] at hm1 ⊢
  linarith [hm1]

/-! ### 2. Smooth Local Frame, Dual Frame, and Christoffel Cancellation -/

section LocalFrameTraces

/-- Nondegenerate chart local frame induced by `trivializationAt E (TangentSpace I) x₀` and
`Module.finBasis ℝ E`. -/
private def chartFrame (x₀ : M) (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  (trivializationAt E (TangentSpace I) x₀).localFrame (Module.finBasis ℝ E) i y

private def chartGram (x₀ y : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ S.metric y (chartFrame (I := I) x₀ i y) (chartFrame (I := I) x₀ j y)

private def chartInvGram (x₀ y : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  (S.chartGram x₀ y)⁻¹

private def chartDual (x₀ : M) (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  ∑ j, S.chartInvGram x₀ y i j • chartFrame (I := I) x₀ j y

omit [T2Space M] in
private lemma chartFrame_contMDiffOn (x₀ : M) (i : Fin (Module.finrank ℝ E)) :
    CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] ∞
      (T% (chartFrame (I := I) x₀ i)) :=
  (trivializationAt E (TangentSpace I) x₀).contMDiffOn_localFrame_baseSet (I := I) ∞
    (Module.finBasis ℝ E) i

omit [T2Space M] in
private lemma chartGram_isUnit_det (x₀ : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    IsUnit (S.chartGram x₀ y).det := by
  let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy
  have hb (i : Fin (Module.finrank ℝ E)) : b i = chartFrame (I := I) x₀ i y :=
    ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
      (Module.finBasis ℝ E) hy).symm
  have hmat : S.chartGram x₀ y = LinearMap.BilinForm.toMatrix b (S.metric y).toBilinForm := by
    ext i j; simp [chartGram, hb, LinearMap.BilinForm.toMatrix_apply]
  rw [hmat]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b := b)).1
    (S.metric.nondegenerate y) |>.isUnit

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private lemma contMDiffOn_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ A y i j) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (A y).det) s := by
  classical
  have hexp : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A y (σ i) i := by
    funext y; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum fun σ _ ↦
    ContMDiffOn.mul contMDiffOn_const (contMDiffOn_finsetProd fun i _ ↦ hA (σ i) i)

omit [T2Space M] in
private lemma chartGram_contMDiffOn (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ S.chartGram x₀ y i j)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hsec := (S.metric.contMDiff.contMDiffOn
    (s := (trivializationAt E (TangentSpace I) x₀).baseSet)).clm_bundle_apply₂
    (chartFrame_contMDiffOn (I := I) x₀ i) (chartFrame_contMDiffOn (I := I) x₀ j)
  intro y hy
  exact (contMDiffWithinAt_totalSpace_iff.mp (hsec y hy)).2

omit [T2Space M] in
private lemma chartInvGram_contMDiffOn (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ S.chartInvGram x₀ y i j)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  classical
  let U := (trivializationAt E (TangentSpace I) x₀).baseSet
  have hcongr : ∀ y ∈ U, S.chartInvGram x₀ y i j =
      ((S.chartGram x₀ y).det)⁻¹ * (S.chartGram x₀ y).adjugate i j := fun y _ ↦ by
    rw [chartInvGram, Matrix.inv_def]; simp [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  have hdet := contMDiffOn_matrix_det (S.chartGram_contMDiffOn x₀)
  have hadj : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ (S.chartGram x₀ y).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply]
    refine contMDiffOn_matrix_det fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k; simp only [Matrix.updateRow_self]; exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]; exact S.chartGram_contMDiffOn x₀ k l
  exact ContMDiffOn.congr
    ((hdet.inv₀ fun y hy ↦ (S.chartGram_isUnit_det x₀ hy).ne_zero).mul hadj) hcongr

omit [T2Space M] in
private lemma chartDual_contMDiffOn (x₀ : M) (i : Fin (Module.finrank ℝ E)) :
    CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] ∞ (T% (S.chartDual x₀ i)) :=
  ContMDiffOn.sum_section fun j _ ↦
    (S.chartInvGram_contMDiffOn x₀ i j).smul_section (chartFrame_contMDiffOn (I := I) x₀ j)

omit [T2Space M] in
private lemma chartDual_eq_dualBasis (x₀ : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ((S.metric y).toBilinForm.dualBasis (S.metric.nondegenerate y)
        ((trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy) :
      Fin (Module.finrank ℝ E) → TangentSpace I y) =
      fun i ↦ S.chartDual x₀ i y := by
  let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy
  have hb (j : Fin (Module.finrank ℝ E)) : b j = chartFrame (I := I) x₀ j y :=
    ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
      (Module.finBasis ℝ E) hy).symm
  refine (LinearMap.BilinForm.dualBasis_eq_iff (S.metric.nondegenerate y) b _).2 fun i k ↦ ?_
  have hmul : S.chartInvGram x₀ y * S.chartGram x₀ y = 1 :=
    Matrix.nonsing_inv_mul _ (S.chartGram_isUnit_det x₀ hy)
  have hkm := congrFun (congrFun hmul i) k
  simp only [Matrix.mul_apply, chartGram, Matrix.of_apply, Matrix.one_apply] at hkm
  change S.metric y (S.chartDual x₀ i y) (b k) = if k = i then 1 else 0
  simp only [chartDual, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hb]
  simpa only [eq_comm] using hkm.symm

omit [T2Space M] in
private lemma christoffel_cancellation (x₀ : M)
    (u : TangentSpace I x₀) (B : TangentSpace I x₀ →ₗ[ℝ] TangentSpace I x₀ →ₗ[ℝ] ℝ) :
    ∑ k, (B (S.cov (S.chartDual x₀ k) x₀ u) (chartFrame (I := I) x₀ k x₀) +
      B (S.chartDual x₀ k x₀) (S.cov (chartFrame (I := I) x₀ k) x₀ u)) = 0 := by
  let U := (trivializationAt E (TangentSpace I) x₀).baseSet
  have hU : IsOpen U := (trivializationAt E (TangentSpace I) x₀).open_baseSet
  have hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hx₀
  let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
  have hb (k) : b k = chartFrame (I := I) x₀ k x₀ :=
    ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
      (Module.finBasis ℝ E) hx₀).symm
  have hd (k) : d k = S.chartDual x₀ k x₀ := congrFun (S.chartDual_eq_dualBasis x₀ hx₀) k
  have hd_diff (k) : MDiffAt (T% (S.chartDual x₀ k)) x₀ :=
    ((S.chartDual_contMDiffOn x₀ k).contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hf_diff (k) : MDiffAt (T% (chartFrame (I := I) x₀ k)) x₀ :=
    ((chartFrame_contMDiffOn (I := I) x₀ k).contMDiffAt
      (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hconst (k l) :
      (fun y ↦ S.metric y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ l y)) =ᶠ[𝓝 x₀]
        fun _ ↦ if k = l then (1 : ℝ) else 0 := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    let hby := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy
    have hby' (m) : hby m = chartFrame (I := I) x₀ m y :=
      ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
        (Module.finBasis ℝ E) hy).symm
    have hdy := congrFun (S.chartDual_eq_dualBasis x₀ hy) k
    change S.metric y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ l y) = _
    rw [← hdy, ← hby']
    simpa only [ContinuousLinearMap.toBilinForm_apply, eq_comm] using
      LinearMap.BilinForm.apply_dualBasis_left (S.metric.nondegenerate y) hby k l
  have hderiv (k l) :
      S.metric x₀ (S.cov (S.chartDual x₀ k) x₀ u) (chartFrame (I := I) x₀ l x₀) +
        S.metric x₀ (S.chartDual x₀ k x₀) (S.cov (chartFrame (I := I) x₀ l) x₀ u) = 0 := by
    have hm := S.isMetricCompatible.mvfderiv_eq (hd_diff k) (hf_diff l) u
    have hzero : mvfderiv I
        (fun y ↦ S.metric y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ l y)) x₀ u = 0 := by
      rw [(hconst k l).mvfderiv_eq, mvfderiv_const]; rfl
    linarith
  have hc1 (k) : S.cov (S.chartDual x₀ k) x₀ u =
      ∑ l, S.metric x₀ (S.cov (S.chartDual x₀ k) x₀ u) (chartFrame (I := I) x₀ l x₀) • d l := by
    conv_lhs => rw [← d.sum_repr (S.cov (S.chartDual x₀ k) x₀ u)]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • d l) ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply, hb]
  have hc2 (k) : S.cov (chartFrame (I := I) x₀ k) x₀ u =
      ∑ l, S.metric x₀ (S.chartDual x₀ l x₀) (S.cov (chartFrame (I := I) x₀ k) x₀ u) • b l := by
    conv_lhs => rw [← b.sum_repr (S.cov (chartFrame (I := I) x₀ k) x₀ u)]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • b l) ?_
    have hdd := LinearMap.BilinForm.dualBasis_dualBasis (S.metric.nondegenerate x₀)
      (S.metric.symm x₀) b
    have hr := LinearMap.BilinForm.dualBasis_repr_apply (S.metric.nondegenerate x₀) d
      (S.cov (chartFrame (I := I) x₀ k) x₀ u) l
    rw [hdd] at hr
    rw [hr, ContinuousLinearMap.toBilinForm_apply, hd l, S.metric.apply_comm x₀]
  have hs1 : ∑ k, B (S.cov (S.chartDual x₀ k) x₀ u) (chartFrame (I := I) x₀ k x₀) =
      ∑ k, ∑ l, S.metric x₀ (S.cov (S.chartDual x₀ k) x₀ u) (chartFrame (I := I) x₀ l x₀) *
        B (d l) (b k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hb k]
    conv_lhs => rw [hc1 k]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hs2 : ∑ k, B (S.chartDual x₀ k x₀) (S.cov (chartFrame (I := I) x₀ k) x₀ u) =
      ∑ k, ∑ l, S.metric x₀ (S.chartDual x₀ l x₀) (S.cov (chartFrame (I := I) x₀ k) x₀ u) *
        B (d k) (b l) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hd k]
    conv_lhs => rw [hc2 k]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_add_distrib, hs1, hs2, Finset.sum_comm (f := fun k l ↦ _ * B (d k) (b l)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← add_mul, hderiv k l, zero_mul]

omit [T2Space M] in
private lemma mvfderiv_metricTrace_eq (x₀ : M) (u : TangentSpace I x₀)
    (B : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ)
    (hB_diff : ∀ {Y Z : Π y : M, TangentSpace I y} {U : Set M},
      IsOpen U → x₀ ∈ U → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
        MDiffAt (fun y ↦ B y (Y y) (Z y)) x₀) :
    mvfderiv I (fun y ↦ (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y))
        x₀ u =
      ∑ k, (mvfderiv I (fun y ↦ B y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ k y)) x₀ u -
        B x₀ (S.cov (S.chartDual x₀ k) x₀ u) (chartFrame (I := I) x₀ k x₀) -
        B x₀ (S.chartDual x₀ k x₀) (S.cov (chartFrame (I := I) x₀ k) x₀ u)) := by
  let U := (trivializationAt E (TangentSpace I) x₀).baseSet
  have hU : IsOpen U := (trivializationAt E (TangentSpace I) x₀).open_baseSet
  have hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hfun :
      (fun y ↦ (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ k, B y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ k y) := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    let byy := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate y) _ byy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbyy : byy k = chartFrame (I := I) x₀ k y :=
      ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
        (Module.finBasis ℝ E) hy).symm
    rw [congrFun (S.chartDual_eq_dualBasis x₀ hy) k, hbyy]
  have hmd (k : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ B y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ k y)) x₀ :=
    hB_diff hU hx₀ (S.chartDual_contMDiffOn x₀ k) (chartFrame_contMDiffOn (I := I) x₀ k)
  have hmv : mvfderiv I (fun y ↦ (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y)
      (B y)) x₀ u =
      ∑ k, mvfderiv I (fun y ↦ B y (S.chartDual x₀ k y) (chartFrame (I := I) x₀ k y)) x₀ u := by
    rw [hfun.mvfderiv_eq, TauCeti.mvfderiv_fun_sum fun k _ ↦ hmd k, sum_apply]
  rw [hmv]
  have hcancel := S.christoffel_cancellation x₀ u (B x₀)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcancel ⊢
  linarith

end LocalFrameTraces

/-! ### 3. Bochner Norm Identities on `𝒲₂` and `𝒲₃` Manifolds -/

section BochnerNorm

omit [T2Space M] in
private lemma sum_dualBasis_swap_local {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ∑ i, B (b i) ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) =
      ∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (S.metric.symm x)
      (S.metric.nondegenerate x) B b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
      (S.metric.nondegenerate x) B b]

omit [T2Space M] in
private lemma sum_dualBasis_J_shift_local {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ∑ i, B (S.J x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)) (b i) =
      ∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (S.J x (b i)) := by
  simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    J_apply] using (S.isNordenMetric x).sum_dualBasis_J_left_eq_right B b

omit [T2Space M] in
private lemma sum_dualBasis_J_both_shift_local {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ∑ i, B (S.J x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i))
        (S.J x (b i)) =
      -∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) := by
  simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    J_apply] using (S.isNordenMetric x).sum_dualBasis_J_both B b

private lemma sum_dualBasis_secondCovJ_eq_zero_of_leeFormTheta_eq_zero (x₀ : M)
    (hθ : ∀ y : M, S.leeFormTheta y = 0)
    (u z : TangentSpace I x₀) :
    let U := (trivializationAt E (TangentSpace I) x₀).baseSet
    let hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hx₀
    let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
    ∑ j, S.metric x₀ (S.secondCovJ x₀ u (d j) (b j)) z = 0 := by
  intro U hx₀ b d
  have hU : IsOpen U := (trivializationAt E (TangentSpace I) x₀).open_baseSet
  have hb (k) : b k = chartFrame (I := I) x₀ k x₀ :=
    ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
      (Module.finBasis ℝ E) hx₀).symm
  have hd (k) : d k = S.chartDual x₀ k x₀ := congrFun (S.chartDual_eq_dualBasis x₀ hx₀) k
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  let B (y : M) : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a c ↦ S.tensorF y a c (Z y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have htr (y : M) (hy : y ∈ U) :
      (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y) = 0 := by
    let byy := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate y) _ byy]
    have hl := S.leeFormTheta_eq_sum_dualBasis y byy (Z y)
    rw [hθ y] at hl; simpa [B] using hl.symm
  have hB_diff {Y W : Π y : M, TangentSpace I y} {V' : Set M} (hV' : IsOpen V') (hx' : x₀ ∈ V')
      (hY : CMDiff[V'] ∞ (T% Y)) (hW : CMDiff[V'] ∞ (T% W)) :
      MDiffAt (fun y ↦ B y (Y y) (W y)) x₀ := by
    have hF := S.contMDiffOn_covDerivJ_apply₂ hY hW
    have hZ' : CMDiff[V'] ∞ (T% Z) := hZ.contMDiffOn
    have hm := ((S.metric.contMDiff.contMDiffOn (s := V')).clm_bundle_apply₂ hF hZ').contMDiffAt
      (hV'.mem_nhds hx')
    simp only [B, LinearMap.mk₂_apply, tensorF_apply_eq]
    exact (contMDiffAt_totalSpace_iff.mp hm).2.mdifferentiableAt (by simp)
  have hm0 : mvfderiv I (fun y ↦
      (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y)) x₀ u = 0 := by
    have hev :
        (fun y ↦ (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y)) =ᶠ[𝓝 x₀]
          fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hx₀] with y hy; exact htr y hy
    rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
  have hdiff_all := S.mvfderiv_metricTrace_eq x₀ u B fun hV' hx' hY hW ↦ hB_diff hV' hx' hY hW
  rw [hm0] at hdiff_all
  have hZ_diff : MDiffAt (T% Z) x₀ := hZ.mdifferentiable (by simp) x₀
  have h2cov (j) :
      S.metric x₀ (S.secondCovJ x₀ u (d j) (b j)) (Z x₀) =
        (mvfderiv I (fun y ↦ B y (S.chartDual x₀ j y) (chartFrame (I := I) x₀ j y)) x₀ u -
          B x₀ (S.cov (S.chartDual x₀ j) x₀ u) (chartFrame (I := I) x₀ j x₀) -
          B x₀ (S.chartDual x₀ j x₀) (S.cov (chartFrame (I := I) x₀ j) x₀ u)) -
          S.tensorF x₀ (d j) (b j) (S.cov Z x₀ u) := by
    have hFj := S.contMDiffOn_covDerivJ_apply₂ (S.chartDual_contMDiffOn x₀ j)
      (chartFrame_contMDiffOn (I := I) x₀ j)
    have hm_pair := S.isMetricCompatible.mvfderiv_eq
      ((hFj.contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)) hZ_diff u
    have hsec := S.secondCovJ_apply_of_contMDiffAt x₀ hU hx₀
      (S.chartDual_contMDiffOn x₀ j) (chartFrame_contMDiffOn (I := I) x₀ j) u
    rw [hd j, hb j, hsec]
    simp only [map_sub, sub_apply, ← tensorF_apply_eq]
    have hm' :
        mvfderiv I (fun y ↦ B y (S.chartDual x₀ j y) (chartFrame (I := I) x₀ j y)) x₀ u =
          S.metric x₀
            (S.cov (fun y ↦ S.covDerivJ y (S.chartDual x₀ j y) (chartFrame (I := I) x₀ j y)) x₀ u)
            (Z x₀) + S.tensorF x₀ (d j) (b j) (S.cov Z x₀ u) := by
      simpa only [B, LinearMap.mk₂_apply, tensorF_apply_eq, ← hd j, ← hb j] using hm_pair
    simp only [B, LinearMap.mk₂_apply, ← hd j, ← hb j] at hm' ⊢
    linarith [hm']
  have hθ0 : ∑ j, S.tensorF x₀ (d j) (b j) (S.cov Z x₀ u) = 0 := by
    have hl := S.leeFormTheta_eq_sum_dualBasis x₀ b (S.cov Z x₀ u)
    rw [hθ x₀] at hl; exact hl.symm
  simp_rw [h2cov]
  rw [Finset.sum_sub_distrib, hθ0, ← hdiff_all, sub_zero]

private lemma scalarCurv_add_secondAssociated_eq_dualFrame (x₀ : M)
    (hθ : ∀ y : M, S.leeFormTheta y = 0) :
    let U := (trivializationAt E (TangentSpace I) x₀).baseSet
    let hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hx₀
    let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
    S.scalarCurv x₀ + S.secondAssociatedScalarCurv x₀ =
      -∑ i, ∑ j, S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b j)) (S.J x₀ (b i)) := by
  intro U hx₀ b d
  rw [S.scalarCurv_eq_double_sum_dualBasis x₀ b, S.secondAssociatedScalarCurv_eq_sum_dualBasis x₀ b]
  have hric (i j) : S.curv x₀ (d i) (d j) (b j) (b i) +
      S.curv x₀ (d i) (d j) (S.J x₀ (b j)) (S.J x₀ (b i)) =
      S.metric x₀ (S.secondCovJ x₀ (d i) (d j) (b j) - S.secondCovJ x₀ (d j) (d i) (b j))
        (S.J x₀ (b i)) :=
    (S.metric_secondCovJ_sub_swap_J x₀ (d i) (d j) (b j) (b i)).symm
  have hA : ∑ i, ∑ j, S.metric x₀ (S.secondCovJ x₀ (d i) (d j) (b j)) (S.J x₀ (b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      S.sum_dualBasis_secondCovJ_eq_zero_of_leeFormTheta_eq_zero x₀ hθ (d i) (S.J x₀ (b i))
  calc
    ∑ i, ∑ j, S.curv x₀ (d i) (d j) (b j) (b i) +
        ∑ i, ∑ j, S.curv x₀ (d i) (d j) (S.J x₀ (b j)) (S.J x₀ (b i))
      = ∑ i, ∑ j, (S.metric x₀ (S.secondCovJ x₀ (d i) (d j) (b j)) (S.J x₀ (b i)) -
          S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b j)) (S.J x₀ (b i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hric i j, map_sub, sub_apply]
    _ = -∑ i, ∑ j, S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b j)) (S.J x₀ (b i)) := by
        simp only [Finset.sum_sub_distrib, hA, zero_sub]

omit [T2Space M] in
private lemma sum_dualBasis_covDerivJ_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : M)
    (b : Module.Basis ι ℝ (TangentSpace I x₀)) :
    let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
    ∑ j, ∑ i, S.metric x₀ (S.covDerivJ x₀ (b j) (d i)) (S.covDerivJ x₀ (d j) (b i)) =
      S.normSqCovDerivJ x₀ := by
  intro d
  have hi (j : ι) :
      ∑ i, S.metric x₀ (S.covDerivJ x₀ (b j) (d i)) (S.covDerivJ x₀ (d j) (b i)) =
        ∑ i, S.metric x₀ (S.covDerivJ x₀ (d j) (d i)) (S.covDerivJ x₀ (b j) (b i)) := by
    let B : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
      LinearMap.mk₂ ℝ (fun a c ↦ S.metric x₀ (S.covDerivJ x₀ (b j) c) (S.covDerivJ x₀ (d j) a))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hsw := (S.sum_dualBasis_swap_local x₀ b B).symm
    change ∑ i, B (d i) (b i) = ∑ i, B (b i) (d i) at hsw
    simpa only [B, LinearMap.mk₂_apply, S.metric.apply_comm x₀] using hsw.symm
  simp_rw [hi]
  rw [Finset.sum_comm, S.normSqCovDerivJ_eq_sum_dualBasis x₀ b, Finset.sum_comm]

private lemma sum_dualBasis_secondCovJ_C_add_normSq (x₀ : M) :
    let U := (trivializationAt E (TangentSpace I) x₀).baseSet
    let hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hx₀
    let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
    (∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (d i)) (S.J x₀ (b i))) +
      S.normSqCovDerivJ x₀ = 0 := by
  intro U hx₀ b d
  have hU : IsOpen U := (trivializationAt E (TangentSpace I) x₀).open_baseSet
  have hb (k) : b k = chartFrame (I := I) x₀ k x₀ :=
    ((trivializationAt E (TangentSpace I) x₀).localFrame_apply_of_mem_baseSet
      (Module.finBasis ℝ E) hx₀).symm
  have hd (k) : d k = S.chartDual x₀ k x₀ := congrFun (S.chartDual_eq_dualBasis x₀ hx₀) k
  have hterm (j : Fin (Module.finrank ℝ E)) :
      (∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (d i)) (S.J x₀ (b i))) +
        ∑ i, S.metric x₀ (S.covDerivJ x₀ (b j) (d i)) (S.covDerivJ x₀ (d j) (b i)) = 0 := by
    let Y := chartFrame (I := I) x₀ j
    have hY : CMDiff[U] ∞ (T% Y) := chartFrame_contMDiffOn (I := I) x₀ j
    let B (y : M) : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun a c ↦ S.tensorF y (Y y) a (S.J y c))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have htr (y : M) (_hy : y ∈ U) :
        (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y) = 0 := by
      have h0 := S.metricTrace_tensorF_J_eq_zero y (Y y)
      convert h0 using 2; ext a c; rfl
    have hB_diff {A C : Π y : M, TangentSpace I y} {V' : Set M} (hV' : IsOpen V') (hx' : x₀ ∈ V')
        (hA : CMDiff[V'] ∞ (T% A)) (hC : CMDiff[V'] ∞ (T% C)) :
        MDiffAt (fun y ↦ B y (A y) (C y)) x₀ := by
      have hn := (hV'.inter hU).mem_nhds ⟨hx', hx₀⟩
      have hF := S.contMDiffOn_covDerivJ_apply₂
        (hY.mono Set.inter_subset_right) (hA.mono Set.inter_subset_left)
      have hJC := (S.contMDiff_J_end.contMDiffOn (s := V' ∩ U)).clm_bundle_apply
        (hC.mono Set.inter_subset_left)
      have hm := ((S.metric.contMDiff.contMDiffOn (s := V' ∩ U)).clm_bundle_apply₂ hF
        hJC).contMDiffAt hn
      simp only [B, LinearMap.mk₂_apply, tensorF_apply_eq]
      exact (contMDiffAt_totalSpace_iff.mp hm).2.mdifferentiableAt (by simp)
    have hm0 : mvfderiv I (fun y ↦
        (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y)) x₀ (d j) = 0 := by
      have hev :
          (fun y ↦ (S.metric y).toBilinForm.metricTrace (S.metric.nondegenerate y) (B y)) =ᶠ[𝓝 x₀]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hx₀] with y hy; exact htr y hy
      rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
    have hdiff_all := S.mvfderiv_metricTrace_eq x₀ (d j) B fun hV' hx' hA hC ↦
      hB_diff hV' hx' hA hC
    rw [hm0] at hdiff_all
    have hstep (i : Fin (Module.finrank ℝ E)) :
        S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (d i)) (S.J x₀ (b i)) +
            S.metric x₀ (S.covDerivJ x₀ (b j) (d i)) (S.covDerivJ x₀ (d j) (b i)) =
          (mvfderiv I (fun y ↦ B y (S.chartDual x₀ i y) (chartFrame (I := I) x₀ i y)) x₀ (d j) -
            B x₀ (S.cov (S.chartDual x₀ i) x₀ (d j)) (chartFrame (I := I) x₀ i x₀) -
            B x₀ (S.chartDual x₀ i x₀) (S.cov (chartFrame (I := I) x₀ i) x₀ (d j))) -
            S.tensorF x₀ (S.cov Y x₀ (d j)) (d i) (S.J x₀ (b i)) := by
      have hFYd := S.contMDiffOn_covDerivJ_apply₂ hY (S.chartDual_contMDiffOn x₀ i)
      have hJb : CMDiff[U] ∞ (T% fun y ↦ S.J y (chartFrame (I := I) x₀ i y)) :=
        S.contMDiff_J_end.contMDiffOn.clm_bundle_apply (chartFrame_contMDiffOn (I := I) x₀ i)
      have hm_pair := S.isMetricCompatible.mvfderiv_eq
        ((hFYd.contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp))
        ((hJb.contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt (by simp)) (d j)
      have hsec := S.secondCovJ_apply_of_contMDiffAt x₀ hU hx₀ hY (S.chartDual_contMDiffOn x₀ i)
        (d j)
      have hJd := S.covDerivJ_apply
        (((chartFrame_contMDiffOn (I := I) x₀ i).contMDiffAt
          (hU.mem_nhds hx₀)).mdifferentiableAt (by simp))
        (d j)
      have hYx₀ : Y x₀ = b j := (hb j).symm
      rw [hYx₀, ← hd i] at hsec
      rw [← hb i] at hJd
      have hJd' := sub_eq_iff_eq_add.mp hJd.symm
      have hmv_eq :
          mvfderiv I (fun y ↦ B y (S.chartDual x₀ i y) (chartFrame (I := I) x₀ i y)) x₀ (d j) =
            mvfderiv I (fun y ↦ S.metric y (S.covDerivJ y (Y y) (S.chartDual x₀ i y))
              (S.J y (chartFrame (I := I) x₀ i y))) x₀ (d j) := by
        simp only [B, LinearMap.mk₂_apply, tensorF_apply_eq]
      rw [← hmv_eq, hYx₀, ← hd i, ← hb i, hJd', map_add] at hm_pair
      have hc1 : S.metric x₀ (S.covDerivJ x₀ (b j) (S.cov (S.chartDual x₀ i) x₀ (d j)))
          (S.J x₀ (b i)) =
          B x₀ (S.cov (S.chartDual x₀ i) x₀ (d j)) (chartFrame (I := I) x₀ i x₀) := by
        simp only [B, LinearMap.mk₂_apply, hb, Y, tensorF_apply_eq]
      have hc2 :
          S.metric x₀ (S.covDerivJ x₀ (b j) (d i))
              (S.J x₀ (S.cov (chartFrame (I := I) x₀ i) x₀ (d j))) =
            B x₀ (S.chartDual x₀ i x₀) (S.cov (chartFrame (I := I) x₀ i) x₀ (d j)) := by
        simp only [B, LinearMap.mk₂_apply, hd, hb, Y, tensorF_apply_eq]
      have hc3 : S.metric x₀ (S.covDerivJ x₀ (S.cov Y x₀ (d j)) (d i)) (S.J x₀ (b i)) =
          S.tensorF x₀ (S.cov Y x₀ (d j)) (d i) (S.J x₀ (b i)) :=
        (S.tensorF_apply_eq _ _ _ _).symm
      rw [hc2] at hm_pair
      rw [hsec]
      simp only [map_sub, sub_apply, hc1, hc3]
      linarith [hm_pair]
    have htrY : ∑ i, S.tensorF x₀ (S.cov Y x₀ (d j)) (d i) (S.J x₀ (b i)) = 0 := by
      have hm := S.metricTrace_tensorF_J_eq_zero x₀ (S.cov Y x₀ (d j))
      rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate x₀) _ b] at hm
      exact hm
    rw [← Finset.sum_add_distrib]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, htrY, ← hdiff_all, sub_zero]
  rw [← S.sum_dualBasis_covDerivJ_swap x₀ b, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ hterm j

private lemma secondCovJ_cyclic_eq_zero_of_isW3 (h : S.IsW3) (x₀ : M)
    (u a b c : TangentSpace I x₀) :
    S.metric x₀ (S.secondCovJ x₀ u a b) c +
      S.metric x₀ (S.secondCovJ x₀ u b c) a +
      S.metric x₀ (S.secondCovJ x₀ u c a) b = 0 := by
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  have hw3 := (S.isW3_iff).1 h
  obtain ⟨A, hA, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ c
  have hterm {X Y Z : Π y : M, TangentSpace I y}
      (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      mvfderiv I (fun y ↦ S.tensorF y (X y) (Y y) (Z y)) x₀ u =
        S.metric x₀ (S.secondCovJ x₀ u (X x₀) (Y x₀)) (Z x₀) +
          S.tensorF x₀ (S.cov X x₀ u) (Y x₀) (Z x₀) +
          S.tensorF x₀ (X x₀) (S.cov Y x₀ u) (Z x₀) +
          S.tensorF x₀ (X x₀) (Y x₀) (S.cov Z x₀ u) := by
    have hF : MDiffAt (T% fun y ↦ S.covDerivJ y (X y) (Y y)) x₀ :=
      (S.contMDiff_covDerivJ_apply₂ hX hY).mdifferentiable (by simp) x₀
    have hm := S.isMetricCompatible.mvfderiv_eq hF (hZ.mdifferentiable (by simp) x₀) u
    have hsec := S.secondCovJ_apply_of_contMDiffAt x₀ isOpen_univ (Set.mem_univ x₀)
      hX.contMDiffOn hY.contMDiffOn u
    have heq_fn : (fun y ↦ S.tensorF y (X y) (Y y) (Z y)) =
        fun y ↦ S.metric y (S.covDerivJ y (X y) (Y y)) (Z y) :=
      funext fun y ↦ S.tensorF_apply_eq y (X y) (Y y) (Z y)
    rw [heq_fn, hm, hsec]
    simp only [map_sub, sub_apply, ← tensorF_apply_eq]
    ring
  have hm0 : mvfderiv I (fun y ↦ S.tensorF y (A y) (B y) (C y) +
      S.tensorF y (B y) (C y) (A y) + S.tensorF y (C y) (A y) (B y)) x₀ u = 0 := by
    have hfun : (fun y ↦ S.tensorF y (A y) (B y) (C y) +
        S.tensorF y (B y) (C y) (A y) + S.tensorF y (C y) (A y) (B y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ hw3 y (A y) (B y) (C y)
    rw [hfun, mvfderiv_const]; rfl
  have hd (X Y Z : Π y : M, TangentSpace I y)
      (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (fun y ↦ S.tensorF y (X y) (Y y) (Z y)) x₀ := by
    have hF := S.contMDiff_covDerivJ_apply₂ hX hY
    have hsec := S.metric.contMDiff.clm_bundle_apply₂ hF hZ
    simp_rw [S.tensorF_apply_eq]
    exact (contMDiffAt_totalSpace_iff.mp (hsec x₀)).2.mdifferentiableAt (by simp)
  have d1 := hd A B C hA hB hC
  have d2 := hd B C A hB hC hA
  have d3 := hd C A B hC hA hB
  have hsum : mvfderiv I (fun y ↦ S.tensorF y (A y) (B y) (C y) +
      S.tensorF y (B y) (C y) (A y) + S.tensorF y (C y) (A y) (B y)) x₀ u =
      mvfderiv I (fun y ↦ S.tensorF y (A y) (B y) (C y)) x₀ u +
        mvfderiv I (fun y ↦ S.tensorF y (B y) (C y) (A y)) x₀ u +
        mvfderiv I (fun y ↦ S.tensorF y (C y) (A y) (B y)) x₀ u := by
    have ha1 := mvfderiv_fun_add (d1.add d2) d3
    have ha2 := mvfderiv_fun_add d1 d2
    have hev1 := congrArg (fun L ↦ L u) ha1
    have hev2 := congrArg (fun L ↦ L u) ha2
    simp only [add_apply] at hev1 hev2
    exact hev1.trans (congrArg (· + _) hev2)
  rw [hsum, hterm hA hB hC, hterm hB hC hA, hterm hC hA hB] at hm0
  have hw1 := hw3 x₀ (S.cov A x₀ u) (B x₀) (C x₀)
  have hw2 := hw3 x₀ (A x₀) (S.cov B x₀ u) (C x₀)
  have hw3' := hw3 x₀ (A x₀) (B x₀) (S.cov C x₀ u)
  linarith

/-- **Bochner-type norm identity on `𝒲₃`-manifolds**:
on every quasi-Kähler (`𝒲₃`) manifold with Norden metric, `‖∇J‖² = -2 (τ + τ**)`. -/
theorem IsW3.normSqCovDerivJ_eq_neg_two_mul (h : S.IsW3) (x₀ : M) :
    S.normSqCovDerivJ x₀ = -2 * (S.scalarCurv x₀ + S.secondAssociatedScalarCurv x₀) := by
  let U := (trivializationAt E (TangentSpace I) x₀).baseSet
  have hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hx₀
  let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
  set Bval := ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b j)) (S.J x₀ (b i))
  set Cval := ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (d i)) (S.J x₀ (b i))
  set Dval := ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (S.J x₀ (b i))) (d i)
  set Eval := ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (S.J x₀ (b i)) (d i)) (b j)
  have hBDE : Bval + Dval + Eval = 0 := by
    calc
      Bval + Dval + Eval
        = ∑ j, ∑ i, (S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b j)) (S.J x₀ (b i)) +
            S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (S.J x₀ (b i))) (d i) +
            S.metric x₀ (S.secondCovJ x₀ (d j) (S.J x₀ (b i)) (d i)) (b j)) := by
          simp only [Bval, Dval, Eval, Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦
          S.secondCovJ_cyclic_eq_zero_of_isW3 h x₀ (d j) (d i) (b j) (S.J x₀ (b i))
  have hEB : Eval = Bval := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
      LinearMap.mk₂ ℝ (fun u v ↦ S.metric x₀ (S.secondCovJ x₀ (d j) u (b j)) v)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hsw : ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (S.J x₀ (b i)) (d i)) (b j) =
        ∑ i, T (S.J x₀ (b i)) (d i) :=
      Finset.sum_congr rfl fun i _ ↦
        S.metric_secondCovJ_comm_right x₀ (d j) (S.J x₀ (b i)) (d i) (b j)
    rw [hsw]
    have h1 := S.sum_dualBasis_swap_local x₀ b (T.compLeft (S.J x₀).toLinearMap)
    have h2 := S.sum_dualBasis_J_shift_local x₀ b T
    exact h1.trans h2
  have hD : Dval + Cval + 2 * S.normSqCovDerivJ x₀ = 0 := by
    have hJ (j i) :
        S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (S.J x₀ (b i))) (d i) +
          S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (b i)) (S.J x₀ (d i)) +
          S.tensorF x₀ (b j) (S.covDerivJ x₀ (d j) (b i)) (d i) +
          S.tensorF x₀ (b j) (b i) (S.covDerivJ x₀ (d j) (d i)) = 0 :=
      S.metric_secondCovJ_J_add x₀ (d j) (b j) (b i) (d i)
    have hsum0 : ∑ j, ∑ i, (S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (S.J x₀ (b i))) (d i) +
        S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (b i)) (S.J x₀ (d i)) +
        S.tensorF x₀ (b j) (S.covDerivJ x₀ (d j) (b i)) (d i) +
        S.tensorF x₀ (b j) (b i) (S.covDerivJ x₀ (d j) (d i))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ hJ j i
    have ht2 : ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (b i)) (S.J x₀ (d i)) = Cval := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
        LinearMap.mk₂ ℝ (fun u v ↦ S.metric x₀ (S.secondCovJ x₀ (d j) (b j) u) (S.J x₀ v))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      exact S.sum_dualBasis_swap_local x₀ b T
    have ht3 : ∑ j, ∑ i, S.tensorF x₀ (b j) (S.covDerivJ x₀ (d j) (b i)) (d i) =
        S.normSqCovDerivJ x₀ := by
      have heq (j i) : S.tensorF x₀ (b j) (S.covDerivJ x₀ (d j) (b i)) (d i) =
          S.metric x₀ (S.covDerivJ x₀ (b j) (d i)) (S.covDerivJ x₀ (d j) (b i)) := by
        rw [S.tensorF_comm_right, tensorF_apply_eq]
      simp_rw [heq]; exact S.sum_dualBasis_covDerivJ_swap x₀ b
    have ht4 : ∑ j, ∑ i, S.tensorF x₀ (b j) (b i) (S.covDerivJ x₀ (d j) (d i)) =
        S.normSqCovDerivJ x₀ := by
      have hi (j) : ∑ i, S.tensorF x₀ (b j) (b i) (S.covDerivJ x₀ (d j) (d i)) =
          ∑ i, S.metric x₀ (S.covDerivJ x₀ (b j) (d i)) (S.covDerivJ x₀ (d j) (b i)) := by
        let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
          LinearMap.mk₂ ℝ (fun u v ↦ S.metric x₀ (S.covDerivJ x₀ (b j) u) (S.covDerivJ x₀ (d j) v))
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        have hsw := (S.sum_dualBasis_swap_local x₀ b T).symm
        simpa only [T, LinearMap.mk₂_apply, tensorF_apply_eq] using hsw.symm
      simp_rw [hi]; exact S.sum_dualBasis_covDerivJ_swap x₀ b
    simp only [Finset.sum_add_distrib, ht2, ht3, ht4] at hsum0
    change Dval + Cval + S.normSqCovDerivJ x₀ + S.normSqCovDerivJ x₀ = 0 at hsum0
    linarith
  have hC : Cval + S.normSqCovDerivJ x₀ = 0 := S.sum_dualBasis_secondCovJ_C_add_normSq x₀
  have hτ : S.scalarCurv x₀ + S.secondAssociatedScalarCurv x₀ = -Bval := by
    rw [S.scalarCurv_add_secondAssociated_eq_dualFrame x₀ h.leeFormTheta_eq_zero]
    simp only [Bval]; rw [Finset.sum_comm]
  linarith

omit [T2Space M] in
private lemma two_mul_Q_eq_normSq_of_isW2 (h : S.IsW2) (x₀ : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x₀)) :
    let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
    2 * (∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (d k) * S.tensorF x₀ (b j) (b i) (b k)) =
      S.normSqCovDerivJ x₀ := by
  intro d
  have hw2 := (S.isW2_iff).1 h
  set Qval := ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (d k) * S.tensorF x₀ (b j) (b i) (b k)
  have hnorm :
      -S.normSqCovDerivJ x₀ =
        ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
          S.tensorF x₀ (b i) (b j) (S.J x₀ (b k)) := by
    rw [S.normSqCovDerivJ_eq_triple_sum_dualBasis x₀ b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
      LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x₀ (d i) (d j) u * S.tensorF x₀ (b i) (b j) v)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    exact (S.sum_dualBasis_J_both_shift_local x₀ b T).symm
  have hcyc (i j k) :
      S.tensorF x₀ (b i) (b j) (S.J x₀ (b k)) =
        -S.tensorF x₀ (b j) (b k) (S.J x₀ (b i)) - S.tensorF x₀ (b k) (b i) (S.J x₀ (b j)) := by
    have hw := hw2.1 x₀ (b i) (b j) (b k)
    rw [w2CyclicSum_def] at hw; linarith
  have hQ1 :
      ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
          (-S.tensorF x₀ (b j) (b k) (S.J x₀ (b i))) = -Qval := by
    have hk_eq (i j k) :
        S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) * (-S.tensorF x₀ (b j) (b k) (S.J x₀ (b i))) =
          S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) * S.tensorF x₀ (b j) (b i) (S.J x₀ (b k)) := by
      have hs : S.tensorF x₀ (b j) (b k) (S.J x₀ (b i)) =
          -S.tensorF x₀ (b j) (b i) (S.J x₀ (b k)) := by
        rw [S.tensorF_comm_right x₀ (b j) (b k) (S.J x₀ (b i)), S.tensorF_apply_J_left]
      rw [hs]; ring
    simp_rw [hk_eq]
    have hij :
        ∑ i, ∑ j, ∑ k,
            S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) * S.tensorF x₀ (b j) (b i) (S.J x₀ (b k)) =
          ∑ i, ∑ j, -∑ k, S.tensorF x₀ (d i) (d j) (d k) * S.tensorF x₀ (b j) (b i) (b k) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
        LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x₀ (d i) (d j) u * S.tensorF x₀ (b j) (b i) v)
          (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
          (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      exact S.sum_dualBasis_J_both_shift_local x₀ b T
    simp only [hij, Finset.sum_neg_distrib, Qval]
  have hQ2 :
      ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
          (-S.tensorF x₀ (b k) (b i) (S.J x₀ (b j))) = -Qval := by
    have hswap (i j k) :
        S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) * (-S.tensorF x₀ (b k) (b i) (S.J x₀ (b j))) =
          S.tensorF x₀ (d i) (d k) (S.J x₀ (d j)) * S.tensorF x₀ (b k) (b i) (S.J x₀ (b j)) := by
      have hs : S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) =
          -S.tensorF x₀ (d i) (d k) (S.J x₀ (d j)) := by
        rw [S.tensorF_comm_right x₀ (d i) (d j) (S.J x₀ (d k)), S.tensorF_apply_J_left]
      rw [hs]; ring
    simp_rw [hswap]
    have hreord :
        ∑ i, ∑ j, ∑ k,
            S.tensorF x₀ (d i) (d k) (S.J x₀ (d j)) * S.tensorF x₀ (b k) (b i) (S.J x₀ (b j)) =
          ∑ i, ∑ k, ∑ j,
            S.tensorF x₀ (d i) (d k) (S.J x₀ (d j)) * S.tensorF x₀ (b k) (b i) (S.J x₀ (b j)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hreord]
    have hij :
        ∑ i, ∑ k, ∑ j,
            S.tensorF x₀ (d i) (d k) (S.J x₀ (d j)) * S.tensorF x₀ (b k) (b i) (S.J x₀ (b j)) =
          ∑ i, ∑ k, -∑ j, S.tensorF x₀ (d i) (d k) (d j) * S.tensorF x₀ (b k) (b i) (b j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
        LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x₀ (d i) (d k) u * S.tensorF x₀ (b k) (b i) v)
          (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
          (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      exact S.sum_dualBasis_J_both_shift_local x₀ b T
    rw [hij]
    simp only [Finset.sum_neg_distrib, Qval]
  have heq :
      ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
          S.tensorF x₀ (b i) (b j) (S.J x₀ (b k)) = -Qval + -Qval := by
    calc
      ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
          S.tensorF x₀ (b i) (b j) (S.J x₀ (b k))
        = ∑ i, ∑ j, ∑ k, (S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
              (-S.tensorF x₀ (b j) (b k) (S.J x₀ (b i))) +
            S.tensorF x₀ (d i) (d j) (S.J x₀ (d k)) *
              (-S.tensorF x₀ (b k) (b i) (S.J x₀ (b j)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcyc i j k]; ring
      _ = -Qval + -Qval := by
          simp only [Finset.sum_add_distrib, hQ1, hQ2]
  linarith

private lemma secondCovJ_w2_cyclic_eq_zero (h : S.IsW2) (x₀ : M)
    (u a b c : TangentSpace I x₀) :
    (S.metric x₀ (S.secondCovJ x₀ u a b) (S.J x₀ c) + S.tensorF x₀ a b (S.covDerivJ x₀ u c)) +
      (S.metric x₀ (S.secondCovJ x₀ u b c) (S.J x₀ a) + S.tensorF x₀ b c (S.covDerivJ x₀ u a)) +
      (S.metric x₀ (S.secondCovJ x₀ u c a) (S.J x₀ b) + S.tensorF x₀ c a (S.covDerivJ x₀ u b)) =
      0 := by
  let _ : ∀ y : M, AddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, Module ℝ (TangentSpace I y →L[ℝ] TangentSpace I y) := fun _ ↦ inferInstance
  have hw2 := (S.isW2_iff).1 h
  obtain ⟨A, hA, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ c
  have hterm {X Y Z : Π y : M, TangentSpace I y}
      (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      mvfderiv I (fun y ↦ S.tensorF y (X y) (Y y) (S.J y (Z y))) x₀ u =
        S.metric x₀ (S.secondCovJ x₀ u (X x₀) (Y x₀)) (S.J x₀ (Z x₀)) +
          S.tensorF x₀ (S.cov X x₀ u) (Y x₀) (S.J x₀ (Z x₀)) +
          S.tensorF x₀ (X x₀) (S.cov Y x₀ u) (S.J x₀ (Z x₀)) +
          S.tensorF x₀ (X x₀) (Y x₀) (S.J x₀ (S.cov Z x₀ u)) +
          S.tensorF x₀ (X x₀) (Y x₀) (S.covDerivJ x₀ u (Z x₀)) := by
    have hF : MDiffAt (T% fun y ↦ S.covDerivJ y (X y) (Y y)) x₀ :=
      (S.contMDiff_covDerivJ_apply₂ hX hY).mdifferentiable (by simp) x₀
    have hJZ : CMDiff ∞ (T% fun y ↦ S.J y (Z y)) :=
      S.contMDiff_J_end.clm_bundle_apply hZ
    have hm := S.isMetricCompatible.mvfderiv_eq hF (hJZ.mdifferentiable (by simp) x₀) u
    have hsec := S.secondCovJ_apply_of_contMDiffAt x₀ isOpen_univ (Set.mem_univ x₀)
      hX.contMDiffOn hY.contMDiffOn u
    have hJZd := S.covDerivJ_apply (hZ.mdifferentiable (by simp) x₀) u
    have heq_fn : (fun y ↦ S.tensorF y (X y) (Y y) (S.J y (Z y))) =
        fun y ↦ S.metric y (S.covDerivJ y (X y) (Y y)) (S.J y (Z y)) :=
      funext fun y ↦ S.tensorF_apply_eq y (X y) (Y y) (S.J y (Z y))
    rw [heq_fn, hm, hsec, sub_eq_iff_eq_add.mp hJZd.symm]
    simp only [map_add, map_sub, sub_apply, ← tensorF_apply_eq]
    ring
  have hm0 : mvfderiv I (fun y ↦ S.w2CyclicSum y (A y) (B y) (C y)) x₀ u = 0 := by
    have hfun : (fun y ↦ S.w2CyclicSum y (A y) (B y) (C y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ hw2.1 y (A y) (B y) (C y)
    rw [hfun, mvfderiv_const]; rfl
  have hd (X Y Z : Π y : M, TangentSpace I y)
      (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (fun y ↦ S.tensorF y (X y) (Y y) (S.J y (Z y))) x₀ := by
    have hJZ : CMDiff ∞ (T% fun y ↦ S.J y (Z y)) := S.contMDiff_J_end.clm_bundle_apply hZ
    have hF := S.contMDiff_covDerivJ_apply₂ hX hY
    have hsec := S.metric.contMDiff.clm_bundle_apply₂ hF hJZ
    simp_rw [S.tensorF_apply_eq]
    exact (contMDiffAt_totalSpace_iff.mp (hsec x₀)).2.mdifferentiableAt (by simp)
  have d1 := hd A B C hA hB hC
  have d2 := hd B C A hB hC hA
  have d3 := hd C A B hC hA hB
  have hsum : mvfderiv I (fun y ↦ S.w2CyclicSum y (A y) (B y) (C y)) x₀ u =
      mvfderiv I (fun y ↦ S.tensorF y (A y) (B y) (S.J y (C y))) x₀ u +
        mvfderiv I (fun y ↦ S.tensorF y (B y) (C y) (S.J y (A y))) x₀ u +
        mvfderiv I (fun y ↦ S.tensorF y (C y) (A y) (S.J y (B y))) x₀ u := by
    have hfun : (fun y ↦ S.w2CyclicSum y (A y) (B y) (C y)) =
        fun y ↦ S.tensorF y (A y) (B y) (S.J y (C y)) +
          S.tensorF y (B y) (C y) (S.J y (A y)) + S.tensorF y (C y) (A y) (S.J y (B y)) :=
      funext fun y ↦ S.w2CyclicSum_def y (A y) (B y) (C y)
    rw [hfun]
    have ha1 := mvfderiv_fun_add (d1.add d2) d3
    have ha2 := mvfderiv_fun_add d1 d2
    have hev1 := congrArg (fun L ↦ L u) ha1
    have hev2 := congrArg (fun L ↦ L u) ha2
    simp only [add_apply] at hev1 hev2
    exact hev1.trans (congrArg (· + _) hev2)
  rw [hsum, hterm hA hB hC, hterm hB hC hA, hterm hC hA hB] at hm0
  have hw1 := hw2.1 x₀ (S.cov A x₀ u) (B x₀) (C x₀)
  have hw2' := hw2.1 x₀ (A x₀) (S.cov B x₀ u) (C x₀)
  have hw3 := hw2.1 x₀ (A x₀) (B x₀) (S.cov C x₀ u)
  rw [w2CyclicSum_def] at hw1 hw2' hw3
  linarith

/-- **Bochner-type norm identity on `𝒲₂`-manifolds**:
on every special complex (`𝒲₂`) manifold with Norden metric, `‖∇J‖² = 2 (τ + τ**)`. -/
theorem IsW2.normSqCovDerivJ_eq_two_mul (h : S.IsW2) (x₀ : M) :
    S.normSqCovDerivJ x₀ = 2 * (S.scalarCurv x₀ + S.secondAssociatedScalarCurv x₀) := by
  have hw2 := (S.isW2_iff).1 h
  let U := (trivializationAt E (TangentSpace I) x₀).baseSet
  have hx₀ : x₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let b := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hx₀
  let d := (S.metric x₀).toBilinForm.dualBasis (S.metric.nondegenerate x₀) b
  set Bval := ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b j)) (S.J x₀ (b i))
  set Qval := ∑ i, ∑ j, ∑ k, S.tensorF x₀ (d i) (d j) (d k) * S.tensorF x₀ (b j) (b i) (b k)
  have hsum0 :
      ∑ j, ∑ i,
        ((S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (d i)) (S.J x₀ (b i)) +
            S.tensorF x₀ (b j) (d i) (S.covDerivJ x₀ (d j) (b i))) +
          (S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b i)) (S.J x₀ (b j)) +
            S.tensorF x₀ (d i) (b i) (S.covDerivJ x₀ (d j) (b j))) +
          (S.metric x₀ (S.secondCovJ x₀ (d j) (b i) (b j)) (S.J x₀ (d i)) +
            S.tensorF x₀ (b i) (b j) (S.covDerivJ x₀ (d j) (d i)))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦
      S.secondCovJ_w2_cyclic_eq_zero h x₀ (d j) (b j) (d i) (b i)
  have h1 : ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b j) (d i)) (S.J x₀ (b i)) =
      -S.normSqCovDerivJ x₀ := by
    have hc := S.sum_dualBasis_secondCovJ_C_add_normSq x₀
    linarith
  have h2 : ∑ j, ∑ i, S.tensorF x₀ (b j) (d i) (S.covDerivJ x₀ (d j) (b i)) =
      S.normSqCovDerivJ x₀ := by
    simpa only [tensorF_apply_eq] using S.sum_dualBasis_covDerivJ_swap x₀ b
  have h3 : ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (d i) (b i)) (S.J x₀ (b j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      S.sum_dualBasis_secondCovJ_eq_zero_of_leeFormTheta_eq_zero x₀ hw2.2 (d j) (S.J x₀ (b j))
  have h4 : ∑ j, ∑ i, S.tensorF x₀ (d i) (b i) (S.covDerivJ x₀ (d j) (b j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hl := S.leeFormTheta_eq_sum_dualBasis x₀ b (S.covDerivJ x₀ (d j) (b j))
      rw [hw2.2 x₀] at hl; exact hl.symm
  have h5 : ∑ j, ∑ i, S.metric x₀ (S.secondCovJ x₀ (d j) (b i) (b j)) (S.J x₀ (d i)) = Bval := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let T : LinearMap.BilinForm ℝ (TangentSpace I x₀) :=
      LinearMap.mk₂ ℝ (fun u v ↦ S.metric x₀ (S.secondCovJ x₀ (d j) u (b j)) (S.J x₀ v))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    exact S.sum_dualBasis_swap_local x₀ b T
  have h6 : ∑ j, ∑ i, S.tensorF x₀ (b i) (b j) (S.covDerivJ x₀ (d j) (d i)) = Qval := by
    have hterm (j i) :
        S.tensorF x₀ (b i) (b j) (S.covDerivJ x₀ (d j) (d i)) =
          ∑ k, S.tensorF x₀ (d j) (d i) (d k) * S.tensorF x₀ (b i) (b j) (b k) := by
      have hrepr : S.covDerivJ x₀ (b i) (b j) =
          ∑ k, S.tensorF x₀ (b i) (b j) (b k) • d k := by
        conv_lhs => rw [← d.sum_repr (S.covDerivJ x₀ (b i) (b j))]
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • d k) ?_
        rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
          ← S.tensorF_apply_eq]
      rw [tensorF_apply_eq, hrepr]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, S.metric.apply_comm x₀, ← S.tensorF_apply_eq]
    simp_rw [hterm]; rfl
  simp only [Finset.sum_add_distrib, h1, h2, h3, h4, h5, h6] at hsum0
  have hBQ : Bval + Qval = 0 := by linarith
  have h2Q : 2 * Qval = S.normSqCovDerivJ x₀ := S.two_mul_Q_eq_normSq_of_isW2 h x₀ b
  have hτ : S.scalarCurv x₀ + S.secondAssociatedScalarCurv x₀ = -Bval := by
    rw [S.scalarCurv_add_secondAssociated_eq_dualFrame x₀ hw2.2]
    simp only [Bval]; rw [Finset.sum_comm]
  linarith

end BochnerNorm

end Manifold.NordenStructure

end
