module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries

/-!
# Affine-Subspace Inexact Newton Methods, Adaptive Forcing, and Krylov Subspace Invariance

Operator-theoretic and finite-dimensional Krylov foundations for affine-subspace Newton reductions,
Dembo–Eisenstat–Steihaug inexact Newton convergence, adaptive forcing schedules, GMRES subspace
invariance, and phase-step series divergence:

1. **Affine subspace reduction (`SubspaceNewton`)**:
   - Given a real normed space `E`, a submodule `V : Submodule ℝ E`, a base point `x₀ : E`, an
     operator `F : E → E`, and a linear operator family `G : E → E →L[ℝ] E` preserving `V` along
     `x₀ + V`, defines the shifted subspace map `shiftedSubspaceMap` and restricted Jacobian family
     `shiftedSubspaceOp`.
   - Proves Fréchet differentiability `hasFDerivAt_shiftedSubspaceMap` of the reduced map,
     Lipschitz continuity `lipschitzOnWith_shiftedSubspaceOp` on `s` from Lipschitz continuity of
     `G` on `(x₀ + ·) '' s`, isometric equivalence `inexactResidual_shiftedSubspace_iff` of the
     inexact Newton residual condition, affine translate invariance `add_mem_affineSubspace`, and
     a Banach-space closed-subspace bridge `affineSubspace_adaptiveInexactNewton_convergence`.
2. **Dembo–Eisenstat–Steihaug inexact Newton & adaptive forcing**:
   - Defines `IsInexactNewtonStep` (`‖J v d + F v‖ ≤ η * ‖F v‖`) and proves the single-step
     Dembo–Eisenstat–Steihaug error bound `norm_add_inexactNewton_sub_le` and lower-bound residual
     coercivity `norm_le_two_mul_norm_apply_of_closedBall`.
   - Establishes local Q-quadratic and Q-superlinear convergence
     `adaptiveInexactNewton_quadratic_convergence` and uniform local sufficient residual decrease
     `exists_closedBall_adaptiveInexactNewton_residual_decrease` under the adaptive forcing rule
     `η_k = min η_tol (ν₂ * ‖F (v k)‖)`.
3. **GMRES subspace invariance, adaptive termination, and phase step-size series**:
   - Proves `gmresIterate_zero_mem_submodule` for arbitrary `A`-invariant submodules `W` of
     `EuclideanSpace ℝ I`, defines `gmresTolStep` and `gmresTolIterate` via `Nat.find`, and proves
     `gmresTolIterate_residual_le` and `gmresTolIterate_mem_submodule`.
   - Proves the logarithmic lower bound `log_div_le_sum_phase_step`, divergence
     `tendsto_sum_phase_step_atTop` for strictly increasing phase sequences, and square-summability
     with non-summability `summable_sq_of_bounded_phases` for bounded-length phase step sizes.
4. **Domain-authentic `EuclideanSpace ℝ (Fin 2)` witnesses**:
   - Constructs a nonlinear 2D system `exists_planar_subspace_adaptiveInexactNewton_witness` whose
     full Jacobian is singular everywhere on `ℝ²` yet restricts on `{(x, -x)}` to an invertible
     family with quadratic adaptive inexact Newton convergence and uniform residual decrease,
     alongside `exists_planar_constant_forcing_linear_slowdown` showing non-quadratic slowdown
     when `η_k` remains bounded away from `0`, and `exists_planar_gmresTolIterate_subspace_witness`.

## Main declarations

- Affine subspace reduction: `shiftedSubspaceMap`, `shiftedSubspaceOp`,
  `hasFDerivAt_shiftedSubspaceMap`, `lipschitzOnWith_shiftedSubspaceOp`,
  `inexactResidual_shiftedSubspace_iff`, `isInexactNewtonStep_shiftedSubspace_iff`,
  `add_mem_affineSubspace`, `closedSubmoduleEquiv`,
  `affineSubspace_adaptiveInexactNewton_convergence`.
- Dembo–Eisenstat–Steihaug inexact Newton: `IsInexactNewtonStep`,
  `isInexactNewtonStep_zero_iff_isNewtonStep`, `norm_add_inexactNewton_sub_le`,
  `norm_le_two_mul_norm_apply_of_closedBall`, `adaptiveInexactNewton_quadratic_convergence`,
  `exists_closedBall_adaptiveInexactNewton_residual_decrease`.
- GMRES subspace invariance & phase step-size series: `gmresIterate_mem_submodule`,
  `gmresIterate_zero_mem_submodule`, `gmresTolStep`, `gmresTolIterate`,
  `gmresTolStep_le_card`, `gmresTolIterate_residual_le`, `gmresTolIterate_mem_submodule`,
  `log_div_le_sum_phase_step`, `tendsto_sum_phase_step_atTop`, `summable_sq_of_bounded_phases`.
- Planar witnesses: `planarAntiDiagSubmodule`,
  `exists_planar_subspace_adaptiveInexactNewton_witness`,
  `exists_planar_constant_forcing_linear_slowdown`,
  `exists_planar_gmresTolIterate_subspace_witness`.

## References

* Debojjal Bagchi, Stephen D. Boyles, *Spectral analysis of the logit mapping and implications
  for stochastic user equilibrium algorithms*, arXiv:2605.21843 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Affine Subspace Reduction for Singular Jacobians -/

section SubspaceNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifted subspace reduction `v ↦ ⟨F (x₀ + v), hF v⟩` of an operator `F : E → E` along the
affine translate `x₀ + V`. -/
def shiftedSubspaceMap (V : Submodule ℝ E) (x₀ : E) (F : E → E)
    (hF : ∀ v : V, F (x₀ + v) ∈ V) (v : V) : V :=
  ⟨F (x₀ + v), hF v⟩

lemma shiftedSubspaceMap_def (V : Submodule ℝ E) (x₀ : E) (F : E → E)
    (hF : ∀ v : V, F (x₀ + v) ∈ V) :
    shiftedSubspaceMap V x₀ F hF = fun v ↦ ⟨F (x₀ + v), hF v⟩ := rfl

@[simp, grind =]
lemma coe_shiftedSubspaceMap (V : Submodule ℝ E) (x₀ : E) (F : E → E)
    (hF : ∀ v : V, F (x₀ + v) ∈ V) (v : V) :
    (shiftedSubspaceMap V x₀ F hF v : E) = F (x₀ + v) := rfl

@[simp, grind =]
lemma shiftedSubspaceMap_eq_zero_iff (V : Submodule ℝ E) (x₀ : E) (F : E → E)
    (hF : ∀ v : V, F (x₀ + v) ∈ V) (v : V) :
    shiftedSubspaceMap V x₀ F hF v = 0 ↔ F (x₀ + v) = 0 := by
  rw [← Subtype.coe_inj, coe_shiftedSubspaceMap, ZeroMemClass.coe_zero]

@[simp, grind =]
lemma norm_shiftedSubspaceMap (V : Submodule ℝ E) (x₀ : E) (F : E → E)
    (hF : ∀ v : V, F (x₀ + v) ∈ V) (v : V) :
    ‖shiftedSubspaceMap V x₀ F hF v‖ = ‖F (x₀ + v)‖ := rfl

/-- Shifted subspace linear operator `v ↦ (G (x₀ + v)).restrict (hG v)` restricting
`G (x₀ + v) : E →L[ℝ] E` to an invariant submodule `V`. -/
def shiftedSubspaceOp (V : Submodule ℝ E) (x₀ : E) (G : E → E →L[ℝ] E)
    (hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V) (v : V) : V →L[ℝ] V :=
  (G (x₀ + v)).restrict (hG v)

lemma shiftedSubspaceOp_def (V : Submodule ℝ E) (x₀ : E) (G : E → E →L[ℝ] E)
    (hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V) (v : V) :
    shiftedSubspaceOp V x₀ G hG v = (G (x₀ + v)).restrict (hG v) := rfl

@[simp, grind =]
lemma coe_shiftedSubspaceOp (V : Submodule ℝ E) (x₀ : E) (G : E → E →L[ℝ] E)
    (hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V) (v u : V) :
    (shiftedSubspaceOp V x₀ G hG v u : E) = G (x₀ + v) u := rfl

/-- Fréchet differentiability of the shifted subspace reduction `shiftedSubspaceMap V x₀ F hF` at
`v : V` with derivative `shiftedSubspaceOp V x₀ G hG v`, whenever `F` has Fréchet derivative `J` at
`x₀ + v` agreeing with `G (x₀ + v)` on `V`. -/
theorem hasFDerivAt_shiftedSubspaceMap {V : Submodule ℝ E} {x₀ : E} {F : E → E}
    {hF : ∀ v : V, F (x₀ + v) ∈ V} {G : E → E →L[ℝ] E}
    {hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V} {J : E →L[ℝ] E} {v : V}
    (hF_deriv : HasFDerivAt F J (x₀ + v))
    (hJG : ∀ u ∈ V, J u = G (x₀ + v) u) :
    HasFDerivAt (shiftedSubspaceMap V x₀ F hF) (shiftedSubspaceOp V x₀ G hG v) v := by
  let ι : V →L[ℝ] E := V.subtypeL
  have hshift : HasFDerivAt (fun u : V ↦ x₀ + (u : E)) ι v :=
    ι.hasFDerivAt.const_add x₀
  have hcomp : HasFDerivAt (fun u : V ↦ F (x₀ + (u : E)))
      (ι.comp (shiftedSubspaceOp V x₀ G hG v)) v := by
    refine (hF_deriv.comp v hshift).congr_fderiv ?_
    ext u
    exact hJG u.val u.property
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hcomp ⊢
  refine Asymptotics.isLittleO_norm_left.mp ?_
  have hnorm_eq : (fun h : V ↦
      ‖shiftedSubspaceMap V x₀ F hF (v + h) - shiftedSubspaceMap V x₀ F hF v -
        shiftedSubspaceOp V x₀ G hG v h‖) =
      (fun h : V ↦ ‖F (x₀ + ((v + h : V) : E)) - F (x₀ + (v : E)) -
        (ι.comp (shiftedSubspaceOp V x₀ G hG v)) h‖) := by
    funext h
    rfl
  rw [hnorm_eq]
  exact Asymptotics.isLittleO_norm_left.mpr hcomp

/-- Lipschitz continuity of `shiftedSubspaceOp V x₀ G hG` on `s : Set V` with constant `L`,
inherited from `L`-Lipschitz continuity of `G` on the affine image `(x₀ + ·) '' s`. -/
theorem lipschitzOnWith_shiftedSubspaceOp {V : Submodule ℝ E} {x₀ : E}
    {G : E → E →L[ℝ] E} {hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V}
    {L : ℝ≥0} {s : Set V}
    (hLip : LipschitzOnWith L G ((fun v : V ↦ x₀ + (v : E)) '' s)) :
    LipschitzOnWith L (shiftedSubspaceOp V x₀ G hG) s := by
  refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hmem₁ : x₀ + (v₁ : E) ∈ (fun v : V ↦ x₀ + (v : E)) '' s := ⟨v₁, hv₁, rfl⟩
  have hmem₂ : x₀ + (v₂ : E) ∈ (fun v : V ↦ x₀ + (v : E)) '' s := ⟨v₂, hv₂, rfl⟩
  have hG_le : ‖G (x₀ + v₁) - G (x₀ + v₂)‖ ≤ (L : ℝ) * ‖v₁ - v₂‖ := by
    have h := hLip.norm_sub_le hmem₁ hmem₂
    have hdiff : (x₀ + (v₁ : E)) - (x₀ + (v₂ : E)) = ((v₁ - v₂ : V) : E) := by
      rw [Submodule.coe_sub]
      abel
    rwa [hdiff, Submodule.norm_coe] at h
  calc
    ‖(shiftedSubspaceOp V x₀ G hG v₁ - shiftedSubspaceOp V x₀ G hG v₂) u‖
        = ‖((shiftedSubspaceOp V x₀ G hG v₁ u -
            shiftedSubspaceOp V x₀ G hG v₂ u : V) : E)‖ := by
          rw [Submodule.norm_coe]; rfl
    _ = ‖(G (x₀ + v₁) - G (x₀ + v₂)) (u : E)‖ := by
          rw [Submodule.coe_sub, coe_shiftedSubspaceOp, coe_shiftedSubspaceOp]; rfl
    _ ≤ ‖G (x₀ + v₁) - G (x₀ + v₂)‖ * ‖(u : E)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((L : ℝ) * ‖v₁ - v₂‖) * ‖u‖ := by
          rw [Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right hG_le (norm_nonneg u)

/-- Isometric equivalence between the ambient and subspace-reduced inexact Newton residual
inequalities for increments `δ : V` along the affine subspace `x₀ + V`. -/
theorem inexactResidual_shiftedSubspace_iff {V : Submodule ℝ E} {x₀ : E} {F : E → E}
    (hF : ∀ v : V, F (x₀ + v) ∈ V) {G : E → E →L[ℝ] E}
    (hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V) (v δ : V) (η : ℝ) :
    ‖G (x₀ + v) δ + F (x₀ + v)‖ ≤ η * ‖F (x₀ + v)‖ ↔
      ‖shiftedSubspaceOp V x₀ G hG v δ + shiftedSubspaceMap V x₀ F hF v‖ ≤
        η * ‖shiftedSubspaceMap V x₀ F hF v‖ := by
  have hres : ‖shiftedSubspaceOp V x₀ G hG v δ + shiftedSubspaceMap V x₀ F hF v‖ =
      ‖G (x₀ + v) δ + F (x₀ + v)‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_add, coe_shiftedSubspaceOp,
      coe_shiftedSubspaceMap]
  rw [hres, norm_shiftedSubspaceMap]

/-- Adding a subspace step `δ : V` to `x₀ + v` rewrites as `x₀ + (v + δ)` and stays in the
affine subspace `AffineSubspace.mk' x₀ V`. -/
theorem add_mem_affineSubspace (V : Submodule ℝ E) (x₀ : E) (v δ : V) :
    (x₀ + (v : E)) + (δ : E) = x₀ + ((v + δ : V) : E) ∧
      (x₀ + (v : E)) + (δ : E) ∈ AffineSubspace.mk' x₀ V := by
  refine ⟨by rw [Submodule.coe_add, add_assoc], ?_⟩
  rw [AffineSubspace.mem_mk', vsub_eq_sub, add_assoc, add_sub_cancel_left]
  exact (v + δ).property

end SubspaceNewton

/-! ### 2. Dembo–Eisenstat–Steihaug Inexact Newton and Adaptive Forcing -/

section InexactNewton

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Relative inexact Newton step condition `‖J v d + F v‖ ≤ η * ‖F v‖` with forcing parameter
`η : ℝ`. -/
def IsInexactNewtonStep (J : V → V →L[ℝ] V) (F : V → V) (η : ℝ) (v d : V) : Prop :=
  ‖J v d + F v‖ ≤ η * ‖F v‖

/-- Definitional unfolding of `IsInexactNewtonStep`. -/
lemma isInexactNewtonStep_def (J : V → V →L[ℝ] V) (F : V → V) (η : ℝ) (v d : V) :
    IsInexactNewtonStep J F η v d = (‖J v d + F v‖ ≤ η * ‖F v‖) := rfl

@[simp, grind =]
lemma isInexactNewtonStep_iff {J : V → V →L[ℝ] V} {F : V → V} {η : ℝ} {v d : V} :
    IsInexactNewtonStep J F η v d ↔ ‖J v d + F v‖ ≤ η * ‖F v‖ := Iff.rfl

/-- At zero forcing `η = 0`, `IsInexactNewtonStep` coincides with the exact Newton equation
`IsNewtonStep`. -/
@[grind =]
theorem isInexactNewtonStep_zero_iff_isNewtonStep {J : V → V →L[ℝ] V} {F : V → V} {v d : V} :
    IsInexactNewtonStep J F 0 v d ↔ IsNewtonStep J F v d := by
  rw [isInexactNewtonStep_iff, zero_mul, norm_le_zero_iff, add_eq_zero_iff_eq_neg,
    isNewtonStep_iff]

/-- Equivalence between the ambient residual inequality along `x₀ + V` and `IsInexactNewtonStep`
for `(shiftedSubspaceOp, shiftedSubspaceMap)`. -/
theorem isInexactNewtonStep_shiftedSubspace_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Submodule ℝ E} {x₀ : E} {F : E → E}
    (hF : ∀ v : V, F (x₀ + v) ∈ V) {G : E → E →L[ℝ] E}
    (hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V) (v δ : V) (η : ℝ) :
    ‖G (x₀ + v) δ + F (x₀ + v)‖ ≤ η * ‖F (x₀ + v)‖ ↔
      IsInexactNewtonStep (shiftedSubspaceOp V x₀ G hG)
        (shiftedSubspaceMap V x₀ F hF) η v δ :=
  inexactResidual_shiftedSubspace_iff hF hG v δ η

private lemma norm_apply_le_of_lipschitzOnWith {J : V → V ≃L[ℝ] V} {vStar y : V}
    {r : ℝ} {L : ℝ≥0}
    (hJ : LipschitzOnWith L (fun z ↦ (J z : V →L[ℝ] V)) (closedBall vStar r))
    (hy : y ∈ closedBall vStar r) :
    ‖(J y : V →L[ℝ] V)‖ ≤ ‖(J vStar : V →L[ℝ] V)‖ + (L : ℝ) * r := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hy)
  have hvStar : vStar ∈ closedBall vStar r := mem_closedBall_self hr
  have hdiff : ‖(J y : V →L[ℝ] V) - (J vStar : V →L[ℝ] V)‖ ≤ (L : ℝ) * r := by
    calc
      ‖(J y : V →L[ℝ] V) - (J vStar : V →L[ℝ] V)‖
          ≤ (L : ℝ) * ‖y - vStar‖ := hJ.norm_sub_le hy hvStar
      _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) L.coe_nonneg
  calc
    ‖(J y : V →L[ℝ] V)‖
        = ‖(J vStar : V →L[ℝ] V) + ((J y : V →L[ℝ] V) - (J vStar : V →L[ℝ] V))‖ := by
          congr 1; abel
    _ ≤ ‖(J vStar : V →L[ℝ] V)‖ + ‖(J y : V →L[ℝ] V) - (J vStar : V →L[ℝ] V)‖ :=
          norm_add_le _ _
    _ ≤ ‖(J vStar : V →L[ℝ] V)‖ + (L : ℝ) * r := add_le_add le_rfl hdiff

/-- **Single-step Dembo–Eisenstat–Steihaug error inequality**: if `F vStar = 0`, `F` has
`L`-Lipschitz Fréchet derivative `J` on `closedBall vStar r`, `‖(J v)⁻¹‖ ≤ M`, `‖J y‖ ≤ K` on
`closedBall vStar r`, `0 ≤ η`, and `d` satisfies `IsInexactNewtonStep J F η v d`, then
`‖(v + d) - vStar‖ ≤ M * K * η * ‖v - vStar‖ + (M * L / 2) * ‖v - vStar‖ ^ 2`. -/
theorem norm_add_inexactNewton_sub_le {J : V → V ≃L[ℝ] V} {F : V → V} {vStar v d : V}
    {r M K η : ℝ} {L : ℝ≥0}
    (hη : 0 ≤ η)
    (hroot : F vStar = 0)
    (hF : ∀ y ∈ closedBall vStar r, HasFDerivAt F (J y : V →L[ℝ] V) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : V →L[ℝ] V)) (closedBall vStar r))
    (hM : ‖((J v).symm : V →L[ℝ] V)‖ ≤ M)
    (hK : ∀ y ∈ closedBall vStar r, ‖(J y : V →L[ℝ] V)‖ ≤ K)
    (hv : v ∈ closedBall vStar r)
    (hstep : IsInexactNewtonStep (fun y ↦ (J y : V →L[ℝ] V)) F η v d) :
    ‖(v + d) - vStar‖ ≤
      M * K * η * ‖v - vStar‖ + (M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hv)
  have hvStar : vStar ∈ closedBall vStar r := mem_closedBall_self hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hdecomp : (v + d) - vStar =
      ((J v).symm : V →L[ℝ] V) ((J v : V →L[ℝ] V) d + F v) +
        ((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v)) := by
    rw [← map_add, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    have hsum : (J v d + F v) + (F vStar - F v - J v (vStar - v)) =
        J v ((v + d) - vStar) := by
      simp only [hroot, map_sub, map_add]
      abel
    rw [hsum, (J v).symm_apply_apply]
  have hFv : ‖F v‖ ≤ K * ‖v - vStar‖ := by
    simpa [hroot] using (convex_closedBall vStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hF y hy).hasFDerivWithinAt) hK hvStar hv
  have hterm₁ : ‖((J v).symm : V →L[ℝ] V) ((J v : V →L[ℝ] V) d + F v)‖ ≤
      M * K * η * ‖v - vStar‖ := by
    calc
      ‖((J v).symm : V →L[ℝ] V) ((J v : V →L[ℝ] V) d + F v)‖
          ≤ M * (η * ‖F v‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hM (isInexactNewtonStep_iff.mp hstep) (norm_nonneg _) hM0)
      _ ≤ M * (η * (K * ‖v - vStar‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFv hη) hM0
      _ = M * K * η * ‖v - vStar‖ := by ring
  have htaylor : ‖F vStar - F v - (J v : V →L[ℝ] V) (vStar - v)‖ ≤
      ((L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by
    simpa only [norm_sub_rev vStar v] using
      norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
        (convex_closedBall vStar r) hF hJ hv hvStar
  have hterm₂ : ‖((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v))‖ ≤
      (M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by
    calc
      ‖((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v))‖
          ≤ M * (((L : ℝ) / 2) * ‖v - vStar‖ ^ 2) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hM htaylor (norm_nonneg _) hM0)
      _ = (M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by ring
  calc
    ‖(v + d) - vStar‖
        ≤ ‖((J v).symm : V →L[ℝ] V) ((J v : V →L[ℝ] V) d + F v)‖ +
            ‖((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v))‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ M * K * η * ‖v - vStar‖ + (M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 :=
          add_le_add hterm₁ hterm₂

/-- **Lower-bound residual coercivity** on `closedBall vStar r`: if `F vStar = 0`, `F` has
`L`-Lipschitz Fréchet derivative `J` on `closedBall vStar r`, `‖(J v)⁻¹‖ ≤ M` at
`v ∈ closedBall vStar r`, and `(M * L / 2) * ‖v - vStar‖ ≤ 1 / 2`, then
`‖v - vStar‖ ≤ 2 * M * ‖F v‖`. -/
theorem norm_le_two_mul_norm_apply_of_closedBall {J : V → V ≃L[ℝ] V} {F : V → V} {vStar : V}
    {r M : ℝ} {L : ℝ≥0}
    (hroot : F vStar = 0)
    (hF : ∀ y ∈ closedBall vStar r, HasFDerivAt F (J y : V →L[ℝ] V) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : V →L[ℝ] V)) (closedBall vStar r))
    {v : V} (hv : v ∈ closedBall vStar r)
    (hM : ‖((J v).symm : V →L[ℝ] V)‖ ≤ M)
    (hML : (M * (L : ℝ) / 2) * ‖v - vStar‖ ≤ 1 / 2) :
    ‖v - vStar‖ ≤ 2 * M * ‖F v‖ := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hv)
  have hvStar : vStar ∈ closedBall vStar r := mem_closedBall_self hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hid : v - vStar =
      ((J v).symm : V →L[ℝ] V) (F v) +
        ((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v)) := by
    rw [← map_add, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    have hsum : F v + (F vStar - F v - J v (vStar - v)) = J v (v - vStar) := by
      simp only [hroot, map_sub]; abel
    rw [hsum, (J v).symm_apply_apply]
  have htaylor : ‖F vStar - F v - (J v : V →L[ℝ] V) (vStar - v)‖ ≤
      ((L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by
    simpa only [norm_sub_rev vStar v] using
      norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
        (convex_closedBall vStar r) hF hJ hv hvStar
  have hrem : ‖((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v))‖ ≤
      (1 / 2 : ℝ) * ‖v - vStar‖ := by
    calc
      ‖((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v))‖
          ≤ ((M * (L : ℝ) / 2) * ‖v - vStar‖) * ‖v - vStar‖ := by
            have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hM htaylor (norm_nonneg _) hM0)
            linarith [show M * (((L : ℝ) / 2) * ‖v - vStar‖ ^ 2) =
              ((M * (L : ℝ) / 2) * ‖v - vStar‖) * ‖v - vStar‖ by ring]
      _ ≤ (1 / 2 : ℝ) * ‖v - vStar‖ := mul_le_mul_of_nonneg_right hML (norm_nonneg _)
  have hle : ‖v - vStar‖ ≤ M * ‖F v‖ + (1 / 2 : ℝ) * ‖v - vStar‖ := by
    calc
      ‖v - vStar‖
          ≤ ‖((J v).symm : V →L[ℝ] V) (F v)‖ +
              ‖((J v).symm : V →L[ℝ] V) (F vStar - F v - (J v : V →L[ℝ] V) (vStar - v))‖ := by
            rw [hid]; exact norm_add_le _ _
      _ ≤ M * ‖F v‖ + (1 / 2 : ℝ) * ‖v - vStar‖ :=
            add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) hrem
  linarith

private lemma norm_add_adaptiveInexactNewton_sub_le {J : V → V ≃L[ℝ] V} {F : V → V}
    {vStar v d : V} {r M η_tol ν₂ : ℝ} {L : ℝ≥0}
    (hη : 0 ≤ η_tol) (hν₂ : 0 ≤ ν₂) (hroot : F vStar = 0)
    (hF : ∀ y ∈ closedBall vStar r, HasFDerivAt F (J y : V →L[ℝ] V) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : V →L[ℝ] V)) (closedBall vStar r))
    (hM : ‖((J v).symm : V →L[ℝ] V)‖ ≤ M)
    (hv : v ∈ closedBall vStar r)
    (hstep : IsInexactNewtonStep (fun y ↦ (J y : V →L[ℝ] V)) F
      (min η_tol (ν₂ * ‖F v‖)) v d) :
    let K := ‖(J vStar : V →L[ℝ] V)‖ + (L : ℝ) * r
    ‖(v + d) - vStar‖ ≤ (M * K ^ 2 * ν₂ + M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by
  intro K
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hv)
  have hvStar : vStar ∈ closedBall vStar r := mem_closedBall_self hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hK : ∀ y ∈ closedBall vStar r, ‖(J y : V →L[ℝ] V)‖ ≤ K :=
    fun y hy ↦ norm_apply_le_of_lipschitzOnWith hJ hy
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK vStar hvStar)
  have hη_nn : 0 ≤ min η_tol (ν₂ * ‖F v‖) :=
    le_min hη (mul_nonneg hν₂ (norm_nonneg _))
  have hsingle := norm_add_inexactNewton_sub_le hη_nn hroot hF hJ hM hK hv hstep
  have hFv : ‖F v‖ ≤ K * ‖v - vStar‖ := by
    have hmvi := (convex_closedBall vStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hF y hy).hasFDerivWithinAt) hK hvStar hv
    simpa [hroot] using hmvi
  have hη_le : min η_tol (ν₂ * ‖F v‖) ≤ ν₂ * (K * ‖v - vStar‖) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hFv hν₂)
  have hlead : M * K * min η_tol (ν₂ * ‖F v‖) * ‖v - vStar‖ ≤
      M * K * (ν₂ * (K * ‖v - vStar‖)) * ‖v - vStar‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_le (mul_nonneg hM0 hK0)) (norm_nonneg _)
  calc
    ‖(v + d) - vStar‖
        ≤ M * K * min η_tol (ν₂ * ‖F v‖) * ‖v - vStar‖ +
            (M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := hsingle
    _ ≤ M * K * (ν₂ * (K * ‖v - vStar‖)) * ‖v - vStar‖ +
          (M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 :=
          add_le_add hlead (le_refl ((M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2))
    _ = (M * K ^ 2 * ν₂ + M * (L : ℝ) / 2) * ‖v - vStar‖ ^ 2 := by ring

omit [NormedSpace ℝ V] in
private lemma adaptiveInexactNewton_ball_and_quad {vStar : V} {r δ C_quad : ℝ}
    (hC0 : 0 ≤ C_quad) (hδ_r : δ ≤ r) (hCδ : C_quad * δ ≤ 1 / 2)
    {v : ℕ → V} (hv0 : v 0 ∈ closedBall vStar δ)
    (hstep_quad : ∀ k : ℕ, v k ∈ closedBall vStar r →
      ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2) (k : ℕ) :
    v k ∈ closedBall vStar δ ∧ v k ∈ closedBall vStar r ∧
      ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2 := by
  induction k with
  | zero =>
    have hv0_r : v 0 ∈ closedBall vStar r :=
      mem_closedBall_iff_norm.mpr ((mem_closedBall_iff_norm.mp hv0).trans hδ_r)
    exact ⟨hv0, hv0_r, hstep_quad 0 hv0_r⟩
  | succ k ih =>
    rcases ih with ⟨hkδ, -, hkquad⟩
    have hk_half : C_quad * ‖v k - vStar‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hkδ) hC0).trans hCδ
    have hsucc_le : ‖v (k + 1) - vStar‖ ≤ ‖v k - vStar‖ := by
      calc
        ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2 := hkquad
        _ = (C_quad * ‖v k - vStar‖) * ‖v k - vStar‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖v k - vStar‖ :=
              mul_le_mul_of_nonneg_right hk_half (norm_nonneg _)
        _ ≤ ‖v k - vStar‖ := by linarith [norm_nonneg (v k - vStar)]
    have hk1δ : v (k + 1) ∈ closedBall vStar δ :=
      mem_closedBall_iff_norm.mpr (hsucc_le.trans (mem_closedBall_iff_norm.mp hkδ))
    have hk1r : v (k + 1) ∈ closedBall vStar r :=
      mem_closedBall_iff_norm.mpr ((mem_closedBall_iff_norm.mp hk1δ).trans hδ_r)
    exact ⟨hk1δ, hk1r, hstep_quad (k + 1) hk1r⟩

private lemma adaptiveInexactNewton_convergence_core {J : V → V ≃L[ℝ] V} {F : V → V}
    {vStar : V} {r M η_tol ν₂ : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hη : 0 ≤ η_tol) (hν₂ : 0 < ν₂)
    (hroot : F vStar = 0)
    (hF : ∀ y ∈ closedBall vStar r, HasFDerivAt F (J y : V →L[ℝ] V) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : V →L[ℝ] V)) (closedBall vStar r))
    (hM : ∀ y ∈ closedBall vStar r, ‖((J y).symm : V →L[ℝ] V)‖ ≤ M) :
    let K := ‖(J vStar : V →L[ℝ] V)‖ + (L : ℝ) * r
    let C_quad := M * K ^ 2 * ν₂ + M * (L : ℝ) / 2
    let δ := min r (1 / (2 * (C_quad + 1)))
    0 < δ ∧ δ ≤ r ∧ 0 ≤ C_quad ∧ C_quad * δ ≤ 1 / 2 ∧
      ∀ v : ℕ → V,
        v 0 ∈ closedBall vStar δ →
        (∀ k : ℕ, IsInexactNewtonStep (fun y ↦ (J y : V →L[ℝ] V)) F
          (min η_tol (ν₂ * ‖F (v k)‖)) (v k) (v (k + 1) - v k)) →
        (∀ k : ℕ, v k ∈ closedBall vStar δ ∧ v k ∈ closedBall vStar r) ∧
          (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2) ∧
          C_quad * ‖v 0 - vStar‖ ≤ 1 / 2 ∧
          Tendsto v atTop (𝓝 vStar) ∧
          Optimization.ConvergesQSuperlinearlyTo v vStar := by
  intro K C_quad δ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM vStar (mem_closedBall_self hr.le))
  have hK0 : 0 ≤ K := by positivity
  have hC0 : 0 ≤ C_quad := by positivity
  have hδ_pos : 0 < δ := lt_min hr (div_pos one_pos (by positivity))
  have hδ_r : δ ≤ r := min_le_left _ _
  have hCδ : C_quad * δ ≤ 1 / 2 := by
    have hδ_inv : δ ≤ 1 / (2 * (C_quad + 1)) := min_le_right _ _
    calc
      C_quad * δ ≤ C_quad * (1 / (2 * (C_quad + 1))) := mul_le_mul_of_nonneg_left hδ_inv hC0
      _ = C_quad / (2 * (C_quad + 1)) := by ring
      _ ≤ (C_quad + 1) / (2 * (C_quad + 1)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨hδ_pos, hδ_r, hC0, hCδ, fun v hv0 hstep ↦ ?_⟩
  have hC0_norm : C_quad * ‖v 0 - vStar‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hv0) hC0).trans hCδ
  have htraj := adaptiveInexactNewton_ball_and_quad hC0 hδ_r hCδ hv0
    (fun k hk ↦ by
      have hq := norm_add_adaptiveInexactNewton_sub_le hη hν₂.le hroot hF hJ (hM _ hk) hk
        (hstep k)
      rwa [add_sub_cancel] at hq)
  have hgeom : ∀ k : ℕ, ‖v k - vStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖v 0 - vStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_half : C_quad * ‖v k - vStar‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp (htraj k).1) hC0).trans hCδ
      calc
        ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2 := (htraj k).2.2
        _ = (C_quad * ‖v k - vStar‖) * ‖v k - vStar‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖v 0 - vStar‖) :=
              mul_le_mul hk_half ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖v 0 - vStar‖ := by ring
  have hlim : Tendsto v atTop (𝓝 vStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖v 0 - vStar‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v 0 - vStar‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hgeom hpow
  have hsup : Optimization.ConvergesQSuperlinearlyTo v vStar :=
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlim
      (Eventually.of_forall fun k ↦ by
        simpa only [dist_eq_norm] using (htraj k).2.2)
  exact ⟨fun k ↦ ⟨(htraj k).1, (htraj k).2.1⟩, fun k ↦ (htraj k).2.2, hC0_norm, hlim, hsup⟩

/-- **Local quadratic convergence of adaptive inexact Newton**: under the adaptive forcing rule
`η_k = min η_tol (ν₂ * ‖F (v k)‖)` (`0 ≤ η_tol`, `0 < ν₂`) near a simple root `F vStar = 0` on
`closedBall vStar r`, there exist `δ > 0` and `C_quad ≥ 0` such that any trajectory starting in
`closedBall vStar δ` remains in `closedBall vStar δ ⊆ closedBall vStar r`, obeys the quadratic
step estimate `‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2` for all `k`, converges to
`vStar`, and converges Q-superlinearly to `vStar`. -/
theorem adaptiveInexactNewton_quadratic_convergence {J : V → V ≃L[ℝ] V} {F : V → V}
    {vStar : V} {r M η_tol ν₂ : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hη : 0 ≤ η_tol) (hν₂ : 0 < ν₂)
    (hroot : F vStar = 0)
    (hF : ∀ y ∈ closedBall vStar r, HasFDerivAt F (J y : V →L[ℝ] V) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : V →L[ℝ] V)) (closedBall vStar r))
    (hM : ∀ y ∈ closedBall vStar r, ‖((J y).symm : V →L[ℝ] V)‖ ≤ M) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ v : ℕ → V,
        v 0 ∈ closedBall vStar δ →
        (∀ k : ℕ, IsInexactNewtonStep (fun y ↦ (J y : V →L[ℝ] V)) F
          (min η_tol (ν₂ * ‖F (v k)‖)) (v k) (v (k + 1) - v k)) →
        (∀ k : ℕ, v k ∈ closedBall vStar δ ∧ v k ∈ closedBall vStar r) ∧
          (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2) ∧
          C_quad * ‖v 0 - vStar‖ ≤ 1 / 2 ∧
          Tendsto v atTop (𝓝 vStar) ∧
          Optimization.ConvergesQSuperlinearlyTo v vStar := by
  obtain ⟨hδ, -, hC0, -, hmain⟩ :=
    adaptiveInexactNewton_convergence_core hr hη hν₂ hroot hF hJ hM
  exact ⟨_, hδ, _, hC0, hmain⟩

/-- **Uniform local sufficient residual decrease** under adaptive forcing
`η = min η_tol (ν₂ * ‖F v‖)`: for any `ν₁ < 1`, there exists `δ > 0` such that every
`v ∈ closedBall vStar δ` and every inexact Newton step `d` at tolerance `η` satisfy
`‖F (v + d)‖ ≤ (1 - ν₁) * ‖F v‖`. -/
theorem exists_closedBall_adaptiveInexactNewton_residual_decrease {J : V → V ≃L[ℝ] V} {F : V → V}
    {vStar : V} {r M η_tol ν₁ ν₂ : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hη : 0 ≤ η_tol) (hν₁ : ν₁ < 1) (hν₂ : 0 < ν₂)
    (hroot : F vStar = 0)
    (hF : ∀ y ∈ closedBall vStar r, HasFDerivAt F (J y : V →L[ℝ] V) y)
    (hJ : LipschitzOnWith L (fun y ↦ (J y : V →L[ℝ] V)) (closedBall vStar r))
    (hM : ∀ y ∈ closedBall vStar r, ‖((J y).symm : V →L[ℝ] V)‖ ≤ M) :
    ∃ δ > 0,
      ∀ v ∈ closedBall vStar δ, ∀ d : V,
        IsInexactNewtonStep (fun y ↦ (J y : V →L[ℝ] V)) F
          (min η_tol (ν₂ * ‖F v‖)) v d →
        ‖F (v + d)‖ ≤ (1 - ν₁) * ‖F v‖ := by
  have hvStar : vStar ∈ closedBall vStar r := mem_closedBall_self hr.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM vStar hvStar)
  let K : ℝ := ‖(J vStar : V →L[ℝ] V)‖ + (L : ℝ) * r
  have hK : ∀ y ∈ closedBall vStar r, ‖(J y : V →L[ℝ] V)‖ ≤ K :=
    fun y hy ↦ norm_apply_le_of_lipschitzOnWith hJ hy
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK vStar hvStar)
  let C_quad : ℝ := M * K ^ 2 * ν₂ + M * (L : ℝ) / 2
  have hC0 : 0 ≤ C_quad := by positivity
  let A : ℝ := 2 * M * K * C_quad + M * (L : ℝ) + C_quad + 1
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := min r (min (1 - ν₁) 1 / A)
  have h1ν₁ : 0 < 1 - ν₁ := sub_pos.mpr hν₁
  have hδ_pos : 0 < δ := lt_min hr (div_pos (lt_min h1ν₁ one_pos) hA_pos)
  have hδ_r : δ ≤ r := min_le_left _ _
  have hδ_inv : δ ≤ 1 / A :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) hA_pos.le)
  have hδ_res : δ ≤ (1 - ν₁) / A :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) hA_pos.le)
  refine ⟨δ, hδ_pos, fun v hv d hstep ↦ ?_⟩
  have hvr : v ∈ closedBall vStar r :=
    mem_closedBall_iff_norm.mpr ((mem_closedBall_iff_norm.mp hv).trans hδ_r)
  have hML : (M * (L : ℝ) / 2) * ‖v - vStar‖ ≤ 1 / 2 := by
    have h1 : M * (L : ℝ) / 2 ≤ A / 2 := by
      have : 0 ≤ 2 * M * K * C_quad + C_quad := by positivity
      linarith [show A = 2 * M * K * C_quad + M * (L : ℝ) + C_quad + 1 from rfl]
    calc
      (M * (L : ℝ) / 2) * ‖v - vStar‖
          ≤ (A / 2) * (1 / A) :=
            mul_le_mul h1 ((mem_closedBall_iff_norm.mp hv).trans hδ_inv)
              (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp
  have hcoerc : ‖v - vStar‖ ≤ 2 * M * ‖F v‖ :=
    norm_le_two_mul_norm_apply_of_closedBall hroot hF hJ hvr (hM v hvr) hML
  have hquad : ‖(v + d) - vStar‖ ≤ C_quad * ‖v - vStar‖ ^ 2 :=
    norm_add_adaptiveInexactNewton_sub_le hη hν₂.le hroot hF hJ (hM v hvr) hvr hstep
  have hC_le : C_quad * ‖v - vStar‖ ≤ 1 := by
    have hCA : C_quad ≤ A := by
      have : 0 ≤ 2 * M * K * C_quad + M * (L : ℝ) := by positivity
      linarith [show A = 2 * M * K * C_quad + M * (L : ℝ) + C_quad + 1 from rfl]
    calc
      C_quad * ‖v - vStar‖
          ≤ A * (1 / A) :=
            mul_le_mul hCA ((mem_closedBall_iff_norm.mp hv).trans hδ_inv) (norm_nonneg _) hA_pos.le
      _ = 1 := mul_one_div_cancel hA_pos.ne'
  have hvd_r : v + d ∈ closedBall vStar r := by
    rw [mem_closedBall_iff_norm]
    calc
      ‖(v + d) - vStar‖ ≤ (C_quad * ‖v - vStar‖) * ‖v - vStar‖ := by
        simpa only [sq, mul_assoc] using hquad
      _ ≤ 1 * ‖v - vStar‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
      _ ≤ r := by rw [one_mul]; exact (mem_closedBall_iff_norm.mp hv).trans hδ_r
  have hFvd : ‖F (v + d)‖ ≤ K * ‖(v + d) - vStar‖ := by
    simpa [hroot] using (convex_closedBall vStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hF y hy).hasFDerivWithinAt) hK hvStar hvd_r
  have hrate : 2 * M * K * C_quad * δ ≤ 1 - ν₁ := by
    have h2MKC : 2 * M * K * C_quad ≤ A := by
      have : 0 ≤ M * (L : ℝ) + C_quad := by positivity
      linarith [show A = 2 * M * K * C_quad + M * (L : ℝ) + C_quad + 1 from rfl]
    calc
      2 * M * K * C_quad * δ
          ≤ A * ((1 - ν₁) / A) :=
            mul_le_mul h2MKC hδ_res hδ_pos.le hA_pos.le
      _ = 1 - ν₁ := mul_div_cancel₀ _ hA_pos.ne'
  calc
    ‖F (v + d)‖ ≤ K * (C_quad * ‖v - vStar‖ ^ 2) :=
      hFvd.trans (mul_le_mul_of_nonneg_left hquad hK0)
    _ = K * C_quad * ‖v - vStar‖ * ‖v - vStar‖ := by ring
    _ ≤ K * C_quad * δ * (2 * M * ‖F v‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hv) (mul_nonneg hK0 hC0))
            hcoerc (norm_nonneg _) (by positivity)
    _ ≤ (1 - ν₁) * ‖F v‖ := by
          rw [show K * C_quad * δ * (2 * M * ‖F v‖) = (2 * M * K * C_quad * δ) * ‖F v‖ by ring]
          exact mul_le_mul_of_nonneg_right hrate (norm_nonneg _)

/-- Bounded-inverse continuous linear automorphism induced by a bijective continuous linear
operator `T : V →L[ℝ] V` on a closed submodule `V` of a Banach space `E`. -/
noncomputable def closedSubmoduleEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : Submodule ℝ E} (hV : IsClosed (V : Set E))
    (T : V →L[ℝ] V) (hbij : Function.Bijective T) : V ≃L[ℝ] V := by
  have instComplete : CompleteSpace V := hV.completeSpace_coe
  exact ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp, grind =]
lemma coe_closedSubmoduleEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : Submodule ℝ E} (hV : IsClosed (V : Set E))
    (T : V →L[ℝ] V) (hbij : Function.Bijective T) :
    (closedSubmoduleEquiv hV T hbij : V →L[ℝ] V) = T := by
  ext x
  rfl

/-- **Affine-subspace adaptive inexact Newton convergence**: on a Banach space `E` with a closed
submodule `V`, if `F` and `G` preserve `V` along `x₀ + V`, `F` is Fréchet differentiable on
`(x₀ + ·) '' closedBall vStar r` with derivative agreeing with `G` on `V`, `G` is `L`-Lipschitz
there, `F (x₀ + vStar) = 0`, and the restricted operators `shiftedSubspaceOp V x₀ G hG y` are
bijective on `V` with inverse norms bounded by `M` on `closedBall vStar r`, then any sequence
`v : ℕ → V` starting sufficiently close to `vStar` and satisfying the ambient inexact Newton
condition with forcing `min η_tol (ν₂ * ‖F (x₀ + v k)‖)` stays in `AffineSubspace.mk' x₀ V` and
converges quadratically and Q-superlinearly to `vStar`. -/
theorem affineSubspace_adaptiveInexactNewton_convergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : Submodule ℝ E} (hV : IsClosed (V : Set E))
    {x₀ : E} {F : E → E} (hF : ∀ v : V, F (x₀ + v) ∈ V)
    {G : E → E →L[ℝ] E} (hG : ∀ v : V, ∀ v' ∈ V, G (x₀ + v) v' ∈ V)
    {vStar : V} {r M η_tol ν₂ : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hη : 0 ≤ η_tol) (hν₂ : 0 < ν₂)
    (hroot : F (x₀ + vStar) = 0)
    (hF_deriv : ∀ y ∈ closedBall vStar r, ∃ J : E →L[ℝ] E,
      HasFDerivAt F J (x₀ + y) ∧ ∀ u ∈ V, J u = G (x₀ + y) u)
    (hG_lip : LipschitzOnWith L G ((fun v : V ↦ x₀ + (v : E)) '' closedBall vStar r))
    (hbij : ∀ y, y ∈ closedBall vStar r →
      Function.Bijective (shiftedSubspaceOp V x₀ G hG y))
    (hM : ∀ y (hy : y ∈ closedBall vStar r),
      ‖((closedSubmoduleEquiv hV (shiftedSubspaceOp V x₀ G hG y)
        (hbij y hy)).symm : V →L[ℝ] V)‖ ≤ M) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ v : ℕ → V,
        v 0 ∈ closedBall vStar δ →
        (∀ k : ℕ, ‖G (x₀ + v k) (v (k + 1) - v k) + F (x₀ + v k)‖ ≤
          min η_tol (ν₂ * ‖F (x₀ + v k)‖) * ‖F (x₀ + v k)‖) →
        (∀ k : ℕ, x₀ + (v k : E) ∈ AffineSubspace.mk' x₀ V) ∧
          (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ C_quad * ‖v k - vStar‖ ^ 2) ∧
          Tendsto v atTop (𝓝 vStar) ∧
          Optimization.ConvergesQSuperlinearlyTo v vStar := by
  classical
  let J_V : V → V ≃L[ℝ] V := fun y ↦
    if hy : y ∈ closedBall vStar r then
      closedSubmoduleEquiv hV (shiftedSubspaceOp V x₀ G hG y) (hbij y hy)
    else
      ContinuousLinearEquiv.refl ℝ V
  have hJ_coe : ∀ y ∈ closedBall vStar r,
      (J_V y : V →L[ℝ] V) = shiftedSubspaceOp V x₀ G hG y := fun y hy ↦ by
    have hd : J_V y = closedSubmoduleEquiv hV (shiftedSubspaceOp V x₀ G hG y) (hbij y hy) := by
      simp only [J_V]; split_ifs; rfl
    rw [hd, coe_closedSubmoduleEquiv]
  have hF_sub : ∀ y ∈ closedBall vStar r,
      HasFDerivAt (shiftedSubspaceMap V x₀ F hF) (J_V y : V →L[ℝ] V) y := by
    intro y hy
    rcases hF_deriv y hy with ⟨J, hJ_at, hJG⟩
    rw [hJ_coe y hy]
    exact hasFDerivAt_shiftedSubspaceMap hJ_at hJG
  have hJ_lip : LipschitzOnWith L (fun y ↦ (J_V y : V →L[ℝ] V)) (closedBall vStar r) := by
    have hsub_lip := lipschitzOnWith_shiftedSubspaceOp (hG := hG) hG_lip
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hJ_coe x hx, hJ_coe y hy]
    exact hsub_lip.dist_le_mul x hx y hy
  have hM_sub : ∀ y ∈ closedBall vStar r, ‖((J_V y).symm : V →L[ℝ] V)‖ ≤ M := by
    intro y hy
    have hd : J_V y = closedSubmoduleEquiv hV (shiftedSubspaceOp V x₀ G hG y) (hbij y hy) := by
      simp only [J_V]; split_ifs; rfl
    rw [hd]
    exact hM y hy
  have hroot_sub : shiftedSubspaceMap V x₀ F hF vStar = 0 :=
    (shiftedSubspaceMap_eq_zero_iff V x₀ F hF vStar).mpr hroot
  obtain ⟨hδ, hδ_r, hC0, hCδ, hconv⟩ :=
    adaptiveInexactNewton_convergence_core hr hη hν₂ hroot_sub hF_sub hJ_lip hM_sub
  refine ⟨_, hδ, _, hC0, fun v hv0 hstep ↦ ?_⟩
  have hstep_sub : ∀ k : ℕ,
      IsInexactNewtonStep (fun y ↦ (J_V y : V →L[ℝ] V))
        (shiftedSubspaceMap V x₀ F hF)
        (min η_tol (ν₂ * ‖shiftedSubspaceMap V x₀ F hF (v k)‖))
        (v k) (v (k + 1) - v k) := by
    have hmem_ind := adaptiveInexactNewton_ball_and_quad hC0 hδ_r hCδ hv0
      (fun k hk ↦ by
        have h0 := (isInexactNewtonStep_shiftedSubspace_iff hF hG (v k) (v (k + 1) - v k) _).mp
          (hstep k)
        rw [← norm_shiftedSubspaceMap V x₀ F hF (v k)] at h0
        have hstk : IsInexactNewtonStep (fun y ↦ (J_V y : V →L[ℝ] V))
            (shiftedSubspaceMap V x₀ F hF)
            (min η_tol (ν₂ * ‖shiftedSubspaceMap V x₀ F hF (v k)‖))
            (v k) (v (k + 1) - v k) := by
          simpa only [isInexactNewtonStep_iff, hJ_coe (v k) hk] using h0
        have hq := norm_add_adaptiveInexactNewton_sub_le hη hν₂.le hroot_sub hF_sub hJ_lip
          (hM_sub (v k) hk) hk hstk
        rwa [add_sub_cancel] at hq)
    intro k
    have hk := (hmem_ind k).2.1
    have h0 := (isInexactNewtonStep_shiftedSubspace_iff hF hG (v k) (v (k + 1) - v k) _).mp
      (hstep k)
    rw [← norm_shiftedSubspaceMap V x₀ F hF (v k)] at h0
    simpa only [isInexactNewtonStep_iff, hJ_coe (v k) hk] using h0
  rcases hconv v hv0 hstep_sub with ⟨-, hquad, -, hlim, hsup⟩
  refine ⟨fun k ↦ ?_, hquad, hlim, hsup⟩
  have haff := (add_mem_affineSubspace V x₀ 0 (v k)).2
  rwa [ZeroMemClass.coe_zero, add_zero] at haff

end InexactNewton

/-! ### 3. GMRES Subspace Invariance, Adaptive Termination, and Phase Step-Size Series -/

section GMRESAndPhases

section GMRESSubmodule

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma krylovSubspace_le_of_invariant (A : Matrix I I ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ I)) {r₀ : EuclideanSpace ℝ I} (hr₀ : r₀ ∈ W)
    (hW : ∀ u ∈ W, A.toEuclideanLin u ∈ W) (k : ℕ) :
    Module.End.krylovSubspace A.toEuclideanLin r₀ k ≤ W := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, -, rfl⟩
  induction j with
  | zero => simpa using hr₀
  | succ j ih =>
    change ((A.toEuclideanLin ^ (j + 1)) r₀) ∈ W
    rw [pow_succ', mul_apply_eq_comp]
    exact hW _ ih

/-- Submodule invariance of `Matrix.gmresIterate`: if `x₀ ∈ W`, `b ∈ W`, and `W` is invariant
under `A.toEuclideanLin`, then `A.gmresIterate b x₀ k ∈ W` for every `k : ℕ`. -/
theorem gmresIterate_mem_submodule (A : Matrix I I ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (b x₀ : EuclideanSpace ℝ I)
    (hb : b ∈ W) (hx₀ : x₀ ∈ W)
    (hW : ∀ u ∈ W, A.toEuclideanLin u ∈ W) (k : ℕ) :
    A.gmresIterate b x₀ k ∈ W := by
  by_cases hA : IsUnit A
  · have hsub := Matrix.gmresIterate_sub_mem_krylovSubspace hA b x₀ k
    have hle := krylovSubspace_le_of_invariant A W (W.sub_mem hb (hW x₀ hx₀)) hW k
    have heq : A.gmresIterate b x₀ k = x₀ + (A.gmresIterate b x₀ k - x₀) := by abel
    rw [heq]
    exact W.add_mem hx₀ (hle hsub)
  · have hdet : A.det = 0 := by
      have hnot : ¬ IsUnit A.det := fun hd ↦ hA (A.isUnit_iff_isUnit_det.mpr hd)
      exact isUnit_iff_ne_zero.not_left.mp hnot
    have hinv : A⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    rw [Matrix.gmresIterate_def, hinv]
    simpa using hx₀

/-- Zero-initial-guess submodule invariance: if `b ∈ W` and `∀ u ∈ W, A.toEuclideanLin u ∈ W`,
then `A.gmresIterate b 0 k ∈ W` for every `k : ℕ`. -/
theorem gmresIterate_zero_mem_submodule (A : Matrix I I ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (b : EuclideanSpace ℝ I)
    (hb : b ∈ W) (hW : ∀ u ∈ W, A.toEuclideanLin u ∈ W) (k : ℕ) :
    A.gmresIterate b 0 k ∈ W :=
  gmresIterate_mem_submodule A W b 0 hb W.zero_mem hW k

/-- Minimal Krylov step `k` achieving relative GMRES residual
`‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖ ≤ η * ‖b‖`, defaulting to `Fintype.card I` if no
finite step achieves `η`. -/
noncomputable def gmresTolStep (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (η : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖ ≤ η * ‖b‖
    then Nat.find h
    else Fintype.card I

lemma gmresTolStep_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (η : ℝ) :
    gmresTolStep A b η = by
      classical
      exact if h : ∃ k : ℕ, ‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖ ≤ η * ‖b‖
        then Nat.find h
        else Fintype.card I := rfl

/-- Adaptive-tolerance GMRES iterate `A.gmresIterate b 0 (gmresTolStep A b η)` selected at the
first Krylov step reaching relative residual tolerance `η`. -/
noncomputable def gmresTolIterate (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (η : ℝ) :
    EuclideanSpace ℝ I :=
  A.gmresIterate b 0 (gmresTolStep A b η)

lemma gmresTolIterate_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (η : ℝ) :
    gmresTolIterate A b η = A.gmresIterate b 0 (gmresTolStep A b η) := rfl

/-- When `IsUnit A` and `0 ≤ η`, `gmresTolStep A b η ≤ Fintype.card I`. -/
theorem gmresTolStep_le_card {A : Matrix I I ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ I)
    {η : ℝ} (hη : 0 ≤ η) :
    gmresTolStep A b η ≤ Fintype.card I := by
  classical
  have hcard : ‖b - A.toEuclideanLin (A.gmresIterate b 0 (Fintype.card I))‖ ≤ η * ‖b‖ := by
    rw [Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 le_rfl, norm_zero]
    exact mul_nonneg hη (norm_nonneg b)
  have hex : ∃ k : ℕ, ‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖ ≤ η * ‖b‖ :=
    ⟨Fintype.card I, hcard⟩
  have hd : gmresTolStep A b η = Nat.find hex := by
    rw [gmresTolStep_def]
    split_ifs with h
    · rfl
    · exact absurd hex h
  rw [hd]
  exact Nat.find_le hcard

/-- Relative residual bound `‖A.toEuclideanLin (gmresTolIterate A b η) - b‖ ≤ η * ‖b‖` when
`IsUnit A` and `0 ≤ η`. -/
theorem gmresTolIterate_residual_le {A : Matrix I I ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ I)
    {η : ℝ} (hη : 0 ≤ η) :
    ‖A.toEuclideanLin (gmresTolIterate A b η) - b‖ ≤ η * ‖b‖ := by
  classical
  have hcard : ‖b - A.toEuclideanLin (A.gmresIterate b 0 (Fintype.card I))‖ ≤ η * ‖b‖ := by
    rw [Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 le_rfl, norm_zero]
    exact mul_nonneg hη (norm_nonneg b)
  have hex : ∃ k : ℕ, ‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖ ≤ η * ‖b‖ :=
    ⟨Fintype.card I, hcard⟩
  have hd : gmresTolStep A b η = Nat.find hex := by
    rw [gmresTolStep_def]
    split_ifs with h
    · rfl
    · exact absurd hex h
  rw [gmresTolIterate_def, hd, norm_sub_rev]
  exact Nat.find_spec hex

/-- Submodule invariance of `gmresTolIterate`: if `b ∈ W` and `∀ u ∈ W, A.toEuclideanLin u ∈ W`,
then `gmresTolIterate A b η ∈ W`. -/
theorem gmresTolIterate_mem_submodule (A : Matrix I I ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ I)) (b : EuclideanSpace ℝ I) (η : ℝ)
    (hb : b ∈ W) (hW : ∀ u ∈ W, A.toEuclideanLin u ∈ W) :
    gmresTolIterate A b η ∈ W :=
  gmresIterate_zero_mem_submodule A W b hb hW (gmresTolStep A b η)

end GMRESSubmodule

section PhaseStepSeries

/-- Logarithmic telescoping lower bound for relative phase step increments: for any strictly
increasing sequence `r : ℕ → ℕ` with `0 < r 0` and any `M : ℕ`,
`Real.log ((r M : ℝ) / (r 0 : ℝ)) ≤
∑ m ∈ Finset.range M, ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ)`. -/
theorem log_div_le_sum_phase_step {r : ℕ → ℕ} (hr : StrictMono r) (hr0 : 0 < r 0) (M : ℕ) :
    Real.log ((r M : ℝ) / (r 0 : ℝ)) ≤
      ∑ m ∈ Finset.range M, ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ) := by
  have hr_pos : ∀ m : ℕ, (0 : ℝ) < (r m : ℝ) := fun m ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le hr0 (hr.monotone (Nat.zero_le m)))
  have hterm : ∀ m : ℕ,
      Real.log (r (m + 1) : ℝ) - Real.log (r m : ℝ) ≤
        ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ) := fun m ↦ by
    have hm1 : (0 : ℝ) < (r (m + 1) : ℝ) := hr_pos (m + 1)
    have hm : (0 : ℝ) < (r m : ℝ) := hr_pos m
    rw [← Real.log_div hm1.ne' hm.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm)
    have hdiv : (r (m + 1) : ℝ) / (r m : ℝ) - 1 =
        ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ) := by
      field_simp
    rwa [hdiv] at hlog
  have hsum : ∑ m ∈ Finset.range M, (Real.log (r (m + 1) : ℝ) - Real.log (r m : ℝ)) ≤
      ∑ m ∈ Finset.range M, ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ) :=
    Finset.sum_le_sum fun m _ ↦ hterm m
  rw [Finset.sum_range_sub (fun m ↦ Real.log (r m : ℝ)) M,
    ← Real.log_div (hr_pos M).ne' (hr_pos 0).ne'] at hsum
  exact hsum

/-- Divergence of the cumulative relative phase step series
`∑ m ∈ Finset.range M, ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ)` to `+∞` for any strictly
increasing sequence `r : ℕ → ℕ` with `0 < r 0`. -/
theorem tendsto_sum_phase_step_atTop {r : ℕ → ℕ} (hr : StrictMono r) (hr0 : 0 < r 0) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ((r (m + 1) : ℝ) - (r m : ℝ)) / (r m : ℝ))
      atTop atTop := by
  have hr0' : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr0
  have hr_top : Tendsto (fun M : ℕ ↦ (r M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop
  have hdiv_top : Tendsto (fun M : ℕ ↦ (r M : ℝ) / (r 0 : ℝ)) atTop atTop :=
    hr_top.atTop_div_const hr0'
  have hlog_top : Tendsto (fun M : ℕ ↦ Real.log ((r M : ℝ) / (r 0 : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv_top
  exact tendsto_atTop_mono (log_div_le_sum_phase_step hr hr0) hlog_top

/-- **Square-summability and non-summability of bounded-phase inverse-index step sizes**: if
`s : ℕ → ℝ` takes constant value `1 / (i j : ℝ)` on each phase `[i j, i (j + 1))` where
`i (j + 1) = i j + N j` and `1 ≤ N j ≤ N_max`, then `Summable (fun k ↦ s k ^ 2)` and
`¬ Summable s`. -/
theorem summable_sq_of_bounded_phases {i N : ℕ → ℕ} {N_max : ℕ} {s : ℕ → ℝ}
    (hi : ∀ j : ℕ, i (j + 1) = i j + N j)
    (hN_pos : ∀ j : ℕ, 1 ≤ N j)
    (hN_le : ∀ j : ℕ, N j ≤ N_max)
    (hs : ∀ j : ℕ, ∀ k : ℕ, i j ≤ k → k < i (j + 1) → s k = 1 / (i j : ℝ)) :
    Summable (fun k ↦ s k ^ 2) ∧ ¬ Summable s := by
  classical
  let f : ℕ → ℕ := fun j ↦ i (j + 1)
  have hf_succ : ∀ j : ℕ, f j + 1 ≤ f (j + 1) := fun j ↦ by
    simpa [f, hi (j + 1)] using Nat.add_le_add_left (hN_pos (j + 1)) (i (j + 1))
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun j ↦ hf_succ j
  have hf0 : 0 < f 0 := by
    rw [show f 0 = i 0 + N 0 from hi 0]
    exact Nat.add_pos_right (i 0) (hN_pos 0)
  have hphase_of_ge : ∀ k : ℕ, i 1 ≤ k → ∃ j : ℕ, i (j + 1) ≤ k ∧ k < i (j + 2) := by
    intro k hk
    have hex : ∃ m : ℕ, k < f m :=
      ⟨k + 1, lt_of_le_of_lt (hf_mono.id_le k) (hf_mono (Nat.lt_succ_self k))⟩
    have hspec : k < f (Nat.find hex) := Nat.find_spec hex
    have hm_ne : Nat.find hex ≠ 0 := by
      intro hm0
      rw [hm0] at hspec
      exact (not_lt_of_ge hk) hspec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : ¬ (k < f j) := Nat.find_min hex (by omega)
    rw [hj] at hspec
    exact ⟨j, le_of_not_gt hmin, hspec⟩
  have hsq : Summable (fun k ↦ s k ^ 2) := by
    rw [← summable_nat_add_iff (i 1)]
    have hmaj : Summable (fun k : ℕ ↦
        ((N_max + 1 : ℕ) : ℝ) ^ 2 * (1 / ((k + i 1 : ℕ) : ℝ) ^ 2)) := by
      have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      exact ((summable_nat_add_iff (i 1)).mpr hp).mul_left (((N_max + 1 : ℕ) : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hmaj
    obtain ⟨j, hjk₁, hjk₂⟩ := hphase_of_ge (k + i 1) (Nat.le_add_left (i 1) k)
    have hsk : s (k + i 1) = 1 / (i (j + 1) : ℝ) := hs (j + 1) (k + i 1) hjk₁ hjk₂
    have hij_nat : 0 < i (j + 1) := lt_of_lt_of_le hf0 (hf_mono.monotone (Nat.zero_le j))
    have hij_pos : (0 : ℝ) < (i (j + 1) : ℝ) := Nat.cast_pos.mpr hij_nat
    have hk_pos : (0 : ℝ) < ((k + i 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hij_nat hjk₁)
    have hij_ge_one : (1 : ℝ) ≤ (i (j + 1) : ℝ) := Nat.one_le_cast.mpr hij_nat
    have hk_le : ((k + i 1 : ℕ) : ℝ) ≤ ((N_max + 1 : ℕ) : ℝ) * (i (j + 1) : ℝ) := by
      have hk_nat : k + i 1 ≤ i (j + 1) + N_max :=
        (by simpa [hi (j + 1)] using hjk₂ : k + i 1 < i (j + 1) + N (j + 1)).le.trans
          (Nat.add_le_add_left (hN_le (j + 1)) (i (j + 1)))
      have hk_real : (k : ℝ) + (i 1 : ℝ) ≤ (i (j + 1) : ℝ) + (N_max : ℝ) := by exact_mod_cast hk_nat
      have hNmax_le : (N_max : ℝ) ≤ (N_max : ℝ) * (i (j + 1) : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg N_max) hij_ge_one
      push_cast
      linarith
    have hinv_le : 1 / (i (j + 1) : ℝ) ≤ ((N_max + 1 : ℕ) : ℝ) / ((k + i 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hij_pos hk_pos, one_mul]
      exact hk_le
    rw [hsk]
    have hsq_le : (1 / (i (j + 1) : ℝ)) ^ 2 ≤
        (((N_max + 1 : ℕ) : ℝ) / ((k + i 1 : ℕ) : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [div_pos one_pos hij_pos, hinv_le]) hinv_le
    simpa only [div_pow, one_pow, mul_one_div] using hsq_le
  refine ⟨hsq, fun hsum ↦ ?_⟩
  have hsum_shift : Summable (fun k ↦ s (k + i 1)) := (summable_nat_add_iff (i 1)).mpr hsum
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s (k + i 1) := fun k ↦ by
    obtain ⟨j, hjk₁, hjk₂⟩ := hphase_of_ge (k + i 1) (Nat.le_add_left (i 1) k)
    rw [hs (j + 1) (k + i 1) hjk₁ hjk₂]
    positivity
  have hico_eq : ∀ M : ℕ,
      ∑ k ∈ Finset.Ico (i 1) (f M), s k =
        ∑ m ∈ Finset.range M, ((f (m + 1) : ℝ) - (f m : ℝ)) / (f m : ℝ) := by
    intro M
    induction M with
    | zero => simp [f]
    | succ M ih =>
      have hle1 : i 1 ≤ f M := hf_mono.monotone (Nat.zero_le M)
      have hle2 : f M ≤ f (M + 1) := (hf_mono (Nat.lt_succ_self M)).le
      rw [← Finset.sum_Ico_consecutive s hle1 hle2, ih, Finset.sum_range_succ]
      congr 1
      have hconst : ∀ k ∈ Finset.Ico (f M) (f (M + 1)), s k = 1 / (f M : ℝ) := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        exact hs (M + 1) k hk.1 hk.2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hle2, one_div, div_eq_mul_inv, mul_comm]
  have hbound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ((f (m + 1) : ℝ) - (f m : ℝ)) / (f m : ℝ) ≤
        ∑' k, s (k + i 1) := fun M ↦ by
    rw [← hico_eq M, Finset.sum_Ico_eq_sum_range]
    have hcongr : ∑ x ∈ Finset.range (f M - i 1), s (i 1 + x) =
        ∑ x ∈ Finset.range (f M - i 1), s (x + i 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [add_comm]
    rw [hcongr]
    exact hsum_shift.sum_le_tsum (Finset.range (f M - i 1)) (fun k _ ↦ hs_nonneg k)
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (tendsto_sum_phase_step_atTop hf_mono hf0)
    ((∑' k, s (k + i 1)) + 1)
  have h1 := hbound M
  have h2 := hM M le_rfl
  linarith

end PhaseStepSeries

end GMRESAndPhases

/-! ### 4. Domain-Authentic `EuclideanSpace ℝ (Fin 2)` Witnesses and Sharpness -/

section PlanarWitnesses

private lemma euclideanFin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma euclideanFin2_coord_abs_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, euclideanFin2_norm_sq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma sub_sq_le_four_mul_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    (z 0 - z 1) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  have hz0 : |z 0| ≤ ‖z‖ := euclideanFin2_coord_abs_le_norm z 0
  have hz1 : |z 1| ≤ ‖z‖ := euclideanFin2_coord_abs_le_norm z 1
  have habs : |z 0 - z 1| ≤ 2 * ‖z‖ := by linarith [abs_sub (z 0) (z 1)]
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * ‖z‖)).mpr habs
  rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  exact hsq

/-- Closed 1D anti-diagonal submodule `{(t, -t) | t ∈ ℝ}` of `EuclideanSpace ℝ (Fin 2)`. -/
def planarAntiDiagSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {v | v 0 + v 1 = 0}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hu hv ⊢
    linarith
  smul_mem' := fun c {v} hv ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    linear_combination c * hv

@[simp, grind =]
lemma mem_planarAntiDiagSubmodule_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ planarAntiDiagSubmodule ↔ v 0 + v 1 = 0 := Iff.rfl

private noncomputable def planarSingularOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let u := x 0 - x 1
  WithLp.toLp 2 (![2 * u + u ^ 2, -(2 * u + u ^ 2)] : Fin 2 → ℝ)

private noncomputable def planarSingularJac (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        let c := (2 + 2 * (x 0 - x 1)) * (v 0 - v 1)
        WithLp.toLp 2 (![c, -c] : Fin 2 → ℝ)
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
private lemma planarSingularJac_apply (x v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarSingularJac x v i =
      (![(2 + 2 * (x 0 - x 1)) * (v 0 - v 1),
        -((2 + 2 * (x 0 - x 1)) * (v 0 - v 1))] : Fin 2 → ℝ) i := rfl

private lemma planarSingularOp_mem (x : EuclideanSpace ℝ (Fin 2)) :
    planarSingularOp x ∈ planarAntiDiagSubmodule := by
  simp [planarSingularOp]

private lemma planarSingularJac_mem (x u : EuclideanSpace ℝ (Fin 2)) :
    planarSingularJac x u ∈ planarAntiDiagSubmodule := by
  simp

private lemma planarSingularJac_singular (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ h : EuclideanSpace ℝ (Fin 2), h ≠ 0 ∧ planarSingularJac x h = 0 := by
  let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  have hh_ne : h ≠ 0 := by
    intro hh0
    have h0 : h 0 = 0 := by rw [hh0]; rfl
    simp [h] at h0
  refine ⟨h, hh_ne, ?_⟩
  ext i
  fin_cases i <;> simp [h]

private lemma planarSingularOp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt planarSingularOp (planarSingularJac x) x := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let diff : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 -
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hdiff : HasFDerivAt diff diff x := diff.hasFDerivAt
  have hq : HasFDerivAt (fun z ↦ 2 * diff z + diff z * diff z)
      ((2 + 2 * diff x) • diff) x := by
    refine ((hdiff.const_mul 2).fun_add (hdiff.mul hdiff)).congr_fderiv ?_
    ext v; simp; ring
  have hg : HasFDerivAt
      (fun z ↦ (![2 * diff z + diff z * diff z,
        -(2 * diff z + diff z * diff z)] : Fin 2 → ℝ))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (2 + 2 * diff x) • diff else -((2 + 2 * diff x) • diff)) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hq
    · exact hq.neg
  have hOp : planarSingularOp = fun z ↦
      e.symm (![2 * diff z + diff z * diff z,
        -(2 * diff z + diff z * diff z)] : Fin 2 → ℝ) := by
    funext z; ext i; fin_cases i <;> simp [planarSingularOp, e, diff] <;> ring
  rw [hOp]
  refine (e.symm.hasFDerivAt.comp x hg).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [e, diff]

private lemma planarSingularJac_lipschitz :
    LipschitzOnWith 16 planarSingularJac univ := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), euclideanFin2_norm_sq, mul_pow, mul_pow]
  have huxy : ((x 0 - x 1) - (y 0 - y 1)) ^ 2 ≤ 4 * ‖x - y‖ ^ 2 := by
    rw [show (x 0 - x 1) - (y 0 - y 1) = (x - y) 0 - (x - y) 1 by simp; ring]
    exact sub_sq_le_four_mul_norm_sq (x - y)
  have huv : (v 0 - v 1) ^ 2 ≤ 4 * ‖v‖ ^ 2 := sub_sq_le_four_mul_norm_sq v
  have hcoord : ∀ i : Fin 2, ((planarSingularJac x - planarSingularJac y) v i) ^ 2 =
      4 * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 * (v 0 - v 1) ^ 2 := fun i ↦ by
    have hsub : (planarSingularJac x - planarSingularJac y) v i =
        planarSingularJac x v i - planarSingularJac y v i := rfl
    rw [hsub]
    fin_cases i <;> simp <;> ring
  rw [hcoord 0, hcoord 1]
  have hprod : ((x 0 - x 1) - (y 0 - y 1)) ^ 2 * (v 0 - v 1) ^ 2 ≤
      (4 * ‖x - y‖ ^ 2) * (4 * ‖v‖ ^ 2) :=
    mul_le_mul huxy huv (sq_nonneg _) (by positivity)
  nlinarith

private noncomputable def planarSubspaceJacEquiv (y : planarAntiDiagSubmodule)
    (hy : y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4)) :
    planarAntiDiagSubmodule ≃L[ℝ] planarAntiDiagSubmodule := by
  have hy_norm : ‖y‖ ≤ 1 / 4 := by simpa using mem_closedBall_zero_iff.mp hy
  have hy0 : |(y : EuclideanSpace ℝ (Fin 2)) 0| ≤ 1 / 4 :=
    (euclideanFin2_coord_abs_le_norm (y : EuclideanSpace ℝ (Fin 2)) 0).trans hy_norm
  have hc_pos : 0 < 4 * (1 + 2 * (y : EuclideanSpace ℝ (Fin 2)) 0) := by
    linarith [(abs_le.mp hy0).1]
  let c : ℝ := 4 * (1 + 2 * (y : EuclideanSpace ℝ (Fin 2)) 0)
  exact LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ c • u
      map_add' := fun u v ↦ smul_add c u v
      map_smul' := fun a u ↦ smul_comm c a u
      invFun := fun u ↦ c⁻¹ • u
      left_inv := fun u ↦ inv_smul_smul₀ hc_pos.ne' u
      right_inv := fun u ↦ smul_inv_smul₀ hc_pos.ne' u }

private lemma planarSubspaceJacEquiv_eq (y : planarAntiDiagSubmodule)
    (hy : y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4)) :
    (planarSubspaceJacEquiv y hy : planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule) =
      shiftedSubspaceOp planarAntiDiagSubmodule 0 planarSingularJac
        (fun v u _ ↦ planarSingularJac_mem (0 + v) u) y := by
  ext u i
  have hy_mem : (y : EuclideanSpace ℝ (Fin 2)) 0 + (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 :=
    (mem_planarAntiDiagSubmodule_iff _).mp y.property
  have hu_mem : (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 = 0 :=
    (mem_planarAntiDiagSubmodule_iff _).mp u.property
  have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = -(y : EuclideanSpace ℝ (Fin 2)) 0 := by linarith
  have hu1 : (u : EuclideanSpace ℝ (Fin 2)) 1 = -(u : EuclideanSpace ℝ (Fin 2)) 0 := by linarith
  change ((planarSubspaceJacEquiv y hy u : planarAntiDiagSubmodule) :
      EuclideanSpace ℝ (Fin 2)) i = planarSingularJac (0 + y) u i
  fin_cases i <;> simp [planarSubspaceJacEquiv, hy1, hu1] <;> ring

private lemma planarSubspaceJacEquiv_symm_le (y : planarAntiDiagSubmodule)
    (hy : y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4)) :
    ‖((planarSubspaceJacEquiv y hy).symm :
        planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule)‖ ≤ (1 / 2 : ℝ) := by
  have hy_norm : ‖y‖ ≤ 1 / 4 := by simpa using mem_closedBall_zero_iff.mp hy
  have hy0 : |(y : EuclideanSpace ℝ (Fin 2)) 0| ≤ 1 / 4 :=
    (euclideanFin2_coord_abs_le_norm (y : EuclideanSpace ℝ (Fin 2)) 0).trans hy_norm
  have hc_ge : (2 : ℝ) ≤ 4 * (1 + 2 * (y : EuclideanSpace ℝ (Fin 2)) 0) := by
    linarith [(abs_le.mp hy0).1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
  have hsymm : ((planarSubspaceJacEquiv y hy).symm :
      planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule) w =
      (4 * (1 + 2 * (y : EuclideanSpace ℝ (Fin 2)) 0))⁻¹ • w := rfl
  rw [hsymm, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (by rw [one_div]; exact inv_anti₀ (by norm_num) hc_ge) (norm_nonneg w)

/-- **Domain-authentic 2D singular-Jacobian adaptive inexact Newton witness**: on
`EuclideanSpace ℝ (Fin 2)`, the nonlinear operator
`F(x) = (2(x₀ - x₁) + (x₀ - x₁)², -(2(x₀ - x₁) + (x₀ - x₁)²))` has Fréchet derivative `J(x)` that
is singular everywhere on `ℝ²` (`∃ h ≠ 0, J(x) h = 0`), yet `F` and `J` preserve the closed
subspace `V = planarAntiDiagSubmodule = {(t, -t)}`, where the shifted subspace reduction possesses
an explicit nonzero adaptive inexact Newton trajectory (`η_k = min (1 / 2) ‖F_V(v k)‖`) remaining
in `AffineSubspace.mk' 0 V`, converging Q-quadratically and Q-superlinearly to `0`, and obeying
uniform residual contraction `‖F_V(v (k + 1))‖ ≤ (1 / 2) * ‖F_V(v k)‖`. -/
theorem exists_planar_subspace_adaptiveInexactNewton_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hF : ∀ v : planarAntiDiagSubmodule, F (0 + v) ∈ planarAntiDiagSubmodule)
      (hG : ∀ v : planarAntiDiagSubmodule, ∀ u ∈ planarAntiDiagSubmodule,
        G (0 + v) u ∈ planarAntiDiagSubmodule)
      (v : ℕ → planarAntiDiagSubmodule)
      (C_quad : ℝ),
      (∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt F (G x) x ∧ ∃ h ≠ 0, G x h = 0) ∧
      (∀ y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4),
        HasFDerivAt (shiftedSubspaceMap planarAntiDiagSubmodule 0 F hF)
          (shiftedSubspaceOp planarAntiDiagSubmodule 0 G hG y) y) ∧
      v 0 ≠ 0 ∧
      0 ≤ C_quad ∧
      (∀ k : ℕ, 0 + (v k : EuclideanSpace ℝ (Fin 2)) ∈
        AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2)) planarAntiDiagSubmodule) ∧
      (∀ k : ℕ, ‖v (k + 1) - 0‖ ≤ C_quad * ‖v k - 0‖ ^ 2) ∧
      (∀ k : ℕ, ‖shiftedSubspaceMap planarAntiDiagSubmodule 0 F hF (v (k + 1))‖ ≤
        (1 / 2 : ℝ) * ‖shiftedSubspaceMap planarAntiDiagSubmodule 0 F hF (v k)‖) ∧
      Tendsto v atTop (𝓝 0) ∧
      Optimization.ConvergesQSuperlinearlyTo v 0 := by
  classical
  let F := planarSingularOp
  let G := planarSingularJac
  have hF : ∀ v : planarAntiDiagSubmodule, F (0 + v) ∈ planarAntiDiagSubmodule :=
    fun v ↦ planarSingularOp_mem (0 + v)
  have hG : ∀ v : planarAntiDiagSubmodule, ∀ u ∈ planarAntiDiagSubmodule,
      G (0 + v) u ∈ planarAntiDiagSubmodule :=
    fun v u _ ↦ planarSingularJac_mem (0 + v) u
  let J_V : planarAntiDiagSubmodule → planarAntiDiagSubmodule ≃L[ℝ] planarAntiDiagSubmodule :=
    fun y ↦
      if hy : y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4) then
        planarSubspaceJacEquiv y hy
      else
        ContinuousLinearEquiv.refl ℝ planarAntiDiagSubmodule
  have hJ_eq : ∀ y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4),
      (J_V y : planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule) =
        shiftedSubspaceOp planarAntiDiagSubmodule 0 G hG y := fun y hy ↦ by
    have hd : J_V y = planarSubspaceJacEquiv y hy := by simp only [J_V]; split_ifs; rfl
    rw [hd]
    exact planarSubspaceJacEquiv_eq y hy
  have hF_sub : ∀ y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4),
      HasFDerivAt (shiftedSubspaceMap planarAntiDiagSubmodule 0 F hF)
        (J_V y : planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule) y := fun y hy ↦ by
    rw [hJ_eq y hy]
    exact hasFDerivAt_shiftedSubspaceMap (planarSingularOp_hasFDerivAt (0 + y)) (fun _ _ ↦ rfl)
  have hJ_lip : LipschitzOnWith 16
      (fun y ↦ (J_V y : planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule))
      (closedBall (0 : planarAntiDiagSubmodule) (1 / 4)) := by
    have hG_on : LipschitzOnWith 16 G
        ((fun v : planarAntiDiagSubmodule ↦ (0 : EuclideanSpace ℝ (Fin 2)) + (v : _)) ''
          closedBall (0 : planarAntiDiagSubmodule) (1 / 4)) :=
      planarSingularJac_lipschitz.mono (subset_univ _)
    have hsub := lipschitzOnWith_shiftedSubspaceOp (hG := hG) hG_on
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hJ_eq x hx, hJ_eq y hy]
    exact hsub.dist_le_mul x hx y hy
  have hM_sub : ∀ y ∈ closedBall (0 : planarAntiDiagSubmodule) (1 / 4),
      ‖((J_V y).symm : planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule)‖ ≤
        (1 / 2 : ℝ) := fun y hy ↦ by
    have hd : J_V y = planarSubspaceJacEquiv y hy := by simp only [J_V]; split_ifs; rfl
    rw [hd]
    exact planarSubspaceJacEquiv_symm_le y hy
  have hroot_sub : shiftedSubspaceMap planarAntiDiagSubmodule 0 F hF 0 = 0 := by
    ext i; fin_cases i <;> simp [F, planarSingularOp]
  let K₁ : ℝ := ‖(J_V 0 : planarAntiDiagSubmodule →L[ℝ] planarAntiDiagSubmodule)‖ +
    ((16 : ℝ≥0) : ℝ) * (1 / 4 : ℝ)
  let C_quad : ℝ := (1 / 2 : ℝ) * K₁ ^ 2 * 1 + (1 / 2 : ℝ) * ((16 : ℝ≥0) : ℝ) / 2
  let δ₁ : ℝ := min (1 / 4 : ℝ) (1 / (2 * (C_quad + 1)))
  obtain ⟨hδ₁, -, hC0, hCδ₁, hconv⟩ := adaptiveInexactNewton_convergence_core
    (r := 1 / 4) (η_tol := 1 / 2) (ν₂ := 1) (M := 1 / 2) (L := 16)
    (by norm_num) (by norm_num) (by norm_num) hroot_sub hF_sub hJ_lip hM_sub
  obtain ⟨δ₂, hδ₂, hdec⟩ := exists_closedBall_adaptiveInexactNewton_residual_decrease
    (r := 1 / 4) (η_tol := 1 / 2) (ν₁ := 1 / 2) (ν₂ := 1) (M := 1 / 2) (L := 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hroot_sub hF_sub hJ_lip hM_sub
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let t₀ : ℝ := min (1 / 8) (δ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  let v₀ : planarAntiDiagSubmodule := ⟨WithLp.toLp 2 (![t₀, -t₀] : Fin 2 → ℝ), by simp⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hcoord : (v₀ : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h0]; rfl
    simp [v₀] at hcoord
    linarith
  have hv₀_norm : ‖v₀ - 0‖ ≤ δ := by
    rw [sub_zero, ← Submodule.norm_coe]
    refine (sq_le_sq₀ (norm_nonneg _) hδ.le).mp ?_
    rw [euclideanFin2_norm_sq]
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht₀_le : t₀ ≤ δ / 2 := min_le_right _ _
    nlinarith
  have hv₀_δ₁ : v₀ ∈ closedBall (0 : planarAntiDiagSubmodule) δ₁ :=
    mem_closedBall_iff_norm.mpr (hv₀_norm.trans (min_le_left _ _))
  let F_V := shiftedSubspaceMap planarAntiDiagSubmodule 0 F hF
  let step : planarAntiDiagSubmodule → planarAntiDiagSubmodule := fun u ↦
    u - (1 - min (1 / 2 : ℝ) (1 * ‖F_V u‖)) • (J_V u).symm (F_V u)
  let v : ℕ → planarAntiDiagSubmodule := fun k ↦ step^[k] v₀
  have hstep_inexact : ∀ k : ℕ,
      IsInexactNewtonStep (fun y ↦ (J_V y : planarAntiDiagSubmodule →L[ℝ] _)) F_V
        (min (1 / 2 : ℝ) (1 * ‖F_V (v k)‖)) (v k) (v (k + 1) - v k) := fun k ↦ by
    rw [isInexactNewtonStep_iff]
    have hdiff : v (k + 1) - v k =
        (-(1 - min (1 / 2 : ℝ) (1 * ‖F_V (v k)‖))) • (J_V (v k)).symm (F_V (v k)) := by
      change step^[k + 1] v₀ - step^[k] v₀ = _
      rw [Function.iterate_succ_apply' step k v₀]
      simp only [step, sub_sub_cancel_left, neg_smul]
      rfl
    rw [hdiff, map_smul, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      neg_smul, sub_smul, one_smul,
      show -(F_V (v k) - min (1 / 2 : ℝ) (1 * ‖F_V (v k)‖) • F_V (v k)) + F_V (v k) =
        min (1 / 2 : ℝ) (1 * ‖F_V (v k)‖) • F_V (v k) by abel,
      norm_smul, Real.norm_of_nonneg (le_min (by norm_num) (by positivity))]
  rcases hconv v hv₀_δ₁ hstep_inexact with ⟨htraj_δ₁, hquad, -, hlim, hsup⟩
  have hres_dec : ∀ k : ℕ, ‖F_V (v (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖F_V (v k)‖ := fun k ↦ by
    have hk_δ₂ : v k ∈ closedBall (0 : planarAntiDiagSubmodule) δ₂ := by
      have hle : ‖v k - 0‖ ≤ δ := by
        induction k with
        | zero => exact hv₀_norm
        | succ m ih =>
          have hm_half : C_quad * ‖v m - 0‖ ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left
              (mem_closedBall_iff_norm.mp (htraj_δ₁ m).1) hC0).trans hCδ₁
          have hqm : ‖v (m + 1) - 0‖ ≤ (C_quad * ‖v m - 0‖) * ‖v m - 0‖ := by
            have h0 : ‖v (m + 1) - 0‖ ≤ C_quad * ‖v m - 0‖ ^ 2 := hquad m
            rwa [sq, ← mul_assoc] at h0
          calc
            ‖v (m + 1) - 0‖ ≤ (C_quad * ‖v m - 0‖) * ‖v m - 0‖ := hqm
            _ ≤ (1 / 2 : ℝ) * ‖v m - 0‖ :=
              mul_le_mul_of_nonneg_right hm_half (norm_nonneg _)
            _ ≤ δ := by linarith [norm_nonneg (v m - 0)]
      exact mem_closedBall_iff_norm.mpr (hle.trans (min_le_right _ _))
    have hdk := hdec (v k) hk_δ₂ (v (k + 1) - v k) (hstep_inexact k)
    rw [add_sub_cancel] at hdk
    linarith
  refine ⟨F, G, hF, hG, v, C_quad,
    fun x ↦ ⟨planarSingularOp_hasFDerivAt x, planarSingularJac_singular x⟩,
    fun y hy ↦ by rw [← hJ_eq y hy]; exact hF_sub y hy,
    hv₀_ne, hC0, fun k ↦ ?_, hquad, hres_dec, hlim, hsup⟩
  have haff := (add_mem_affineSubspace planarAntiDiagSubmodule 0 0 (v k)).2
  rwa [ZeroMemClass.coe_zero, add_zero] at haff

/-- **Sharpness counterexample for adaptive forcing on `EuclideanSpace ℝ (Fin 2)`**: when the
relative forcing parameter stays bounded away from zero (`η_k = 1 / 2`), even for the linear
identity operator `F(x) = x` (`L = 0`), the inexact Newton iterates `v k = ((1 / 2) ^ k, 0)`
satisfy `IsInexactNewtonStep` at every step and converge Q-linearly with factor `1 / 2`, yet fail
to converge Q-superlinearly or Q-quadratically. -/
theorem exists_planar_constant_forcing_linear_slowdown :
    ∃ (J : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (v : ℕ → EuclideanSpace ℝ (Fin 2)),
      F 0 = 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        HasFDerivAt F (J y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y) ∧
      LipschitzOnWith 0
        (fun y ↦ (J y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) univ ∧
      (∀ k : ℕ, IsInexactNewtonStep
        (fun y ↦ (J y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) F
        (1 / 2) (v k) (v (k + 1) - v k)) ∧
      Optimization.ConvergesQLinearlyTo v 0 (1 / 2) ∧
      ¬ Optimization.ConvergesQSuperlinearlyTo v 0 ∧
      (∀ C : ℝ, 0 ≤ C → ∃ k : ℕ, ¬ (‖v (k + 1) - 0‖ ≤ C * ‖v k - 0‖ ^ 2)) := by
  let J : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let v : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 (![(1 / 2 : ℝ) ^ k, 0] : Fin 2 → ℝ)
  have hv_norm : ∀ k : ℕ, ‖v k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
    rw [euclideanFin2_norm_sq]
    simp [v]
  have hstep : ∀ k : ℕ, IsInexactNewtonStep
      (fun y ↦ (J y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) F
      (1 / 2) (v k) (v (k + 1) - v k) := fun k ↦ by
    rw [isInexactNewtonStep_iff]
    have heq : (J (v k) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (v (k + 1) - v k) + F (v k) = v (k + 1) := by simp [J, F]
    rw [heq, hv_norm (k + 1)]
    change (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) * ‖v k‖
    rw [hv_norm k, pow_succ']
  have hqlin : Optimization.ConvergesQLinearlyTo v 0 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, hv_norm (k + 1), hv_norm k, pow_succ']
  have hnot_sup : ¬ Optimization.ConvergesQSuperlinearlyTo v 0 := by
    intro hsup
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Optimization.convergesQSuperlinearlyTo_iff.mp hsup (1 / 4) (by norm_num))
    have hN' := hN N le_rfl
    rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, hv_norm (N + 1), hv_norm N] at hN'
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    rw [pow_succ'] at hN'
    nlinarith
  have hnot_quad : ∀ C : ℝ, 0 ≤ C → ∃ k : ℕ, ¬ (‖v (k + 1) - 0‖ ≤ C * ‖v k - 0‖ ^ 2) := by
    intro C hC
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (hlim (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (C + 1)))))
    refine ⟨k, fun hle ↦ ?_⟩
    rw [sub_zero, sub_zero, hv_norm (k + 1), hv_norm k] at hle
    have hmul : (C + 1) * (1 / 2 : ℝ) ^ k < 1 / 2 := by
      have h1 := mul_lt_mul_of_pos_left (hk k le_rfl) (by positivity : 0 < C + 1)
      have h2 : (C + 1) * (1 / (2 * (C + 1))) = 1 / 2 := by field_simp
      linarith
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [pow_succ'] at hle
    nlinarith
  exact ⟨J, F, v, rfl, fun y ↦ hasFDerivAt_id y,
    LipschitzOnWith.of_dist_le_mul (fun x _ y _ ↦ by simp [J]),
    hstep, hqlin, hnot_sup, hnot_quad⟩

/-- **Planar GMRES subspace-invariance witness**: for `A = 2 • 1` and right-hand side
`b = (3, -3) ∈ planarAntiDiagSubmodule`, `gmresTolIterate A b (1 / 8)` lies in
`planarAntiDiagSubmodule` and satisfies `‖A.toEuclideanLin (gmresTolIterate A b (1 / 8)) - b‖ ≤
(1 / 8) * ‖b‖`. -/
theorem exists_planar_gmresTolIterate_subspace_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧
      b ≠ 0 ∧
      b ∈ planarAntiDiagSubmodule ∧
      (∀ u ∈ planarAntiDiagSubmodule, A.toEuclideanLin u ∈ planarAntiDiagSubmodule) ∧
      gmresTolIterate A b (1 / 8) ∈ planarAntiDiagSubmodule ∧
      ‖A.toEuclideanLin (gmresTolIterate A b (1 / 8)) - b‖ ≤ (1 / 8 : ℝ) * ‖b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![3, -3] : Fin 2 → ℝ)
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hcoord : b 0 = 0 := by rw [h0]; rfl
    simp [b] at hcoord
  have hb : b ∈ planarAntiDiagSubmodule := by simp [b]
  have hW : ∀ u ∈ planarAntiDiagSubmodule, A.toEuclideanLin u ∈ planarAntiDiagSubmodule := by
    intro u hu
    have heq : A.toEuclideanLin u = (2 : ℝ) • u := by
      simp [A]
    rw [heq]
    exact planarAntiDiagSubmodule.smul_mem 2 hu
  exact ⟨A, b, hA, hb_ne, hb, hW,
    gmresTolIterate_mem_submodule A planarAntiDiagSubmodule b (1 / 8) hb hW,
    gmresTolIterate_residual_le hA b (by norm_num)⟩

end PlanarWitnesses

end NumericalAnalysis.NonlinearEquations
